#!/usr/bin/env bash
# Adversarial mutant audit for SkewCorners/check.sh.
# Runs check.sh against 14 hostile mutations (harness, axiom, word, proof, and
# compiling statement-pin weakenings) in isolated temp copies (at most 2 workers)
# and verifies EVERY SINGLE mutant is rejected at the exact expected stage (0 survivors).
set -euo pipefail
cd "$(dirname "$0")"

RESDIR=$(mktemp -d "${TMPDIR:-/tmp}/skewcorners-mutres.XXXXXX")
trap 'rm -rf "$RESDIR"' EXIT

run_one() {
  local idx="$1"
  local name="$2"
  local expected_stage="$3"
  local patch_cmd="$4"
  local tmp
  tmp=$(mktemp -d "${TMPDIR:-/tmp}/skewcorners-mutant.XXXXXX")
  cp -Rp SkewCorners SkewCorners.lean Audit.lean Statements.lean axioms.expected \
         lakefile.toml lean-toolchain lake-manifest.json check.sh "$tmp/"
  mkdir -p "$tmp/.lake"
  ln -s "$(cd .lake/packages && pwd -P)" "$tmp/.lake/packages"
  if [ -d .lake/build ]; then
    cp -Rp .lake/build "$tmp/.lake/build"
  fi
  (cd "$tmp" && eval "$patch_cmd")
  local out rc=0
  out=$(cd "$tmp" && ./check.sh 2>&1) || rc=$?
  rm -rf "$tmp"
  if [ "$rc" -ne 0 ] && echo "$out" | grep -q "FAIL \[$expected_stage\]"; then
    printf "CAUGHT  [%s] %s\n" "$expected_stage" "$name" > "$RESDIR/$idx.out"
    echo "PASS" > "$RESDIR/$idx.status"
  else
    {
      printf "SURVIVED [%s] %s (rc=%s)\n" "$expected_stage" "$name" "$rc"
      echo "$out" | tail -20
    } > "$RESDIR/$idx.out"
    echo "FAIL" > "$RESDIR/$idx.status"
  fi
  cat "$RESDIR/$idx.out"
}

# Bounded 2-worker dispatcher (CPU discipline: <= 2 concurrent Lean/check processes)
PIDS=()
IDX=0
launch_mutant() {
  IDX=$((IDX + 1))
  local id
  id=$(printf "%02d" "$IDX")
  run_one "$id" "$1" "$2" "$3" &
  PIDS+=("$!")
  if [ "${#PIDS[@]}" -ge 2 ]; then
    wait "${PIDS[0]}" || true
    PIDS=("${PIDS[@]:1}")
  fi
}

# 1-4: Forbidden-word / sorry / axiom / option injections (Stage b)
launch_mutant "inject sorry in CarryProof.lean" "b" \
  "python3 -c 'p=\"SkewCorners/CarryProof.lean\"; s=open(p).read().replace(\"apply hd\n  linarith\",\"sorry\",1); open(p,\"w\").write(s)'"

launch_mutant "inject axiom in Defs.lean" "b" \
  "python3 -c 'p=\"SkewCorners/Defs.lean\"; s=open(p).read()+\"\naxiom fakeAx : False\n\"; open(p,\"w\").write(s)'"

launch_mutant "inject native_decide comment in Defs.lean" "b" \
  "python3 -c 'p=\"SkewCorners/Defs.lean\"; s=\"-- native_decide\n\"+open(p).read(); open(p,\"w\").write(s)'"

launch_mutant "inject set_option in ShellBound.lean" "b" \
  "python3 -c 'p=\"SkewCorners/ShellBound.lean\"; s=\"set_option maxHeartbeats 0\n\"+open(p).read(); open(p,\"w\").write(s)'"

# 5-6: Layout & toolchain tampering (Stage a)
launch_mutant "add extra unaudited file under SkewCorners/" "a" \
  "printf 'import Mathlib\nnamespace SkewCorners\nend SkewCorners\n' > SkewCorners/Extra.lean"

launch_mutant "tamper lean-toolchain version" "a" \
  "echo 'leanprover/lean4:v4.33.0' > lean-toolchain"

# 7-8: Audit & axiom-list tampering (Stage d)
launch_mutant "drop headline skew_corners_explicit_bound from Audit.lean" "d" \
  "grep -v 'skew_corners_explicit_bound' Audit.lean > Audit.lean.tmp && mv Audit.lean.tmp Audit.lean"

launch_mutant "tamper axioms.expected with sorryAx" "d" \
  "python3 -c 'p=\"axioms.expected\"; s=open(p).read().replace(\"propext\", \"sorryAx\", 1); open(p,\"w\").write(s)'"

# 9-12: Statement weakening mutations that STILL COMPILE cleanly, caught by Statements.lean (Stage e)
launch_mutant "weaken SkewCornerFree to positive shifts d > 0 only in Defs.lean (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"SkewCorners/Defs.lean\"
s = open(p).read().replace(\"∀ (x y y\x27 : ℕ) (d : ℤ), d ≠ 0 →\", \"∀ (x y y\x27 : ℕ) (d : ℤ), 0 < d →\", 1)
open(p, \"w\").write(s)
p2 = \"SkewCorners/CarryProof.lean\"
s2 = open(p2).read().replace(\"apply hd\n  linarith\", \"linarith\", 1)
open(p2, \"w\").write(s2)
'"

launch_mutant "weaken prefactor 1/16 -> 1/32 in skew_corners_explicit_bound (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"SkewCorners/Asymptotic.lean\"
s = open(p).read()
s = s.replace(\"(1 / 16 : ℝ) * (N : ℝ) ^ 2 /\", \"(1 / 32 : ℝ) * (N : ℝ) ^ 2 /\", 2)
s = s.replace(\"have hpref : (1 / 16 : ℝ) ≤ c_num / c_den\", \"have hpref : (1 / 32 : ℝ) ≤ c_num / c_den\", 1)
s = s.replace(\"set U : ℝ := 64 / (ε * Real.log 2) ^ 2\", \"set U : ℝ := 128 / (ε * Real.log 2) ^ 2\", 1)
s = s.replace(\"rw [show U = 64 / (ε * Real.log 2) ^ 2 from rfl]\", \"rw [show U = 128 / (ε * Real.log 2) ^ 2 from rfl]\", 1)
s = s.replace(\"have h16u_le : 16 * u ≤ (2 : ℝ) ^ (ε * u)\", \"have h16u_le : 32 * u ≤ (2 : ℝ) ^ (ε * u)\", 1)
s = s.replace(\"have hux : 16 * u ≤ x ^ 2 / 4\", \"have hux : 32 * u ≤ x ^ 2 / 4\", 1)
s = s.replace(\"have hU_mul : 64 ≤ u * (ε * Real.log 2) ^ 2\", \"have hU_mul : 128 ≤ u * (ε * Real.log 2) ^ 2\", 1)
s = s.replace(\"have h\x27 : 64 / (ε * Real.log 2) ^ 2 ≤ u := hu_ge_U\", \"have h\x27 : 128 / (ε * Real.log 2) ^ 2 ≤ u := hu_ge_U\", 1)
s = s.replace(\"have hden_le : 16 * (u * (2 : ℝ) ^ (4 * u)) ≤\", \"have hden_le : 32 * (u * (2 : ℝ) ^ (4 * u)) ≤\", 1)
s = s.replace(\"have h16_eq : (1 / 16 : ℝ) * (N : ℝ) ^ 2 / (u * (2 : ℝ) ^ (4 * u)) =\n      (N : ℝ) ^ 2 / (16 * (u * (2 : ℝ) ^ (4 * u)))\", \"have h16_eq : (1 / 32 : ℝ) * (N : ℝ) ^ 2 / (u * (2 : ℝ) ^ (4 * u)) =\n      (N : ℝ) ^ 2 / (32 * (u * (2 : ℝ) ^ (4 * u)))\", 1)
open(p, \"w\").write(s)
'"

launch_mutant "weaken beats_e9_exponent 4 -> 3 (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"SkewCorners/Asymptotic.lean\"
s = open(p).read()
s = s.replace(\"theorem beats_e9_exponent : (4 : ℝ) < 4 * Real.sqrt (Real.logb 2 3)\", \"theorem beats_e9_exponent : (3 : ℝ) < 4 * Real.sqrt (Real.logb 2 3)\", 1)
s = s.replace(\"have := beats_e9_exponent\n    dsimp [ε]\n    linarith\", \"have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)\n    have h1 : (1 : ℝ) < Real.logb 2 3 := by rw [Real.logb, one_lt_div hlog2]; exact Real.log_lt_log (by norm_num) (by norm_num)\n    have hsq : (1 : ℝ) < Real.sqrt (Real.logb 2 3) := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) h1\n    dsimp [ε]\n    linarith\")
open(p, \"w\").write(s)
'"

launch_mutant "weaken beats_beker_exponent 4 -> 3 (compiles, caught by Statements)" "e" \
  "python3 -c '
p = \"SkewCorners/Asymptotic.lean\"
s = open(p).read().replace(\"theorem beats_beker_exponent : (4 : ℝ) < 4 * Real.sqrt 2\", \"theorem beats_beker_exponent : (3 : ℝ) < 4 * Real.sqrt 2\", 1)
open(p, \"w\").write(s)
'"

# 13-14: Proof-step mutations (Stage c)
launch_mutant "break carry-positivity summation-by-parts in CarryProof.lean" "c" \
  "python3 -c 'p=\"SkewCorners/CarryProof.lean\"; s=open(p).read(); old=\"have hsq_nonpos : ∑ k : Fin n, ((x\x27 k : ℤ) - (x k : ℤ)) ^ 2 ≤ 0 := by linarith\"; assert old in s; s=s.replace(old,\"have hsq_nonpos : ∑ k : Fin n, ((x\x27 k : ℤ) - (x k : ℤ)) ^ 2 ≤ 0 := False.elim (by omega)\",1); open(p,\"w\").write(s)'"

launch_mutant "break Popoviciu variance bound in ShellBound.lean" "c" \
  "python3 -c 'p=\"SkewCorners/ShellBound.lean\"; s=open(p).read().replace(\"have hquad : L * μ - μ ^ 2 ≤ L ^ 2 / 4 := by\n    have : (μ - L / 2) ^ 2 ≥ 0 := sq_nonneg _\n    nlinarith\",\"have hquad : L * μ - μ ^ 2 ≤ L ^ 2 / 4 := by omega\",1); open(p,\"w\").write(s)'"

for pid in "${PIDS[@]}"; do
  wait "$pid" || true
done

PASS=$({ grep -l "^PASS$" "$RESDIR"/*.status 2>/dev/null || true; } | wc -l | tr -d " ")
FAIL=$({ grep -l "^FAIL$" "$RESDIR"/*.status 2>/dev/null || true; } | wc -l | tr -d " ")
echo
echo "MUTANT SUMMARY: $PASS caught, $FAIL survived"
[ "$FAIL" -eq 0 ] && [ "$PASS" -eq 14 ]
