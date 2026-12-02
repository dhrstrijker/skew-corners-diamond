#!/usr/bin/env bash
# 6-stage acceptance & adversarial audit harness for SkewCorners.
#
#   ./check.sh            run all six stages against the current build
#   ./check.sh --clean    move .lake/build aside first to rebuild from scratch
set -euo pipefail
cd "$(dirname "$0")"

CLEAN=0
for arg in "$@"; do
  case "$arg" in
    --clean) CLEAN=1 ;;
    *) echo "usage: $0 [--clean]" >&2; exit 2 ;;
  esac
done

LOGDIR="${CHECK_LOG_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/skewcorners-check.XXXXXX")}"
mkdir -p "$LOGDIR"

LIB=SkewCorners
VERSION=v4.33.1

MODULES=(
  SkewCorners.Defs
  SkewCorners.CarryProof
  SkewCorners.ShellBound
  SkewCorners.Asymptotic
)

HEADLINE=(
  triShell_skewCornerFree
  skew_corners_finite_bound
  skew_corners_explicit_bound
  skew_corners_asymptotic
  beats_e9_exponent
  beats_beker_exponent
  beats_e9_asymptotic
)

REQUIRED='sorry|admit|decide|native_decide|bv_decide|axiom|unsafe|partial|implemented_by|extern|opaque|csimp|set_option|macro|notation|syntax|elab|attribute|run_cmd'
EXTRA='sorryAx|ofReduceBool|trustCompiler|reduceBool|skipKernelTC|addDecl|macro_rules|elab_rules|command_elab|term_elab|declare_syntax_cat|run_elab|run_tac|run_meta|initialize|builtin_initialize|include|instance|infix|infixl|infixr|prefix|postfix|local|scoped|deriving|unif_hint|binder_predicate|export|alias'
WORD_RE="(^|[^A-Za-z0-9])(${REQUIRED}|${EXTRA})(\$|[^A-Za-z0-9])"
SYMBOL_RE='@\[|\+native|«'
HASH_RE='#[A-Za-z_]'
AUDIT_LINE_RE="^#print axioms ${LIB}\\.[A-Za-z0-9_.']+\$"
STD='(propext|Classical\.choice|Quot\.sound)'
AXIOM_LINE_RE="^'${LIB}\\.[A-Za-z0-9_.']+' (does not depend on any axioms|depends on axioms: \\[${STD}(, ${STD})*\\])\$"

RESULTS=()
FAILED=()
REASON=""

report() {
  if [ "$3" -eq 0 ]; then
    echo "PASS [$1] $2: $4"
    RESULTS+=("PASS [$1] $2")
  else
    echo "FAIL [$1] $2: $4"
    RESULTS+=("FAIL [$1] $2")
    FAILED+=("$1")
  fi
}

module_file() { echo "$(echo "$1" | tr . /).lean"; }
scan() { LC_ALL=C grep -nE "$1" "${@:2}" /dev/null; }

stage_a() {
  local expected actual m f root_expected imports bad ns rev head note
  expected=$(for m in "${MODULES[@]}"; do module_file "$m"; done | LC_ALL=C sort)
  [ -d "$LIB" ] || { REASON="directory $LIB is missing"; return 1; }
  for f in "$LIB.lean" Audit.lean Statements.lean axioms.expected lakefile.toml lean-toolchain lake-manifest.json; do
    [ -f "$f" ] || { REASON="$f is missing"; return 1; }
  done
  [ -z "$(find "$LIB" "$LIB.lean" Audit.lean Statements.lean axioms.expected -type l)" ] \
    || { REASON="symbolic link among the sources"; return 1; }
  actual=$(find "$LIB" -type f | LC_ALL=C sort)
  if [ "$actual" != "$expected" ]; then
    REASON="files under $LIB/ differ from expected"
    return 1
  fi
  root_expected=$(for m in "${MODULES[@]}"; do echo "import $m"; done | LC_ALL=C sort)
  if [ "$(LC_ALL=C sort "$LIB.lean")" != "$root_expected" ]; then
    REASON="$LIB.lean is not exactly the list of module imports"
    return 1
  fi
  for m in "${MODULES[@]}"; do
    f=$(module_file "$m")
    imports=$(grep -E '^[[:space:]]*(public |meta |private )*import([[:space:]]|$)' "$f" || true)
    [ -n "$imports" ] || { REASON="$f has no import"; return 1; }
    bad=$(echo "$imports" | grep -vxE "import (Mathlib|$(IFS='|'; echo "${MODULES[*]}" | sed 's/\./\\./g'))" || true)
    [ -z "$bad" ] || { REASON="$f imports unexpected module: $bad"; return 1; }
    ns=$(grep -E '^[[:space:]]*(namespace|section|end)([[:space:]]|$)' "$f" | tr '\n' ';')
    [ "$ns" = "namespace $LIB;end $LIB;" ] \
      || { REASON="$f: expected single namespace $LIB ... end $LIB, found '$ns'"; return 1; }
  done
  for f in Audit.lean Statements.lean; do
    [ "$(grep -E '^[[:space:]]*(public |meta |private )*import([[:space:]]|$)' "$f")" = "import $LIB" ] \
      || { REASON="$f must import exactly $LIB"; return 1; }
  done
  [ "$(cat lean-toolchain)" = "leanprover/lean4:$VERSION" ] \
    || { REASON="lean-toolchain is not leanprover/lean4:$VERSION"; return 1; }
  grep -A8 '"url": "https://github.com/leanprover-community/mathlib4"' lake-manifest.json \
      | grep -q "\"inputRev\": \"$VERSION\"" \
    || { REASON="lake-manifest.json does not pin Mathlib $VERSION"; return 1; }
  [ -e .lake/packages ] || { REASON=".lake/packages is missing"; return 1; }
  rev=$(grep -A8 '"url": "https://github.com/leanprover-community/mathlib4"' lake-manifest.json \
      | sed -nE 's/.*"rev": "([0-9a-f]+)".*/\1/p' | head -1)
  head=$(git -C .lake/packages/mathlib rev-parse HEAD 2>/dev/null || true)
  note="Mathlib checkout ${rev:0:12}"
  if [ -n "$head" ] && [ "$rev" != "$head" ]; then
    REASON="Mathlib checkout $head != manifest $rev"
    return 1
  fi
  REASON="${#MODULES[@]} library modules, Lean & Mathlib pinned to $VERSION ($note)"
  return 0
}

stage_b() {
  local files=() m s hits n
  for s in '  sorry' 'by decide' '  native_decide' 'axiom foo : False' 'unsafe def f' 'partial def f' 'set_option x 0' 'bv_decide' 'by admit'; do
    echo "$s" | LC_ALL=C grep -qE "$WORD_RE" || { REASON="self-test failed on '$s'"; return 1; }
  done
  files=("$LIB.lean")
  while IFS= read -r m; do files+=("$m"); done < <(find "$LIB" -name '*.lean' | LC_ALL=C sort)
  n=${#files[@]}
  hits=$(
    scan "$WORD_RE" "${files[@]}" Audit.lean Statements.lean || true
    scan "$SYMBOL_RE" "${files[@]}" Audit.lean Statements.lean || true
    scan "$HASH_RE" "${files[@]}" Statements.lean || true
    LC_ALL=C grep -nE "$HASH_RE" Audit.lean | LC_ALL=C grep -vE "^[0-9]+:${AUDIT_LINE_RE#^}" | sed 's/^/Audit.lean:/' || true
  )
  if [ -n "$hits" ]; then
    echo "$hits" | head -40
    REASON="$(echo "$hits" | wc -l | tr -d ' ') forbidden occurrence(s)"
    return 1
  fi
  REASON="0 forbidden words across $n library files, Audit.lean, Statements.lean"
  return 0
}

BUILD_OK=0
stage_c() {
  local log="$LOGDIR/build.log" rc=0
  if [ "$CLEAN" -eq 1 ] && [ -d .lake/build ]; then
    mv .lake/build ".lake/build.old-$(date +%Y%m%d-%H%M%S)-$$"
  fi
  lake build > "$log" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ]; then
    grep -iE 'error' "$log" | head -20 || true
    REASON="lake build exited $rc (log: $log)"
    return 1
  fi
  BUILD_OK=1
  if grep -qiE 'warning|error' "$log"; then
    grep -iE 'warning|error' "$log" | head -20
    REASON="lake build printed a warning or error (log: $log)"
    return 1
  fi
  grep -q 'Build completed successfully' "$log" || { REASON="lake build did not report success"; return 1; }
  REASON="$(grep 'Build completed successfully' "$log" | tail -1 | sed 's/\.$//'), 0 warnings, 0 errors"
  return 0
}

stage_d() {
  local out="$LOGDIR/axioms.out" rc=0 name public reported missing extra bad n=0
  local problems=()
  lake env lean Audit.lean > "$out" 2>&1 || rc=$?
  if ! cmp -s "$out" axioms.expected; then
    diff axioms.expected "$out" | head -20 || true
    problems+=("Audit.lean output differs from axioms.expected (rc=$rc)")
  elif [ "$rc" -ne 0 ]; then
    problems+=("lean Audit.lean exited $rc")
  fi
  bad=$(grep -vE "$AXIOM_LINE_RE" axioms.expected || true)
  [ -z "$bad" ] || problems+=("non-standard axiom line: $(echo "$bad" | head -1)")
  for name in "${HEADLINE[@]}"; do
    grep -q "^'$LIB\\.$name' " axioms.expected || problems+=("missing headline $name in axioms.expected")
    grep -qx "#print axioms $LIB\\.$name" Audit.lean || problems+=("missing headline $name in Audit.lean")
  done
  public=$(for f in $(find "$LIB" -name '*.lean' | LC_ALL=C sort); do
      sed -nE 's/^(noncomputable |protected )*(theorem|lemma|def|abbrev) ([^ :({[]+).*/\3/p' "$f"
    done | LC_ALL=C sort)
  reported=$(sed -n "s/^#print axioms $LIB\\.//p" Audit.lean | LC_ALL=C sort)
  missing=$(comm -23 <(echo "$public") <(echo "$reported"))
  [ -z "$missing" ] || problems+=("public decls missing from Audit.lean: $(echo $missing)")
  extra=$(comm -13 <(echo "$public") <(echo "$reported"))
  [ -z "$extra" ] || problems+=("extra decls in Audit.lean: $(echo $extra)")
  if [ "${#problems[@]}" -gt 0 ]; then
    REASON=$(printf '%s; ' "${problems[@]}")
    REASON=${REASON%; }
    return 1
  fi
  n=$(grep -c '' "$out")
  REASON="$n declarations (${#HEADLINE[@]} headline theorems + all public decls), standard axioms only"
  return 0
}

stage_e() {
  local out="$LOGDIR/statements.out" rc=0 name
  for name in "${HEADLINE[@]}"; do
    grep -qE "^  (@?)$LIB\\.$name" Statements.lean \
      || { REASON="headline theorem $name not pinned in Statements.lean"; return 1; }
  done
  lake env lean Statements.lean > "$out" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ] || [ -s "$out" ]; then
    head -20 "$out" || true
    REASON="lean Statements.lean exited $rc with output"
    return 1
  fi
  REASON="${#HEADLINE[@]} headline theorems & definitions pinned with 0 output"
  return 0
}

stage_f() {
  local m out rc n=0
  if ! lake env sh -c 'command -v leanchecker' > /dev/null 2>&1; then
    REASON="leanchecker not found"
    return 1
  fi
  for m in "${MODULES[@]}"; do
    rc=0
    out=$(lake env leanchecker -v "$m" 2>&1) || rc=$?
    if [ "$rc" -ne 0 ] || [ "$out" != "replaying $m" ]; then
      echo "$out" | head -10
      REASON="leanchecker failed on $m (rc=$rc)"
      return 1
    fi
    echo "  replayed $m"
    n=$((n + 1))
  done
  REASON="leanchecker replayed $n/${#MODULES[@]} modules through kernel"
  return 0
}

run_stage() {
  local rc=0
  echo "== [$1] $2"
  REASON=""
  "$3" || rc=$?
  report "$1" "$2" "$rc" "$REASON"
}

STAGE_A_OK=0
run_stage a layout stage_a
if [ "${#FAILED[@]}" -eq 0 ]; then
  STAGE_A_OK=1
fi
run_stage b words stage_b
if [ "$STAGE_A_OK" -eq 1 ]; then
  run_stage c build stage_c
else
  echo "== [c] build"
  report c build 1 "not run, layout/toolchain check failed (guards shared Mathlib tree)"
fi
if [ "$BUILD_OK" -eq 1 ]; then
  run_stage d axioms stage_d
  run_stage e statements stage_e
  run_stage f replay stage_f
else
  for s in "d axioms" "e statements" "f replay"; do
    set -- $s
    echo "== [$1] $2"
    report "$1" "$2" 1 "not run, build failed"
  done
fi

echo
echo "== SUMMARY (logs in $LOGDIR)"
printf '%s\n' "${RESULTS[@]}"
if [ "${#FAILED[@]}" -eq 0 ]; then
  echo "RESULT: ALL 6 STAGES PASSED"
  exit 0
fi
echo "RESULT: FAILED (stages: ${FAILED[*]})"
exit 1
