#!/usr/bin/env python3
"""
Standalone pure-Python-3 exact verifier for SkewCornersDiamond.

Verifies five independent suites in < 2 seconds with zero external dependencies:
  - Suite 1: Carry-positive triangle B_tri finite shells (0 skew corners for both d > 0
      and d < 0 across 10 (M, n) pairs), exact integer Popoviciu-Chebyshev bound,
      carry-positivity witness, x_i >= 1 sharpness, strictly monotone Bernoulli lower
      envelope Phi(L) for L in [250, 1000], and exact rational constants of Lean 4.
  - Suite 2: Universal Sink Ceiling |B| <= |G|(|G|+1)/2, sharp cyclic attainment B_stair(m)
      on Z_m^n x Z_m^n (0 skew corners across 7 group powers), strict torus potential
      gain >= 1 for m = 2..15, and char-2 F_2^2 potential ceiling = 9 across 24 orderings.
  - Suite 3: Discrete mixed-difference curvature wall (osc(g) >= w1*w2, osc(h) >= floor(w1^2/4),
      exact extremal witnesses for 1 <= w1, w2 <= 10) and shifted 1D parabola drop 1/2 -> 1/3.
  - Suite 4: 2D Symmetric-Bregman Product Wall (exact MIS = (m-x1)(m-x2) across every fiber
      for m = 4, 5, 6 and symmetric Q with a > b >= 0; x = (1, 1) up to m = 14 including
      non-clique cross-diagonal check) and Strongly Anisotropic Diagonal Wall (lambda > 3m).
  - Suite 5: Audited negative empirical ledger (negative off-diagonal Q, non-full pi_X,
      and coupled 2-digit base-M carry parity at M = 6).

Exit code 0 iff ALL checks pass.
"""

import itertools
import json
import math
import os
import random
import time
from fractions import Fraction


def brute_force_verify_B_tri(M, n):
    """Exhaustively enumerate ALL shells of B_M^n in [0, M^n)^2 and verify 0 skew corners."""
    B_M = [(a, b) for a in range(1, M) for b in range(0, M - a)]
    assert len(B_M) == M * (M - 1) // 2

    shells = {}

    def gen(pos, xv, yv, s1, s2, mult):
        if pos == n:
            shells.setdefault((s1, s2), []).append((xv, yv))
            return
        for a, b in B_M:
            gen(pos + 1, xv + a * mult, yv + b * mult, s1 + a * a, s2 + a * b, mult * M)

    gen(0, 0, 0, 0, 0, 1)

    total_pts = 0
    max_shell = 0
    limit = M ** n
    for pts in shells.values():
        total_pts += len(pts)
        if len(pts) > max_shell:
            max_shell = len(pts)
        by_x = {}
        for x, y in pts:
            assert 0 <= x < limit and 0 <= y < limit
            by_x.setdefault(x, []).append(y)
        xs = set(by_x.keys())
        for x, ys in by_x.items():
            for i in range(len(ys)):
                for j in range(len(ys)):
                    if i == j:
                        continue
                    d = ys[j] - ys[i]  # tests BOTH d > 0 and d < 0
                    assert (x + d) not in xs, f"Skew corner found at M={M}, n={n}, x={x}, d={d}"

    card_B = M * (M - 1) // 2
    assert total_pts == card_B ** n
    # Exact integer Popoviciu-Chebyshev inequality: 4 * n * M^4 * max_shell >= |B_M|^n
    assert 4 * n * (M ** 4) * max_shell >= card_B ** n
    return len(shells), total_pts, max_shell


def suite1_b_tri_and_envelope():
    print("\n=== SUITE 1: Carry-Positive Triangle B_tri, Finite Shells & Monotone Envelope ===")

    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "skew_tri_cert.json")
    with open(cert_path, "r") as f:
        cert = json.load(f)

    area_new = Fraction(cert["carry_positive_triangle"]["digit_area_exact"])
    area_zc = Fraction(cert["benchmarks"]["two_sided_zero_carry"]["digit_area_exact"])
    area_pb = Fraction(cert["benchmarks"]["standard_product_behrend"]["digit_area_exact"])
    assert area_new == Fraction(1, 2)
    assert area_zc == Fraction(1, 3)
    assert area_pb == Fraction(1, 4)
    assert area_new > area_zc > area_pb

    c_new = 4.0 * math.sqrt(math.log2(float(1 / area_new)))
    c_zc = 4.0 * math.sqrt(math.log2(float(1 / area_zc)))
    c_pb = 4.0 * math.sqrt(math.log2(float(1 / area_pb)))
    assert abs(c_new - 4.0) < 1e-15
    assert abs(c_zc - cert["benchmarks"]["two_sided_zero_carry"]["constant_decimal"]) < 1e-14
    assert abs(c_pb - cert["benchmarks"]["standard_product_behrend"]["constant_decimal"]) < 1e-14
    assert abs((c_zc - c_new) - cert["carry_positive_triangle"]["improvement_over_two_sided_zero_carry"]) < 1e-14
    assert abs((c_pb - c_new) - cert["carry_positive_triangle"]["improvement_over_product_behrend"]) < 1e-14
    assert c_new < c_zc < c_pb

    # Exhaustively brute-force ALL shells across 10 (M, n) pairs
    tot_shells = 0
    tot_points = 0
    for M, n in [(2, 3), (3, 3), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (4, 3), (5, 3)]:
        ns, np_cnt, _ = brute_force_verify_B_tri(M, n)
        tot_shells += ns
        tot_points += np_cnt

    # Verify Popoviciu-Chebyshev box count bound for all 2 <= M <= 30, 1 <= n <= 30
    for M in range(2, 31):
        for n in range(1, 31):
            lhs = (2.0 * math.sqrt(n) * M * M + 1.0) * (0.5 * math.sqrt(n) * M * M + 1.0)
            assert lhs <= 2.0 * n * (M ** 4)

    # Verify carry positivity is genuinely exercised in X(B_5, 2): c_1 = +1 occurs, c_1 < 0 never occurs
    M = 5
    B5 = [(a, b) for a in range(1, M) for b in range(0, M - a)]
    X5 = [(a0 + M * a1, b0 + M * b1, a0, b0, a1, b1) for a0, b0 in B5 for a1, b1 in B5]
    by_x5 = {}
    for pt in X5:
        by_x5.setdefault(pt[0], []).append(pt)
    pos_carry = 0
    neg_carry = 0
    for x, pts in by_x5.items():
        for p1 in pts:
            for p2 in pts:
                if p1[1] == p2[1]:
                    continue
                d = p2[1] - p1[1]
                if (x + d) in by_x5:
                    p3 = by_x5[x + d][0]
                    # delta_0 = (x'_0 - x_0) - (y'_0 - y_0) = M * c_1
                    delta0 = (p3[2] - p1[2]) - (p2[3] - p1[3])
                    assert delta0 % M == 0
                    c1 = delta0 // M
                    if c1 == 1:
                        pos_carry += 1
                    elif c1 < 0:
                        neg_carry += 1
                    else:
                        assert c1 == 0
    assert pos_carry == 51 and neg_carry == 0

    # Verify sharpness of x_i >= 1: including x_i = 0 at M=4, n=2 produces 3 explicit skew corners
    B_with_0 = [(a, b) for a in range(0, 4) for b in range(0, 4 - a)]
    sh0 = {}
    for a0, b0 in B_with_0:
        for a1, b1 in B_with_0:
            sh0.setdefault((a0 * a0 + a1 * a1, a0 * b0 + a1 * b1), []).append((a0 + 4 * a1, b0 + 4 * b1))
    sc_found = 0
    for pts in sh0.values():
        by_x = {}
        for x, y in pts:
            by_x.setdefault(x, []).append(y)
        xs = set(by_x.keys())
        for x, ys in by_x.items():
            for y1 in ys:
                for y2 in ys:
                    if y1 != y2 and (x + y2 - y1) in xs:
                        sc_found += 1
    assert sc_found == 3

    # Verify strictly monotone continuous Bernoulli lower envelope Phi(L) on L in [250, 1000]
    def phi_env(L):
        u = math.sqrt(L)
        r_star = 2.0 ** (L / (2.0 * u + 1.0))
        return (
            (1.0 - (4.0 * u + 2.0) / r_star)
            * (1.0 - (2.0 * u + 1.0) / (r_star - 1.0))
            * (2.0 ** (-1.0 / (2.0 * u)))
            / (4.0 * (2.0 + 1.0 / u))
        )

    p250 = phi_env(250.0)
    assert p250 > 1.0 / 16.0 and abs(p250 - cert["carry_positive_triangle"]["monotone_envelope_at_L250"]) < 1e-9
    prev = p250
    for L in range(251, 1001):
        cur = phi_env(float(L))
        assert cur > prev, f"Envelope not strictly increasing at L={L}"
        prev = cur
        n = math.ceil(2.0 * math.sqrt(L))
        r = 2.0 ** (L / n)
        disc = (
            ((1.0 - 1.0 / r) ** (2 * n))
            * ((1.0 - 1.0 / (r - 1.0)) ** n)
            * (2.0 ** (-1.0 / n))
            / (4.0 * (n / math.sqrt(L)))
        )
        assert disc >= cur > 1.0 / 16.0

    # Exact rational verification of the Lean 4 Asymptotic.lean arithmetic lemmas
    u0 = Fraction(158, 10)
    assert u0 * u0 <= 250
    assert 200 ** 20 < 2 ** 153
    assert 2 < Fraction(103, 100) ** 31
    c_num = (1 - (4 * u0 + 2) / 200) * (1 - (2 * u0 + 1) / 199)
    c_den = 4 * (2 + 1 / u0) * Fraction(103, 100)
    assert c_num / c_den >= Fraction(1, 16)

    print(f"  [PASS] Cert exact: area 1/2 > 1/3 > 1/4; C = 4.0 < 4*sqrt(log2 3) = {c_zc:.12f} < 4*sqrt(2) = {c_pb:.12f}.")
    print(f"  [PASS] Brute-force verified {tot_shells} shells ({tot_points} pts) across 10 (M,n) pairs: 0 skew corners.")
    print(f"  [PASS] Carry positivity active ({pos_carry} c_1=+1, 0 c_1<0 in X(B_5,2)); x_i=0 sharpness = 3 skew corners at (4,2).")
    print(f"  [PASS] Monotone envelope Phi(250) = {p250:.8f} > 1/16 on [250,1000]; Lean rational prefactor = {float(c_num/c_den):.6f} >= 1/16.")


def suite2_finite_group_staircase():
    print("\n=== SUITE 2: Universal Sink Ceiling & Sharp Cyclic Attainment B_stair(m) ===")

    def check_stair(m, n):
        B = [(a, b) for a in range(m) for b in range(m - a)]
        assert len(B) == m * (m + 1) // 2
        shells = {}

        def gen(pos, xv, yv, s1, s2):
            if pos == n:
                shells.setdefault((s1, s2), []).append((xv, yv))
                return
            for a, b in B:
                gen(pos + 1, xv + (a,), yv + (b,), s1 + a * a, s2 + a * b)

        gen(0, (), (), 0, 0)
        max_sh = 0
        for pts in shells.values():
            if len(pts) > max_sh:
                max_sh = len(pts)
            by_x = {}
            for x, y in pts:
                by_x.setdefault(x, []).append(y)
            xs = set(by_x.keys())
            for x, ys in by_x.items():
                for i in range(len(ys)):
                    for j in range(len(ys)):
                        if i == j:
                            continue
                        x3 = tuple((x[k] + ys[j][k] - ys[i][k]) % m for k in range(n))
                        assert x3 not in xs
        card_B = m * (m + 1) // 2
        assert 4 * n * (m ** 4) * max_sh >= card_B ** n
        return len(shells), max_sh

    tested = []
    for m, n in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2), (5, 2), (6, 2)]:
        ns, ms = check_stair(m, n)
        tested.append(f"Z_{m}^{n}({ns}sh,max={ms})")

    # Strict torus potential h(x) = x^2, g(x, y) = 2xy (gain >= 1) for m = 2..15
    for m in range(2, 16):
        B = [(a, b) for a in range(m) for b in range(m - a)]
        by_x = {}
        for a, b in B:
            by_x.setdefault(a, []).append(b)
        min_gain = min(
            ((x + y2 - y1) % m) ** 2 - x * x - 2 * x * (y2 - y1)
            for x, ys in by_x.items()
            for y1 in ys
            for y2 in ys
            if y1 != y2
        )
        assert min_gain >= 1

    # Char-2 F_2^2 potential ceiling = 9 = 3^2 across all 24 orderings
    for perm in itertools.permutations(range(4)):
        cap_sum = 0
        for k in range(4):
            forb = {perm[j] ^ perm[k] for j in range(k)}
            best_i = 0
            for mask in range(1, 16):
                S = [u for u in range(4) if (mask >> u) & 1]
                if all((u ^ v) not in forb for u in S for v in S if u != v):
                    best_i = max(best_i, len(S))
            cap_sum += best_i
        assert cap_sum == 9

    print(f"  [PASS] Brute-force B_stair 0-skew-corner verified: {', '.join(tested)}.")
    print("  [PASS] Strict torus potential h(x)=x^2, g(x,y)=2xy verified (gain >= 1) for m = 2..15.")
    print("  [PASS] Char-2 F_2^2 potential ceiling = 9 = 3^2 verified across all 24 orderings.")


def suite3_discrete_curvature_and_shifted_1d():
    print("\n=== SUITE 3: Discrete Mixed-Difference Curvature (alpha >= 4) & Shifted 1D Parabola ===")

    # Exact mixed and second differences on B_tri(12)
    h_tri = lambda x: x * x
    g_tri = lambda x, y: 2 * x * y
    for x in range(1, 5):
        for y in range(0, 5):
            assert g_tri(x + 1, y + 1) - g_tri(x + 1, y) - g_tri(x, y + 1) + g_tri(x, y) == 2
    for x in range(1, 4):
        assert h_tri(x + 2) - 2 * h_tri(x + 1) + h_tri(x) == 2

    # Sharpness of osc(h) >= floor(w1^2 / 4) and osc(g) >= w1 * w2 via exact extremal witnesses
    for w1 in range(1, 11):
        for w2 in range(1, 11):
            h = [x * (x - w1) for x in range(w1 + 1)]
            g = [[2 * x * y - w2 * x - w1 * y for y in range(w2 + 1)] for x in range(w1 + 1)]
            assert max(h) - min(h) == (w1 * w1) // 4
            g_flat = [v for row in g for v in row]
            assert max(g_flat) - min(g_flat) == w1 * w2
            # Verify strict gain >= 1 on every zero-carry skew corner inside [0, w1] x [0, w2]
            for x in range(w1 + 1):
                for y in range(w2 + 1):
                    for v in range(-w1, w1 + 1):
                        if v == 0:
                            continue
                        if 0 <= x + v <= w1 and 0 <= y + v <= w2:
                            gain = (h[x + v] - h[x]) - (g[x][y + v] - g[x][y])
                            assert gain == v * v >= 1

    # Shifted 1D parabola h(x) = (x - c)^2 drops monotonically from 0.5 (c = 0) to 1/3 (c = 1/2)
    prev = 1.0
    vals = {}
    N = 4000
    for ci in range(0, 11):
        c = ci / 20.0
        tot = 0.0
        for i in range(N):
            x = (i + 0.5) / N
            if x >= c:
                L = max(1.0 - x, 1.0 - math.sqrt(2.0 * (x - c)))
            else:
                L = max(x, 1.0 - math.sqrt(2.0 * (c - x)))
            tot += min(1.0, L)
        area = tot / N
        vals[c] = area
        assert area <= prev + 1e-6
        prev = area
    assert abs(vals[0.0] - 0.5) < 1e-4
    assert abs(vals[0.5] - 1.0 / 3.0) < 1e-4

    print("  [PASS] Discrete curvature osc(h) = floor(w1^2/4), osc(g) = w1*w2 sharply attained for all 1 <= w1,w2 <= 10.")
    print("  [PASS] Shifted 1D parabola area decreases monotonically from 0.5000 (c=0) to 0.3333 (c=1/2).")


def exact_mis(adj, n):
    """Exact branch-and-bound maximum independent set on bitmask graph (n <= 64)."""
    best = [0]

    def bt(cand, cur):
        if cur + cand.bit_count() <= best[0]:
            return
        while True:
            tmp = cand
            found0 = False
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                if (adj[v] & cand) == 0:
                    cand ^= lsb
                    cur += 1
                    found0 = True
                tmp ^= lsb
            if not found0:
                break
        if cur > best[0]:
            best[0] = cur
        if cand == 0 or cur + cand.bit_count() <= best[0]:
            return
        bv = -1
        bd = -1
        tmp = cand
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            d = (adj[v] & cand).bit_count()
            if d > bd:
                bd = d
                bv = v
            tmp ^= lsb
        bt(cand & ~(adj[bv] | (1 << bv)), cur + 1)
        bt(cand ^ (1 << bv), cur)

    bt((1 << n) - 1, 0)
    return best[0]


def build_fiber_graph(m, x1, x2, Q, piX=None):
    a, b, d_q = Q[0][0], Q[0][1], Q[1][1]
    gx1 = a * x1 + b * x2
    gx2 = b * x1 + d_q * x2
    bad = set()
    for dy1 in range(-(m - 1), m):
        for dy2 in range(-(m - 1), m):
            if dy1 == 0 and dy2 == 0:
                continue
            k1 = 1 if x1 + dy1 < 0 else (-1 if x1 + dy1 >= m else 0)
            k2 = 1 if x2 + dy2 < 0 else (-1 if x2 + dy2 >= m else 0)
            xp1 = x1 + dy1 + k1 * m
            xp2 = x2 + dy2 + k2 * m
            if piX is not None and (xp1, xp2) not in piX:
                continue
            dx1 = xp1 - x1
            dx2 = xp2 - x2
            val = a * dx1 * dx1 + 2 * b * dx1 * dx2 + d_q * dx2 * dx2 + 2 * m * (gx1 * k1 + gx2 * k2)
            if val <= 0:
                bad.add((dy1, dy2))
    pts = [(i, j) for i in range(m) for j in range(m)]
    n = m * m
    adj = [0] * n
    for u, (y1, y2) in enumerate(pts):
        mask = 0
        for v, (z1, z2) in enumerate(pts):
            if u == v:
                continue
            if (z1 - y1, z2 - y2) in bad or (y1 - z1, y2 - z2) in bad:
                mask |= 1 << v
        adj[u] = mask
    return adj, n


def suite4_2d_bregman_walls():
    print("\n=== SUITE 4: 2D Symmetric-Bregman Product Wall (mu_2 <= 1/4) & Anisotropic Wall ===")

    # Exact MIS on ALL fibers for m = 4, 5, 6 and symmetric Q with a > b >= 0
    for m, Qs in [
        (4, [((1, 0), (0, 1)), ((2, 1), (1, 2))]),
        (5, [((1, 0), (0, 1)), ((2, 1), (1, 2)), ((3, 2), (2, 3)), ((5, 2), (2, 5))]),
        (6, [((1, 0), (0, 1)), ((2, 1), (1, 2)), ((4, 3), (3, 4))]),
    ]:
        expected_tot = (m * (m + 1) // 2) ** 2
        for Q in Qs:
            tot = 0
            for x1 in range(m):
                for x2 in range(m):
                    adj, n = build_fiber_graph(m, x1, x2, Q)
                    alpha = exact_mis(adj, n)
                    base = (m - x1) * (m - x2)
                    assert alpha == base, f"Wall violated at m={m}, Q={Q}, x=({x1},{x2}): {alpha} != {base}"
                    tot += alpha
            assert tot == expected_tot

    # Boundary exact MIS at x = (1, 1) up to m = 14 + non-clique cross-diagonal confirmation
    for m in [8, 10, 12, 14]:
        adj_full, _ = build_fiber_graph(m, 1, 1, ((1, 0), (0, 1)))
        # Confirm (0, m-1) and (m-1, 0) are NON-adjacent (showing the graph is not a product clique!)
        u_corner = m - 1          # (0, m-1)
        v_corner = (m - 1) * m    # (m-1, 0)
        assert ((adj_full[u_corner] >> v_corner) & 1) == 0
        iso = sum(1 for a in adj_full if a == 0)
        active = [u for u, a in enumerate(adj_full) if a != 0]
        adj_sub = [0] * len(active)
        for i, u in enumerate(active):
            mask = 0
            for j, v in enumerate(active):
                if (adj_full[u] >> v) & 1:
                    mask |= 1 << j
            adj_sub[i] = mask
        alpha = iso + exact_mis(adj_sub, len(active))
        assert alpha == (m - 1) ** 2

    # Strongly Anisotropic Diagonal Wall (lambda > 3m): all fibers including x2 = 0
    m = 5
    lam = 16  # > 3 * 5 = 15
    Q_aniso = ((1, 0), (0, lam))
    tot_aniso = 0
    for x1 in range(m):
        for x2 in range(m):
            adj, n = build_fiber_graph(m, x1, x2, Q_aniso)
            alpha = exact_mis(adj, n)
            assert alpha == (m - x1) * (m - x2)
            tot_aniso += alpha
    assert tot_aniso == (m * (m + 1) // 2) ** 2

    print("  [PASS] Symmetric-Bregman wall exact MIS = (m-x1)(m-x2) verified across all fibers for m=4,5,6 and x=(1,1) up to m=14.")
    print("  [PASS] Cross-diagonal non-clique phenomenon confirmed; strongly anisotropic wall verified for m=5, lambda=16 (>3m).")


def suite5_negative_empirical_ledger():
    print("\n=== SUITE 5: Audited Negative Ledger (Negative b, Non-Full pi_X, 2-Digit Carry) ===")

    # Negative off-diagonal Q = [[2, -1], [-1, 2]] at m = 6: total 343 < 441
    m = 6
    Q_neg = ((2, -1), (-1, 2))
    tot_neg = sum(exact_mis(*build_fiber_graph(m, x1, x2, Q_neg)) for x1 in range(m) for x2 in range(m))
    assert tot_neg == 343 < (m * (m + 1) // 2) ** 2

    # Non-full pi_X hill-climb at m = 4
    m = 4
    all_x = [(i, j) for i in range(m) for j in range(m)]
    base = (m * (m + 1) // 2) ** 2  # 100

    def score_piX(S, Q):
        return sum(exact_mis(*build_fiber_graph(m, x1, x2, Q, piX=S)) for x1, x2 in S)

    assert score_piX(set(all_x), ((1, 0), (0, 1))) == base
    rng = random.Random(123)
    for Q, exp_best in [(((1, 0), (0, 1)), 100), (((2, -1), (-1, 2)), 80)]:
        best_sc = 0
        for trial in range(8):
            S = set(all_x) if trial == 0 else {x for x in all_x if rng.random() < 0.75}
            cur = score_piX(S, Q)
            improved = True
            while improved:
                improved = False
                for x in all_x:
                    S2 = S ^ {x}
                    sc = score_piX(S2, Q)
                    if sc > cur:
                        S, cur, improved = S2, sc, True
                        break
            best_sc = max(best_sc, cur)
        assert best_sc == exp_best and best_sc <= base

    # Coupled 2-digit carry block at M = 6 hits exact parity 225 == (6*5/2)^2
    M = 6
    piX = [(x0, x1) for x0 in range(M) for x1 in range(1, M)]
    tot = 0
    for x0, x1 in piX:
        rem0 = x0 - 1
        x0p = rem0 % M
        c_mid = (x0p - rem0) // M
        rem1 = x1 - c_mid
        x1p = rem1 % M
        self_bad = False
        if x1p != 0:
            c_out = (x1p - rem1) // M
            if c_out < 0 or c_out > 1:
                self_bad = True
            else:
                val = (
                    (x0p - x0) ** 2
                    + (x1p - x1) ** 2
                    + 2 * c_mid * (M * x0 - x1)
                    + (2 * (M * x1 - (M - 1)) if c_out == 1 else 0)
                )
                if val <= 0:
                    self_bad = True
        if self_bad:
            continue
        bad = set()
        for dy0 in range(-(M - 1), M):
            for dy1 in range(-(M - 1), M):
                if dy0 == 0 and dy1 == 0:
                    continue
                is_bad = False
                for c_in in (0, 1):
                    r0 = x0 + dy0 - c_in
                    x0p = r0 % M
                    cm = (x0p - r0) // M
                    r1 = x1 + dy1 - cm
                    x1p = r1 % M
                    if x1p == 0:
                        continue
                    co = (x1p - r1) // M
                    if co < 0 or co > 1:
                        is_bad = True
                        break
                    val = (
                        (x0p - x0) ** 2
                        + (x1p - x1) ** 2
                        + 2 * cm * (M * x0 - x1)
                        + (2 * (M * x1 - (M - 1)) if co == 1 else 0)
                    )
                    if val <= 0:
                        is_bad = True
                        break
                if is_bad:
                    bad.add((dy0, dy1))
        pts = [(i, j) for i in range(M) for j in range(M)]
        n = M * M
        adj = [0] * n
        for u, (y0, y1) in enumerate(pts):
            mask = 0
            for v, (z0, z1) in enumerate(pts):
                if u == v:
                    continue
                if (z0 - y0, z1 - y1) in bad or (y0 - z0, y1 - z1) in bad:
                    mask |= 1 << v
            adj[u] = mask
        tot += exact_mis(adj, n)
    assert tot == 225 == (M * (M - 1) // 2) ** 2

    print("  [PASS] Negative off-diagonal Q (343 < 441 at m=6), non-full pi_X (<= 100 at m=4), and M=6 coupled 2-digit parity (225 == 225) verified.")


def main():
    t0 = time.time()
    print("=========================================================================")
    print("  SkewCornersDiamond — Standalone Pure-Python Exact Verifier")
    print("=========================================================================")
    suite1_b_tri_and_envelope()
    suite2_finite_group_staircase()
    suite3_discrete_curvature_and_shifted_1d()
    suite4_2d_bregman_walls()
    suite5_negative_empirical_ledger()
    dt = time.time() - t0
    print("\n=========================================================================")
    print(f"  ALL 5 SUITES PASSED IN {dt:.2f}s (EXIT CODE 0)")
    print("=========================================================================")


if __name__ == "__main__":
    main()
