"""Exact-arithmetic independent verification of PROOF.md for Conjecture 5.2
(Kaiser, Stehlik, Skrekovski, Combinatorica 2024, arXiv:2301.03420v3).

Verifies:
1. Exact rational-arithmetic Gale's Evenness Criterion (Proposition 1.1) on moment-curve
   polytopes C(n, D) using exact Fraction polynomials a_0 + sum_{r=1}^D a_r t^r.
2. Exact faithful implementation of PROOF.md:
   - Lemma D: All-monochromatic-boundary solver for complementary C(4k, 2k) via Base k=1,
     Rule 1 (+2,+2 extension), and Rule 2 (2-2 block insertion).
   - Theorem 4.1: Master Even Theorem with optional singleton-color vertex p in tau cap sigma
     (Case 1: Lemma B 1-vertex deletion; Case 2: adjacent shared pair {0, 1};
      Case 3: uncontraction -> Lemma D -> Lemma C monochromatic edge contraction).
   - Theorem 1.2: Full Conjecture 5.2 (even D directly; odd D via Lemma A.1 lift with p = n).
3. Exhaustive verification against ALL Gale facets (literal definition) across D = 1..8,
   plus exhaustive verification of the singleton-color guarantee in Theorem 4.1 for every
   p in tau cap sigma, plus all disjoint pairs of C(14, 7) and C(16, 8).
4. Independent O(n)-clause SAT Gale-evenness oracle (cross-checked 100% against brute-force
   enumeration) verifying high-dimensional random and adversarial pairs up to D = 22, n = 46.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import random
import time

from pysat.solvers import Cadical195


# ============================================================================
# 1. Exact literal definitions (Proposition 1.1 & Gale's Evenness Criterion)
# ============================================================================

def is_gale_facet(n: int, D: int, F: tuple[int, ...]) -> bool:
    """Literal definition of IsGaleFacet D F from spec/Defs.lean."""
    if len(F) != D:
        return False
    fset = set(F)
    if len(fset) != D or any(not (0 <= v < n) for v in F):
        return False
    non = [i for i in range(n) if i not in fset]
    for a in range(len(non)):
        x = non[a]
        for b in range(a + 1, len(non)):
            y = non[b]
            between = sum(1 for z in F if x < z < y)
            if between % 2 != 0:
                return False
    return True


def all_gale_facets(n: int, D: int) -> list[tuple[int, ...]]:
    return [F for F in combinations(range(n), D) if is_gale_facet(n, D, F)]


def poly_from_roots(roots: list[Fraction]) -> list[Fraction]:
    """Exact coefficients [a_0, a_1, ..., a_D] of prod_{r in roots} (t - r)."""
    coeffs = [Fraction(1)]
    for r in roots:
        nxt = [Fraction(0)] * (len(coeffs) + 1)
        for i, c in enumerate(coeffs):
            nxt[i] -= c * r
            nxt[i + 1] += c
        coeffs = nxt
    return coeffs


def eval_affine_on_moment_curve(coeffs: list[Fraction], t: Fraction) -> Fraction:
    """Evaluate a_0 + sum_{r=1}^D a_r * t^r in exact rational arithmetic."""
    acc = coeffs[0]
    p = t
    for r in range(1, len(coeffs)):
        acc += coeffs[r] * p
        p *= t
    return acc


def verify_proposition_1_1_exact() -> None:
    """Verify exact rational supporting hyperplane <-> Gale evenness on moment-curve polytopes."""
    checked = 0
    for D, n, ts in [
        (2, 5, [Fraction(-3, 2), Fraction(0), Fraction(1, 3), Fraction(2), Fraction(7, 2)]),
        (3, 6, [Fraction(-2), Fraction(-1, 2), Fraction(0), Fraction(1, 4), Fraction(1), Fraction(5)]),
        (4, 7, [Fraction(i, 3) - Fraction(1) for i in range(7)]),
        (5, 8, [Fraction(i * i + i, 5) for i in range(8)]),
    ]:
        assert len(ts) == n and all(ts[i] < ts[i + 1] for i in range(n - 1))
        for F in combinations(range(n), D):
            fset = set(F)
            base_coeffs = poly_from_roots([ts[i] for i in F])
            non_vals = [eval_affine_on_moment_curve(base_coeffs, ts[j]) for j in range(n) if j not in fset]
            # Exact sign uniformity holds iff either +base_coeffs or -base_coeffs is strictly positive off F
            all_pos = all(v > 0 for v in non_vals)
            all_neg = all(v < 0 for v in non_vals)
            is_cyclic = all_pos or all_neg
            gale = is_gale_facet(n, D, F)
            assert is_cyclic == gale, f"Gale mismatch on C({n},{D}), F={F}"
            if is_cyclic:
                coeffs = base_coeffs if all_pos else [-c for c in base_coeffs]
                assert all(eval_affine_on_moment_curve(coeffs, ts[i]) == 0 for i in F)
                assert all(eval_affine_on_moment_curve(coeffs, ts[j]) > 0 for j in range(n) if j not in fset)
            checked += 1
    print(f"[OK] Proposition 1.1 (exact Fraction moment-curve supporting hyperplanes): {checked} subsets verified.")


# ============================================================================
# 2. Exact implementation of PROOF.md (Lemma D, Theorem 4.1, Theorem 1.2)
# ============================================================================

def lemma_d_solve_runs(runs: list[tuple[str, int]]) -> list[list[int]]:
    """Exact implementation of Lemma D (induction on k via Base k=1, Rule 1, Rule 2).

    Input: cyclic alternating list [('T', 2*a_1), ('S', 2*b_1), ..., ('T', 2*a_m), ('S', 2*b_m)]
           with sum(a_i) == sum(b_i) == k >= 1.
    Output: list of color lists (one per run) over 0..2k-1 with every cyclic transition edge
            monochromatic, and tau, sigma the ONLY two rainbow Gale facets of C(4k, 2k).
    """
    L = len(runs)
    assert L >= 2 and L % 2 == 0
    for idx, (lbl, length) in enumerate(runs):
        assert lbl == ("T" if idx % 2 == 0 else "S")
        assert length >= 2 and length % 2 == 0
    halves = [length // 2 for _, length in runs]
    k = sum(halves[0::2])
    assert k == sum(halves[1::2]) and k >= 1

    # Base case k = 1
    if k == 1:
        assert L == 2 and halves == [1, 1]
        return [[0, 1], [1, 0]]

    alpha, beta = 2 * (k - 1), 2 * (k - 1) + 1

    # Case 1 (Rule 1): find adjacent (i, j) with halves[i] >= 2 and halves[j] >= 2
    for i in range(L):
        j = (i + 1) % L
        if halves[i] >= 2 and halves[j] >= 2:
            sub_runs = list(runs)
            sub_runs[i] = (runs[i][0], runs[i][1] - 2)
            sub_runs[j] = (runs[j][0], runs[j][1] - 2)
            sub_cols = lemma_d_solve_runs(sub_runs)
            gamma = sub_cols[i][-1]
            assert sub_cols[j][0] == gamma
            new_cols = [list(r) for r in sub_cols]
            new_cols[i] = new_cols[i] + [alpha, beta]
            new_cols[j] = [beta, gamma, alpha] + new_cols[j][1:]
            return new_cols

    # Case 2 (Rule 2): L >= 4 and there must exist adjacent (i, j) with halves[i] == 1 and halves[j] == 1
    assert L >= 4
    for i in range(L):
        j = (i + 1) % L
        if halves[i] == 1 and halves[j] == 1:
            if i < j:
                sub_runs = runs[:i] + runs[i + 2:]
                sub_cols = lemma_d_solve_runs(sub_runs)
                idx_prev = (i - 1) % len(sub_runs) if i > 0 else len(sub_runs) - 1
                idx_next = i % len(sub_runs)
                gamma = sub_cols[idx_prev][-1]
                assert sub_cols[idx_next][0] == gamma
                new_cols = [list(r) for r in sub_cols]
                new_cols[idx_next][0] = beta
                new_cols = new_cols[:i] + [[gamma, alpha], [alpha, beta]] + new_cols[i:]
                return new_cols
            else:
                # Wrap-around pair (i = L-1, j = 0): swap T <-> S on inner runs[1:L-1]
                inner = [("T" if lbl == "S" else "S", length) for lbl, length in runs[1:L - 1]]
                sub_cols = lemma_d_solve_runs(inner)
                gamma = sub_cols[-1][-1]
                assert sub_cols[0][0] == gamma
                new_cols = [list(r) for r in sub_cols]
                new_cols[0][0] = beta
                return [[alpha, beta]] + new_cols + [[gamma, alpha]]

    raise AssertionError(f"Unreachable by alternation argument: runs={runs}")


def lemma_d_complementary(N: int, D: int, tau: tuple[int, ...], sigma: tuple[int, ...]) -> list[int]:
    """Lemma D on C(4k, 2k) where tau and sigma partition Z_{4k}."""
    assert D % 2 == 0 and D >= 2 and N == 2 * D
    tset, sset = set(tau), set(sigma)
    assert len(tset) == D and len(sset) == D and not (tset & sset)

    start = next(v for v in range(N) if v in tset and ((v - 1) % N) in sset)
    runs: list[tuple[str, int]] = []
    cur = start
    visited = 0
    while visited < N:
        lbl = "T" if cur in tset else "S"
        length = 0
        while visited < N and ((cur in tset) == (lbl == "T")):
            cur = (cur + 1) % N
            length += 1
            visited += 1
        runs.append((lbl, length))

    run_cols = lemma_d_solve_runs(runs)
    flat = [c for r in run_cols for c in r]
    assert len(flat) == N
    col = [0] * N
    for off in range(N):
        col[(start + off) % N] = flat[off]

    # Check Lemma D's monochromatic boundary invariant
    for v in range(N):
        nxt = (v + 1) % N
        if (v in tset) != (nxt in tset):
            assert col[v] == col[nxt], f"Boundary ({v},{nxt}) not monochromatic"
    return col


def master_even_coloring(
    N: int,
    D: int,
    tau: tuple[int, ...],
    sigma: tuple[int, ...],
    p: int | None = None,
) -> list[int]:
    """Exact implementation of Theorem 4.1 (Master Even Theorem with singleton-color vertex p)."""
    assert D % 2 == 0 and D >= 2 and N > D
    tau = tuple(sorted(tau))
    sigma = tuple(sorted(sigma))
    assert tau != sigma and len(tau) == D and len(sigma) == D
    tset, sset = set(tau), set(sigma)
    if p is not None:
        assert p in tset and p in sset

    used = tset | sset
    inter = tset & sset

    # Case 1: unused vertex g in Z_N \ (tau U sigma) -> Lemma B
    if len(used) < N:
        if p is not None:
            # Cyclically shift p to N - 1: x -> (x - shift) mod N with shift = (p + 1) % N
            shift = (p + 1) % N
            tau_r = tuple(sorted((x - shift) % N for x in tau))
            sigma_r = tuple(sorted((x - shift) % N for x in sigma))
            tset_r, sset_r = set(tau_r), set(sigma_r)
            g = next(v for v in range(N) if v not in tset_r and v not in sset_r)
            assert g < N - 1
            u = g - 1 if g > 0 else 1
            assert u != N - 1
            tau_s = tuple(v if v < g else v - 1 for v in tau_r)
            sigma_s = tuple(v if v < g else v - 1 for v in sigma_r)
            p_s = N - 2  # image of N - 1 after deleting g < N - 1
            col_s = master_even_coloring(N - 1, D, tau_s, sigma_s, p=p_s)
            u_s = u if u < g else u - 1
            col_r = col_s[:g] + [col_s[u_s]] + col_s[g:]
            col = [col_r[(x - shift) % N] for x in range(N)]
        else:
            g = next(v for v in range(N) if v not in used)
            u = g - 1 if g > 0 else 1
            tau_s = tuple(v if v < g else v - 1 for v in tau)
            sigma_s = tuple(v if v < g else v - 1 for v in sigma)
            col_s = master_even_coloring(N - 1, D, tau_s, sigma_s, p=None)
            u_s = u if u < g else u - 1
            col = col_s[:g] + [col_s[u_s]] + col_s[g:]
        if p is not None:
            assert col.count(col[p]) == 1
        return col

    # Case 2: tau U sigma = Z_N and cyclically adjacent shared pair {v, (v+1)%N} in tau cap sigma
    adj_v = None
    for v in sorted(inter):
        if ((v + 1) % N) in inter:
            adj_v = v
            break
    if adj_v is not None:
        assert D >= 4
        # Shift adj_v -> 0 and (adj_v + 1) % N -> 1 via x -> (x - adj_v) % N
        shift = adj_v
        tau_r = tuple(sorted((x - shift) % N for x in tau))
        sigma_r = tuple(sorted((x - shift) % N for x in sigma))
        assert 0 in tau_r and 1 in tau_r and 0 in sigma_r and 1 in sigma_r
        p_r = ((p - shift) % N) if p is not None else None
        tau_s = tuple(x - 2 for x in tau_r if x >= 2)
        sigma_s = tuple(x - 2 for x in sigma_r if x >= 2)
        p_s = (p_r - 2) if (p_r is not None and p_r >= 2) else None
        col_s = master_even_coloring(N - 2, D - 2, tau_s, sigma_s, p=p_s)
        col_r = [D - 2, D - 1] + col_s
        col = [col_r[(x - shift) % N] for x in range(N)]
        if p is not None:
            assert col.count(col[p]) == 1
        return col

    # Case 3: tau U sigma = Z_N and tau cap sigma has no cyclically adjacent pair
    # Uncontract each v in inter into (v_T, v_S) or (v_S, v_T) -> Lemma D -> Lemma C
    expanded_labels: list[str] = []
    orig_to_exp: list[tuple[int, ...]] = []
    for v in range(N):
        if v in inter:
            prev_v = (v - 1) % N
            next_v = (v + 1) % N
            if prev_v in tset and prev_v not in sset:
                assert next_v in sset and next_v not in tset
                idx = len(expanded_labels)
                expanded_labels.extend(["T", "S"])
                orig_to_exp.append((idx, idx + 1))
            else:
                assert prev_v in sset and prev_v not in tset
                assert next_v in tset and next_v not in sset
                idx = len(expanded_labels)
                expanded_labels.extend(["S", "T"])
                orig_to_exp.append((idx, idx + 1))
        elif v in tset:
            idx = len(expanded_labels)
            expanded_labels.append("T")
            orig_to_exp.append((idx,))
        else:
            idx = len(expanded_labels)
            expanded_labels.append("S")
            orig_to_exp.append((idx,))

    N_big = len(expanded_labels)
    assert N_big == 2 * D
    tau_big = tuple(i for i, lbl in enumerate(expanded_labels) if lbl == "T")
    sigma_big = tuple(i for i, lbl in enumerate(expanded_labels) if lbl == "S")
    col_big = lemma_d_complementary(N_big, D, tau_big, sigma_big)

    col = []
    for v in range(N):
        idxs = orig_to_exp[v]
        if len(idxs) == 1:
            col.append(col_big[idxs[0]])
        else:
            c1, c2 = col_big[idxs[0]], col_big[idxs[1]]
            assert c1 == c2
            col.append(c1)

    # Every v in inter gets a singleton color
    for v in inter:
        assert col.count(col[v]) == 1
    return col


def solve_conjecture_5_2(
    n: int,
    D: int,
    tau: tuple[int, ...],
    sigma: tuple[int, ...],
    tau_order: tuple[int, ...] | None = None,
) -> list[int]:
    """Exact implementation of Theorem 1.2 (and Sperner labelling permutation if tau_order given)."""
    assert D >= 1 and n > D
    tau = tuple(sorted(tau))
    sigma = tuple(sorted(sigma))
    assert tau != sigma and is_gale_facet(n, D, tau) and is_gale_facet(n, D, sigma)

    if D % 2 == 0:
        col = master_even_coloring(n, D, tau, sigma, p=None)
    else:
        # Lift to C(n + 1, D + 1) with distinguished vertex p = n
        tau_plus = tau + (n,)
        sigma_plus = sigma + (n,)
        col_plus = master_even_coloring(n + 1, D + 1, tau_plus, sigma_plus, p=n)
        c_n = col_plus[n]
        assert col_plus.count(c_n) == 1
        remap: dict[int, int] = {}
        nxt = 0
        for c in range(D + 1):
            if c != c_n:
                remap[c] = nxt
                nxt += 1
        col = [remap[col_plus[v]] for v in range(n)]

    if tau_order is not None:
        assert tuple(sorted(tau_order)) == tau
        perm = {col[v]: r for r, v in enumerate(tau_order)}
        col = [perm[c] for c in col]
        assert all(col[v] == r for r, v in enumerate(tau_order))
    return col


# ============================================================================
# 3. Independent O(n)-clause SAT Gale-evenness oracle
# ============================================================================

def sat_find_extra_rainbow(
    n: int,
    D: int,
    tau: tuple[int, ...],
    sigma: tuple[int, ...],
    col: list[int],
) -> tuple[int, ...] | None:
    """Independent SAT oracle checking whether ANY 3rd rainbow Gale facet exists."""
    assert len(col) == n and all(0 <= c < D for c in col)
    assert is_gale_facet(n, D, tau) and len({col[v] for v in tau}) == D
    assert is_gale_facet(n, D, sigma) and len({col[v] for v in sigma}) == D

    def x(i: int) -> int:
        return i + 1

    def s(i: int) -> int:
        return n + i + 1

    def p(i: int) -> int:
        return 2 * n + i + 1

    with Cadical195() as solver:
        by_col: list[list[int]] = [[] for _ in range(D)]
        for v, c in enumerate(col):
            by_col[c].append(v)
        for c in range(D):
            vs = by_col[c]
            solver.add_clause([x(v) for v in vs])
            for a in range(len(vs)):
                for b in range(a + 1, len(vs)):
                    solver.add_clause([-x(vs[a]), -x(vs[b])])

        solver.add_clause([-s(0), -x(0)])
        solver.add_clause([s(0), x(0)])
        solver.add_clause([-p(0)])
        for i in range(1, n):
            solver.add_clause([-s(i - 1), s(i)])
            solver.add_clause([x(i), s(i)])
            solver.add_clause([-s(i), s(i - 1), -x(i)])
            solver.add_clause([x(i), -p(i - 1)])
            solver.add_clause([x(i), -p(i)])
            solver.add_clause([-x(i), s(i - 1), -p(i)])
            solver.add_clause([-x(i), -s(i - 1), -p(i), -p(i - 1)])
            solver.add_clause([-x(i), -s(i - 1), p(i), p(i - 1)])

        solver.add_clause([-x(v) for v in tau])
        solver.add_clause([-x(v) for v in sigma])

        if not solver.solve():
            return None
        model = set(solver.get_model() or [])
        return tuple(v for v in range(n) if x(v) in model)


def verify_sat_oracle_exactness() -> None:
    for D in (1, 2, 3, 4, 5):
        for n in range(D + 1, D + 5):
            expected = set(all_gale_facets(n, D))

            def x(i: int) -> int:
                return i + 1

            def s(i: int) -> int:
                return n + i + 1

            def p(i: int) -> int:
                return 2 * n + i + 1

            found: set[tuple[int, ...]] = set()
            with Cadical195() as solver:
                solver.add_clause([-s(0), -x(0)])
                solver.add_clause([s(0), x(0)])
                solver.add_clause([-p(0)])
                for i in range(1, n):
                    solver.add_clause([-s(i - 1), s(i)])
                    solver.add_clause([x(i), s(i)])
                    solver.add_clause([-s(i), s(i - 1), -x(i)])
                    solver.add_clause([x(i), -p(i - 1)])
                    solver.add_clause([x(i), -p(i)])
                    solver.add_clause([-x(i), s(i - 1), -p(i)])
                    solver.add_clause([-x(i), -s(i - 1), -p(i), -p(i - 1)])
                    solver.add_clause([-x(i), -s(i - 1), p(i), p(i - 1)])
                while solver.solve():
                    model = set(solver.get_model() or [])
                    F = tuple(v for v in range(n) if x(v) in model)
                    if len(F) == D:
                        found.add(F)
                    solver.add_clause([-x(v) if v in F else x(v) for v in range(n)])
            assert found == expected, f"SAT oracle mismatch on C({n},{D})"
    print("[OK] Independent SAT Gale-evenness oracle matches literal enumeration 100% on D=1..5.")


def random_gale_facet(rng: random.Random, n: int, D: int) -> tuple[int, ...]:
    if D % 2 == 0:
        k = D // 2
        rem = n - 2 * k
        cuts = sorted(rng.randint(0, rem) for _ in range(k - 1))
        parts = (
            [cuts[0]] + [cuts[i + 1] - cuts[i] for i in range(k - 2)] + [rem - cuts[-1]]
            if k > 1
            else [rem]
        )
        pos = rng.randrange(n)
        verts: list[int] = []
        for gap in parts:
            verts.extend([pos % n, (pos + 1) % n])
            pos += 2 + gap
        F = tuple(sorted(verts))
        assert is_gale_facet(n, D, F)
        return F
    else:
        k = (D + 1) // 2
        rem = (n + 1) - 2 * k
        cuts = sorted(rng.randint(0, rem) for _ in range(k - 1))
        parts = (
            [cuts[0]] + [cuts[i + 1] - cuts[i] for i in range(k - 2)] + [rem - cuts[-1]]
            if k > 1
            else [rem]
        )
        if rng.random() < 0.5:
            pos = 1
            verts = [0]
            for gap in parts[:-1]:
                pos += gap
                verts.extend([pos, pos + 1])
                pos += 2
        else:
            pos = 0
            verts = [n - 1]
            for gap in parts[:-1]:
                pos += gap
                verts.extend([pos, pos + 1])
                pos += 2
        F = tuple(sorted(verts))
        assert is_gale_facet(n, D, F)
        return F


# ============================================================================
# 4. Exhaustive + Singleton-Color + High-Dimensional Verification Suites
# ============================================================================

def verify_exhaustive_all_pairs() -> None:
    t0 = time.time()
    total_pairs = 0
    grid = [
        (1, range(2, 10)),
        (2, range(3, 12)),
        (3, range(4, 12)),
        (4, range(5, 12)),
        (5, range(6, 12)),
        (6, range(7, 12)),
        (7, range(8, 12)),
        (8, range(9, 12)),
    ]
    for D, ns in grid:
        for n in ns:
            facets = all_gale_facets(n, D)
            for i in range(len(facets)):
                tau = facets[i]
                for j in range(i + 1, len(facets)):
                    sigma = facets[j]
                    col = solve_conjecture_5_2(n, D, tau, sigma)
                    rb = [F for F in facets if len({col[v] for v in F}) == D]
                    assert set(rb) == {tau, sigma}, f"FAIL C({n},{D}) tau={tau} sigma={sigma} rb={rb}"
                    total_pairs += 1

    # Also test ALL disjoint pairs of C(14, 7) and C(16, 8)
    for D in (7, 8):
        n = 2 * D
        facets = all_gale_facets(n, D)
        for i, tau in enumerate(facets):
            tset = set(tau)
            for sigma in facets[i + 1:]:
                if not (tset & set(sigma)):
                    col = solve_conjecture_5_2(n, D, tau, sigma)
                    rb = [F for F in facets if len({col[v] for v in F}) == D]
                    assert set(rb) == {tau, sigma}, f"FAIL disjoint C({n},{D})"
                    total_pairs += 1

    # Also test Sperner labelling permutation alignment on C(8, 4) and C(9, 5)
    for n, D in ((8, 4), (9, 5)):
        facets = all_gale_facets(n, D)
        tau, sigma = facets[0], facets[-1]
        tau_rev = tuple(reversed(tau))
        col = solve_conjecture_5_2(n, D, tau, sigma, tau_order=tau_rev)
        assert all(col[v] == r for r, v in enumerate(tau_rev))
        rb = [F for F in facets if len({col[v] for v in F}) == D]
        assert set(rb) == {tau, sigma}

    print(f"[OK] Exhaustive literal-Gale verification: {total_pairs:,} pairs passed (0 failures, {time.time() - t0:.2f}s).")


def verify_theorem_4_1_singleton_invariant() -> None:
    """Verify Theorem 4.1 explicitly for EVERY distinguished vertex p in tau cap sigma."""
    t0 = time.time()
    checked = 0
    for D, ns in ((2, range(3, 10)), (4, range(5, 10)), (6, range(7, 10))):
        for n in ns:
            facets = all_gale_facets(n, D)
            for i in range(len(facets)):
                tau = facets[i]
                tset = set(tau)
                for j in range(i + 1, len(facets)):
                    sigma = facets[j]
                    shared = sorted(tset & set(sigma))
                    for p in shared:
                        col = master_even_coloring(n, D, tau, sigma, p=p)
                        assert col.count(col[p]) == 1, f"Singleton color failed for p={p}"
                        rb = [F for F in facets if len({col[v] for v in F}) == D]
                        assert set(rb) == {tau, sigma}
                        checked += 1
    print(f"[OK] Theorem 4.1 singleton-color invariant: {checked:,} (tau, sigma, p) triples verified ({time.time() - t0:.2f}s).")


def verify_high_dim_sat() -> None:
    t0 = time.time()
    rng = random.Random(20261207)
    total = 0
    for D, n, trials in [
        (8, 16, 30), (8, 22, 20), (9, 17, 30), (9, 18, 30), (10, 20, 30),
        (11, 22, 25), (12, 24, 25), (15, 30, 20), (18, 36, 15), (20, 42, 15), (22, 46, 15),
    ]:
        for _ in range(trials):
            tau = random_gale_facet(rng, n, D)
            sigma = random_gale_facet(rng, n, D)
            while sigma == tau:
                sigma = random_gale_facet(rng, n, D)
            col = solve_conjecture_5_2(n, D, tau, sigma)
            extra = sat_find_extra_rainbow(n, D, tau, sigma, col)
            assert extra is None, f"Extra rainbow facet {extra} at C({n},{D})"
            total += 1

    # Adversarial structured cases up to D = 22
    for D in range(9, 23):
        n = 2 * D
        # Contiguous disjoint
        tau = tuple(range(D))
        sigma = tuple(range(D, 2 * D))
        col = solve_conjecture_5_2(n, D, tau, sigma)
        assert sat_find_extra_rainbow(n, D, tau, sigma, col) is None
        total += 1

        # Max-fragmented alternating 2-blocks
        if D % 2 == 0:
            tau = tuple(v for blk in range(0, 2 * D, 4) for v in (blk, blk + 1))
            sigma = tuple(v for blk in range(2, 2 * D, 4) for v in (blk, blk + 1))
        else:
            tau = (0,) + tuple(v for blk in range(3, 2 * D - 1, 4) for v in (blk, blk + 1))
            sigma = tuple(v for blk in range(1, 2 * D - 1, 4) for v in (blk, blk + 1)) + (2 * D - 1,)
        col = solve_conjecture_5_2(n, D, tau, sigma)
        assert sat_find_extra_rainbow(n, D, tau, sigma, col) is None
        total += 1

        # Odd-D with k isolated interior shared vertices
        if D % 2 == 1:
            k = (D - 1) // 2
            n_iso = 3 * k + 2
            tau_iso = [0]
            sigma_iso = []
            for j in range(k):
                base = 3 * j + 1
                sigma_iso.append(base)
                tau_iso.append(base + 1)
                sigma_iso.append(base + 1)
                tau_iso.append(base + 2)
            sigma_iso.append(n_iso - 1)
            tau_t, sigma_t = tuple(sorted(tau_iso)), tuple(sorted(sigma_iso))
            col = solve_conjecture_5_2(n_iso, D, tau_t, sigma_t)
            assert sat_find_extra_rainbow(n_iso, D, tau_t, sigma_t, col) is None
            total += 1

    print(f"[OK] High-dim SAT verification (D=8..22, n<=46): {total} random + adversarial pairs verified ({time.time() - t0:.2f}s).")


if __name__ == "__main__":
    verify_proposition_1_1_exact()
    verify_sat_oracle_exactness()
    verify_exhaustive_all_pairs()
    verify_theorem_4_1_singleton_invariant()
    verify_high_dim_sat()
    print("\nALL VERIFICATIONS PASSED (EXIT 0).")
