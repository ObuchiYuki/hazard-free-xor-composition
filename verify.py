#!/usr/bin/env python3
"""Independent finite checks for "Hazard-free formulas: shrinkage and composition with parity".

Standard library only. Exact arithmetic (integers and fractions) throughout.
Exit code 0 means every check passed.

What this script checks is finite: small cases by exhaustive enumeration and
the explicit constants and arithmetic used in the proofs. It does not prove the
asymptotic theorems, and it says nothing about Theorem H (Hastad 1998,
Theorem 7.1), which is an external theorem.

    python3 verify.py          # about 15-40 s
    python3 verify.py --deep   # adds 4-leaf enumeration with all restrictions,
                               # 4-variable prime-implicant DNFs, larger balancing tests
"""

import itertools
import random
import sys
from fractions import Fraction

DEEP = "--deep" in sys.argv
FAILS = []


def check(cond, msg):
    if not cond:
        FAILS.append(msg)
        print("  FAIL:", msg)


# ---------------------------------------------------------------------------
# Kleene's strong three-valued logic. Values: 0 = zero, 1 = u, 2 = one.
# Truth order 0 < 1 < 2: and = min, or = max, not = 2 - x.
# Information order: u below 0 and 1; 0 and 1 incomparable.
# ---------------------------------------------------------------------------
ZERO, U, ONE = 0, 1, 2
T = (ZERO, U, ONE)


def k_and(a, b):
    return min(a, b)


def k_or(a, b):
    return max(a, b)


def k_not(a):
    return 2 - a


def le_i(a, b):
    return a == U or a == b


def vec_le_i(v, w):
    return all(le_i(a, b) for a, b in zip(v, w))


def points(n):
    return list(itertools.product(T, repeat=n))


def bool_points(n):
    return list(itertools.product((0, 1), repeat=n))


def resolutions(alpha):
    choices = [(0, 1) if a == U else ((0,) if a == ZERO else (1,)) for a in alpha]
    return itertools.product(*choices)


def hf_ext(h, n):
    """h: dict from Boolean tuples to 0/1. Returns the hazard-free extension as a vector over points(n)."""
    out = []
    for alpha in points(n):
        vals = {h[y] for y in resolutions(alpha)}
        out.append(U if len(vals) == 2 else (ONE if vals == {1} else ZERO))
    return tuple(out)


# ---------------------------------------------------------------------------
# Formulas: ('v', i), ('n', i), ('c', b), ('&', A, B), ('|', A, B).
# ---------------------------------------------------------------------------
_eval_cache = {}


def evalk(F, alpha):
    t = F[0]
    if t == "v":
        return alpha[F[1]]
    if t == "n":
        return k_not(alpha[F[1]])
    if t == "c":
        return ONE if F[1] else ZERO
    a = evalk(F[1], alpha)
    b = evalk(F[2], alpha)
    return k_and(a, b) if t == "&" else k_or(a, b)


def vec(F, n):
    key = (F, n)
    r = _eval_cache.get(key)
    if r is None:
        r = tuple(evalk(F, a) for a in points(n))
        _eval_cache[key] = r
    return r


def lit_leaves(F):
    t = F[0]
    if t in ("v", "n"):
        return 1
    if t == "c":
        return 0
    return lit_leaves(F[1]) + lit_leaves(F[2])


def depth(F):
    if F[0] in ("v", "n", "c"):
        return 0
    return 1 + max(depth(F[1]), depth(F[2]))


def has_const(F):
    if F[0] == "c":
        return True
    if F[0] in ("v", "n"):
        return False
    return has_const(F[1]) or has_const(F[2])


def bool_fn(F, n):
    return {y: (1 if evalk(F, tuple(2 * b for b in y)) == ONE else 0) for y in bool_points(n)}


def set_var(F, i, b):
    t = F[0]
    if t == "v":
        return ("c", b) if F[1] == i else F
    if t == "n":
        return ("c", 1 - b) if F[1] == i else F
    if t == "c":
        return F
    return (t, set_var(F[1], i, b), set_var(F[2], i, b))


def restrict(F, rho):
    t = F[0]
    if t in ("v", "n"):
        r = rho[F[1]]
        if r is None:
            return F
        return ("c", r) if t == "v" else ("c", 1 - r)
    if t == "c":
        return F
    return (t, restrict(F[1], rho), restrict(F[2], rho))


def combine(op, A, B):
    """Hastad's rules 1-6 at a gate whose two inputs are already simplified."""
    for X, Y in ((A, B), (B, A)):
        if X[0] == "c":
            if op == "|":
                return ("c", 1) if X[1] == 1 else Y      # rules 2 and 1
            return Y if X[1] == 1 else ("c", 0)          # rules 3 and 4
    if A[0] in ("v", "n"):
        i = A[1]
        # rule 5 (or): make the literal 0 in the other input; rule 6 (and): make it 1
        target = 0 if op == "|" else 1
        val = target if A[0] == "v" else 1 - target
        B2 = simplify(set_var(B, i, val))
        if B2[0] == "c":
            return combine(op, A, B2)
        return (op, A, B2)
    if B[0] in ("v", "n"):
        i = B[1]
        target = 0 if op == "|" else 1
        val = target if B[0] == "v" else 1 - target
        A2 = simplify(set_var(A, i, val))
        if A2[0] == "c":
            return combine(op, A2, B)
        return (op, A2, B)
    return (op, A, B)


def simplify(F):
    if F[0] in ("v", "n", "c"):
        return F
    return combine(F[0], simplify(F[1]), simplify(F[2]))


def formulas_with_leaves(n, nvars, include_consts=False):
    leaves = [("v", i) for i in range(nvars)] + [("n", i) for i in range(nvars)]
    if include_consts:
        leaves += [("c", 0), ("c", 1)]
    memo = {}

    def gen(k):
        if k in memo:
            return memo[k]
        if k == 1:
            res = list(leaves)
        else:
            res = []
            for a in range(1, k):
                for A in gen(a):
                    for B in gen(k - a):
                        res.append(("&", A, B))
                        res.append(("|", A, B))
        memo[k] = res
        return res

    return gen(n)


def fn_key(h, n):
    return tuple(h[y] for y in bool_points(n))


def restrict_fn(h, rho, n):
    out = {}
    for y in bool_points(n):
        z = tuple(rho[i] if rho[i] is not None else y[i] for i in range(n))
        out[y] = h[z]
    return out


def is_const_fn(h):
    return len(set(h.values())) == 1


def is_literal_fn(h, n):
    for i in range(n):
        for neg in (0, 1):
            if all(h[y] == (y[i] ^ neg) for y in h):
                return True
    return False


def weight(rho, p):
    w = Fraction(1)
    for r in rho:
        w *= p if r is None else (1 - p) / 2
    return w


def le_sqrt(x, c, s):
    """Exact test of x <= c * sqrt(s) for rational x, c >= 0, integer s >= 0."""
    if x <= 0:
        return True
    return x * x <= c * c * s


# ---------------------------------------------------------------------------
# 1. Kleene logic facts (Fact 2.3(i), Fact 2.4(a))
# ---------------------------------------------------------------------------
def check_kleene():
    print("[1] Kleene logic: identities and information-order monotonicity")
    for a, b, c in itertools.product(T, repeat=3):
        check(k_not(k_and(a, b)) == k_or(k_not(a), k_not(b)), "De Morgan")
        check(k_and(a, k_or(b, c)) == k_or(k_and(a, b), k_and(a, c)), "distributivity")
    for v in T:
        check(k_or(ZERO, v) == v and k_or(ONE, v) == ONE and k_and(ONE, v) == v and k_and(ZERO, v) == ZERO,
              "constant propagation identities")
        check(k_not(k_not(v)) == v, "double negation")
    for a, a2, b, b2 in itertools.product(T, repeat=4):
        if le_i(a, a2) and le_i(b, b2):
            check(le_i(k_and(a, b), k_and(a2, b2)), "and monotone")
            check(le_i(k_or(a, b), k_or(a2, b2)), "or monotone")
    for a, a2 in itertools.product(T, repeat=2):
        if le_i(a, a2):
            check(le_i(k_not(a), k_not(a2)), "not monotone")
    # Lemma 6.5: one-hole context identity C(z) = C(0) or (z and C(1)), checked on depth-2 contexts
    ctx_ok = 0
    for ops in itertools.product("&|", repeat=2):
        for x, y, z in itertools.product(T, repeat=3):
            def C(w):
                inner = k_and(w, x) if ops[0] == "&" else k_or(w, x)
                return k_and(y, inner) if ops[1] == "&" else k_or(y, inner)
            check(C(z) == k_or(C(ZERO), k_and(z, C(ONE))), "Lemma 6.5 identity")
            ctx_ok += 1
    print("    ok ({} context evaluations for Lemma 6.5)".format(ctx_ok))


# ---------------------------------------------------------------------------
# 2. Remark 3.2 and Proposition 4.1(c): the counterexamples
# ---------------------------------------------------------------------------
def check_examples():
    print("[2] Remark 3.2 and Proposition 4.1(c) examples")
    x1, x2, x3 = ("v", 0), ("v", 1), ("v", 2)
    nx1, nx2, nx3 = ("n", 0), ("n", 1), ("n", 2)
    n = 2
    F = ("|", x1, x2)
    G = ("|", x1, ("&", nx1, x2))
    h = bool_fn(F, n)
    check(bool_fn(G, n) == h, "x1 or x2 vs x1 or (not x1 and x2): Boolean equal")
    check(vec(F, n) == hf_ext(h, n), "x1 or x2 is hazard-free")
    check(evalk(G, (U, ONE)) == U and hf_ext(h, n)[points(n).index((U, ONE))] == ONE,
          "x1 or (not x1 and x2) has a hazard at (u,1)")
    check(vec_le_i(vec(G, n), vec(F, n)) and not vec_le_i(vec(F, n), vec(G, n)),
          "refinement goes one way only")
    check(simplify(G) == ("|", x1, x2), "rules 5 then 3 turn x1 or (not x1 and x2) into x1 or x2")
    H = ("|", x1, ("&", x2, nx2))
    check(vec(("v", 0), 2) == hf_ext(bool_fn(("v", 0), 2), 2), "x1 hazard-free")
    check(bool_fn(H, 2) == bool_fn(("v", 0), 2) and evalk(H, (ZERO, U)) == U, "x1 or (x2 and not x2) has a hazard")
    n = 3
    MUX6 = ("|", ("|", ("&", x1, x3), ("&", x2, nx3)), ("&", x1, x2))
    MUX4 = ("|", ("&", x1, x3), ("&", x2, nx3))
    hm = bool_fn(MUX6, n)
    check(vec(MUX6, n) == hf_ext(hm, n), "6-leaf multiplexer formula is hazard-free")
    check(bool_fn(MUX4, n) == hm and evalk(MUX4, (ONE, ONE, U)) == U, "4-leaf multiplexer has a hazard at (1,1,u)")
    print("    ok")


# ---------------------------------------------------------------------------
# 3. Exhaustive test of Corollary 4.3 and Corollary W', and of Lemma 6.1
# ---------------------------------------------------------------------------
def check_enumeration(max_leaves, nvars=3):
    print("[3] Exhaustive: constant-free formulas on {} variables with 1..{} leaves, all {} restrictions".format(
        nvars, max_leaves, 3 ** nvars))
    pts = points(nvars)
    restrictions = list(itertools.product((None, 0, 1), repeat=nvars))
    ext_cache = {}

    def ext_of(h):
        k = fn_key(h, nvars)
        if k not in ext_cache:
            ext_cache[k] = hf_ext(h, nvars)
        return ext_cache[k]

    all_f = []
    for L in range(1, max_leaves + 1):
        all_f.extend(formulas_with_leaves(L, nvars))
    # L_hf table (exact for functions with L_hf <= max_leaves; constants have L_hf = 0)
    lhf = {}
    hf_formulas = []
    for F in all_f:
        h = bool_fn(F, nvars)
        if vec(F, nvars) == ext_of(h):
            hf_formulas.append((F, h))
            k = fn_key(h, nvars)
            s = lit_leaves(F)
            if k not in lhf or s < lhf[k]:
                lhf[k] = s
    for c in (0, 1):
        lhf[tuple([c] * (2 ** nvars))] = 0
    print("    formulas: {}, hazard-free: {}".format(len(all_f), len(hf_formulas)))

    hf_set = set(F for F, _ in hf_formulas)
    pairs = changed = 0
    for F in all_f:
        h = bool_fn(F, nvars)
        is_hf = F in hf_set
        for rho in restrictions:
            Fr = restrict(F, rho)
            S = simplify(Fr)
            pairs += 1
            vr, vs = vec(Fr, nvars), vec(S, nvars)
            if not vec_le_i(vr, vs):
                check(False, "Prop 4.2: F|rho <=_I simplified fails for {} {}".format(F, rho))
            if vr != vs:
                changed += 1
            if S[0] != "c" and has_const(S):
                check(False, "simplified formula neither constant nor constant-free")
            if lit_leaves(S) > lit_leaves(F):
                check(False, "simplification increased literal leaves")
            if is_hf:
                hr = restrict_fn(h, rho, nvars)
                if vs != ext_of(hr):
                    check(False, "Cor 4.3: simplified formula not hazard-free for h|rho: {} {}".format(F, rho))
                k = fn_key(hr, nvars)
                if lhf.get(k, 10 ** 9) > lit_leaves(S):
                    check(False, "Cor 4.3: L_hf(h|rho) > L(F|rho simplified)")
                if (S[0] == "c") != is_const_fn(hr):
                    check(False, "Cor 4.3: 'constant iff constant' fails")
    print("    formula x restriction pairs: {}, three-valued table changed by simplification: {}".format(
        pairs, changed))

    # Corollary W' (with d(d+2)), exact expectation over R_p
    ps = [Fraction(1, 100), Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), Fraction(2, 5), Fraction(7, 10)]
    worst = Fraction(0)
    count = 0
    for F, h in hf_formulas:
        s, d = lit_leaves(F), depth(F)
        lh = [lhf[fn_key(restrict_fn(h, rho, nvars), nvars)] for rho in restrictions]
        for p in ps:
            q = 2 * p / (1 - p)
            E = sum(weight(rho, p) * l for rho, l in zip(restrictions, lh))
            rhs_lin = q * q / 8 * d * (d + 2) * s
            if not le_sqrt(E - rhs_lin, q / 2, s):
                check(False, "Corollary W' fails for {} at p={}".format(F, p))
            count += 1
    print("    Corollary W' (exact expectations): {} formula x p cases, no violation".format(count))

    # Lemma 6.1 for every constant-free formula (not only hazard-free ones)
    cnt61 = 0
    for p in (Fraction(1, 10), Fraction(1, 3), Fraction(1, 2)):
        q = 2 * p / (1 - p)
        for F in all_f:
            a = bool_fn(F, nvars)
            prob = sum(weight(rho, p) for rho in restrictions if is_literal_fn(restrict_fn(a, rho, nvars), nvars)
                       and not is_const_fn(restrict_fn(a, rho, nvars)))
            if not le_sqrt(prob, q / 2, lit_leaves(F)):
                check(False, "Lemma 6.1 fails for {} at p={}".format(F, p))
            cnt61 += 1
    print("    Lemma 6.1 (exact probabilities): {} cases, no violation".format(cnt61))
    return lhf


# ---------------------------------------------------------------------------
# 4. Lemma 6.2 (two literals on different variables), exact, small formulas
# ---------------------------------------------------------------------------
def lit_var(h, n):
    for i in range(n):
        for neg in (0, 1):
            if all(h[y] == (y[i] ^ neg) for y in h):
                return i
    return None


def check_two_literals(max_leaves=2, nvars=3):
    print("[4] Lemma 6.2: pairs of constant-free formulas with <= {} leaves each".format(max_leaves))
    fs = []
    for L in range(1, max_leaves + 1):
        fs.extend(formulas_with_leaves(L, nvars))
    restrictions = list(itertools.product((None, 0, 1), repeat=nvars))
    tabs = []
    for F in fs:
        a = bool_fn(F, nvars)
        tabs.append((lit_leaves(F), [lit_var(restrict_fn(a, r, nvars), nvars) for r in restrictions]))
    cnt = 0
    for p in (Fraction(1, 10), Fraction(1, 3)):
        q = 2 * p / (1 - p)
        ws = [weight(r, p) for r in restrictions]
        for sA, la in tabs:
            for sB, lb in tabs:
                prob = sum(w for w, i, j in zip(ws, la, lb) if i is not None and j is not None and i != j)
                if not le_sqrt(prob, q * q / 4, sA * sB):
                    check(False, "Lemma 6.2 fails")
                cnt += 1
    print("    {} pairs x p, no violation".format(cnt))


# ---------------------------------------------------------------------------
# 5. Facts 2.8, 2.9, 2.10
# ---------------------------------------------------------------------------
def prime_implicant_dnf(h, n):
    ones = [y for y in bool_points(n) if h[y] == 1]
    implicants = []
    for term in itertools.product((None, 0, 1), repeat=n):
        cube = [y for y in bool_points(n) if all(t is None or y[i] == t for i, t in enumerate(term))]
        if all(h[y] == 1 for y in cube):
            implicants.append(term)
    imp_set = set(implicants)
    primes = []
    for term in implicants:
        maximal = True
        for i, t in enumerate(term):
            if t is not None:
                bigger = term[:i] + (None,) + term[i + 1:]
                if bigger in imp_set:
                    maximal = False
                    break
        if maximal:
            primes.append(term)
    assert ones
    D = None
    for term in primes:
        lits = [("v", i) if t == 1 else ("n", i) for i, t in enumerate(term) if t is not None]
        C = lits[0]
        for l in lits[1:]:
            C = ("&", C, l)
        D = C if D is None else ("|", D, C)
    return D


def check_facts(nvars_dnf):
    print("[5] Facts 2.8 (composition), 2.9 (parity), 2.10 (prime implicants)")
    # Fact 2.10
    cnt = 0
    for n in range(1, nvars_dnf + 1):
        for bits in range(1, 2 ** (2 ** n) - 1):
            h = {y: (bits >> idx) & 1 for idx, y in enumerate(bool_points(n))}
            D = prime_implicant_dnf(h, n)
            check(vec(D, n) == hf_ext(h, n), "Fact 2.10: prime-implicant DNF not hazard-free")
            check(lit_leaves(D) <= n * 3 ** n, "Fact 2.10: size bound")
            cnt += 1
    print("    Fact 2.10: {} non-constant functions on 1..{} variables".format(cnt, nvars_dnf))
    # Fact 2.9(a): hazard-free extension of parity is u off the Boolean cube
    for n in range(1, 5):
        h = {y: sum(y) % 2 for y in bool_points(n)}
        ext = hf_ext(h, n)
        for alpha, v in zip(points(n), ext):
            if U in alpha:
                check(v == U, "Fact 2.9(a)")
    # Fact 2.9(b): explicit parity formulas of size <= 4n^2

    def xor_formula(vs):
        if len(vs) == 1:
            return ("v", vs[0]), ("n", vs[0])
        mid = len(vs) // 2
        P, nP = xor_formula(vs[:mid])
        Q, nQ = xor_formula(vs[mid:])
        pos = ("|", ("&", P, nQ), ("&", nP, Q))
        neg = ("|", ("&", P, Q), ("&", nP, nQ))
        return pos, neg

    for n in range(1, 41):
        size = 1
        # size recursion for the balanced construction: s(n) = 2 s(floor) + 2 s(ceil)
        def s(m):
            return 1 if m == 1 else 2 * s(m // 2) + 2 * s(m - m // 2)
        size = s(n)
        check(size <= 4 * n * n, "Fact 2.9(b) size bound for n={}".format(n))
    for n in range(1, 7):
        P, _ = xor_formula(list(range(n)))
        check(all(bool_fn(P, n)[y] == sum(y) % 2 for y in bool_points(n)), "parity formula correct")
        check(lit_leaves(P) <= 4 * n * n, "parity formula size")
    print("    Fact 2.9: parity extension is u off the cube (n<=4); explicit formulas of size <= 4n^2 (n<=40)")
    # Fact 2.8(a): composition commutes with hazard-free extension (k = m = 2)
    cnt = 0
    for fb in range(16):
        f = {y: (fb >> i) & 1 for i, y in enumerate(bool_points(2))}
        for gb in range(16):
            g = {y: (gb >> i) & 1 for i, y in enumerate(bool_points(2))}
            comp = {y: f[(g[(y[0], y[1])], g[(y[2], y[3])])] for y in bool_points(4)}
            ext = hf_ext(comp, 4)
            fe, ge = hf_ext(f, 2), hf_ext(g, 2)
            P2 = points(2)
            for X, v in zip(points(4), ext):
                b = (ge[P2.index((X[0], X[1]))], ge[P2.index((X[2], X[3]))])
                if fe[P2.index(b)] != v:
                    check(False, "Fact 2.8(a)")
            cnt += 1
    print("    Fact 2.8(a): all {} pairs (f, g) of 2-variable functions, all 81 points".format(cnt))


# ---------------------------------------------------------------------------
# 6. Lemma 6.6 (balancing with three-valued identities), random formulas
# ---------------------------------------------------------------------------
def nleaves(F):
    if F[0] in ("v", "n", "c"):
        return 1
    return nleaves(F[1]) + nleaves(F[2])


def prop_consts(F):
    if F[0] in ("v", "n", "c"):
        return F
    A, B = prop_consts(F[1]), prop_consts(F[2])
    op = F[0]
    for X, Y in ((A, B), (B, A)):
        if X[0] == "c":
            if op == "|":
                return ("c", 1) if X[1] == 1 else Y
            return Y if X[1] == 1 else ("c", 0)
    return (op, A, B)


def fill_hole(F, path, G):
    if not path:
        return G
    if path[0] == 1:
        return (F[0], fill_hole(F[1], path[1:], G), F[2])
    return (F[0], F[1], fill_hole(F[2], path[1:], G))


def subtree(F, path):
    for d in path:
        F = F[d]
    return F


def balance(F, gamma):
    n = nleaves(F)
    if n == 1:
        return F
    path = []
    D = F
    while D[0] in ("&", "|"):
        moved = False
        for d in (1, 2):
            if nleaves(D[d]) > (1 - gamma) * n:
                path.append(d)
                D = D[d]
                moved = True
                break
        if not moved:
            break
    assert D[0] in ("&", "|")
    C0 = prop_consts(fill_hole(F, path, ("c", 0)))
    C1 = prop_consts(fill_hole(F, path, ("c", 1)))
    D1, D2 = balance(D[1], gamma), balance(D[2], gamma)
    C0b = C0 if C0[0] == "c" else balance(C0, gamma)
    C1b = C1 if C1[0] == "c" else balance(C1, gamma)
    return prop_consts(("|", C0b, ("&", (D[0], D1, D2), C1b)))


def random_formula(n_leaves, nvars, rng):
    if n_leaves == 1:
        i = rng.randrange(nvars)
        return ("v", i) if rng.random() < 0.5 else ("n", i)
    a = rng.randint(1, n_leaves - 1)
    return (rng.choice("&|"), random_formula(a, nvars, rng), random_formula(n_leaves - a, nvars, rng))


def check_balancing(count, max_leaves):
    print("[6] Lemma 6.6: balancing of {} random constant-free formulas (4 variables, up to {} leaves)".format(
        count, max_leaves))
    rng = random.Random(20261208)
    E_UP = Fraction(27183, 10000)  # e < 2.7183
    nvars = 4
    done = 0
    for _ in range(count):
        n = rng.randint(2, max_leaves)
        F = random_formula(n, nvars, rng)
        for eps, gamma, inv in ((Fraction(1), Fraction(1, 2), 1), (Fraction(1, 2), Fraction(1, 4), 2)):
            G = balance(F, gamma)
            check(G[0] != "c" and not has_const(G), "balanced formula is constant-free")
            check(vec(G, nvars) == vec(F, nvars), "balancing is a three-valued identity")
            Lg = nleaves(G)
            # L(F') <= n^(1+eps): eps = 1 -> L <= n^2; eps = 1/2 -> L^2 <= n^3
            check(Lg <= n * n if inv == 1 else Lg * Lg <= n ** 3, "balancing size bound")
            # depth <= 3 (1 + 2^(1/eps) ln n)  <=>  e^((d - 3) / (3 * 2^(1/eps))) <= n
            d = depth(G)
            K = 2 ** inv
            num, den = d - 3, 3 * K
            if num > 0:
                # sufficient exact test: (e_up)^num <= n^den
                check(E_UP ** num <= Fraction(n) ** den, "balancing depth bound (n={}, d={})".format(n, d))
            done += 1
    print("    {} balanced formulas, no violation".format(done))


# ---------------------------------------------------------------------------
# 7. Constants and arithmetic in the proofs
# ---------------------------------------------------------------------------
def check_arithmetic():
    print("[7] Arithmetic in the proofs of Theorems S and W and in Remark 6.8")
    # Theorem S, sanity (i): c <= 1/(32 (ln 2)^2) < 1/4, i.e. 32 (ln 2)^2 > 4; ln 2 > 0.69
    check(32 * Fraction(69, 100) ** 2 > 4, "32 (ln 2)^2 > 4")
    # Theorem W, Case 2: 64 * 49 < 2^12, and 7 * sqrt(5) <= 16
    check(64 * 49 < 2 ** 12, "64*49 < 2^12")
    check(49 * 5 <= 16 * 16, "7 sqrt(5) <= 16")
    # log2 s <= 5K with s <= 4 k 3^k m^2 and K = k + log2(m+1):  4 k 3^k m^2 <= 2^(5k) (m+1)^5
    for k in range(1, 61):
        for m in list(range(1, 201)) + [10 ** 6, 10 ** 12]:
            check(4 * k * 3 ** k * m * m <= 2 ** (5 * k) * (m + 1) ** 5, "log2 s <= 5K at k={}, m={}".format(k, m))
    # Theorem W, Case 1: 8k <= 2^(3 + 2 sqrt k), i.e. k <= 4^sqrt(k); exact on squares via k <= 4^j for j = ceil(sqrt k)
    for k in range(1, 10001):
        j = 0
        while j * j < k:
            j += 1
        # 2 sqrt(k) >= 2 (j - 1) since j - 1 < sqrt(k); check the stronger k <= 4^(j-1)
        check(k <= 4 ** max(j - 1, 0) or k <= 4, "k <= 4^sqrt(k) at k={}".format(k))
    # Remark 6.8: m^2 > 2^(C sqrt(k + log2(m+1))) needs 4 x^2 > C^2 (k + x) with x ~ log2 m; at k = 1:
    for C, x_bad in ((31, 241), (40, 400)):
        check(4 * x_bad * x_bad <= C * C * (1 + x_bad), "Remark 6.8: x = {} does not suffice for C = {}".format(x_bad, C))
    # Remark 6.8: smallest k with k log2 3 + log2 k > 2 x0(k), x0(k) = (C^2 + sqrt(C^4 + 16 C^2 k)) / 8
    # (floating point; the note states these thresholds only approximately: "about 670", "about 1130")
    import math
    res = {}
    for C in (31, 40):
        k = 1
        while not (k * math.log2(3) + math.log2(k) > 2 * (C * C + math.sqrt(C ** 4 + 16 * C * C * k)) / 8):
            k += 1
        res[C] = k
    check(660 <= res[31] <= 700 and 1110 <= res[40] <= 1160, "Remark 6.8 k thresholds")
    print("    ok (Remark 6.8: smallest k is {} for C = 31 and {} for C = 40, floating point)".format(res[31], res[40]))


def main():
    check_kleene()
    check_examples()
    check_enumeration(4 if DEEP else 3)
    check_two_literals(2)
    check_facts(4 if DEEP else 3)
    check_balancing(1500 if DEEP else 300, 60 if DEEP else 30)
    check_arithmetic()
    if FAILS:
        print("FAILED: {} check(s)".format(len(FAILS)))
        sys.exit(1)
    print("ALL CHECKS PASSED" + (" (deep)" if DEEP else ""))


if __name__ == "__main__":
    main()
