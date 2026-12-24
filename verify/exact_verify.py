#!/usr/bin/env python3
"""Exact verifier for the tricyclic three-distance-eigenvalue classification.

Theorem (Hayat & Khan, arXiv:2612.32925v1, Problem 5.1): a finite simple
connected tricyclic graph Gamma (|E| = |V| + 2) has exactly three distinct
distance eigenvalues if and only if Gamma is isomorphic to K_{2,4}.

Every decision in this script is exact: SymPy over Q, exact integer
arithmetic, and linear algebra over F_P with P = 10^9 + 7.  The C++ census
(source verify/census35.cpp) is compiled on the fly into a temporary directory
and deleted automatically, so this repository carries no precompiled binaries.
"""
import os, sys, subprocess, itertools, re, tempfile, shutil
import sympy as sp
from collections import deque

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = 1000000007


# ---------- graph / exact algebra helpers ----------
def dist_matrix(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    D = sp.zeros(n, n)
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u] + 1
                    q.append(v)
        if any(x < 0 for x in d):
            raise ValueError('disconnected')
        for j in range(n):
            D[s, j] = d[j]
    return D


def is_connected(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                st.append(v)
    return len(seen) == n


def is_simple(n, edges):
    return (all(0 <= u < n and 0 <= v < n and u != v for u, v in edges)
            and len({(min(u, v), max(u, v)) for u, v in edges}) == len(edges))


def is_tricyclic_with_offset(n, edges, offset=2):
    return (is_simple(n, edges) and is_connected(n, edges)
            and len(edges) == n + offset)


def is_tricyclic(n, edges):
    return is_tricyclic_with_offset(n, edges, 2)


def distinct_eig_count(D):
    """Exact number of distinct eigenvalues of symmetric integer D."""
    x = sp.symbols('x')
    cp = sp.expand(D.charpoly(x).as_expr())
    g = sp.gcd(cp, sp.diff(cp, x))
    sqf = sp.cancel(cp / g)
    return sp.Poly(sqf, x).degree(), sp.factor(cp)


# ---------- mod-p Krylov rank-4 certificate ----------
def rank4_vec_mod(D, vec, p=P):
    n = D.shape[0]
    cols = []
    cur = [int(x) % p for x in vec]
    for k in range(4):
        cols.append(cur[:])
        if k < 3:
            nxt = []
            for i in range(n):
                s = 0
                for j in range(n):
                    s += int(D[i, j]) * cur[j]
                nxt.append(s % p)
            cur = nxt
    M = [[cols[c][r] for c in range(4)] for r in range(n)]
    row = 0
    for c in range(4):
        piv = None
        for r in range(row, n):
            if M[r][c] % p:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = pow(M[row][c], p - 2, p)
        M[row] = [(v * inv) % p for v in M[row]]
        for r in range(n):
            if r != row and M[r][c] % p:
                f = M[r][c]
                M[r] = [(M[r][j] - f * M[row][j]) % p for j in range(4)]
        row += 1
        if row == 4:
            return 4
    return row


def max_rank4_mod(D):
    n = D.shape[0]
    vecs = [[i + 1 for i in range(n)],
            [1] * n,
            [((i + 1) * (i + 3) + 1) for i in range(n)]]
    return max(rank4_vec_mod(D, v) for v in vecs)


def rejects_as_ge4_mod(D):
    return max_rank4_mod(D) == 4


# ---------- structural core checks ----------
def core_canonical_enumerate():
    """Connected multigraphs H with min degree >= 3, sum(deg-2)=4, <=1 loop, h<=4."""
    def canon(h, a):
        best = None
        for perm in itertools.permutations(range(h)):
            b = tuple(a[perm[i]][perm[j]] for i in range(h) for j in range(i, h))
            if best is None or b < best:
                best = b
        return (h, best)

    out = set()
    for h in range(1, 5):
        pairs = [(i, j) for i in range(h) for j in range(i, h)]

        def rec(k, rem, a):
            if k == len(pairs):
                if rem != 0:
                    return
                deg = [0] * h
                loops = 0
                for (i, j), v in zip(pairs, a):
                    if i == j:
                        deg[i] += 2 * v
                        loops += v
                    else:
                        deg[i] += v
                        deg[j] += v
                if any(d < 3 for d in deg):
                    return
                if sum(d - 2 for d in deg) != 4:
                    return
                if loops > 1:
                    return
                M = [[0] * h for _ in range(h)]
                for (i, j), v in zip(pairs, a):
                    M[i][j] = M[j][i] = v
                seen = {0}
                st = [0]
                while st:
                    u = st.pop()
                    for v in range(h):
                        if v != u and M[u][v] > 0 and v not in seen:
                            seen.add(v)
                            st.append(v)
                if len(seen) != h:
                    return
                out.add(canon(h, M))
                return

            for v in range(rem + 1):
                a.append(v)
                rec(k + 1, rem - v, a)
                a.pop()

        rec(0, h + 2, [])
    return out


def expected_core_matrices():
    fams = []

    def mat(h, ed, loop=False):
        M = [[0] * h for _ in range(h)]
        if loop:
            M[0][0] = 1
        for i, j, m in ed:
            M[i][j] = M[j][i] = m
        return M

    fams.append(('T2', 2, mat(2, [(0, 1, 4)])))
    fams.append(('T3', 3, mat(3, [(0, 1, 2), (0, 2, 2), (1, 2, 1)])))
    fams.append(('K4', 4, mat(4, [(0, 1, 1), (0, 2, 1), (0, 3, 1),
                                  (1, 2, 1), (1, 3, 1), (2, 3, 1)])))
    fams.append(('C4d', 4, mat(4, [(0, 2, 1), (0, 3, 2), (1, 2, 2), (1, 3, 1)])))
    fams.append(('L2', 2, mat(2, [(0, 1, 3)], loop=True)))
    fams.append(('L3a', 3, mat(3, [(0, 1, 1), (1, 2, 3)], loop=True)))
    fams.append(('L3b', 3, mat(3, [(0, 1, 1), (0, 2, 1), (1, 2, 2)], loop=True)))
    fams.append(('L4', 4, mat(4, [(0, 1, 1), (1, 2, 1), (1, 3, 1), (2, 3, 2)], loop=True)))
    return fams


def canon_of(h, M):
    best = None
    for perm in itertools.permutations(range(h)):
        b = tuple(M[perm[i]][perm[j]] for i in range(h) for j in range(i, h))
        if best is None or b < best:
            best = b
    return (h, best)


def cores_match(enum, famset):
    return enum == famset


def candidates_match(lines):
    return lines == ['T2 2 2 2 2 leaf -1', 'K4 1 1 1 1 1 1 leaf -1']


# ---------- graph builders ----------
def k24_edges():
    edges = []
    for b in range(2, 6):
        edges += [(0, b), (1, b)]
    return 6, edges


def k4_edges():
    return 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]


def t2_paths(lengths):
    edges = []
    nxt = 2
    for L in lengths:
        prev = 0
        for _ in range(L - 1):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
        edges.append((prev, 1))
    return nxt, edges


def c5_edges():
    return 5, [(i, (i + 1) % 5) for i in range(5)]


def simple_constraint_ok(core_name, lengths):
    par_map = {
        'T2': [0, 0, 0, 0],
        'T3': [0, 0, 1, 1, 2],
        'C4d': [0, 1, 1, 2, 2, 3],
        'K4': [0, 1, 2, 3, 4, 5],
        'L2': [-1, 0, 0, 0],
        'L3a': [-1, 0, 1, 1, 1],
        'L3b': [-1, 0, 1, 2, 2],
        'L4': [-1, 0, 1, 2, 3, 3],
    }
    par = par_map[core_name]
    for i in range(len(lengths)):
        if par[i] >= 0 and lengths[i] == 1:
            for j in range(i + 1, len(lengths)):
                if par[j] == par[i] and lengths[j] == 1:
                    return False
    return True


# ---------- compile and run the exact census without leaving binaries ----------
def compile_census(tmpdir):
    src = os.path.join(REPO, 'verify', 'census35.cpp')
    binp = os.path.join(tmpdir, 'census35')
    cxx = os.environ.get('CXX')
    if not cxx:
        for cand in ('c++', 'g++', 'clang++'):
            found = shutil.which(cand)
            if found:
                cxx = found
                break
    assert cxx, 'no C++ compiler found'
    res = subprocess.run([cxx, '-O3', '-std=c++17', src, '-o', binp],
                         capture_output=True, text=True, timeout=120)
    assert res.returncode == 0, res.stderr
    return binp


def run_census():
    with tempfile.TemporaryDirectory(prefix='hk_tricyclic_') as td:
        binp = compile_census(td)
        candpath = os.path.join(td, 'census35_cands.log')
        res = subprocess.run([binp, candpath], cwd=td, capture_output=True,
                             text=True, timeout=170)
        assert res.returncode == 0, res.stderr
        out = res.stdout
        candlines = [l.strip() for l in open(candpath) if l.strip()]
    return out, candlines


# ---------- red-beam calibration helpers ----------
def diam_poly_check(lo):
    """Original verifier checks 2D^2 - 16D - 11 > 0 for D >= 9."""
    return all(2 * D * D - 16 * D - 11 > 0 for D in range(lo, 30))


def main():
    print('== EXACT VERIFIER: Hayat-Khan tricyclic three-distance-eigenvalue theorem ==')

    # 1. Symbolic Rayleigh identities for path P_m
    m, i, j = sp.symbols('m i j', integer=True, positive=True)
    w = lambda k: 2 * k - (m - 1)
    S1 = sp.summation(w(j) ** 2, (j, 0, m - 1))
    S2 = sp.summation(sp.summation(2 * (j - i) * w(i) * w(j), (i, 0, j - 1)),
                      (j, 0, m - 1))
    assert sp.simplify(3 * S1 - m * (m ** 2 - 1)) == 0
    assert sp.simplify(15 * S2 + m * (m ** 2 - 1) * (m ** 2 + 1)) == 0
    assert sp.simplify(S2 + sp.Rational(1, 5) * (m ** 2 + 1) * S1) == 0
    print('PASS [algebra] Rayleigh quotient of P_m with w_j=2j-(m-1) is exactly -(m^2+1)/5')

    # 2. K identity
    mu, nu, n = sp.symbols('mu nu n')
    K1 = n + 2 * (mu + nu) + 2 * mu * nu
    K2 = n + 2 * (mu + 1) * (nu + 1) - 2
    assert sp.simplify(K1 - K2) == 0
    print('PASS [algebra] K = n+2s+2p = n-2+2(mu+1)(nu+1)')

    # 3. Exact integer inequalities fixing the finite bounds
    assert all(D * D - 8 * D + 2 > 0 for D in range(8, 30))
    assert all(2 * D * D - 16 * D - 11 > 0 for D in range(9, 30))
    assert all(4 * D * D - 12 * D - 17 > 0 for D in range(5, 30))
    print('PASS [algebra] exact diameter bounds: D<=7 (mu<0), D<=8 (0<=mu<1), D<=4 (mu>=1)')

    # 4. Core multigraph enumeration completeness
    enum = core_canonical_enumerate()
    fams = expected_core_matrices()
    famset = {canon_of(h, M) for _, h, M in fams}
    assert len(fams) == 8 and len(famset) == 8
    assert cores_match(enum, famset)
    print('PASS [structure] brute force gives exactly the 8 core multigraphs (4 loopless + 4 looped)')

    # 5. Exact positive controls K_{2,4} and K_4
    n, ed = k24_edges()
    assert is_tricyclic(n, ed)
    D24 = dist_matrix(n, ed)
    deg24, cp24 = distinct_eig_count(D24)
    assert deg24 == 3 and cp24 == (sp.symbols('x') + 2) ** 4 * (sp.symbols('x') ** 2 - 8 * sp.symbols('x') + 4)
    assert not rejects_as_ge4_mod(D24)
    print('PASS [positive control] K_{2,4}: tricyclic (n=6,m=8), charpoly=(x+2)^4(x^2-8x+4), exactly 3 distinct eigenvalues; passes mod-p rank<=3')

    n4, e4 = k4_edges()
    assert is_tricyclic(n4, e4)
    D4 = dist_matrix(n4, e4)
    deg4, cp4 = distinct_eig_count(D4)
    assert deg4 == 2 and cp4 == (sp.symbols('x') - 3) * (sp.symbols('x') + 1) ** 3
    assert not rejects_as_ge4_mod(D4)
    print('PASS [positive control] K_4: tricyclic (n=4,m=6), exactly 2 distinct eigenvalues; passes mod-p rank<=3')

    # 6. Planted errors / hypothesis drops
    n7, ed7 = t2_paths([2, 2, 2, 3])
    assert is_tricyclic(n7, ed7)
    D7 = dist_matrix(n7, ed7)
    deg7, _ = distinct_eig_count(D7)
    assert deg7 == 6 > 3 and rejects_as_ge4_mod(D7)
    print('PASS [planted error] T2(2,2,2,3) is tricyclic D<=8,n<=35 but has 6 distinct eig and is rejected by mod-p rank-4')

    n5, ed5 = c5_edges()
    deg5, _ = distinct_eig_count(dist_matrix(n5, ed5))
    assert deg5 == 3 and (not is_tricyclic(n5, ed5))
    print('PASS [hypothesis drop] C5 has 3 distinct eig but is NOT tricyclic (m=5,n=5), so tricyclic test rejects it')

    assert not simple_constraint_ok('T3', (1, 1, 2, 2, 1))
    assert simple_constraint_ok('T2', (2, 2, 2, 2))
    print('PASS [planted error] T3(1,1,2,2,1) has two length-1 parallel edges (not simple); validator rejects it')

    ed_extra = ed + [(2, 3)]
    assert is_simple(6, ed_extra) and is_connected(6, ed_extra) and len(ed_extra) == 6 + 3
    D_ex = dist_matrix(6, ed_extra)
    deg_ex, _ = distinct_eig_count(D_ex)
    assert deg_ex >= 4 and rejects_as_ge4_mod(D_ex)
    print('PASS [planted error] K_{2,4}+one internal edge has >=4 distinct eig and is rejected by mod-p rank-4')

    # 7. Six Red-Beam planted-error calibration checks (each mutation must be caught)
    # M1: omit K_{2,4} candidate from the expected survivor list
    real_cands = ['T2 2 2 2 2 leaf -1', 'K4 1 1 1 1 1 1 leaf -1']
    assert candidates_match(real_cands)
    m1 = [real_cands[1]]
    assert not candidates_match(m1)
    print('PASS [red-beam M1] omit_K24_candidate -> CAUGHT by candidate-list equality check')

    # M2: drop T2 from the expected 8-core list
    m2 = famset - {canon_of(2, [[0, 4], [4, 0]])}
    assert not cores_match(enum, m2)
    print('PASS [red-beam M2] drop_T2_core -> CAUGHT by brute-force core enumeration')

    # M3: corrupt the rank-4 Krylov rejection threshold from 4 to 5
    assert max_rank4_mod(D7) == 4
    detects_ok = max_rank4_mod(D7) >= 4
    detects_mut = max_rank4_mod(D7) >= 5
    assert detects_ok and not detects_mut
    print('PASS [red-beam M3] corrupt_Krylov_rank_threshold(4->5) -> CAUGHT: T2(2,2,2,3) escapes mutated detector')

    # M4: flip the sign of 2s in K = n + 2s + 2p
    def K_val(noff, s, p, s_sign):
        return noff + s_sign * 2 * s + 2 * p
    assert K_val(10, 3, 2, 1) == 20 == 10 - 2 + 2 * (1 + 1) * (2 + 1)
    assert K_val(10, 3, 2, -1) != 20
    print('PASS [red-beam M4] corrupt_K_sign(+2s -> -2s) -> CAUGHT by K identity check')

    # M5: falsely tighten the D<=8 polynomial check from D>=9 to D>=8
    assert diam_poly_check(9)
    assert not diam_poly_check(8)
    print('PASS [red-beam M5] corrupt_diameter_bound_D8(D>=9 -> D>=8) -> CAUGHT at D=8')

    # M6: corrupt the tricyclic definition m = n + 2 into m = n
    assert not is_tricyclic_with_offset(5, c5_edges()[1], 2)
    assert is_tricyclic_with_offset(5, c5_edges()[1], 0)
    print('PASS [red-beam M6] corrupt_tricyclic_def(m=n+2 -> m=n) -> CAUGHT: C5 would be misclassified')

    # 8. Reproduce exact exhaustive census (fresh compilation in a temp dir)
    out, candlines = run_census()
    mtotal = re.search(
        r'TOTAL tuples (\d+) cheap (\d+) DMok (\d+) tested_nl (\d+) tested_leaf (\d+) cand_nl (\d+) cand_leaf (\d+)',
        out)
    assert mtotal, out
    tuples, cheap, dmok, tnl, tleaf, cnl, cleaf = map(int, mtotal.groups())
    assert tuples == 7476294, tuples
    assert (tnl, tleaf, cnl, cleaf) == (257027, 3780770, 2, 0), (tnl, tleaf, cnl, cleaf)
    assert tnl + tleaf == 4037797
    assert candlines == ['T2 2 2 2 2 leaf -1', 'K4 1 1 1 1 1 1 leaf -1'], candlines
    print(f'PASS [census] {tuples:,} raw tuples; {cheap:,} pass cheap pruning; {dmok:,} pass D<=8; '
          f'{tnl:,} no-leaf + {tleaf:,} leaf = {tnl + tleaf:,} structural graphs screened; candidates={candlines}')

    # 9. Exact candidate spectra
    for line, exp_deg, is_k24 in [(candlines[0], 3, True), (candlines[1], 2, False)]:
        parts = line.split()
        fam = parts[0]
        L = list(map(int, parts[1:1 + (4 if fam == 'T2' else 6)]))
        if fam == 'T2':
            nn, edd = t2_paths(L)
        elif fam == 'K4':
            nn, edd = k4_edges()
        else:
            raise AssertionError(fam)
        assert is_tricyclic(nn, edd)
        dd, cp = distinct_eig_count(dist_matrix(nn, edd))
        assert dd == exp_deg
        assert (fam == 'T2') == is_k24
        if is_k24:
            assert cp == (sp.symbols('x') + 2) ** 4 * (sp.symbols('x') ** 2 - 8 * sp.symbols('x') + 4)
        else:
            assert cp == (sp.symbols('x') - 3) * (sp.symbols('x') + 1) ** 3
    print('PASS [candidates] exact survivors are K_{2,4} (3 distinct eig) and K_4 (2 distinct eig); '
          'hence K_{2,4} is the unique connected tricyclic graph with exactly three distinct distance eigenvalues')

    print('ALL EXACT VERIFICATION TESTS PASSED.')


if __name__ == '__main__':
    main()
