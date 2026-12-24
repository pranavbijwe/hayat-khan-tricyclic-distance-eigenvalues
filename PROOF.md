# Proof: The Unique Tricyclic Graph with Three Distance Eigenvalues

## Theorem

Let $\Gamma$ be a finite simple connected tricyclic graph, so $n = \lvert V(\Gamma) \rvert \ge 4$ and $m = \lvert E(\Gamma) \rvert = n + 2$. Then the distance matrix $D(\Gamma)$ has exactly three distinct real eigenvalues if and only if

```math
\Gamma \cong K_{2,4} \qquad (n = 6,\ m = 8).
```

This settles Problem 5.1 of S. Hayat and M. u. I. Khan, *Graphs with three distinct distance eigenvalues: two classifications and an infinite family*, `arXiv:2612.32925v1`.

The graph $K_{2,4}$ has distance characteristic polynomial $(x+2)^4(x^2-8x+4)$ and distance spectrum $\{-2,\ 4 - 2\sqrt{3},\ 4 + 2\sqrt{3}\}$, so it indeed has exactly three distinct distance eigenvalues. The only other tricyclic candidate arising in the finite census is $K_4$ ($n = 4$, $m = 6$), whose distance characteristic polynomial is $(x-3)(x+1)^3$ and which has only two distinct distance eigenvalues $3$ and $-1$.

---

## 1. Structural reduction to eight core multigraphs

Assume that $\Gamma$ is connected, simple, tricyclic, and has exactly three distinct distance eigenvalues. Write its distance eigenvalues as $\rho > \mu > \nu$. We use the following lemmas proved in Hayat–Khan (`arXiv:2612.32925v1`):

- **Lemma 2.1 (`lem:perron`):** with $s = \mu + \nu$ and $p = \mu\nu$, the matrix $Q := D^2 - sD + pI$ satisfies $Q = \alpha\alpha^\top$ for a positive Perron vector $\alpha$ with $D\alpha = \rho\alpha$.
- **Lemma 2.2 (`lem:bounds`):** $\mu \ge 1 - \sqrt{3}$ and $\nu \le -\mathrm{diam}\Gamma \le -2$ (and $-1$ is not a distance eigenvalue).
- **Corollary 3.3 (`cor:oneleaf`):** a non-star connected graph with three distance eigenvalues has at most one leaf. Every tricyclic graph satisfies $m = n + 2 \ne n - 1$, so $\Gamma$ is not a star and has at most one leaf.
- **Lemma 3.4 (`lem:supportdeg`):** if a leaf $v$ has support $w$ and $n \ge 4$, then $\deg_\Gamma(w) \ge 3$.
- **Lemma 3.6 (`lem:attached`):** if $\Gamma$ contains a cycle $C$ such that every vertex of $C$ except one has degree $2$ in $\Gamma$, then $\Gamma = C$. This is impossible here because $\Gamma$ is tricyclic.

Let $v$ be the possible leaf, and set $M = \Gamma$ if there is no leaf and $M = \Gamma - v$ otherwise. Removing $v$ removes one vertex and one edge, so $M$ is connected and tricyclic, with $\lvert E(M) \rvert = \lvert V(M) \rvert + 2$ and cyclomatic number $3$.

If there is no leaf then $\Gamma = M$ and $\min\deg(M) \ge 2$ because a connected graph with minimum degree $1$ has a leaf. If there is a leaf then by Lemma 3.4 its support $w$ satisfies $\deg_\Gamma(w) \ge 3$, so $\deg_M(w) = \deg_\Gamma(w) - 1 \ge 2$; all other vertices of $M$ have degree at least $2$ as well. Hence in every case

```math
\min_{x \in V(M)} \deg_M(x) \ge 2,
\qquad
\sum_{x \in V(M)} \bigl(\deg_M(x) - 2\bigr) = 2\lvert E(M) \rvert - 2\lvert V(M) \rvert = 4.
```

Suppress all degree $2$ vertices of $M$ to obtain a connected multigraph $H$ (loops allowed, parallel edges allowed) whose vertices are the branch vertices of $M$. Then $\min\deg(H) \ge 3$ and

```math
\sum_{x \in V(H)} \bigl(\deg_H(x) - 2\bigr) = 4.
```

Since each term is at least $1$, the number $h = \lvert V(H) \rvert$ of branch vertices satisfies $h \le 4$. Also each loop contributes $2$ to the degree of its vertex. By Lemma 3.6, a loop of $H$ corresponds to a cycle of $M$ attached at one branch vertex and is an attached cycle of $\Gamma$; hence $H$ has at most one loop. If $H$ has a loop, the possible leaf of $\Gamma$ must be attached to an internal degree $2$ vertex of that loop, because otherwise the loop would yield an attached cycle in $\Gamma$; and if $\Gamma$ has no leaf, $H$ has no loop. Finally, because $\Gamma$ is simple, at most one edge of length $1$ may occur in any parallel class.

All connected multigraphs $H$ with $\min\deg(H) \ge 3$, at most one loop, and $\sum_{x}(\deg_H(x) - 2) = 4$, for $h \le 4$, are exactly the following eight cores. The exhaustive enumeration is performed by brute force over symmetric nonnegative integer adjacency matrices (loops counted twice in the degree) in `verify/exact_verify.py`.

Loopless cores:

- `T2`: $h = 2$, four parallel edges between the two branch vertices.
- `T3`: $h = 3$, multiplicities $(2,2,1)$ on the pairs $(01,02,12)$.
- `C4d`: $h = 4$, a $4$-cycle with opposite pairs doubled; edges $02$ once, $03$ twice, $12$ twice, $13$ once.
- `K4`: $h = 4$, all six pairs once.

Looped cores (the unique loop is at branch vertex $0$):

- `L2`: $h = 2$, a loop at $0$ and three parallel edges $01$.
- `L3a`: $h = 3$, a loop at $0$, edge $01$, and three parallel edges $12$.
- `L3b`: $h = 3$, a loop at $0$, edges $01$ and $02$, and two parallel edges $12$.
- `L4`: $h = 4$, a loop at $0$, edges $01$, $12$, and $13$, with edge $23$ doubled.

Every graph in the structural class is obtained from one of these eight cores by assigning a positive integer length $\ell_e \ge 1$ to each edge (for the loop, its length $g \ge 3$ because it is a cycle of a simple graph), subdividing each edge into a path of $\ell_e$ unit edges, and then attaching the possible leaf to an arbitrary vertex of $M$ for a loopless core or to an internal vertex of the loop for a looped core. Put $S = \sum_e \ell_e$. Since $H$ has $h + 2$ edges (counting a loop as one edge),

```math
\lvert V(M) \rvert = h + \sum_e (\ell_e - 1) = S - 2,
\qquad
\lvert E(M) \rvert = S,
\qquad
n = \lvert V(\Gamma) \rvert = S - 2 + \mathbf{1}_{\mathrm{leaf}}.
```

---

## 2. The length–diameter bound $n \le 4D + 3$

Regard $M$ as a metric graph whose unit edges have length $1$. Then $M$ is connected, has no leaves (its minimum degree is at least $2$), has cyclomatic number $3$, and has total length $\lvert E(M) \rvert$. By the length–diameter theorem for metric graphs, Ahn–Cabello–Cheong–Garijo–Moon, `arXiv:2608.08716`, Theorem 2,

```math
\mathrm{len}(G) \le \left(\mathrm{cyc}(G) + \max\left\{1, \frac{\ell(G)}{2}\right\}\right) \cdot \mathrm{diam}_{\mathrm{metric}}(G),
```

where $\ell(G)$ is the number of leaves. Applied to $M$ with $\mathrm{cyc}(M) = 3$ and $\ell(M) = 0$, this gives

```math
\lvert E(M) \rvert \le (3 + 1)\,\mathrm{diam}_{\mathrm{metric}}(M) = 4\,\mathrm{diam}_{\mathrm{metric}}(M).
```

Let $D = \mathrm{diam}(\Gamma)$ be the graph diameter on vertices. The leaf of $\Gamma$ lies on no shortest path between vertices of $M$, so $M$ is an isometric subgraph of $\Gamma$ on its vertices. Any two points $x, y$ of the unit metric graph $M$ can be moved to nearest vertices of $M$ at distance at most $1/2$ each; those vertices lie in $M$, and their distance in $M$ (hence in $\Gamma$) is at most $D$. Hence

```math
\mathrm{diam}_{\mathrm{metric}}(M) \le D + \frac{1}{2} + \frac{1}{2} = D + 1.
```

Since $\lvert E(M) \rvert = S$ and $n \le S - 1$ (with equality in the leaf case), we obtain

```math
n \le \lvert E(M) \rvert - 1 \le 4(D + 1) - 1 = 4D + 3.
```

Thus every tricyclic graph in the structural class satisfies the bound $n \le 4D + 3$.

---

## 3. The rank-one identity and the integer $K$

Let $\rho > \mu > \nu$ be the three distinct distance eigenvalues of $\Gamma$, and put $s = \mu + \nu$ and $p = \mu\nu$. By Lemma 2.1, there is a positive Perron vector $\alpha$ with $D\alpha = \rho\alpha$ and

```math
Q := D^2 - sD + pI = \alpha\alpha^\top,
```

which has rank $1$. For two distinct vertices $x, y$, set $h = e_x - e_y$ and $L(x,y) = \sum_{z \in V(\Gamma)} \bigl(d(x,z) - d(y,z)\bigr)^2$. Since $h^\top D h = -2d(x,y)$ and $h^\top h = 2$,

```math
(\alpha_x - \alpha_y)^2 = h^\top Q h = L(x,y) + 2s\,d(x,y) + 2p.
```

If $xy$ is an edge, then for every vertex $z$ the distances $d(x,z)$ and $d(y,z)$ differ by at most $1$, so $d(x,z) - d(y,z) \in \{-1, 0, 1\}$. Hence $L(x,y) = n - e_{xy}$, where $e_{xy} = \lvert \{z : d(x,z) = d(y,z)\} \rvert$. Therefore, for every edge $xy$,

```math
(\alpha_x - \alpha_y)^2 = K - e_{xy},
\qquad
K := n + 2s + 2p = n - 2 + 2(\mu + 1)(\nu + 1),
```

and in particular $K \ge e_{xy} \ge 0$ for every edge $xy$.

We now use the classification of connected graphs with three distinct distance eigenvalues due to J. H. Koolen, S. Hayat, and Q. Iqbal, *Linear Algebra Appl.* 505 (2016), 97–108 (`arXiv:1512.04160`), Proposition 4.2, together with its Corrigendum in *Linear Algebra Appl.* 506 (2016), 628–629. Every such graph falls in one of these four classes:

1. complete bipartite;
2. regular complete multipartite;
3. $n$ odd, $m_\mu = m_\nu = (n-1)/2 \ge 2$, and $\rho = c(n-1)/2$ for an integer $c \ge 3$;
4. $\rho, \mu, \nu$ are integers, $\mu \ge 0$, and $\nu \le -3$.

### 3.1 Complete bipartite and regular complete multipartite graphs

If $\Gamma = K_{a,b}$ is complete bipartite, then it is tricyclic exactly when

```math
ab = a + b + 2 \iff (a - 1)(b - 1) = 3.
```

The positive integer solutions are $\{a,b\} = \{2,4\}$, so $\Gamma \cong K_{2,4}$.

If $\Gamma = K_{a,\dots,a}$ is a regular complete multipartite graph with $k \ge 2$ parts of size $a \ge 1$, then $n = ka$ and $m = k(k-1)a^2/2$. Being tricyclic means $m = n + 2$, equivalently

```math
k\bigl((k-1)a^2 - 2a\bigr) = 4.
```

The only positive integer solution is $(k,a) = (4,1)$, namely $K_4$, which has only two distinct distance eigenvalues. Indeed, if $a \ge 3$ then $(k-1)a^2 - 2a \ge a^2 - 2a \ge 3$, so the left side is at least $6$; if $a = 2$ then the left side is $k(4k-8)$, which is $0$ for $k = 2$ and at least $12$ for $k \ge 3$; hence $a = 1$, and then $k(k-3) = 4$, i.e. $(k-4)(k+1) = 0$, so $k = 4$.

For completeness, we record why a non-regular complete $s$-partite graph with $s \ge 3$ cannot be in the class. Let its part sizes be $a_1, \dots, a_s$ and let $E_r$ be the all-ones matrix on part $r$ (zero elsewhere). Then $D + 2I = J + \sum_{r=1}^s E_r$. On the subspace of vectors summing to zero on every part, $D + 2I = 0$, giving the distance eigenvalue $-2$. On the $s$-dimensional span of the part-indicator vectors, the positive eigenvalues $\lambda$ of $D + 2I$ satisfy

```math
P(\lambda) = \prod_{r=1}^s (\lambda - a_r) - \sum_{r=1}^s a_r \prod_{q \ne r} (\lambda - a_q) = 0.
```

Group the distinct part sizes as $b_1 < \dots < b_t$ with multiplicities $m_1, \dots, m_t$. Then $P(\lambda) = \prod_{q}(\lambda - b_q)^{m_q-1} Q(\lambda)$ with

```math
Q(\lambda) = \prod_{q=1}^t (\lambda - b_q) - \sum_{q=1}^t m_q b_q \prod_{r \ne q} (\lambda - b_r).
```

For each $q$, $Q(b_q) = -m_q b_q \prod_{r \ne q}(b_q - b_r) \ne 0$, and these signs alternate, so $Q$ has $t$ distinct positive roots (one in every interval $(b_q, b_{q+1})$, and one above $b_t$). If $t \ge 3$ these already give three distinct positive eigenvalues; if $t = 2$ and $s \ge 3$, some $m_q \ge 2$, so $\lambda = b_q$ is a further positive root of $P$ distinct from the two roots of $Q$. Since the graph is non-regular, some part has size at least $2$, so $n > s$ and $0$ is an eigenvalue of $D + 2I$ (giving the distance eigenvalue $-2$). Thus there are at least four distinct distance eigenvalues. This proves in two lines that only regular complete multipartite graphs (already handled) can occur in class (ii).

### 3.2 Classes (iii) and (iv): integrality and the sign of $K$

In both remaining classes the Perron eigenvalue $\rho$ is an integer: in class (iii), $\rho = c(n-1)/2$ with $c \in \mathbb{Z}$ and $n$ odd; in class (iv), all three eigenvalues are integers. The distance matrix $D$ is a symmetric integer matrix, so its minimal polynomial over $\mathbb{Q}$ is monic with integer coefficients. Consequently the quadratic factor $(x-\mu)(x-\nu) = x^2 - sx + p$ has integer coefficients, i.e. $s, p \in \mathbb{Z}$, and $K = n + 2s + 2p \in \mathbb{Z}$.

Because $\rho$ is an integer and a simple eigenvalue of $D$, the kernel $\ker(D - \rho I) \subset \mathbb{Q}^n$ is one-dimensional and contains the positive real Perron vector $\alpha$. Hence it contains a positive integer vector $m$; dividing by the gcd of its entries, we may choose $m$ primitive with positive integer entries and $Dm = \rho m$. Thus $\alpha = c_0 m$ for some real $c_0 > 0$, and

```math
Q = \alpha\alpha^\top = c_0^2 m m^\top.
```

Since $Q$ is an integer matrix, every entry $c_0^2 m_x m_y$ is an integer. Write $c_0^2 = a/b$ in lowest terms. Then $b$ divides every $m_x^2$; because $\gcd(m_x) = 1$, we have $\gcd(m_x^2) = 1$, so $b = 1$. Therefore $q := c_0^2$ is a positive integer and $Q = q m m^\top$. For every edge $xy$,

```math
q(m_x - m_y)^2 = K - e_{xy} \ge 0,
```

so indeed $K \ge 0$. We will use only this non-negativity.

---

## 4. Diameter and order bounds

### 4.1 Lower bound for $\lvert \nu \rvert$ from an isometric path

Let $D = \mathrm{diam}(\Gamma)$, and let $v_0, v_1, \dots, v_D$ be a shortest path of length $D$. The induced distance matrix on these vertices is exactly the distance matrix $D(P_{D+1})$ of the path $P_{D+1}$. By Cauchy interlacing for symmetric matrices,

```math
\nu \le \lambda_{\min}\bigl(D(P_{D+1})\bigr).
```

For the path $P_m$ on vertices $0, 1, \dots, m-1$, take the integer vector $w_j = 2j - (m-1)$. Direct summation gives

```math
\sum_{j=0}^{m-1} w_j^2 = \frac{m(m^2-1)}{3},
\qquad
\sum_{i,j=0}^{m-1} \lvert i-j \rvert\, w_i w_j = -\frac{m(m^2-1)(m^2+1)}{15}.
```

Indeed, the second sum is twice the ordered sum over $0 \le i < j \le m-1$, and evaluating the inner polynomial sum gives the closed form; both identities are verified symbolically over $\mathbb{Q}$ in `verify/exact_verify.py` and proved for all $m$ in `lean/HayatKhanTricyclic.lean`. Hence the Rayleigh quotient is exactly

```math
\frac{w^\top D(P_m) w}{w^\top w} = -\frac{m^2+1}{5},
```

so $\lambda_{\min}(P_m) \le -(m^2+1)/5$. Taking $m = D + 1$ yields

```math
\lvert \nu \rvert \ge \frac{D^2 + 2D + 2}{5}.
```

### 4.2 Case $\mu \ge 0$

Write $c = \lvert \nu \rvert = -\nu > 0$. Then $s = \mu - c$ and $p = -\mu c$, so

```math
K = n + 2(\mu - c) - 2\mu c = n - 2c - 2\mu(c - 1).
```

Since $K \ge 0$:

- if $0 \le \mu < 1$, then $\mu(c-1) \ge 0$ and hence $n \ge 2c = 2\lvert \nu \rvert$;
- if $\mu \ge 1$, then $\mu(c-1) \ge c - 1$ and hence $n \ge 2c + 2(c-1) = 4c - 2 = 4\lvert \nu \rvert - 2$.

Combining with $\lvert \nu \rvert \ge (D^2+2D+2)/5$ and $n \le 4D+3$:

- If $0 \le \mu < 1$,

```math
\frac{2(D^2+2D+2)}{5} \le n \le 4D+3,
```

which is equivalent to $2D^2 - 16D - 11 \le 0$. For $D \ge 9$, writing $2D^2 - 16D - 11 = 2D(D-9) + 2D - 11 \ge 0 + 7 > 0$, a contradiction. Hence $D \le 8$ and $n \le 4D+3 \le 35$.

- If $\mu \ge 1$,

```math
\frac{4(D^2+2D+2)}{5} - 2 \le n \le 4D+3,
```

which gives $4D^2 - 12D - 17 \le 0$. For $D \ge 5$, writing $4D^2 - 12D - 17 = 4D(D-5) + 8D - 17 \ge 0 + 23 > 0$, a contradiction. Hence $D \le 4$ (and in fact $n \le 19$).

Thus in every case with $\mu \ge 0$ we have $D \le 8$ and $n \le 35$.

### 4.3 Case $\mu < 0$

Class (iv) requires $\mu \ge 0$, so $\Gamma$ lies in class (iii). Hence $n$ is odd, $m_\mu = m_\nu = (n-1)/2 \ge 2$, and $\rho = c(n-1)/2$ for an integer $c \ge 3$. Since the trace of $D$ is $0$,

```math
0 = \rho + m_\mu \mu + m_\nu \nu = \frac{c(n-1)}{2} + \frac{n-1}{2}(\mu + \nu),
```

so $s = \mu + \nu = -c$. As $\mu < 0$, we have $c = \lvert \mu \rvert + \lvert \nu \rvert \ge \lvert \nu \rvert$.

The spectral radius of the nonnegative matrix $D$ is at most its maximum row sum, so

```math
\rho \le \max_{x \in V(\Gamma)} \sum_{y \in V(\Gamma)} d(x,y) \le (n-1)D.
```

Since $\rho = c(n-1)/2$, this gives $c \le 2D$. Combining with $\lvert \nu \rvert \le c \le 2D$ and the path bound,

```math
\frac{D^2 + 2D + 2}{5} \le \lvert \nu \rvert \le 2D,
```

so $D^2 - 8D + 2 \le 0$. For $D \ge 8$, we have $D^2 - 8D + 2 = D(D-8) + 2 \ge 2 > 0$, contradiction. Hence $D \le 7$ and $n \le 4D+3 \le 31$.

### 4.4 Conclusion of the reduction

Every connected tricyclic graph with three distinct distance eigenvalues that is neither complete bipartite nor regular complete multipartite satisfies

```math
D = \mathrm{diam}(\Gamma) \le 8,
\qquad
n = \lvert V(\Gamma) \rvert \le 35.
```

The complete bipartite case gives only $K_{2,4}$, and the regular complete multipartite case gives only $K_4$ (two eigenvalues, excluded). It remains to screen all structural graphs from the eight cores with $D \le 8$ and $n \le 35$.

---

## 5. The exact finite census

The program `verify/census35.cpp` enumerates all structural graphs from Section 1 satisfying $D \le 8$ and $n \le 35$:

- for each of the eight core families, all positive integer length assignments with loop length $g \ge 3$, with $S = \sum_e \ell_e \le 37$ in the no-leaf case ($n = S - 2 \le 35$) and $S \le 36$ in the leaf case ($n = S - 1 \le 35$);
- for each parallel class, at most one edge of length $1$, because $\Gamma$ is simple (two parallel edges of length $1$ would give a double edge between two branch vertices);
- for looped cores, only leaf attachments are considered, at internal vertices of the loop; for loopless cores, both the no-leaf graph and all leaf attachments are considered.

### 5.1 Soundness of the branch-distance pruning

For each edge $e$ of length $\ell$ joining branch vertices $u$ and $v$ (with $u = v$ for the loop), the implementation computes shortest branch-to-branch distances $d_H$ in the weighted core and prunes a length assignment if any branch vertex $w$ satisfies

```math
\ell + d_H(u,w) + d_H(v,w) > 2D_{\max} + 1,
```

where $D_{\max} = 8$. This is sound. Put $a = d_M(u,w)$ and $b = d_M(v,w)$ (these are exactly the computed branch distances). Since $d_M(u,v) \le \ell$ and distances in $M$ satisfy the triangle inequality, $\lvert a - b \rvert \le \ell$. Thus $t_0 := \lfloor(\ell + b - a)/2\rfloor \in \{0, 1, \dots, \ell\}$ is an actual vertex $x$ on the subdivided edge $e$, at distance $t_0$ from $u$ and $\ell - t_0$ from $v$. Any path from $x$ to $w$ must leave $e$ through $u$ or $v$, so its distance to $w$ is

```math
d_M(x,w) = \min\bigl(t_0 + a,\ \ell - t_0 + b\bigr)
         = \left\lfloor \frac{\ell + a + b}{2} \right\rfloor.
```

If $\ell + a + b > 2D_{\max} + 1$, integrality gives $d_M(x,w) \ge D_{\max} + 1$, so $\mathrm{diam}(\Gamma) \ge \mathrm{diam}(M) > D_{\max}$. Therefore a graph with diameter at most $D_{\max}$ can never be pruned. (For $u = v$ the loop edge has $a = b$ and the same formula applies.)

### 5.2 Soundness of the modulo $P$ Krylov rank-4 certificate

For each remaining graph, the program builds the exact integer distance matrix $D = D(\Gamma)$ and tries deterministic vectors $v \in \mathbb{F}_P^n$ (with $P = 10^9 + 7$) until the four vectors $v, Dv, D^2v, D^3v$ are linearly independent over $\mathbb{F}_P$. If this happens, the graph is rejected as having at least four distinct distance eigenvalues.

This rejection is sound. Suppose for contradiction that $D$ has at most three distinct eigenvalues. Since $D$ is symmetric, it is diagonalizable over $\mathbb{R}$, so its minimal polynomial $m_D(x) \in \mathbb{Q}[x]$ has degree at most $3$. Because $D$ is an integer matrix, $m_D$ is monic with integer coefficients: it divides the monic integer characteristic polynomial, and Gauss's lemma makes the quotient integral. Reducing $m_D$ modulo $P$ gives a monic polynomial $\overline{m}_D \in \mathbb{F}_P[x]$ of degree at most $3$ with $\overline{m}_D(D) = 0$ over $\mathbb{F}_P$. Then every vector $v$ satisfies a linear dependence among $v, Dv, D^2v, D^3v$ over $\mathbb{F}_P$, contradicting linear independence. Hence any graph passing the rank-4 rejection has at least four distinct distance eigenvalues. No floating-point arithmetic is used anywhere.

Graphs that are not rejected are recorded as candidates and checked exactly over $\mathbb{Q}$ with SymPy.

### 5.3 Census result

The exact census output is

```text
TOTAL tuples 7476294 cheap 868595 DMok 286405 tested_nl 257027 tested_leaf 3780770 cand_nl 2 cand_leaf 0
```

Thus $7{,}476{,}294$ raw length tuples were enumerated; $868{,}595$ passed the cheap simplicity/branch-distance pruning and $286{,}405$ passed the diameter $D \le 8$ test as core graphs; after expanding all leaf attachments, exactly

```math
4{,}037{,}797 = 257{,}027 + 3{,}780{,}770
```

structural graphs with $D \le 8$ and $n \le 35$ were screened by the exact modulo $P$ rank-4 certificate. There are exactly two non-rejected candidates:

```text
T2 2 2 2 2 leaf -1
K4 1 1 1 1 1 1 leaf -1
```

The first is $K_{2,4}$ and the second is $K_4$. Exact SymPy characteristic polynomials give

```math
\chi_{D(K_{2,4})}(x) = (x+2)^4(x^2 - 8x + 4),
\qquad
\chi_{D(K_4)}(x) = (x-3)(x+1)^3.
```

Therefore $K_{2,4}$ has exactly three distinct distance eigenvalues, $K_4$ has only two, and no tricyclic graph with a leaf survives. This proves that $K_{2,4}$ is the unique connected tricyclic graph with exactly three distinct distance eigenvalues.

---

## 6. Independent checks and Lean formalization

`verify/exact_verify.py` independently verifies with exact arithmetic:

1. the symbolic Rayleigh identities for $P_m$ over $\mathbb{Q}$;
2. the identity $K = n + 2s + 2p = n - 2 + 2(\mu+1)(\nu+1)$;
3. the integer diameter cutoffs ($D \le 7$, $D \le 8$, $D \le 4$);
4. brute-force enumeration of exactly the eight core multigraphs;
5. positive controls $K_{2,4}$ (tricyclic, $3$ distinct eigenvalues) and $K_4$ (tricyclic, $2$ distinct eigenvalues);
6. planted-error and hypothesis-drop controls: $T2(2,2,2,3)$ (tricyclic but six eigenvalues, rejected modulo $P$), $C_5$ (three eigenvalues but not tricyclic), the non-simple duplicate-edge tuple $T3(1,1,2,2,1)$, and $K_{2,4}$ plus one extra internal edge (at least four eigenvalues, rejected modulo $P$);
7. six Red-Beam planted-error calibration checks (omitting the $K_{2,4}$ candidate, dropping the `T2` core, corrupting the Krylov rank threshold from $4$ to $5$, flipping the sign of $2s$ in $K$, tightening the $D \le 8$ cutoff from $D \ge 9$ to $D \ge 8$, and corrupting the tricyclic definition $m = n+2$ to $m = n$);
8. the exact census counts and the exact candidate spectra above.

The file `lean/HayatKhanTricyclic.lean` is a standalone zero-Mathlib Lean 4.37.1 formalization of the algebraic and arithmetic core, with `set_option autoImplicit false`, zero `sorry`, zero custom axioms, zero `native_decide`, and zero warnings. It proves the cleared-denominator Rayleigh identities for all $m:\mathbb{N}$,

```math
3\sum_{j=0}^{m-1}\bigl(2j-(m-1)\bigr)^2 = m(m^2-1),
```

```math
15\sum_{i,j=0}^{m-1}\lvert i-j\rvert\bigl(2i-(m-1)\bigr)\bigl(2j-(m-1)\bigr) = -m(m^2-1)(m^2+1),
```

the identity $K = n + 2(\mu+\nu) + 2\mu\nu = n - 2 + 2(\mu+1)(\nu+1)$ over $\mathbb{Z}$, the three diameter cutoffs for all $D:\mathbb{N}$, the complete bipartite uniqueness $(a-1)(b-1) = 3 \implies \{a,b\} = \{2,4\}$, the regular complete multipartite solution $k((k-1)a^2 - 2a) = 4 \implies (k,a) = (4,1)$, and the exact matrix annihilation identities

```math
(D(K_{2,4}) + 2I)\bigl(D(K_{2,4})^2 - 8D(K_{2,4}) + 4I\bigr) = 0,
\qquad
(D(K_4) - 3I)\bigl(D(K_4) + I\bigr) = 0,
```

together with concrete inhabiting examples.

---

## References

- S. Hayat and M. u. I. Khan, *Graphs with three distinct distance eigenvalues: two classifications and an infinite family*, `arXiv:2612.32925v1`, Problem 5.1, Lemmas 2.1, 2.2, 3.4, 3.6, and Corollary 3.3.
- J. H. Koolen, S. Hayat, and Q. Iqbal, *Linear Algebra Appl.* 505 (2016), 97–108 (`arXiv:1512.04160`), Proposition 4.2, together with its Corrigendum in *Linear Algebra Appl.* 506 (2016), 628–629.
- H.-K. Ahn, S. Cabello, O. Cheong, D. Garijo, and J. Moon, *Diameter and Length of Metric Graphs*, `arXiv:2608.08716`, Theorem 2.
