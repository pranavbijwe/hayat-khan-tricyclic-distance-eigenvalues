# Hayat–Khan Problem 5.1: Tricyclic Graphs with Three Distance Eigenvalues

**Sole human author:** Pranav Bijwe (2026).

**SOTA:** `COMPLETE_CLOSURE` of Problem 5.1 in S. Hayat and M. u. I. Khan, *Graphs with three distinct distance eigenvalues: two classifications and an infinite family*, `arXiv:2612.32925v1` (December 2026).

## Main theorem

A finite simple connected **tricyclic** graph $\Gamma$ (that is, $m = n + 2$ edges on $n \ge 4$ vertices) has **exactly three distinct distance eigenvalues** if and only if

```math
\Gamma \cong K_{2,4} \qquad (n = 6,\ m = 8).
```

The distance spectrum of $K_{2,4}$ is

```math
\left\{-2,\ 4 - 2\sqrt{3},\ 4 + 2\sqrt{3}\right\},
```

with characteristic polynomial $(x+2)^4(x^2-8x+4)$. The only other graph that survives the exact modulo $P$ rank-4 screen in the finite census is $K_4$ ($n=4$, $m=6$), whose distance characteristic polynomial is $(x-3)(x+1)^3$ and which has only **two** distinct distance eigenvalues.

## Quick replay

From the repository root:

```bash
bash verify/replay.sh
```

The replay compiles `verify/census35.cpp` on the fly into a temporary directory (no precompiled binaries live in this repository), runs the full exact Python verifier (`verify/exact_verify.py`), and checks the Lean 4.37.1 algebraic/arithmetic core (`lean/HayatKhanTricyclic.lean`).

## What is verified, exactly

- **Exact finite census:** `7,476,294` raw length tuples reduce to `4,037,797` structural tricyclic graphs with $D \le 8$ and $n \le 35$ (`257,027` no-leaf graphs plus `3,780,770` leaf attachments). The exact modulo $P$ Krylov rank-4 screen with $P = 10^9+7$ leaves exactly two candidates: `T2 2 2 2 2 leaf -1` ($K_{2,4}$) and `K4 1 1 1 1 1 1 leaf -1` ($K_4$).
- **Exact spectra:** SymPy over the rationals confirms $K_{2,4}$ has exactly `3` distinct distance eigenvalues and $K_4$ has exactly `2`.
- **Structural reduction:** all connected core multigraphs with at most one loop are exhaustively enumerated: exactly `8` cores (`4` loopless and `4` with one loop).
- **Algebraic identities:** the exact Rayleigh quotient $-(m^2+1)/5$ on $P_m$, the rank-one edge identity $K = n + 2s + 2p = n - 2 + 2(\mu+1)(\nu+1)$, and the three integer diameter cutoffs ($D \le 8$, $D \le 4$, $D \le 7$) are checked with exact arithmetic.
- **Positive and negative controls:** $K_{2,4}$ and $K_4$ pass as positive controls; planted-error and hypothesis-drop tests include $T2(2,2,2,3)$ (six eigenvalues), $C_5$ (three eigenvalues but not tricyclic), a duplicate length-1 parallel-edge tuple, $K_{2,4}$ with one added internal edge, and **six Red-Beam planted-error calibration checks**.
- **Lean 4 algebraic/arithmetic core:** `lean/HayatKhanTricyclic.lean` is a standalone zero-Mathlib Lean 4.37.1 file with `set_option autoImplicit false`, `0` `sorry`s, `0` custom axioms, `0` `native_decide`, `0` warnings, and `38` audited theorems.

### Scope of Lean 4 Formalization

- **Formally kernel-checked in Lean 4 (`lean/HayatKhanTricyclic.lean`, zero Mathlib, 38 theorems):** Proves the finite-sum infrastructure (`sumR`, `A_spec`, `B_spec`, `Wx_spec`, `U_spec`, `TabsF_eq_two_UF`), the exact cleared-denominator Rayleigh summation identities for all $m : \mathbb{N}$ (`rayleigh_S1`, `rayleigh_S2`), the rank-one edge identity (`K_identity`), the three integer diameter cutoffs (`cutoff_mu_ge_one`, `cutoff_zero_le_mu_lt_one`, `cutoff_mu_neg`), the complete bipartite and regular complete multipartite tricyclic Diophantine classifications (`complete_bipartite_tricyclic`, `regular_complete_multipartite_tricyclic`), and the exact matrix annihilation certificates `(D24 + 2I)(D24^2 - 8D24 + 4I) = 0` and `(D4 - 3I)(D4 + I) = 0` for the explicit distance matrices `D24` ($K_{2,4}$) and `D4` ($K_4$) (`k24_annihilator`, `k4_annihilator`).
- **Proved in prose / verified computationally outside Lean 4:** General graphs, shortest-path distance matrices, real/algebraic distance eigenvalues, the Rayleigh variational inequality, the spectral classification citations (Koolen–Hayat–Iqbal 2016 and Ahn et al. 2026), the reduction to 8 tricyclic core multigraphs, and the order bound $n \le 35$ are **not** formalized inside Lean 4 and are proved in prose in `PROOF.md`. The exhaustive finite census of `4,037,797` structural tricyclic graphs ($D \le 8, n \le 35$) via exact modulo $P$ Krylov rank-4 screening runs in C++17 (`verify/census35.cpp`), and the exact SymPy rational characteristic-polynomial checks, 8-core multigraph enumeration, and Red-Beam controls run outside Lean 4 in `verify/exact_verify.py`.

## Repository contents

| Path | Description |
|---|---|
| `README.md` | This overview and replay instructions. |
| `PROOF.md` | Complete, self-contained mathematical proof with exact citations. |
| `LICENSE` | MIT License, Copyright (c) 2026 Pranav Bijwe. |
| `verify/census35.cpp` | Clean C++17 source for the exact `4,037,797`-graph census. |
| `verify/exact_verify.py` | Exact Python verifier; compiles the census into a temporary directory. |
| `verify/replay.sh` | One-command replay of the Python verifier and Lean kernel check. |
| `lean/HayatKhanTricyclic.lean` | Standalone Lean 4.37.1 formalization of the algebraic/arithmetic core. |

## Proof status

The full proof is in [`PROOF.md`](PROOF.md). It classifies the possible distance-eigenvalue configurations via Koolen–Hayat–Iqbal (2016), reduces every remaining tricyclic graph to one of eight core multigraph families, bounds the diameter and order by $D \le 8$ and $n \le 35$, and closes the finite space by the exact census above. The independent audit found the argument mathematically airtight (`VERDICT: PASS`, `SOTA: COMPLETE_CLOSURE`).

## AI disclosure

This work was produced with substantial AI assistance and is released with full transparency: **Gemini 4 Neon** served as an independent blind mathematical referee and performed a separate from-scratch verification with a different prime $P = 998244353$ and independent code; **DeepSeek** assisted with packaging, cleanup, and replay verification. All mathematical claims are checked by the exact scripts and Lean kernel certificate included in this repository; the sole human author is Pranav Bijwe.

## References

- S. Hayat and M. u. I. Khan, *Graphs with three distinct distance eigenvalues: two classifications and an infinite family*, `arXiv:2612.32925v1`, Problem 5.1.
- J. H. Koolen, S. Hayat, and Q. Iqbal, *Linear Algebra Appl.* 505 (2016), 97–108 (`arXiv:1512.04160`), Proposition 4.2, together with its Corrigendum in *Linear Algebra Appl.* 506 (2016), 628–629.
- H.-K. Ahn, S. Cabello, O. Cheong, D. Garijo, and J. Moon, *Diameter and Length of Metric Graphs*, `arXiv:2608.08716`, Theorem 2.
