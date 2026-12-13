# Mathematics manuscript collection

## 001. Harmonic analysis and Diophantine geometry

### [Bourgain’s conjecture for the two-torus via Vojta’s height inequality](preprints/Bourgains-conjecture-for-the-two-torus-under-Vojtas-height-inequality-December-13-2026/paper.pdf)

December 13, 2026 · [Manuscript notes](preprints/Bourgains-conjecture-for-the-two-torus-under-Vojtas-height-inequality-December-13-2026/README.md) · [LaTeX source](preprints/Bourgains-conjecture-for-the-two-torus-under-Vojtas-height-inequality-December-13-2026/build/main.tex) · [Lean](lean/README.md) · [Catalogue](lean/formalization.yaml)

The manuscript addresses the uniform $L^p$ conjecture for Laplace eigenfunctions on the standard flat two-torus. For each $1\le p<\infty$, Theorem A gives

$$
\|F\|_{L^p(\mathbb T^2)}\le C_p\|F\|_{L^2(\mathbb T^2)}
$$

for arbitrary complex Fourier coefficients, with $C_p$ independent of the eigenvalue.

Theorem B covers nondegenerate zero sums on a lattice circle by conditions with two free summands. For tuples of length $m$, each condition allows at most $\binom{2m-6}{m-3}$ values for a fixed pair. The number of conditions is uniform in the circle, with no explicit bound.

The arithmetic argument uses the empty-boundary case of [OpenAI’s Theorem A on Vojta’s height inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L266). The manuscript states this input as Theorem $V_0$.
