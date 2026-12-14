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

## 002. Probabilistic combinatorics and Markov chains

### [Resolving the directed Kannan–Tetali–Vempala conjecture by two-sided repair](preprints/Directed-KTV-by-Two-Sided-Repair-December-14-2026/paper.pdf)

December 14, 2026 · Revision 1 · [Manuscript notes](preprints/Directed-KTV-by-Two-Sided-Repair-December-14-2026/README.md) · [LaTeX source](preprints/Directed-KTV-by-Two-Sided-Repair-December-14-2026/build/main.tex) · [Lean](lean/DirectedKTV/README.md) · [Catalogue](lean/formalization.yaml)

For every feasible directed degree sequence on $n$ vertices, Theorem 1.1 gives
a spectral gap of at least $1/(40000n^9)$ on nonsingleton fibers and
$t_{\mathrm{mix}}(1/4)\le 40000n^{11}$. The chain includes ordinary switches,
triple switches and rejected proposals. Corollary 1.2 gives the same bounds
for the lazy bipartite and simple undirected chains.

Theorem 2.1 compares the uniform variance with the energies of four-cycle
and chordless six-cycle flips. The proof pairs the symmetric difference,
reduces the variance to single-circuit flips and repairs a partial flip and
its companion at adjacent positions. The comparison applies to a complete
simple host or a complete bipartite host with a matching removed.
