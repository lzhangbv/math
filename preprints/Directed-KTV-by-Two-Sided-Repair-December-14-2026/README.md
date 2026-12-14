# [Resolving the directed Kannan–Tetali–Vempala conjecture by two-sided repair](paper.pdf)

December 14, 2026 edition · Revision 1 · Probabilistic combinatorics and Markov chains · Preprint

Theorem 1.1 treats the switch and triple-switch chain on loopless simple
directed graphs with prescribed feasible in- and outdegrees. Opposite arcs
are allowed. Each rejected proposal counts as a step. With $N$ realizations
on $n$ vertices and $N>1$, the chain is irreducible and

$$
\operatorname{gap}(J)\ge\frac{1}{40000n^9},
\qquad t_{\mathrm{mix}}(1/4)\le 40000n^{11}.
$$

Corollary 1.2 treats the lazy swap chain on $K_{a,b}$, with $n=\max(a,b)$,
and the lazy four-vertex switch chain on $K_n$. Theorem 2.1 gives the
underlying comparison, including bipartite hosts with a forbidden matching.

This is an unsigned research draft. Independent checks of the argument
and its correspondence with the formal statements are welcome.

## Lean formalization

[Rev1.lean](../../lean/DirectedKTV/Rev1.lean) gives the three mixing results.
[VBTransfer.lean](../../lean/DirectedKTV/VBTransfer.lean) states the
comparison on rectangular tables with a forbidden matching.
[VerifyDirectedKTV.lean](../../lean/VerifyDirectedKTV.lean) expresses the
bounds using finite sums. See the [formalization catalogue](../../lean/formalization.yaml)
and the [build and audit instructions](../../lean/DirectedKTV/README.md#build-and-audit).

## Manuscript files

The [LaTeX source](build/main.tex) contains the TikZ figure and bibliography.
To rebuild the [PDF](paper.pdf) with pdfLaTeX and latexmk, run these commands
from this directory.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{DirectedKTV20261214,
  title = {{Resolving the directed Kannan--Tetali--Vempala conjecture by two-sided repair}},
  howpublished = {Preprint},
  year = {2026},
  note = {December 14, 2026 edition, Revision 1}
}
```
