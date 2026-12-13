# [Bourgain’s conjecture for the two-torus via Vojta’s height inequality](paper.pdf)

December 13, 2026 edition · Harmonic analysis and Diophantine geometry · Preprint

Using [OpenAI’s proof of Vojta’s height inequality, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L252-L266), we prove Bourgain’s conjecture in full for the standard flat two-torus. For every $1 \le p < \infty$, the estimate $\|F\|_p \le C_p \|F\|_2$ holds for all Laplace eigenfunctions, with a constant independent of the eigenvalue.

Theorem A of this manuscript gives the uniform estimate for arbitrary complex Fourier coefficients. Theorem B gives the arithmetic covering result used in its proof. Theorem $V_0$ records the precise specialization of OpenAI’s result to points of bounded degree with empty boundary.

This preprint relies on the cited proof. Neither that proof nor the argument here has been independently verified as part of this work.

## Lean formalization

[Theorem A](../../lean/Bourgain/Conclusion.lean) and
[Theorem B](../../lean/Bourgain/ArithmeticCover.lean) are formalized in Lean 4.
The [spectral characterization](../../lean/Bourgain/Spectrum.lean) connects
the Fourier formulation with the [classical eigenfunction estimate](../../lean/Bourgain/Eigenfunction.lean),
including the zero eigenvalue.

The manuscript applies Theorem $V_0$. The formal proof uses the
[bounded-degree logarithmic Jacobian estimate](../../lean/Bourgain/VojtaInput.lean)
from the same OpenAI development. See the [formalization catalogue](../../lean/formalization.yaml)
and [build and audit instructions](../../lean/README.md#build-and-audit).

## Manuscript files

The [LaTeX source](build/main.tex) contains the bibliography. To rebuild the [PDF](paper.pdf) with pdfLaTeX and latexmk, run the following commands from this directory.

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex
cp main.pdf ../paper.pdf
```

## Citation

```bibtex
@misc{BourgainTorusVojta20261213,
  title = {{Bourgain's conjecture for the two-torus via Vojta's height inequality}},
  howpublished = {Preprint},
  year = {2026},
  note = {December 13, 2026 edition}
}
```
