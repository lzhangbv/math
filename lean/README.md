# Uniform Fourier bounds on the standard two-torus

For manuscript 002, see the [directed KTV formalization](DirectedKTV/README.md).

[Manuscript](../preprints/Bourgains-conjecture-for-the-two-torus-under-Vojtas-height-inequality-December-13-2026/paper.pdf) · [Formalization catalogue](formalization.yaml) · [Build and audit](#build-and-audit)

This Lean 4 development proves the arithmetic cover in Theorem B and
the uniform estimate in Theorem A of the accompanying paper. The final
statements take no conjectural hypotheses.

## Statements

[ArithmeticCover.lean](Bourgain/ArithmeticCover.lean) and
[Conclusion.lean](Bourgain/Conclusion.lean) export these theorems in the
namespace `Bourgain`.

```lean
theorem theoremB : TheoremB

theorem theoremA : TheoremA := theoremA_of_theoremB theoremB

theorem bourgain (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℂ,
      lpNorm (series point a) (ENNReal.ofReal p) volume ≤
        C * Real.sqrt (∑ x, ‖a x‖ ^ 2)
```

The torus carries Haar probability measure. The real exponent is finite.
The constant precedes the choice of the circle and the complex coefficients.
[NormForm.lean](Bourgain/NormForm.lean) proves Parseval's identity and the
equivalent estimate with the function's L² norm on the right. Its theorem
`bourgain_integral` spells out the integral using Mathlib's `mFourier`,
the equation for the frequencies and an arbitrary finite injective indexing.
[Spectrum.lean](Bourgain/Spectrum.lean) uses Mathlib alone to define the
classical eigenvalue equation and identify the spectrum. For each integer
n ≥ 0, `Independent.spectrum_iff` proves both directions of the equivalence
between the equation with eigenvalue 4π²n and a finite expansion on the
corresponding lattice circle. The functions and their first and pure
second derivatives along the two coordinate circles are continuous.
[Eigenfunction.lean](Bourgain/Eigenfunction.lean) gives the uniform estimate
for every real eigenvalue, including zero. It takes the differential
equation as input, with no hypothesis on Fourier support.

```lean
theorem bourgain_eigenfunctions (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℝ) (f : C(UnitAddTorus (Fin 2), ℂ)),
      Independent.Eigen f E →
        lpNorm f (ENNReal.ofReal p) volume ≤ C * lpNorm f 2 volume
```

[VerifyBourgain.lean](VerifyBourgain.lean) checks the explicit integral on
the unit square and the classical eigenfunction statement. It also restates
the arithmetic cover using Gaussian multiplicities and absolute heights,
and verifies the required algebraic root witnesses and binomial fiber cap.
The reference for the uniform bound is the two-dimensional case of
[Bourgain, formulas (0.3) and (0.7)](https://arxiv.org/pdf/1107.1129#page=2).

[Cover.lean](Bourgain/Cover.lean) specifies a common list of polynomial
conditions, a leading-coefficient test and a degree cap in Y. Its parameter
r is the number of tail entries, so m = r + 2. The list length is bounded
before choosing the circle, scale or prime sets. The first term of each
sequence has index zero. [Ratio.lean](Bourgain/Ratio.lean) identifies the
lattice prime support and computes the distance by Gaussian valuations.
[AbsoluteHeight.lean](Bourgain/AbsoluteHeight.lean) and
[GaussianField.lean](Bourgain/GaussianField.lean) equate the distance to
the absolute logarithmic height used by the arithmetic estimate.

## Build and audit

Use Git, Python 3, a POSIX shell and elan. The toolchain file specifies Lean
4.34.1. From the repository root, run

```sh
cd lean
sh tools/check.sh
```

[check.sh](tools/check.sh) verifies [SHA256SUMS](SHA256SUMS), then
[fetch_oai.py](tools/fetch_oai.py) retrieves 1,266 Lean files from the
pinned OpenAI revision into `.lake/oai-src/`. It checks each file against
[the module hashes](tools/vojta-modules.json). These sources are covered
by the [OpenAI license](LICENSE-OpenAI.txt). The first build needs network
access for these files, the Lean toolchain, mathlib and its dependencies.
Use a recent Git version with partial clone support.

The script builds `Bourgain`, `VerifyBourgain` and `VojtaBridge`.
[Audit.lean](Audit.lean) checks the project and verification namespaces
for transitive axiom dependencies outside `propext`, `Classical.choice`
and `Quot.sound`. It checks the statement types and follows the proof
of the integral estimate through the selection argument, the arithmetic
cover, the integer Jacobian bound and the valuative criterion.

Two kernel checks follow the audit. Lean's `leanchecker` replays the project
modules against their imports. [KernelValidation.lean](tools/KernelValidation.lean)
traces the proof terms of the selected results, rejects unsafe or partial
dependencies and unexpected axioms, then replays the entire dependency
closure in an empty Lean kernel environment. Both checks use Lean's
kernel. The script exits on a failed step and reports success only after
both replays finish.

To inspect the statements separately after the build, run
`lake env lean Audit.lean`. The two principal entry points are
`Bourgain.bourgain` and `Bourgain.bourgain_eigenfunctions`.

## Arithmetic input

The paper uses the empty-boundary case of Vojta’s height inequality.
The Lean proof uses an intermediate estimate from the proof of that inequality.
The source revision is
[openai/math at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta).
[The manifest](tools/vojta-modules.json) gives the file hashes.
[VojtaInput.lean](Bourgain/VojtaInput.lean) imports the
[Vojta theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean).
The arithmetic proof uses the bounded-degree logarithmic Jacobian estimate
from that development directly. The construction of `verifiedJacobian`
follows the inputs of the upstream
[rational reduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/RationalReduction.lean).
The audit checks the full truncated height inequality separately.
[VojtaBridge.lean](VojtaBridge.lean) records a differential identity.

## Proof of Theorem B

1. [Generic](Bourgain/Generic.lean) turns failure of the cover into an
   ultrafilter on admissible tuples. Every separating projection escapes
   all functions of the pool and the free ratio. Each circle supplies
   only finitely many possible free ratios. [BranchGraph](Bourgain/BranchGraph.lean)
   interpolates on these nodes, using polynomials of degree one in Y.
   The statement permits unrestricted degree in T.
2. [FiberPower](Bourgain/FiberPower.lean) forms independent copies over
   the same pool. [ChartDet](Bourgain/ChartDet.lean) evaluates each
   logarithmic Jacobian determinant as a product of selected derivatives.
   [Replication](Bourgain/Replication.lean) charges the common primes
   once. [RelativeDerivative](Bourgain/RelativeDerivative.lean) and
   [RelativeForms](Bourgain/RelativeForms.lean) obtain sublinear heights
   for the relative logarithmic derivative coefficients.
3. Write B for the field of pool-dependent elements of height O(H) and
   L for the field of elements of height o(H).
   [Separation](Bourgain/Separation.lean) extracts relations after
   rescaling by elements of L. [Radical](Bourgain/Radical.lean) and
   [ClassWeight](Bourgain/ClassWeight.lean) separate multiplicative
   classes by rational weights. [ExtremeBlocks](Bourgain/ExtremeBlocks.lean)
   uses the circle identity and nondegeneracy to exclude distinct extreme
   weights. [RatioRigidity](Bourgain/RatioRigidity.lean) factors every
   normalized tail entry and the free ratio as a product from B and L.
4. [DisjointFields](Bourgain/DisjointFields.lean) proves disjointness over
   the intersection. [LowRoots](Bourgain/LowRoots.lean) controls algebraic
   roots of small height polynomials. Together with the lower height bound
   these facts give a [derivation](Bourgain/HighTail.lean) preserving B and
   killing L whose logarithmic derivatives separate two tail entries.
5. Let U and V be the sums of the normalized tail entries and of their
   inverses. Their derivative orbits span finite-dimensional spaces over
   the field of functions of the pool and free ratio. The circle identity
   puts every derivative of UV in that field.
   [JetProduct](Bourgain/JetProduct.lean) proves algebraicity of DU/U.
   For each valuation trivial on the base field, take the earliest
   derivatives of U and V of maximal valuation norm. Their product gives
   the unique maximal term in the corresponding Leibniz sum. The valuative
   criterion for integrality then applies. [JetSpan](Bourgain/JetSpan.lean)
   verifies the hypotheses. [LabelProjection](Bourgain/LabelProjection.lean)
   makes this same separating projection transcendental, a contradiction.

## From Theorem B to Theorem A

| Files | Checked results |
| --- | --- |
| [Fourier](Bourgain/Fourier.lean), [Fourth](Bourgain/Fourth.lean), [Bounds](Bourgain/Bounds.lean) | Fourier orthogonality, even moment expansion, the fourth moment bound with constant 3 in the fourth power, passage to real exponents |
| [Extremizer](Bourgain/Extremizer.lean), [Reduction](Bourgain/Reduction.lean), [ZeroSum](Bourgain/ZeroSum.lean) | Compact symmetric maximum, even majorization, positive-support zero-sum law |
| [Variation](Bourgain/Variation.lean), [Degenerate](Bourgain/Degenerate.lean), [Tail](Bourgain/Tail.lean) | Averaged variations, lower-moment control of proper vanishing subsums, iterated upper tail estimate |
| [Denominator](Bourgain/Denominator.lean), [PoolTransfer](Bourgain/PoolTransfer.lean) | Reconstruction of the two free entries, triangle inequalities and transfer from row prime sets to one pool |
| [Gaussian](Bourgain/Gaussian.lean), [Valuation](Bourgain/Valuation.lean), [Factorization](Bourgain/Factorization.lean) | Gaussian prime powers, divisibility of the cleared ratio, common factor and unit on each circle |
| [Cuts](Bourgain/Cuts.lean), [Ratio](Bourgain/Ratio.lean), [NoSingleton](Bourgain/NoSingleton.lean) | Weighted valuation cuts, exact prime support and exclusion of a single active row |
| [Kernel](Bourgain/Kernel.lean), [Spread](Bourgain/Spread.lean), [Scale](Bourgain/Scale.lean), [Window](Bourgain/Window.lean) | Second moment for the distance kernel, lower spread and a localized event of uniformly positive probability |
| [ChoosePools](Bourgain/ChoosePools.lean), [Event](Bourgain/Event.lean), [Surprise](Bourgain/Surprise.lean) | Simultaneous event and test optimization for a finite law, retained score and a common good event for all thresholds |
| [Incidence](Bourgain/Incidence.lean), [Push](Bourgain/Push.lean), [Order](Bourgain/Order.lean) | Row refinement codes, entropy of the joint labels and a permutation putting each free pair first |
| [Sample](Bourgain/Sample.lean), [Fibers](Bourgain/Fibers.lean), [Realize](Bourgain/Realize.lean) | Exact mass normalization, disjoint first-row supports, admissible pools and the tuple injection in each row model |
| [Parameters](Bourgain/Parameters.lean), [Select](Bourgain/Select.lean), [Main](Bourgain/Main.lean) | Uniform parameters, conditioning of the localized law, construction of the selection and the final implication |
| [FiniteEntropy](Bourgain/FiniteEntropy.lean), [EntropyRank](Bourgain/EntropyRank.lean), [Closing](Bourgain/Closing.lean) | Diminishing marginal entropy, shared-label inequality, restoration of arbitrary weights and the final logarithmic bound |
| [Quadrature](Bourgain/Quadrature.lean), [Matching](Bourgain/Matching.lean), [PairHigh](Bourgain/PairHigh.lean) | Simultaneous finite character averages, exact count of matches and both even endpoints |
| [SingleCondition](Bourgain/SingleCondition.lean), [Analytic](Bourgain/Analytic.lean), [Selection](Bourgain/Selection.lean) | Single-condition estimate from normalized rows, followed by the union over the cover and the uniform bound on a selection |

Several arguments use different implementations from the paper.

* The proof takes the smallest positive integer radius H with a ball
  of sufficient mass. For H greater than one, the exponential kernel
  gives lower spread at a fraction of H. At H equal to one, integrality
  of the dot product forces a cancelling pair if every denominator is one.
  Nondegeneracy excludes that possibility.
* A common denominator D for the tail clears the sum of the two remaining
  points. The integer dot product and determinant give a denominator at
  most 8 D³ for either point. This gives a reconstruction radius of
  (4 + 3r) R for r tail rows and R at least 1.
* A weighted information increment controls all prime cutoffs by one
  Markov inequality. The loss in the penalized score is at most 4(m + L).
* Every nonzero frequency to be integrated receives its own two-point
  average. Their finite product gives exact orthogonality on the required
  spectrum. This argument only uses finite sums.
* Weighted AM–GM gives an estimate for indicator tests. The finite-set
  induction in [Restricted](Bourgain/Restricted.lean) restores general
  coefficients with half the original entropy gain. `Selection.D` and
  `Selection.scale` account for the changed normalization.
