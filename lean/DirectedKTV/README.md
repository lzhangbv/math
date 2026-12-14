# Switch chains with prescribed degrees

[Manuscript](../../preprints/Directed-KTV-by-Two-Sided-Repair-December-14-2026/paper.pdf) · [Formalization catalogue](../formalization.yaml) · [Build and audit](#build-and-audit)

The [public theorems](Rev1.lean) concern three lazy chains. In the
directed model a realization is a binary table with a zero diagonal,
prescribed row and column sums and no restriction on opposite arcs.
Feasibility means that the state type is inhabited.

## Statements

| Manuscript | Declaration | Kernel or host |
| --- | --- | --- |
| Theorem 1.1 | `Q8.Rev.theorem11` | [Directed proposals](VLKernel.lean) on the positive degree supports |
| Corollary 1.2 | `Q8.Rev.corollary12_bipartite` | [Lazy rectangle swaps](VLBipKernel.lean) on both full shores |
| Corollary 1.2 | `Q8.Rev.corollary12_simple` | [Lazy four-vertex switches](UndirKernel.lean) on a simple graph |
| Theorem 2.1 | [`Q8.Matching.comparison`](VBTransfer.lean) | A complete bipartite host with a matching removed |
| Theorem 2.1 | `Q8.Rev.theorem21_simple` | The complete simple host |

[VerifyDirectedKTV.lean](../VerifyDirectedKTV.lean) writes the eigenvector
equation, the mean-zero constraint, the total variation distance and the
comparison in finite sums. The size parameter $n$ counts vertices for the
directed and simple chains. For the bipartite chain it is $\max(a,b)$,
including isolated vertices. The [rectangular embedding](VBRect.lean) uses
$a+b$ labels internally.

For $N>1$ realizations, [`Q8.Rev.Conclusion`](VLConclusion.lean) gives
irreducibility, a spectral gap of at least $1/(40000n^9)$ and

$$
t_{\mathrm{mix}}(1/4)\le 40000n^{11},\qquad
t_{\mathrm{mix}}(\varepsilon)\le
\left\lceil40000n^9\left(\tfrac12\log N+\log(1/\varepsilon)\right)\right\rceil
\quad(0<\varepsilon<1).
$$

The time is the least integer at which every starting state satisfies
the bound. For $N=1$ this time is zero. The directed kernel includes
every rejection. In a triple switch the unused matching need only meet
the diagonal. The [rate calculation](ReducedRates.lean) distinguishes
triangle reversals from the other admissible triple switches.

## Build and audit

The KTV development uses the repository's Lean 4.34.1 toolchain and
pinned mathlib. From the repository root, run

```sh
cd lean
lake exe cache get
sh tools/check.sh ktv
```

The cache step is optional when mathlib is already built. The KTV check
does not fetch the Vojta sources. Running [check.sh](../tools/check.sh)
without arguments retains the [two-torus check](../README.md#build-and-audit).

The script checks [SHA256SUMS](../SHA256SUMS), builds `DirectedKTV` and
`VerifyDirectedKTV`, and runs [AuditDirectedKTV.lean](../AuditDirectedKTV.lean).
The audit covers all declarations in the imported project modules, including
private names and generated declarations. It accepts only `propext`,
`Classical.choice` and `Quot.sound`. The first kernel check replays
`VerifyDirectedKTV` and all imports with `leanchecker --fresh`. The second
uses [KernelValidation.lean](../tools/KernelValidation.lean) to trace and
replay the dependencies of the selected statements in an empty kernel.

## Proof guide

* [Walsh expansion](VWalsh.lean) gives the single-circuit inequality for
  the [directed](VCCube.lean) and [simple](VCUnoriented.lean) pairings.
  Recoloring the earlier circuits is a weight-preserving involution.
  It identifies the summands with segments of the ordered path
  ([directed](VRPrefix.lean), [simple](WUPrefix.lean)).
* [Prefix minima](VRRepair.lean) give an injective repair and its inverse
  for binary tables. The [simple graph proof](WURepair.lean) selects an
  injection using Hall's theorem. The two orientations of a circuit in
  the symmetric lift are [identified](WUClosed.lean) to avoid counting
  the circuit twice.
* The [grid estimate](VGrid.lean) uses [short connections](VRShort.lean)
  between adjacent positive corners. The [decoder](VRLeg.lean) reconstructs
  the negative corner from one end of the observed transition.
* The [pairing count](VLRecover.lean) uses the product of the two row
  multiplicities. If the marks are in the same row, the bound
  $h(h-1)\ge h^2/2$ for $h\ge2$ accounts for the loss. A
  [potential estimate](VPotential.lean) handles repeated visits.
  The [load bounds](VLLoad.lean) are $10000Nn^3$ and $48Nn$.
* [Single-circuit energy](VRCircuit.lean) and its [simple graph counterpart](WUCircuit.lean)
  yield the comparison. The [host embedding](VBHost.lean) preserves both
  [move relations](VBMoves.lean). The final steps are the
  [kernel comparison](VLPI.lean), [spectral estimate](VLSpectrum.lean)
  and [total variation bound](VLTV.lean).

These choices differ from the manuscript in the construction of the
undirected injection and in the accounting for repeated rows and visits.
The displayed estimates use the manuscript's normalization.
