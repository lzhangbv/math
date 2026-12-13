import VerifyBourgain
import VojtaBridge
import Lean.Util.CollectAxioms

open Lean

/- Fail the audit if any imported declaration in the project and verification namespaces uses
an axiom outside the standard classical Lean foundation. -/
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants.toList do
    if [`Bourgain, `Independent, `VerificationB].any (fun ns => ns.isPrefixOf name) then
      n := n + 1
      if info.isTheorem then thms := thms + 1
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Unexpected axiom {dep} in {name}"
  unless n > 0 do throwError "No project declarations found"
  logInfo m!"Audited {n} declarations ({thms} theorem declarations, including generated ones)."

#print axioms Bourgain.uniform_through_four
#print axioms Bourgain.TheoremB.with_pair_estimates
#print axioms Bourgain.EnergyBound.degenerate
#print axioms Bourgain.Extremal.outside_iterate
#print axioms Bourgain.reconstruct_height
#print axioms Bourgain.Law.select_thresholds
#print axioms Bourgain.admissible_of_rows
#print axioms Bourgain.single_condition
#print axioms Bourgain.Selection.single_of_rows
#print axioms Bourgain.TheoremB.selected_bound
#print axioms Bourgain.theoremA_of_cover_and_selection
#print axioms Bourgain.dlog_circle
#print axioms Bourgain.Gauss.circle_factorization
#print axioms Bourgain.Gauss.support_iff
#print axioms Bourgain.Gauss.distance_eq
#print axioms Bourgain.Gauss.clear_iff
#print axioms Bourgain.Gauss.distance_sum
#print axioms Bourgain.Gauss.no_singleton
#print axioms Bourgain.window
#print axioms Bourgain.Retained.model
#print axioms Bourgain.selection_step
#print axioms Bourgain.theoremA_of_theoremB
#check Bourgain.selection_step
#check Bourgain.theoremA_of_theoremB
example : Bourgain.TheoremB → Bourgain.TheoremA := Bourgain.theoremA_of_theoremB
#print axioms Bourgain.TheoremB.full_circle
#check Bourgain.TheoremB.full_circle

#print axioms OAI.NumberTheory.Vojta.truncated_height_inequality
#print axioms Bourgain.Adelic.verifiedJacobian
#print axioms Bourgain.Gauss.height_ratio
#print axioms Bourgain.Obs.unit_free
#print axioms Bourgain.generic_of_failure
#print axioms Bourgain.Generic.scale
#print axioms Bourgain.Generic.projection
#print axioms Bourgain.theoremB_of_projection
#print axioms Bourgain.Fiber.Fresh.power
#print axioms Bourgain.Adelic.ultra_chart
#print axioms Bourgain.Adelic.relative_derivative
#check Bourgain.theoremB_of_projection
#check Bourgain.Adelic.relative_derivative

#print axioms Bourgain.Adelic.moving_fresh
#print axioms Bourgain.Adelic.coefficient_small
#print axioms Bourgain.Adelic.separate_forms
#print axioms Bourgain.Adelic.constant_of_respects
#print axioms Bourgain.Adelic.split_relation
#print axioms Bourgain.Adelic.same_of_pow
#print axioms Bourgain.Adelic.exists_weight

#print axioms Bourgain.Adelic.ratio_rigidity
#print axioms Bourgain.Jets.algebraic_log
#print axioms Bourgain.Adelic.fields_disjoint
#print axioms Bourgain.Adelic.detecting_derivation
#print axioms Bourgain.Adelic.no_generic
#print axioms Bourgain.theoremB
#print axioms Bourgain.theoremA
#print axioms Bourgain.bourgain
#check Bourgain.theoremB
#check Bourgain.theoremA
#check Bourgain.bourgain
example : Bourgain.TheoremB := Bourgain.theoremB
example : Bourgain.TheoremA := Bourgain.theoremA

#print axioms Bourgain.series_parseval
#print axioms Bourgain.bourgain_norm
#print axioms Bourgain.bourgain_integral
#check Bourgain.bourgain_norm
#check Bourgain.bourgain_integral

/- Inspect proof terms to check that the integral estimate actually uses
the cover, the selection argument and the imported arithmetic results. -/
run_cmd do
  let env ← getEnv
  let mut pending := [``Bourgain.bourgain_integral]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    if !(`Bourgain).isPrefixOf name then continue
    let some ci := env.checked.get.find? name | throwError "Missing declaration {name}"
    if let some value := ci.value? (allowOpaque := true) then
      pending := value.getUsedConstants.toList ++ pending
  for name in [``Bourgain.theoremA, ``Bourgain.theoremB, ``Bourgain.selection_step,
      ``Bourgain.Adelic.verifiedJacobian, ``Bourgain.Jets.algebraic_log,
      ``OAI.NumberTheory.Vojta.Geometry.Jacobian.integerJacobianBound,
      ``OAI.NumberTheory.Vojta.isIntegral_of_mem_valuationSubrings] do
    unless seen.contains name do throwError "Missing proof dependency {name}"
  logInfo "Confirmed the arithmetic and analytic dependencies of the integral estimate."


#print axioms Independent.moment_integrable
#print axioms Independent.spectrum_iff
#print axioms Independent.checked_square
#print axioms Independent.checked_eigen
#print axioms Bourgain.bourgain_eigenfunctions
#print axioms VerificationB.checked_cover
#print axioms Bourgain.Gauss.height_coord
#check Independent.spectrum_iff
#check Bourgain.bourgain_eigenfunctions
example : Independent.SquareEstimate := Independent.checked_square
example : Independent.EigenEstimate := Independent.checked_eigen
example : VerificationB.Cover := VerificationB.checked_cover
