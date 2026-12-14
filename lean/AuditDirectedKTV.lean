import VerifyDirectedKTV
import Lean.Util.CollectAxioms

open Lean

/- Work by module so that the audit includes private names, generated
declarations and all namespaces used by the two-sided repair proof. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DirectedKTV).isPrefixOf mod || mod == `VerifyDirectedKTV then
      mods := mods + 1
      for info in data.constants do
        decls := decls + 1
        if info.isTheorem then thms := thms + 1
        for ax in ← collectAxioms info.name do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {info.name}"
  unless decls > 0 do throwError "No project declarations found"
  logInfo m!"Audited {mods} modules, {decls} declarations and {thms} theorem entries."

#print axioms VerificationKTV.checked_directed
#print axioms VerificationKTV.checked_bipartite
#print axioms VerificationKTV.checked_simple
#print axioms VerificationKTV.checked_matching
#print axioms Q8.Rev.theorem11
#print axioms Q8.Rev.directed_gap
#print axioms Q8.Rev.directed_time
#print axioms Q8.Rev.directed_quarter
#print axioms Q8.Rev.corollary12_bipartite
#print axioms Q8.Rev.corollary12_simple
#print axioms Q8.Rev.theorem21
#print axioms Q8.Matching.comparison
#print axioms Q8.Rev.theorem21_simple
#print axioms Q8.Matching.four_iff
#print axioms Q8.Matching.six_iff
#print axioms Q8.Rev.J.probability_eq
#print axioms Q8.Rev.J.hold_eq
#print axioms Q8.Rev.J.rejected_iff
#print axioms Q8.Rev.J.chain_eq
#print axioms Q8.Rev.Swap.chain_eq
#print axioms Q8.Reduced.switch_rate
#print axioms Q8.Reduced.triangle_rate
#print axioms Q8.Bip.Rectangle.exact_rate
#print axioms Undir.printed_rate
#print axioms Q8.Rev.cube
#print axioms Undir.SignCube.cube
#print axioms Q8.Rev.injective_repair
#print axioms Undir.Rev.injections
#print axioms Q8.Rev.grid
#print axioms Q8.Rev.short
#print axioms Undir.Rev.short
#print axioms Q8.Rev.circuit_energy
#print axioms Undir.SignCube.segment_bound
#print axioms Q8.Rev.budget
#print axioms Undir.SignCube.total_fee
#print axioms Q8.Rev.load4
#print axioms Q8.Rev.load6
#print axioms Undir.Rev.capacity
#print axioms Q8.Rev.walsh_comparison
#print axioms Q8.Rev.binary_comparison
#print axioms Undir.SignCube.comparison_tight
#print axioms Undir.Rev.comparison_tight
#print axioms Q8.Rev.second_spec
#print axioms Q8.Rev.tv_exp
#print axioms Q8.Rev.conclusion
