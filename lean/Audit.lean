import Wiener
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Fail the build if a reported theorem depends on any axiom beyond
the three standard logical principles on the allow-list. -/
elab "#audit " target:ident : command => do
  let name := target.getId
  unless (← getEnv).contains name do
    throwError "unknown declaration {name}"
  let refs := (← collectAxioms name).qsort Name.lt
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in refs do
    unless allowed.contains ax do
      throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"{name} | {refs.toList}"

#audit Wiener.Paper.exact_threshold
#audit Wiener.PublishedBoundary.complete_boundary
#audit Wiener.Paper.fixed_diameter_reentry
#audit Wiener.Paper.all_diameters_status
#audit Wiener.Exceptions.exceptional_winners
#audit Wiener.Exceptions.distinct_winners
#audit Wiener.Exceptions.optimal_score
#audit Wiener.Exceptions.all_other_diameters
#audit Wiener.Exceptions.uniqueness_iff
#audit Wiener.Exceptions.broom_value
#audit Wiener.Exceptions.broom_polynomial
#audit Wiener.Example75.order99
#audit Wiener.Example75.order100
#audit Wiener.Example75.order101
#audit Wiener.Example75.tied_unique_beaten
#audit Wiener.Trees.Tree.affine_gap
#audit Wiener.Ends.maximum_slope
#audit Wiener.Centre.maximal_canonical
#audit Wiener.Trees.Tree.graph_distance
#audit Wiener.Trees.Tree.iso_iff_graph_iso
#audit Wiener.Trees.Tree.maximises_wiener_iff
#audit Wiener.Finite.realise
