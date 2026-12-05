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
#audit Wiener.Reroot.every_leaf_is_peripheral
#audit Wiener.Trees.Tree.split_data
#audit Wiener.Trees.Tree.wienerIndex_eq_edgeCutSum
#audit Wiener.Centre.central_ends
#audit Wiener.CompactV6.local_budget_of_fork
#audit Wiener.CompactV6.remainder_identity
#audit Wiener.CompactV6.remainder_bound
#audit Wiener.CompactV6.remainder_elimination
#audit Wiener.CompactV6.chord_identity
#audit Wiener.CompactV6.right_identity
#audit Wiener.CompactV6.reduced_gap_positive
#audit Wiener.CompactV6.table_minima
#audit Wiener.CompactV6.table_nonpositive
#audit Wiener.CompactV6.small_gap_classification
#audit Wiener.CompactV6.Levels.level_square_bound
#audit Wiener.CompactV6.Levels.square_mass_parity
#audit Wiener.CompactV6.Levels.mem_partitions
#audit Wiener.CompactV6.Levels.profile_table
#audit Wiener.Paper.fixed_diameter_reentry_v6
#audit Wiener.CompactV6.allSplit_order
#audit Wiener.CompactV6.allSplit_diameter
#audit Wiener.CompactV6.allSplit_gain
#audit Wiener.CompactV6.reentryThree_data
#audit Wiener.CompactV6.reentryThree_failure
#audit Wiener.CompactV6.merged_arm_of_fork
#audit Wiener.CompactV6.merge_balance_comparison
#audit Wiener.CompactV6.excess_merge_bound
#audit Wiener.CompactV6.interval_iff
#audit Wiener.CompactV6.interval_unique
#audit Wiener.CompactV6.interval_value
#audit Wiener.CompactV6.threshold_excess_rows
#audit Wiener.CompactV6.exact_threshold_analytic
#audit Wiener.CompactV6.regular_boundary_complete
#audit Wiener.CompactV6.all_diameters_analytic
#audit Wiener.CompactV6.fixed_diameter_reentry_analytic
#audit Wiener.CompactV6.order99_analytic
#audit Wiener.CompactV6.order100_analytic
#audit Wiener.CompactV6.order101_analytic
#audit Wiener.CompactV6.Levels.compatibility_23336
#audit Wiener.CompactV6.Levels.compatibility_22238
#audit Wiener.CompactV6.Levels.compatibility_22337
#audit Wiener.CompactV6.Levels.winning_profile_table
#audit Wiener.CompactV6.exceptional_nine_analytic
#audit Wiener.CompactV6.exceptional_eleven_analytic
#audit Wiener.CompactV6.small_failure_analytic
#audit Wiener.CompactV6.broom_polynomial_analytic
#audit Wiener.CompactV6.fixed_deficit_scalar_cutoff
#audit Wiener.CompactV6.finite_patterns_cover
#audit Wiener.CompactV6.Levels.side_layer_upper
#audit Wiener.CompactV6.Levels.side_profile
#audit Wiener.CompactV6.Levels.side_layer_scalar_bound
#audit Wiener.CompactV6.Levels.early_exact_scores
#audit Wiener.CompactV6.Levels.corrected_layer_bound_810
#audit Wiener.CompactV6.Levels.early_810_score
#audit Wiener.CompactV6.diameter_three_analytic
#audit Wiener.Trees.Tree.maximiser_exists
#audit Wiener.CompactV6.Levels.corrected_profile_bound_810
#audit Wiener.CompactV6.Levels.side_eq_chainSupports_aux
#audit Wiener.CompactV6.Levels.early_even_necessity
#audit Wiener.CompactV6.Levels.early_odd_necessity
#audit Wiener.CompactV6.Levels.appendix_distinct
#audit Wiener.CompactV6.small_boundary_data
#audit Wiener.CompactV6.small_boundary_iff
#audit Wiener.CompactV6.small_boundary_distinct
#audit Wiener.CompactV6.appendix_winners_analytic
#audit Wiener.CompactV6.appendix_optimum_analytic
#audit Wiener.CompactV6.appendix_representative_count
#audit Wiener.CompactV6.tail_gap
#audit Wiener.CompactV6.tail_slope_zero_iso
#audit Wiener.CompactV6.tail_iso_slope_zero
#audit Wiener.CompactV6.tail_cutoff_iff
#audit Wiener.CompactV6.failure_diameter_iff
#audit Wiener.CompactV6.fixed_deficit_with_correct
#audit Wiener.CompactV6.fixed_deficit_algorithm_correct
#audit Wiener.CompactV6.centre_contraction_consequence
#audit Wiener.Trees.Tree.balanced_among_brooms
#audit Wiener.Centre.ecc_via_root
#audit Wiener.Ties.toggle_left
#audit Wiener.Ties.toggle_right
#audit Wiener.CompactV6.transfer_many
#audit Wiener.CompactV6.high_fork_positive
#audit Wiener.CompactV6.threshold_side_cases
#audit Wiener.CompactV6.Levels.side_layer_cut_score
#audit Wiener.CompactV6.regular_boundary_iff
#audit Wiener.CompactV6.affine_failure_iff
#audit Wiener.CompactV6.separated_roots_by_eccentricity
