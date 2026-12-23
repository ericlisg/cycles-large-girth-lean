import ConjectureSix
import AllLengths
import Price
import LongCycles
import UniformThreshold
import PathFibers
import EdgeLoss
import MarkovWeight
import IncidenceBridge
import CycleBounds

#check GirthCycles.Bounded.cycles_power
#print axioms GirthCycles.Bounded.cycles_power
#check GirthCycles.Bounded.comparison_uniform
#print axioms GirthCycles.Bounded.comparison_uniform
#check GirthCycles.Bounded.balanced_uniform
#print axioms GirthCycles.Bounded.balanced_uniform
#check GirthCycles.Bounded.linear_large
#print axioms GirthCycles.Bounded.linear_large
#check GirthCycles.Bounded.long_cycle_bound
#print axioms GirthCycles.Bounded.long_cycle_bound
#check GirthCycles.Bounded.bipartite_product_bound
#print axioms GirthCycles.Bounded.bipartite_product_bound
#check GirthCycles.Bounded.bipartite_long_cycle_bound
#print axioms GirthCycles.Bounded.bipartite_long_cycle_bound
#check GirthCycles.Bounded.compare_all_lengths
#print axioms GirthCycles.Bounded.compare_all_lengths
#check GirthCycles.Bounded.comparison_factor
#print axioms GirthCycles.Bounded.comparison_factor
#check GirthCycles.Bounded.comparison_limit
#print axioms GirthCycles.Bounded.comparison_limit
#check GirthCycles.Bounded.polygon_scale
#print axioms GirthCycles.Bounded.polygon_scale
#check GirthCycles.Bounded.order_upper
#print axioms GirthCycles.Bounded.order_upper
#check GirthCycles.Bounded.polygon_lower_unrestricted
#print axioms GirthCycles.Bounded.polygon_lower_unrestricted
#check GirthCycles.Bounded.polygon_lower_order
#print axioms GirthCycles.Bounded.polygon_lower_order
#check GirthCycles.Bounded.polygon_lower_bound
#print axioms GirthCycles.Bounded.polygon_lower_bound
#check GirthCycles.Bounded.exchange_budget
#print axioms GirthCycles.Bounded.exchange_budget
#check GirthCycles.Bounded.exclusion_lower_bound
#print axioms GirthCycles.Bounded.exclusion_lower_bound
#check GirthCycles.Bounded.entropy_gaps
#print axioms GirthCycles.Bounded.entropy_gaps
#check GirthCycles.Bounded.firstHalf_info
#print axioms GirthCycles.Bounded.firstHalf_info
#check GirthCycles.Bounded.delta_eq
#print axioms GirthCycles.Bounded.delta_eq
#check GirthCycles.Bounded.Process.Model.cost_sharp
#print axioms GirthCycles.Bounded.Process.Model.cost_sharp
#check GirthCycles.Bounded.Process.Model.H_K_joint
#print axioms GirthCycles.Bounded.Process.Model.H_K_joint
#check GirthCycles.Bounded.Process.Model.low_sharp
#print axioms GirthCycles.Bounded.Process.Model.low_sharp
#check GirthCycles.Bounded.Process.Model.exchange_sharp
#print axioms GirthCycles.Bounded.Process.Model.exchange_sharp
#check GirthCycles.Bounded.joint_price
#print axioms GirthCycles.Bounded.joint_price
#check GirthCycles.Bounded.degree_two
#print axioms GirthCycles.Bounded.degree_two
#check GirthCycles.Bounded.law_exchange_sharp
#print axioms GirthCycles.Bounded.law_exchange_sharp
#check GirthCycles.Bounded.swap_budget
#print axioms GirthCycles.Bounded.swap_budget
#check GirthCycles.Bounded.heavy_bound_six
#print axioms GirthCycles.Bounded.heavy_bound_six
#check GirthCycles.Bounded.heavy_cost_six
#print axioms GirthCycles.Bounded.heavy_cost_six
#check GirthCycles.Bounded.swap_restricted
#print axioms GirthCycles.Bounded.swap_restricted
#check GirthCycles.Bounded.LongCycles.Uniform.shore_root
#print axioms GirthCycles.Bounded.LongCycles.Uniform.shore_root
#check GirthCycles.Bounded.LongCycles.Uniform.shore_short
#print axioms GirthCycles.Bounded.LongCycles.Uniform.shore_short
#check GirthCycles.Bounded.PolygonLower.from_far
#print axioms GirthCycles.Bounded.PolygonLower.from_far
#check GirthCycles.Bounded.PolygonLower.advance
#print axioms GirthCycles.Bounded.PolygonLower.advance
#check GirthCycles.Bounded.PolygonLower.depth_end
#print axioms GirthCycles.Bounded.PolygonLower.depth_end
#check GirthCycles.Bounded.PolygonLower.extend_count
#print axioms GirthCycles.Bounded.PolygonLower.extend_count
#check GirthCycles.Bounded.PolygonLower.total_count
#print axioms GirthCycles.Bounded.PolygonLower.total_count
#check GirthCycles.H2_weighted
#print axioms GirthCycles.H2_weighted
#check GirthCycles.Bounded.LongCycles.Uniform.concave
#print axioms GirthCycles.Bounded.LongCycles.Uniform.concave
#check GirthCycles.Bounded.LongCycles.close
#print axioms GirthCycles.Bounded.LongCycles.close
#check GirthCycles.Bounded.LongCycles.Uniform.average
#print axioms GirthCycles.Bounded.LongCycles.Uniform.average
#check GirthCycles.Bounded.LongCycles.Uniform.short_bound
#print axioms GirthCycles.Bounded.LongCycles.Uniform.short_bound
#check GirthCycles.Bounded.LongCycles.Uniform.entropy_bound
#print axioms GirthCycles.Bounded.LongCycles.Uniform.entropy_bound
#check GirthCycles.Bounded.LongCycles.Uniform.mean_side
#print axioms GirthCycles.Bounded.LongCycles.Uniform.mean_side
#check GirthCycles.Bounded.tour_power
#print axioms GirthCycles.Bounded.tour_power
#check GirthCycles.Bounded.firstHalves_iff
#print axioms GirthCycles.Bounded.firstHalves_iff
#check GirthCycles.Bounded.regular_completions_fin
#print axioms GirthCycles.Bounded.regular_completions_fin
#check GirthCycles.Bounded.firstHalves_card
#print axioms GirthCycles.Bounded.firstHalves_card
#check GirthCycles.Bounded.path_identity_sequences
#print axioms GirthCycles.Bounded.path_identity_sequences
#check GirthCycles.Bounded.path_identity_nonisolated
#print axioms GirthCycles.Bounded.path_identity_nonisolated
#check GirthCycles.Bounded.hell_unnormalized
#print axioms GirthCycles.Bounded.hell_unnormalized
#check GirthCycles.Bounded.Process.Model.prepend
#print axioms GirthCycles.Bounded.Process.Model.prepend
#check GirthCycles.Bounded.Process.Model.chain_bound
#print axioms GirthCycles.Bounded.Process.Model.chain_bound
#check GirthCycles.Bounded.Process.Model.first_half_deficit
#print axioms GirthCycles.Bounded.Process.Model.first_half_deficit
#check GirthCycles.Bounded.Process.markov_consequences
#print axioms GirthCycles.Bounded.Process.markov_consequences
#check GirthCycles.Bounded.power_close
#print axioms GirthCycles.Bounded.power_close
#check GirthCycles.Bounded.edgePower_pos
#print axioms GirthCycles.Bounded.edgePower_pos
#check GirthCycles.Bounded.Process.Model.power_entropy
#print axioms GirthCycles.Bounded.Process.Model.power_entropy
#check GirthCycles.Bounded.Process.Model.count_power
#print axioms GirthCycles.Bounded.Process.Model.count_power
#check GirthCycles.Bounded.Process.potential_sum
#print axioms GirthCycles.Bounded.Process.potential_sum
#check GirthCycles.Bounded.Process.potential_edges
#print axioms GirthCycles.Bounded.Process.potential_edges
#check GirthCycles.Bounded.Process.Model.potential_pos
#print axioms GirthCycles.Bounded.Process.Model.potential_pos
#check GirthCycles.Bounded.Process.Model.potential_growth
#print axioms GirthCycles.Bounded.Process.Model.potential_growth
#check GirthCycles.Bounded.Process.Model.potential_entropy
#print axioms GirthCycles.Bounded.Process.Model.potential_entropy
#check GirthCycles.Bounded.Process.Model.markov_log
#print axioms GirthCycles.Bounded.Process.Model.markov_log
#check GirthCycles.Bounded.Process.Model.markov_linear
#print axioms GirthCycles.Bounded.Process.Model.markov_linear
#check GirthCycles.Bounded.Process.Model.markov_accumulate
#print axioms GirthCycles.Bounded.Process.Model.markov_accumulate
#check GirthCycles.Bounded.Process.Model.markov_bound
#print axioms GirthCycles.Bounded.Process.Model.markov_bound
#check GirthCycles.Bounded.polygon_plane
#print axioms GirthCycles.Bounded.polygon_plane
#check GirthCycles.Bounded.incidence_axioms
#print axioms GirthCycles.Bounded.incidence_axioms
#check GirthCycles.Bounded.path_defect
#print axioms GirthCycles.Bounded.path_defect
#check GirthCycles.Bounded.cycles_bound
#print axioms GirthCycles.Bounded.cycles_bound
#check GirthCycles.Bounded.comparison_from_polygon
#print axioms GirthCycles.Bounded.comparison_from_polygon
#check GirthCycles.Bounded.edge_count
#print axioms GirthCycles.Bounded.edge_count
#check GirthCycles.Bounded.polygon_count
#print axioms GirthCycles.Bounded.polygon_count
#check GirthCycles.Bounded.weighted_bound
#print axioms GirthCycles.Bounded.weighted_bound
#check GirthCycles.Bounded.count_cycles
#print axioms GirthCycles.Bounded.count_cycles
#check GirthCycles.Bounded.unoriented
#print axioms GirthCycles.Bounded.unoriented
#check GirthCycles.Bounded.orbit_card
#print axioms GirthCycles.Bounded.orbit_card
#check GirthCycles.Bounded.moore
#print axioms GirthCycles.Bounded.moore
#check GirthCycles.Bounded.regular_count
#print axioms GirthCycles.Bounded.regular_count
#check GirthCycles.Bounded.polygon_of_regular
#print axioms GirthCycles.Bounded.polygon_of_regular
#check GirthCycles.Bounded.polygon_part
#print axioms GirthCycles.Bounded.polygon_part
#check GirthCycles.Bounded.high_of_girth
#print axioms GirthCycles.Bounded.high_of_girth
#check GirthCycles.Bounded.path_identity
#print axioms GirthCycles.Bounded.path_identity
#check GirthCycles.Bounded.path_cap
#print axioms GirthCycles.Bounded.path_cap
#check GirthCycles.Bounded.core_saturation
#print axioms GirthCycles.Bounded.core_saturation
#check GirthCycles.Bounded.drift_tangent
#print axioms GirthCycles.Bounded.drift_tangent
#check GirthCycles.Bounded.walk_lower
#print axioms GirthCycles.Bounded.walk_lower
#check GirthCycles.Bounded.cover_lower
#print axioms GirthCycles.Bounded.cover_lower
#check GirthCycles.Bounded.cover_upper
#print axioms GirthCycles.Bounded.cover_upper
#check GirthCycles.Bounded.options_good
#print axioms GirthCycles.Bounded.options_good
#check GirthCycles.Bounded.options_regular
#print axioms GirthCycles.Bounded.options_regular
#check GirthCycles.Bounded.pair_regular
#print axioms GirthCycles.Bounded.pair_regular
#check GirthCycles.Bounded.cycle_count
#print axioms GirthCycles.Bounded.cycle_count
#check GirthCycles.Bounded.active_tours
#print axioms GirthCycles.Bounded.active_tours
#check GirthCycles.Bounded.weighted_linear
#print axioms GirthCycles.Bounded.weighted_linear
#check GirthCycles.Bounded.linear_cycle
#print axioms GirthCycles.Bounded.linear_cycle
#check GirthCycles.Bounded.edges_opposite
#print axioms GirthCycles.Bounded.edges_opposite
#check GirthCycles.Bounded.tax_surplus
#print axioms GirthCycles.Bounded.tax_surplus
#check GirthCycles.Bounded.tax_path
#print axioms GirthCycles.Bounded.tax_path
#check GirthCycles.Bounded.tax_tangent
#print axioms GirthCycles.Bounded.tax_tangent
#check GirthCycles.Bounded.tax_reciprocal
#print axioms GirthCycles.Bounded.tax_reciprocal
#check GirthCycles.Bounded.opposite_weight
#print axioms GirthCycles.Bounded.opposite_weight
#check GirthCycles.Bounded.mean_weight
#print axioms GirthCycles.Bounded.mean_weight
#check GirthCycles.Bounded.heavy_bound
#print axioms GirthCycles.Bounded.heavy_bound
#check GirthCycles.Bounded.swap_member
#print axioms GirthCycles.Bounded.swap_member
#check GirthCycles.Bounded.swap_defect
#print axioms GirthCycles.Bounded.swap_defect
#check GirthCycles.Bounded.law_exchange
#print axioms GirthCycles.Bounded.law_exchange
#check GirthCycles.Bounded.overlap_global
#print axioms GirthCycles.Bounded.overlap_global
#check GirthCycles.Bounded.small_degree
#print axioms GirthCycles.Bounded.small_degree
#check GirthCycles.Bounded.Sample.avoid
#print axioms GirthCycles.Bounded.Sample.avoid
#check GirthCycles.Bounded.Sample.submod
#print axioms GirthCycles.Bounded.Sample.submod
#check GirthCycles.Bounded.Sample.overlap
#print axioms GirthCycles.Bounded.Sample.overlap
#check GirthCycles.Bounded.entropy_close
#print axioms GirthCycles.Bounded.entropy_close
#check GirthCycles.Bounded.conjecture_five
#print axioms GirthCycles.Bounded.conjecture_five
#check GirthCycles.Bounded.unrestricted
#print axioms GirthCycles.Bounded.unrestricted
#check GirthCycles.Bounded.Process.coefficients
#print axioms GirthCycles.Bounded.Process.coefficients
#check GirthCycles.Bounded.Process.general_close
#print axioms GirthCycles.Bounded.Process.general_close
#check GirthCycles.Bounded.Process.ref_total
#print axioms GirthCycles.Bounded.Process.ref_total
#check GirthCycles.Bounded.Process.wt_sum
#print axioms GirthCycles.Bounded.Process.wt_sum
#check GirthCycles.Bounded.Process.Model.short_budget
#print axioms GirthCycles.Bounded.Process.Model.short_budget
#check GirthCycles.Bounded.Process.Model.short_log
#print axioms GirthCycles.Bounded.Process.Model.short_log
#check GirthCycles.Bounded.Process.Model.short_linear
#print axioms GirthCycles.Bounded.Process.Model.short_linear
#check GirthCycles.Bounded.Process.Model.gap_slope
#print axioms GirthCycles.Bounded.Process.Model.gap_slope
#check GirthCycles.Bounded.Process.Model.penultimate
#print axioms GirthCycles.Bounded.Process.Model.penultimate
#check GirthCycles.Bounded.Process.Model.arbitrary_gap
#print axioms GirthCycles.Bounded.Process.Model.arbitrary_gap
#check GirthCycles.Bounded.Process.Model.delta_bound
#print axioms GirthCycles.Bounded.Process.Model.delta_bound
#check GirthCycles.Bounded.Process.Model.key_bounds
#print axioms GirthCycles.Bounded.Process.Model.key_bounds
#check GirthCycles.Bounded.Process.Model.H_edge
#print axioms GirthCycles.Bounded.Process.Model.H_edge
#check GirthCycles.Bounded.Process.Model.H_K
#print axioms GirthCycles.Bounded.Process.Model.H_K
#check GirthCycles.Bounded.Process.Model.low_bound
#print axioms GirthCycles.Bounded.Process.Model.low_bound
#check GirthCycles.Bounded.Process.Model.exchange
#print axioms GirthCycles.Bounded.Process.Model.exchange
#check GirthCycles.Bounded.Process.Model.completion
#print axioms GirthCycles.Bounded.Process.Model.completion
#check GirthCycles.Bounded.Process.Model.global_overlap
#print axioms GirthCycles.Bounded.Process.Model.global_overlap
#check GirthCycles.Bounded.Process.Model.cost
#print axioms GirthCycles.Bounded.Process.Model.cost
#check GirthCycles.Bounded.Process.Model.entropy
#print axioms GirthCycles.Bounded.Process.Model.entropy
#check GirthCycles.Bounded.Process.Model.all_entropy
#print axioms GirthCycles.Bounded.Process.Model.all_entropy
#check GirthCycles.H2_triangle
#print axioms GirthCycles.H2_triangle
#check GirthCycles.H2_le_KL
#print axioms GirthCycles.H2_le_KL
#check GirthCycles.H2_joint_le
#print axioms GirthCycles.H2_joint_le
#check GirthCycles.H2_push
#print axioms GirthCycles.H2_push
#check GirthCycles.HighGirth.bridge
#print axioms GirthCycles.HighGirth.bridge

#check Six.not_conjecture_six
#print axioms Six.not_conjecture_six
#check Six.not_arbitrary_reference_bound
#print axioms Six.not_arbitrary_reference_bound
#check Six.no_common_extremal_value
#print axioms Six.no_common_extremal_value
#check Six.unbounded_separation
#print axioms Six.unbounded_separation
#check Six.explicit_counterexample
#print axioms Six.explicit_counterexample
#check Six.separation_at_order
#print axioms Six.separation_at_order
#check Six.no_order_formula
#print axioms Six.no_order_formula
#check Six.more_cycles_iff
#print axioms Six.more_cycles_iff
#check Six.equal_cycles_iff
#print axioms Six.equal_cycles_iff
#check Six.length28_formula
#print axioms Six.length28_formula
#check Six.short_polynomial
#print axioms Six.short_polynomial
#check Six.cycle_formula
#print axioms Six.cycle_formula
#check Six.compare_twist
#print axioms Six.compare_twist
#check Six.tour_conversion
#print axioms Six.tour_conversion
#check Six.Plane.isPolygon
#print axioms Six.Plane.isPolygon
#check Six.Plane.eligible
#print axioms Six.Plane.eligible
#check Six.Plane.girthSix
#print axioms Six.Plane.girthSix
#check Six.Plane.exactSix
#print axioms Six.Plane.exactSix
#check Six.Plane.diameterThree
#print axioms Six.Plane.diameterThree
#check Six.Plane.polygon
#print axioms Six.Plane.polygon
#check Six.Plane.partialPlane
#print axioms Six.Plane.partialPlane
#check Six.Separated.no_common
#print axioms Six.Separated.no_common
#check Six.Separated.no_reference
#print axioms Six.Separated.no_reference
#check Six.UnboundedSeparation.refute
#print axioms Six.UnboundedSeparation.refute
#check Six.UnboundedSeparation.refute_any
#print axioms Six.UnboundedSeparation.refute_any
#check Six.ring_copies
#print axioms Six.ring_copies
#check Six.ring_pattern
#print axioms Six.ring_pattern
#check Six.ring_degree
#print axioms Six.ring_degree
#check Six.ring_coefficient
#print axioms Six.ring_coefficient
#check Six.pattern_coefficient
#print axioms Six.pattern_coefficient
#check Six.Formula.step
#print axioms Six.Formula.step
#check Six.core_coefficient
#print axioms Six.core_coefficient
#check Six.empty_count
#print axioms Six.empty_count
#check Six.Rich.child
#print axioms Six.Rich.child
#check Six.Budget.fold
#print axioms Six.Budget.fold
#check Six.Budget.core
#print axioms Six.Budget.core
#check Six.sum_addAt
#print axioms Six.sum_addAt
#check Six.extension_identity
#print axioms Six.extension_identity
#check Six.supply_card
#print axioms Six.supply_card
#check Six.split_choices
#print axioms Six.split_choices
#check Six.extend_count
#print axioms Six.extend_count
#check Six.copy_merge_iff
#print axioms Six.copy_merge_iff
#check Six.model_of_core
#print axioms Six.model_of_core
#check Six.Model.count
#print axioms Six.Model.count
#check Six.Plane.core_min
#print axioms Six.Plane.core_min
#check Six.SmallCore.pencil
#print axioms Six.SmallCore.pencil
#check Six.SmallCore.size
#print axioms Six.SmallCore.size
#check Six.SmallCore.Configuration.pattern
#print axioms Six.SmallCore.Configuration.pattern
#check Six.fanoCount_pos_iff
#print axioms Six.fanoCount_pos_iff
#check Six.fano_rich
#print axioms Six.fano_rich
#check Six.Good.plane
#print axioms Six.Good.plane
#check Six.no_fano_of_plane
#print axioms Six.no_fano_of_plane
#check Six.no_classical_fano
#print axioms Six.no_classical_fano
#check Six.field_tower
#print axioms Six.field_tower
#check Six.tower_large
#print axioms Six.tower_large
#check Six.tower_mod
#print axioms Six.tower_mod
#check Six.twist_good
#print axioms Six.twist_good
#check Six.twist_nonsquare
#print axioms Six.twist_nonsquare
#check Six.twist_fano
#print axioms Six.twist_fano
#check Six.hall_order
#print axioms Six.hall_order
#check Six.hall_family
#print axioms Six.hall_family

#print GirthCycles.Bounded.n
#print GirthCycles.Bounded.target
#print GirthCycles.Bounded.ratio
#print GirthCycles.Bounded.edgeCount
#print GirthCycles.Bounded.edgeMass
#print GirthCycles.Bounded.deg
#print GirthCycles.Bounded.nbr
#print GirthCycles.Bounded.IsTour
#print GirthCycles.Bounded.tours
#print GirthCycles.Bounded.orbit
#print GirthCycles.Bounded.cycles
#print GirthCycles.Bounded.GirthAtLeast
#print GirthCycles.Bounded.ExactGirth
#print GirthCycles.Bounded.Within
#print GirthCycles.Bounded.Diameter
#print GirthCycles.Bounded.Polygon
#print GirthCycles.Bounded.tourMass
#print GirthCycles.Bounded.paths
#print GirthCycles.Bounded.cover
#print GirthCycles.Bounded.opposite
#print GirthCycles.Bounded.matched
#print GirthCycles.Bounded.prodDeg
#print GirthCycles.Bounded.heavy
#print GirthCycles.Bounded.tax
#print GirthCycles.Bounded.cycleRate
#print GirthCycles.Bounded.weightedCount
#print GirthCycles.Bounded.oppositeBranch
#print GirthCycles.Bounded.EdgeCap
#print GirthCycles.Bounded.MeanCap
#print GirthCycles.Bounded.OppositeCap
#print GirthCycles.HighGirth
#print GirthCycles.H2
#print GirthCycles.Bounded.Process.arc
#print GirthCycles.Bounded.Process.Model
#print GirthCycles.Bounded.Process.a
#print GirthCycles.Bounded.Process.b
#print GirthCycles.Bounded.Process.D
#print GirthCycles.Bounded.Process.delta
#print GirthCycles.Bounded.Process.T
#print GirthCycles.Bounded.Process.geo
#print GirthCycles.Bounded.Process.S
#print GirthCycles.Bounded.Process.nu
#print GirthCycles.Bounded.Process.mu
#print GirthCycles.Bounded.Process.low
#print GirthCycles.Bounded.Process.K
#print GirthCycles.Bounded.Process.refTriple
#print GirthCycles.Bounded.PartialPlane
#print GirthCycles.Bounded.Process.potential
#print GirthCycles.Bounded.edgePower
#print GirthCycles.Bounded.firstHalves
#print GirthCycles.Bounded.firstHalf
#print GirthCycles.Bounded.completions
#print GirthCycles.Bounded.nonisolated
#print GirthCycles.Bounded.LongCycles.H
#print GirthCycles.Bounded.LongCycles.block
#print GirthCycles.Bounded.LongCycles.shore
#print GirthCycles.Bounded.PolygonLower.depth

#print Six.ConjectureSix
#print Six.ArbitraryReferenceBound
#print Six.Separated
#print Six.UnboundedSeparation
#print Six.HasReference
#print Six.ExactMaximum
#print Six.PolygonExists
#print Six.Eligible
#print Six.IsPolygon
#print Six.cycleCount
#print Six.Plane
#print Six.Pt
#print Six.Ln
#print Six.V
#print Six.side
#print Six.Good
#print Six.inc
#print Six.edge
#print Six.twist
#print Six.Fano
#print Six.block
#print Six.fanoCount
#print Six.link
#print Six.ink
#print Six.Label
#print Six.Core
#print Six.Pattern
#print Six.Fits
#print Six.Copy
#print Six.copies
#print Six.adj
#print Six.merge
#print Six.mates
#print Six.supply
#print Six.Budget
#print Six.addAt
#print Six.Model
#print Six.incidence
#print Six.SmallCore.Thin
#print Six.SmallCore.Configuration
#print Six.arcImage
#print Six.Rich
#print Six.ringRel
#print Six.ringSide
#print Six.succIdx
#print Six.Formula
#print Six.Coefficient
