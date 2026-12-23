import ConjectureSix
import AllLengths
import LongCycles
import UniformThreshold

/-!
# Axiom audit

The theorems, the corollary and the bounds for all cycle lengths.
The build of this file fails if any theorem below acquires a dependency beyond
Lean's three standard axioms.
-/

/-- info: 'GirthCycles.Bounded.cycles_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.cycles_power

/-- info: 'GirthCycles.Bounded.comparison_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.comparison_uniform

/-- info: 'GirthCycles.Bounded.balanced_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.balanced_uniform

/-- info: 'Six.short_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.short_polynomial

/-- info: 'Six.length28_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.length28_formula

/-- info: 'Six.more_cycles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.more_cycles_iff

/-- info: 'Six.equal_cycles_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.equal_cycles_iff

/-- info: 'Six.explicit_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.explicit_counterexample

/-- info: 'Six.not_conjecture_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.not_conjecture_six

/-- info: 'Six.not_arbitrary_reference_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Six.not_arbitrary_reference_bound

/-- info: 'GirthCycles.Bounded.weighted_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.weighted_bound

/-- info: 'GirthCycles.Bounded.long_cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.long_cycle_bound

/-- info: 'GirthCycles.Bounded.bipartite_long_cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.bipartite_long_cycle_bound

/-- info: 'GirthCycles.Bounded.bipartite_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.bipartite_product_bound

/-- info: 'GirthCycles.Bounded.compare_all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GirthCycles.Bounded.compare_all_lengths
