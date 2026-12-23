# Proof guide for the cycle counts

For Conjecture 5, read `cycles_power`, `comparison_uniform` and `balanced_uniform` in [UniformThreshold.lean](lean/UniformThreshold.lean). The first gives the absolute bound, the second compares with a polygon, and the third uses the original balanced integer parameters.

For Conjecture 6, read the definitions in [SixStatement.lean](lean/SixStatement.lean) alongside [the published conjecture on page 11](https://backoffice.biblio.ugent.be/download/610007/624758#page=11). The general counting formulas are in [CycleFormula.lean](lean/CycleFormula.lean). The two plane constructions come together in [ConjectureSix.lean](lean/ConjectureSix.lean). In particular, `Six.explicit_counterexample` names both slope actions and the common order. The [declaration index](Statements.md) gives the quantifiers and definitions printed by Lean.

## Conventions

For Sections 2 through 8 the namespace is `GirthCycles.Bounded` unless indicated. `Process` and `Process.Model` lie inside it. A graph consists of a finite vertex type, a symmetric relation `E` and a map `side` to the Booleans. The condition `cr` or `cross` requires adjacent vertices to have distinct sides. It rules out loops and allows unequal parts. The relation has no multiplicities. For the main comparison the parameter `h` is $k-1$ and the length is $2(h+2)$. Theorem 1 and Corollary 2 allow real $q$ in Lean. The balanced specialization and Theorem 14 use integers.

- `GirthAtLeast` excludes all injective cyclic tours of lengths from three up to but excluding the girth bound. `high_of_girth` derives the short path property used by the proof.
- `Polygon` means regularity of degree $q+1$, exact diameter $k$ and exact girth $2k$. The side and symmetry hypotheses are separate. This is the graph definition in [De Winter, Lazebnik and Verstraëte, p. 2](https://backoffice.biblio.ugent.be/download/610007/624758#page=2).
- `edgeCount` counts edges once on the false side. `edgeMass` counts both directions. `cycles` counts distinct orbits of injective tours under rotations and reversal. `orbit_card` and `count_cycles` prove the factor $2L$. No test for chords is imposed.
- `Process.Model` says that the finite sample consists of all rooted oriented cycles. The law is uniform. Cyclic symmetry and reversal are derived from the cycle set when it is nonempty. It is absent from the hypotheses of the final results. `Process.delta` is the paper's $u$, and `GirthCycles.H2` uses the unhalved squared Hellinger distance.

## Checking the counterexample

The new declarations are in the namespace `Six`. The following distinctions matter for the comparison.

- `Plane E c q` requires symmetry, crossing the two sides, $q^2+q+1$ vertices on each side, $q+1$ neighbors at every vertex and a unique common neighbor for distinct vertices on the same side. The two proofs `Plane.eligible` and `Plane.isPolygon` derive every graph hypothesis used in the comparison. In particular, the proof of exact girth and diameter is in [PlanePolygon.lean](lean/PlanePolygon.lean).
- `Eligible k q E c` requires the two prescribed part sizes and girth at least $2k$. `IsPolygon` requires the incidence axioms of a partial plane together with exact diameter, girth and regularity. `cycleCount E t` counts ordinary cycles of length $2t$ using `cycles E (t-2)`. Every use has $t\ge3$. The two alternating designations together count $4t$ rooted directed tours per ordinary cycle, including 56 at length 28.
- In [PlaneDefs.lean](lean/PlaneDefs.lean), `Pt` includes the points at infinity and `Ln` includes vertical lines and the line at infinity. `inc` defines incidence, `edge` gives the symmetric bipartite graph and `side` distinguishes the two parts. Multiplication is the ordinary slope action. The other action is `twist` in [SixTwist.lean](lean/SixTwist.lean).
- `fanoCount` counts injections of all fourteen labelled vertices preserving sides and edges. The seven triples are `block`. No division by the automorphism group occurs. `Fano` describes the same existence question in coordinates, and `fanoCount_pos_iff` relates it to the count.
- `Rich` permits repetitions. It requires minimum degree three in the nonempty graph formed by the actual images of edges. This condition certifies positivity of the coefficient. It is never used to count a nonsimple tour as a simple cycle. `ring_copies` counts the injective maps, and `tour_conversion` gives the factor $4t$.
- `Formula` quantifies over the polynomial before the ambient plane is specified. In `Coefficient` the unsigned multiplier is a natural number. The sign in `Formula` is determined by the number of vertices. The proof tracks the degree constraint and total weight using `Budget`. For a pattern on a subset of a finite type, `copies` fixes unused indices at a default vertex so they introduce no factor in the count.

## Correspondence

Each entry gives the declarations to read together. Some results are proved in a more general form, and some paper statements combine several declarations.

| Paper | Lean declarations | Point to check |
|---|---|---|
| Theorem 1 | `cycles_power`, `edge_count`, `unoriented`, `count_cycles`, `linear_large` | The ratio uses the original edge count. Equality compares the outer terms. The exponent is $2-94/(q-1)$ for $q\ge49$ and is at least one for $q\ge95$. |
| Corollary 2 | `comparison_uniform`, `balanced_uniform`, `polygon_count`, `polygon_part`, `polygon_plane`, `incidence_axioms` | The comparison graph can have a different vertex type. Equality characterizes the class. The reference polygon need not be isomorphic to the graph attaining equality. |
| Theorem 3 | `Six.short_polynomial`, `Six.length28_formula`, `Six.more_cycles_iff`, `Six.equal_cycles_iff` | The polynomials have integer coefficients after multiplying by $4t$. The multiplier of the labelled Fano count at $t=14$ is positive and independent of the plane and its order. The comparisons allow different vertex types. |
| Theorem 4 | `Six.explicit_counterexample`, `Six.separation_at_order`, `Six.unbounded_separation`, `Six.not_conjecture_six`, `Six.not_arbitrary_reference_bound` | Each $j$ gives two named coordinate constructions on one field of cardinality $9^{3^j}$. The strict inequality holds for ordinary cycles. Both graphs meet all incidence and extremal problem hypotheses. |
| Lemma 5 | `walk_lower`, `drift_tangent`, `core_saturation`, `moore` | The edge and equality statements include isolates. |
| Lemma 6 | `firstHalves_iff`, `firstHalves_card`, `path_identity_sequences`, `path_identity_nonisolated`, `path_defect`, `path_cap` | Two ordered pairs, given by the endpoints and their first neighbors, determine the half path. The identity counts sequences with leaves allowed. The cap is applied after pruning. |
| Lemma 7 | `regular_completions_fin`, `options_regular`, `pair_regular`, `cycle_count`, `regular_count`, `polygon_of_regular`, `polygon_part`, `polygon_count` | These count completions, prove the diameter and girth assertions and establish the part sizes. |
| Lemma 8 | `Sample.avoid`, `Sample.submod` | Conditional entropies are differences of joint entropies. The extra symbol is `none`. |
| Lemma 9 | `entropy_gaps`, `delta_eq`, `firstHalf_info`, `Process.Model.markov_bound`, `Process.markov_consequences` | The potential on directed edges proves the sign of $u$ and the inequalities for the first half. |
| Lemma 10 | `exchange_budget`, `swap_budget`, `swap_restricted`, `heavy_bound_six`, `Process.Model.low_sharp`, `Process.Model.exchange_sharp`, `hell_unnormalized` | The two classes of paths entering the exchange cost are disjoint. The degree-two contribution is handled separately. |
| Lemma 11 | `GirthCycles.H2_weighted`, `Process.Model.H_K_joint`, `Process.Model.cost_sharp`, `exclusion_lower_bound` | The joint information estimate controls both the neighbor law and the exceptional degree. |
| End of Theorem 1 | `power_close`, `Process.Model.power_entropy`, `Process.Model.count_power`, `tour_power` | The entropy bound is applied to the uniform cycle law. The final statements include the zero-cycle case. |
| Theorem 12 | `weighted_bound`, `weighted_linear`, `opposite_weight`, `mean_weight`, `edges_opposite`, `linear_cycle` | The weight is `tax`. Extra sufficient conditions appear only where the weight is removed. |
| Proposition 13 | `long_cycle_bound`, `bipartite_long_cycle_bound`, `bipartite_product_bound`, `LongCycles.Uniform.concave`, `LongCycles.Uniform.shore_short` | The count is of rooted oriented simple cycles. The bipartite assertions give bounds in terms of the total size and the product of the two part sizes. No divisibility of $m$ by $r$ is assumed. |
| Theorem 14 | `polygon_scale`, `PolygonLower.total_count`, `polygon_lower_order`, `polygon_lower_unrestricted`, `compare_all_lengths`, `comparison_factor`, `comparison_limit` | The comparison is for integer $q>m$, any $k\ge3$ and even $m\ge2k$. A size estimate for the polygon is derived from its defining properties. The limit holds for fixed $m$. |
| Extension identity (9.1) | `Six.supply_card`, `Six.split_choices`, `Six.extend_count`, `Six.copy_merge_iff`, `Six.extension_identity` | The three numbers of choices before enforcing injectivity are $q^2+q+1$, $q+1$ and $1$. Each collision has one partner. |
| Lemma 15 | `Six.SmallCore.pencil`, `Six.SmallCore.size`, `Six.SmallCore.Configuration.pattern`, `Six.model_of_core`, `Six.Model.count` | For a nonempty pattern of minimum degree three without a 4-cycle, size at most fourteen forces size exactly fourteen and a part-preserving Fano labelling. |
| Proposition 16 | `Six.Budget.fold`, `Six.Budget.core`, `Six.Rich.child`, `Six.core_coefficient`, `Six.Formula.step`, `Six.pattern_coefficient` | A deletion lowers the weight. An identification preserves total weight and reverses the parity of the number of vertices. A map whose image has minimum degree three supplies an identification preserving the same image. |
| End of Theorem 3 | `Six.ring_coefficient`, `Six.fano_rich`, `Six.ring_copies`, `Six.tour_conversion`, `Six.cycle_formula` | An explicit walk in a plane with a Fano subplane proves positivity. The resulting formula applies to all planes, including those containing no Fano subplane. |
| Lemma 17 | `Six.no_classical_fano`, `Six.no_fano_of_plane`, `Six.compare_twist` | The plane axioms supply uniqueness of the join. The field characteristic gives the nonzero factor two. |
| Lemma 18 | `Six.field_tower`, `Six.tower_mod`, `Six.twist_good`, `Six.Good.plane`, `Six.twist_nonsquare`, `Six.twist_fano`, `Six.hall_order` | The field, the square root of $-1$, the incidence structure and the seven triples are constructed. The existence of a suitable plane is a conclusion. |
| End of Theorem 4 | `Six.tower_large`, `Six.Separated.no_common`, `Six.no_common_extremal_value`, `Six.no_order_formula`, `Six.UnboundedSeparation.refute`, `Six.UnboundedSeparation.refute_any` | No common value can characterize all polygon graphs by equality. Even an eventual formula for the 28-cycle count depending only on the order is impossible. |

## Quantifiers and scope

[Conjecture 5](https://backoffice.biblio.ugent.be/download/610007/624758#page=11) compares with an existing polygon. Theorem 1 gives an absolute bound without an existence assumption. Corollary 2 covers the balanced problem for $k=4,6$ once $q\ge49$. Theorem 12 for $q\ge11$ is weighted. Theorem 14 gives the asymptotic comparison for each fixed length.

In `Six.ConjectureSix` one first fixes $k$ and $t$, then chooses a threshold. At every admissible order above it, `HasReference` permits a choice of polygon. Its cycle count $M$ must satisfy `ExactMaximum`, which quantifies over all eligible graphs and requires both the bound and the equivalence between equality and being a polygon graph. `Six.Separated` exhibits two such polygon graphs with different counts. At those orders even the implication from being a polygon to attaining $M$ is impossible for any $M$.

If a reference polygon is specified arbitrarily, the proposed inequality alone is `Six.ArbitraryReferenceBound`. The classical reference violates it. The counterexample leaves open what the true maximum is over all eligible graphs at length 28. Among projective planes of a given order, equality of cycle counts is equivalent to equality of the labelled Fano counts.

The source tree retains some weaker intermediate estimates, including `cycles_bound`. For the uniform threshold and power of the edge ratio, use `cycles_power`.

## Numerical supplement

Theorem 3 asserts the existence of a positive integer independent of the ambient plane and its order. That full statement, including positivity, is proved by `Six.length28_formula`. The separate numerical evaluation $\kappa=68\,344$ in Appendix A of the paper is **not part of the Lean verification**. No numbered result uses that value. Appendix A gives the reduction, and [matchings.py](supplement/matchings.py) and [trace.cpp](supplement/trace.cpp) are two independent exact enumerations.
