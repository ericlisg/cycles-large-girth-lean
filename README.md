# Cycles in Bipartite Graphs of Large Girth in Lean

A **full and unconditional** Lean 4 / Mathlib formalization of Eric Li's paper *Cycles in bipartite
graphs of large girth: a proof of Conjecture 5 and a counterexample to Conjecture 6 of De Winter,
Lazebnik and Verstraëte* ([PDF](cycles-large-girth-paper.pdf),
[LaTeX](cycles-large-girth-paper.tex)).

Every numbered result of the paper (all 5 theorems, 10 lemmas, 2 propositions and the corollary) has
a Lean proof. Nothing in the library depends on an axiom beyond Lean's own three, on a `sorry`, or on
any result quoted from the literature.

## The problems

In [*An extremal characterization of projective planes*](https://doi.org/10.37236/867) (2008),
De Winter, Lazebnik and Verstraëte asked which bipartite graphs of given order and girth have the most
cycles of a given length. Their two conjectures predict that the incidence graphs of generalized
polygons are exactly the maximizers.

| Conjecture | What it says | Answer |
|---|---|---|
| **5** | For `k = 4, 6` and large `q`, generalized `k`-gons of order `q` are exactly the graphs of girth at least `2k` with the most `(2k+2)`-cycles | **True**, for every `q ≥ 49` and even with unequal part sizes |
| **6** | For `k = 3, 4, 6` the same holds at every fixed even length at least `2k`, for large `q` | **False**, already for 28-cycles in projective planes (`k = 3`) |

The counterexample comes from an exact formula. Through length 26 the number of cycles in a projective
plane is a polynomial in its order. At length 28 a positive multiple of the number of labelled Fano
subplanes is added, and two planes of the same order can differ in that number.

## Main theorems

**Conjecture 6 is false.** The refutation has no hypotheses
([`ConjectureSix.lean`](lean/ConjectureSix.lean), with the conjecture itself stated in
[`SixStatement.lean`](lean/SixStatement.lean)):

```lean
def ConjectureSix : Prop :=
  ∀ k : ℕ, k = 3 ∨ k = 4 ∨ k = 6 → ∀ t : ℕ, k ≤ t →
    ∃ B : ℕ, ∀ q : ℕ, B ≤ q → 2 ≤ q → PolygonExists k q → HasReference k t q

theorem not_conjecture_six : ¬ ConjectureSix
```

It rests on two explicit planes of each order `9^(3^j)`:

```lean
theorem explicit_counterexample (j : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), CharP K 3 ∧
      Fintype.card K = 9^(3^j) ∧
      Plane (edge (fun m x : K => m*x)) side (9^(3^j)) ∧
      Plane (edge (twist (F:=K))) side (9^(3^j)) ∧
      cycleCount (edge (fun m x : K => m*x)) 14 <
        cycleCount (edge (twist (F:=K))) 14
```

**Conjecture 5 holds for `q ≥ 49`** ([`UniformThreshold.lean`](lean/UniformThreshold.lean)). Here `E` is
any bipartite graph with the conjectured part sizes and girth, and `F` is a generalized `k`-gon:

```lean
theorem balanced_uniform
    (sy : ∀ {x y}, E x y → E y x) (cr : ∀ {x y}, E x y → side x ≠ side y)
    (sy' : ∀ {x y}, F x y → F y x) (cr' : ∀ {x y}, F x y → part x ≠ part y)
    (hk : k=4 ∨ k=6) (hq : 49 ≤ q)
    (size : ∀ b, (univ.filter (fun x => side x = b)).card = ∑ i ∈ range k, q^i)
    (hg : GirthAtLeast E (2*k)) (hf : Polygon F k q) :
    (cycles E (k-1)).card ≤ (cycles F (k-1)).card ∧
    ((cycles E (k-1)).card = (cycles F (k-1)).card ↔
      PartialPlane E side ∧ Polygon E k q)
```

## Paper-to-Lean map

Names are in the namespace `GirthCycles.Bounded` unless they start with `Six`. Every numbered item,
including the lemmas, is in [`FORMALIZATION.md`](FORMALIZATION.md). The full printed types are in
[`Statements.md`](Statements.md).

| Paper | Result | Lean |
|---|---|---|
| Theorem 1 | Cycle bound with a power of the edge ratio, and its equality case | `cycles_power` |
| Corollary 2 | Conjecture 5 for `q ≥ 49` | `comparison_uniform`, `balanced_uniform` |
| Theorem 3 | Cycle counts in projective planes through length 28 | `Six.short_polynomial`, `Six.length28_formula`, `Six.more_cycles_iff`, `Six.equal_cycles_iff` |
| Theorem 4 | Counterexamples to Conjecture 6 | `Six.explicit_counterexample`, `Six.not_conjecture_six` |
| Theorem 12 | Weighted bound for `q ≥ 11` | `weighted_bound` |
| Proposition 13 | Bound for cycles of any length | `long_cycle_bound`, `bipartite_long_cycle_bound`, `bipartite_product_bound` |
| Theorem 14 | Asymptotic comparison at every fixed length | `compare_all_lengths`, `comparison_limit` |

## What the claim means

**Full.** Every numbered result is stated and proved, not only its consequences. Some are proved in a
more general form, and some paper statements combine several declarations. The guide lists each case.

**Unconditional.** The Moore bound with its equality case, the entropy inequalities, the extension
identity, the uniqueness of the Fano plane and both families of planes are proved here from Mathlib.
The hypotheses of the final theorems are the paper's own. `#print axioms` returns exactly

```text
[propext, Classical.choice, Quot.sound]
```

for each of the 15 headline theorems in [`AxiomAudit.lean`](checks/AxiomAudit.lean). `#guard_msgs`
enforces this, so CI fails if any of them acquires another dependency. There is no `sorry`, `admit`,
`axiom`, `unsafe` or `native_decide` in the library.

**One number is outside the formalization.** Theorem 3 says that the coefficient `κ` of the Fano count
is a positive integer, and that is proved in Lean. Its value `κ = 68,344`, in Appendix A of the paper,
is a separate computation. No numbered result uses it. Two independent exact programs reproduce it:

```bash
python3 supplement/matchings.py
c++ -O3 -std=c++17 supplement/trace.cpp -o fano-trace && ./fano-trace
```

## Build

With [`elan`](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
lake env lean checks/AxiomAudit.lean
```

Lean and Mathlib are both `v4.33.1`, pinned in `lean-toolchain` and `lake-manifest.json`. Do not run
`lake update`, which could move the dependencies off the pinned revisions.

## Full audit

The build already checks every proof. For an independent pass, this recompiles the 39 modules, then
replays all 25,731 declarations in the dependency closure, Mathlib's included, through the kernel from
an empty environment. It then compares the printed statements with [`Statements.md`](Statements.md):

```bash
lake env sh checks/run.sh > run.log 2>&1
python3 checks/verify_log.py run.log --index rebuilt.md && cmp Statements.md rebuilt.md
```

CI runs the build, the axiom audit, this replay, and [`check-docs.py`](scripts/check-docs.py), which
checks that every Lean name in the paper-to-Lean tables exists and that every numbered item has a row.

## Repository guide

- [`lean/`](lean): the 39 modules, listed in dependency order in [`lean/modules`](lean/modules).
  `CycleCore` to `AllLengths` cover Sections 2 to 8 of the paper. `PlaneDefs` to `ConjectureSix` cover
  Sections 9 and 10. Some weaker estimates from earlier versions of the argument are kept, and a few
  comments in `CycleCore` cite lemma numbers from an earlier draft. The current numbering is in
  [`FORMALIZATION.md`](FORMALIZATION.md).
- [`FORMALIZATION.md`](FORMALIZATION.md): conventions, the full correspondence, and scope.
- [`Statements.md`](Statements.md): 205 theorem types and 104 definitions as printed by Lean.
- [`checks/`](checks): the axiom audit, the kernel replay and a recorded run.
- [`supplement/`](supplement): the two programs for `κ`.

## Citation

Please cite the paper and this repository. See [`CITATION.cff`](CITATION.cff).

## License

The Lean development is released under Apache 2.0. See [`LICENSE`](LICENSE). The licence does not cover
the paper.
