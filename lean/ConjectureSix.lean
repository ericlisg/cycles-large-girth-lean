import CycleFormula
import NoFano

/-! The two planes have the same order. Their ordinary cycle counts differ
strictly, contradicting both the proposed equality cases and the bound
with the classical plane as reference. -/
noncomputable section
open Finset
open scoped Classical
namespace Six

theorem compare_twist {K : Type} [Field K] [Fintype K] [CharP K 3] {a : K → K → K}
    (g : Good a) (h : Fano (inc a)) :
    Plane (edge (fun m x : K => m*x)) side (Fintype.card K) ∧
    cycleCount (edge (fun m x : K => m*x)) 14 < cycleCount (edge a) 14 := by
  have mul : Good (fun m x : K => m*x) :=
    ⟨fun m x y => mul_sub m x y,fun x hx _ _ e => mul_right_cancel₀ hx e⟩
  have two : (2:K) ≠ 0 := by
    have h3 : (3:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
    intro e
    have : (1:K) = 0 := by linear_combination h3 - e
    exact one_ne_zero this
  have free := no_fano_of_plane two mul.plane
  have small := mt fanoCount_pos_iff.mp free
  have big := fanoCount_pos_iff.mpr h
  exact ⟨mul.plane,(more_cycles_iff mul.plane g.plane).mpr (by omega)⟩

/-- The two specified incidence graphs in Theorem 4, including the formula
for the slope action in each graph. The parameter j is unrestricted. -/
theorem explicit_counterexample (j : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), CharP K 3 ∧
      Fintype.card K = 9^(3^j) ∧
      Plane (edge (fun m x : K => m*x)) side (9^(3^j)) ∧
      Plane (edge (twist (F:=K))) side (9^(3^j)) ∧
      cycleCount (edge (fun m x : K => m*x)) 14 <
        cycleCount (edge (twist (F:=K))) 14 := by
  obtain ⟨K,_,_,h3,hq,i,hi⟩ := field_tower j
  have hc : Fintype.card K % 16 = 9 := by rw [hq,tower_mod]
  have g : Good (twist (F:=K)) := twist_good
  obtain ⟨p,lt⟩ := compare_twist g (twist_fano hc i hi)
  refine ⟨K,_,_,h3,hq,?_⟩
  rw [←hq]
  exact ⟨p,g.plane,lt⟩

theorem separation_at_order (j : ℕ) : Separated (9^(3^j)) := by
  obtain ⟨K,_,_,_,hq,p,r,lt⟩ := explicit_counterexample j
  have bound : 2 ≤ 9^(3^j) := hq ▸ (Fintype.one_lt_card (α:=K))
  exact ⟨V K,_,_,_,_,p.eligible,p.isPolygon bound,r.eligible,r.isPolygon bound,lt⟩

theorem unbounded_separation : UnboundedSeparation := by
  intro N
  have hn := tower_large (N+1)
  exact ⟨_,by omega,by omega,separation_at_order (N+1)⟩

theorem no_order_formula :
    ¬ ∃ (f : ℕ → ℕ) (B : ℕ), ∀ (X : Type) [Fintype X] (E : X → X → Prop)
      (c : X → Bool) (q : ℕ), B ≤ q → Plane E c q → cycleCount E 14 = f q := by
  rintro ⟨f,B,hf⟩
  obtain ⟨K,_,_,h3,hq,a,g,h⟩ := hall_family B
  obtain ⟨p,lt⟩ := compare_twist g h
  exact lt.ne ((hf _ _ _ _ hq.le p).trans (hf _ _ _ _ hq.le g.plane).symm)

theorem no_common_extremal_value (j M : ℕ) : ¬ ExactMaximum 3 14 (9^(3^j)) M :=
  fun h => (separation_at_order j).no_common
    ⟨M,fun X _ E c a p => (h X E c a).2.mpr p⟩

theorem not_conjecture_six : ¬ ConjectureSix := unbounded_separation.refute

theorem not_arbitrary_reference_bound : ¬ ArbitraryReferenceBound :=
  unbounded_separation.refute_any

end Six
