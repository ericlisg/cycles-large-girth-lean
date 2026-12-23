import PatternFormula
import RingCopies
import SixStatement
import PlaneCoordinates
import SixTwist
import FanoTour

/-! Polynomiality up to length 26 and the exact dependence on labelled
Fano subplanes at length 28. -/
noncomputable section
open Finset GirthCycles.Bounded
open scoped Classical
namespace Six

variable {X Y : Type} [Fintype X] [Fintype Y] {E : X → X → Prop} {F : Y → Y → Prop}
  {c : X → Bool} {z : Y → Bool} {q n t : ℕ}

theorem ring_coefficient (he : Even n) (hn : n ≤ 28) (b : Bool) :
    ∃ k : ℕ, Coefficient (univ : Finset (Fin n)) ringRel (ringSide b) (fun _ => 1) k := by
  refine pattern_coefficient (ring_pattern he b) ⟨fun _ _ => le_rfl,fun i _ => ring_degree i⟩ ?_
  simpa using hn

theorem Plane.vertex (p : Plane E c q) : Nonempty X := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (univ.filter (fun i => c i = true)).card by
    rw [p.size];omega)
  exact ⟨x⟩

theorem cycle_formula (lo : 3 ≤ t) (hi : t ≤ 14) :
    ∃ (A : Polynomial ℤ) (k : ℕ), (t < 14 → k = 0) ∧ (t = 14 → 0 < k) ∧
      ∀ {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
        Plane E c q → (cycleCount E t : ℤ) * (4 * t) =
          A.eval (q : ℤ) + (k : ℤ) * fanoCount E c := by
  have he : Even (2*t) := even_two_mul t
  have hn : 2*t ≤ 28 := by omega
  obtain ⟨u,⟨A,hA⟩,zu,pu⟩ := ring_coefficient he hn false
  obtain ⟨v,⟨B,hB⟩,zv,_⟩ := ring_coefficient he hn true
  refine ⟨A+B,u+v,?_,?_,?_⟩
  · intro h
    have lt : (∑ _ : Fin (2*t), (1:ℕ)) < 28 := by simp;omega
    rw [zu lt,zv lt]
  · rintro rfl
    obtain ⟨K,_,_,_,_,a,g,h⟩ := hall_order 0
    have := pu g.plane (fano_rich h)
    omega
  · intro X _ E c q p
    obtain ⟨o⟩ := p.vertex
    have eq := (tour_conversion p.symm lo).symm.trans (ring_copies p o (by omega))
    have cast := congrArg (Nat.cast : ℕ → ℤ) eq
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,hA p o,hB p o,card_univ,
      Fintype.card_fin,he.neg_one_pow,one_mul] at cast
    rw [cast,Polynomial.eval_add,Nat.cast_add]
    ring

theorem short_polynomial (lo : 3 ≤ t) (hi : t ≤ 13) :
    ∃ A : Polynomial ℤ, ∀ {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool}
      {q : ℕ}, Plane E c q → (cycleCount E t : ℤ) * (4 * t) = A.eval (q : ℤ) := by
  obtain ⟨A,k,z,_,h⟩ := cycle_formula lo (by omega)
  exact ⟨A,fun p => by simpa [z (by omega)] using h p⟩

theorem length28_formula :
    ∃ (A : Polynomial ℤ) (k : ℕ), 0 < k ∧
      ∀ {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
        Plane E c q → (cycleCount E 14 : ℤ) * 56 =
          A.eval (q : ℤ) + (k : ℤ) * fanoCount E c := by
  obtain ⟨A,k,_,pos,h⟩ := cycle_formula (t:=14) (by decide) (by decide)
  refine ⟨A,k,pos rfl,?_⟩
  intro X _ E c q p
  have u := h p
  norm_num at u
  exact u

theorem more_cycles_iff (p : Plane E c q) (r : Plane F z q) :
    cycleCount E 14 < cycleCount F 14 ↔ fanoCount E c < fanoCount F z := by
  obtain ⟨A,k,pos,h⟩ := length28_formula
  have u := h p
  have v := h r
  have ord : (cycleCount E 14 : ℤ) * 56 < (cycleCount F 14 : ℤ) * 56 ↔
      (fanoCount E c : ℤ) < fanoCount F z := by
    rw [u,v,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (by omega : 0 < (k:ℤ))]
  omega

theorem equal_cycles_iff (p : Plane E c q) (r : Plane F z q) :
    cycleCount E 14 = cycleCount F 14 ↔ fanoCount E c = fanoCount F z := by
  have h := more_cycles_iff p r
  have h' := more_cycles_iff r p
  omega

end Six
