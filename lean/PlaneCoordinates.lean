import PlaneDefs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

/-! Finite incidence planes obtained from additive maps with distinct slopes. -/
noncomputable section
open Finset
open scoped Classical
namespace Six

variable {F : Type} [Field F] [Fintype F] {a : F → F → F}

namespace Coordinates

/-- The intercept of the line of direction d through (x,y).
The vertical direction has intercept x. -/
def intercept (a : F → F → F) (x y : F) : Option F → F
| none => x
| some m => y - a m x

omit [Fintype F] in
theorem affine_iff (x y b : F) (d : Option F) :
    inc a (.inr (x,y)) (some (d,b)) ↔ intercept a x y d = b := by
  cases d with
  | none => exact Iff.rfl
  | some m => exact sub_eq_iff_eq_add'.symm

omit [Fintype F] in
theorem joinInfinity (d : Option F) (x y : F) :
    ∃! l, inc a (.inl d) l ∧ inc a (.inr (x,y)) l := by
  refine ⟨some (d,intercept a x y d), ⟨rfl, (affine_iff _ _ _ _).mpr rfl⟩, ?_⟩
  rintro (_|⟨e,b⟩) ⟨h₁,h₂⟩
  · exact False.elim h₂
  · change d = e at h₁
    subst e
    rw [(affine_iff _ _ _ _).mp h₂]

theorem joinAffine (ha : Good a) (x y u v : F)
    (h : (x,y) ≠ (u,v)) :
    ∃! l, inc a (.inr (x,y)) l ∧ inc a (.inr (u,v)) l := by
  by_cases he : x = u
  · subst u
    refine ⟨some (none,x), ⟨rfl,rfl⟩, ?_⟩
    rintro (_|⟨(_|m),b⟩) ⟨h₁,h₂⟩
    · exact False.elim h₁
    · change x = b at h₁
      rw [h₁]
    · have h' : y = v := Eq.trans (show y = a m x + b from h₁)
        (show v = a m x + b from h₂).symm
      exact (h (by rw [h'])).elim
  · have inj := ha.2 _ (sub_ne_zero.mpr he)
    obtain ⟨m,hm⟩ := Finite.surjective_of_injective inj (y-v)
    have hh : a m (x-u) = y-v := hm
    rw [ha.1] at hh
    have heq : y - a m x = v - a m u := sub_eq_sub_iff_sub_eq_sub.mpr hh.symm
    refine ⟨some (some m,y-a m x), ⟨sub_eq_iff_eq_add'.mp rfl,
      sub_eq_iff_eq_add'.mp heq.symm⟩, ?_⟩
    rintro (_|⟨(_|n),b⟩) ⟨h₁,h₂⟩
    · exact False.elim h₁
    · exact (he (Eq.trans (show x = b from h₁) (show u = b from h₂).symm)).elim
    · have p₁ : y - a n x = b := sub_eq_iff_eq_add'.mpr h₁
      have p₂ : v - a n u = b := sub_eq_iff_eq_add'.mpr h₂
      have hnm : n = m := by
        apply inj
        change a n (x-u) = a m (x-u)
        rw [ha.1,ha.1,hh]
        exact (sub_eq_sub_iff_sub_eq_sub.mp (p₁.trans p₂.symm)).symm
      subst n
      rw [p₁]

theorem join (ha : Good a) (p t : Pt F) (hne : p ≠ t) :
    ∃! l, inc a p l ∧ inc a t l := by
  rcases p with d|⟨x,y⟩ <;> rcases t with e|⟨u,v⟩
  · refine ⟨none,⟨trivial,trivial⟩,?_⟩
    rintro (_|⟨f,b⟩) ⟨h₁,h₂⟩
    · rfl
    · exact (hne (congrArg Sum.inl (Eq.trans (show d = f from h₁)
        (show e = f from h₂).symm))).elim
  · exact joinInfinity d u v
  · simp only [and_comm (a:=inc a (.inr (x,y)) _)]
    exact joinInfinity e x y
  · exact joinAffine ha x y u v (fun eq => hne (congrArg Sum.inr eq))

omit [Fintype F] in
theorem difference (ha : Good a) {m n : F} (hmn : m ≠ n) :
    Function.Injective (fun x => a m x - a n x) := by
  intro x y he
  by_contra hxy
  have e : a m (x-y) = a n (x-y) := by
    rw [ha.1,ha.1]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  exact hmn (ha.2 _ (sub_ne_zero.mpr hxy) e)

theorem meet_exists (ha : Good a) (l r : Ln F) :
    ∃ p, inc a p l ∧ inc a p r := by
  rcases l with _|⟨d,b⟩ <;> rcases r with _|⟨e,c⟩
  · exact ⟨.inl none,trivial,trivial⟩
  · exact ⟨.inl e,trivial,rfl⟩
  · exact ⟨.inl d,rfl,trivial⟩
  · rcases d with _|m <;> rcases e with _|n
    · exact ⟨.inl none,rfl,rfl⟩
    · exact ⟨.inr (b,a n b+c),rfl,rfl⟩
    · exact ⟨.inr (c,a m c+b),rfl,rfl⟩
    · by_cases h : m = n
      · subst n
        exact ⟨.inl (some m),rfl,rfl⟩
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective (difference ha h) (c-b)
      have e' : a m x + b = a n x + c := by
        rw [add_comm (a n x)]
        exact sub_eq_sub_iff_add_eq_add.mp hx
      exact ⟨.inr (x,a m x+b),rfl,e'⟩

theorem meet (ha : Good a) (l r : Ln F) (hne : l ≠ r) :
    ∃! p, inc a p l ∧ inc a p r := by
  obtain ⟨p,hp⟩ := meet_exists ha l r
  refine ⟨p,hp,?_⟩
  intro t ht
  by_contra h
  exact hne ((join ha t p h).unique ⟨ht.1,hp.1⟩ ⟨ht.2,hp.2⟩)

theorem common (ha : Good a) (x y : V F) (hne : x ≠ y) (hs : side x = side y) :
    ∃! z, edge a x z ∧ edge a y z := by
  rcases x with p|l <;> rcases y with t|r
  · obtain ⟨j,hj,hu⟩ := join ha p t (fun e => hne (congrArg Sum.inl e))
    refine ⟨.inr j,hj,?_⟩
    rintro (s|m) h
    · exact False.elim h.1
    · exact congrArg Sum.inr (hu m h)
  · cases hs
  · cases hs
  · obtain ⟨s,hs',hu⟩ := meet ha l r (fun e => hne (congrArg Sum.inr e))
    refine ⟨.inl s,hs',?_⟩
    rintro (u|m) h
    · exact congrArg Sum.inl (hu u h)
    · exact False.elim h.1


omit [Field F] in
theorem side_size (b : Bool) :
    (univ.filter fun x : V F => side x = b).card =
      Fintype.card F ^ 2 + Fintype.card F + 1 := by
  cases b
  · have he : univ.filter (fun x : V F => side x = false) =
        (univ : Finset (Pt F)).image Sum.inl := by
      ext x
      rw [mem_filter]
      cases x <;> simp [side]
    rw [he,card_image_of_injective _ Sum.inl_injective,card_univ]
    simp only [Pt,Fintype.card_sum,Fintype.card_option,Fintype.card_prod]
    ring
  · have he : univ.filter (fun x : V F => side x = true) =
        (univ : Finset (Ln F)).image Sum.inr := by
      ext x
      rw [mem_filter]
      cases x <;> simp [side]
    rw [he,card_image_of_injective _ Sum.inr_injective,card_univ]
    simp only [Ln,Fintype.card_option,Fintype.card_prod]
    ring

/-- This parametrizes the neighbors without appealing to a regularity axiom. -/
def neighbor (a : F → F → F) : V F → Option F → V F
| .inl (.inl _), none => .inr none
| .inl (.inl d), some b => .inr (some (d,b))
| .inl (.inr (x,y)), d => .inr (some (d,intercept a x y d))
| .inr none, d => .inl (.inl d)
| .inr (some (d,_)), none => .inl (.inl d)
| .inr (some (none,b)), some y => .inl (.inr (b,y))
| .inr (some (some m,b)), some x => .inl (.inr (x,a m x+b))

omit [Fintype F] in
theorem neighbor_inj (x : V F) : Function.Injective (neighbor a x) := by
  rintro (u|u) (v|v) e <;>
    rcases x with ((d|⟨t,y⟩)|(_|⟨(_|m),b⟩)) <;>
    simp_all only [neighbor,Sum.inl.injEq,Sum.inr.injEq,Option.some.injEq,
      Prod.mk.injEq,true_and,reduceCtorEq]

omit [Fintype F] in
theorem neighbor_edge (x : V F) (u : Option F) : edge a x (neighbor a x u) := by
  rcases x with (d|⟨t,y⟩)|(_|⟨e,b⟩)
  · cases u
    · trivial
    · rfl
  · exact (affine_iff _ _ _ _).mpr rfl
  · trivial
  · rcases u with _|k
    · rfl
    · cases e <;> rfl

omit [Fintype F] in
theorem neighbor_surj (x z : V F) (h : edge a x z) : ∃ u, neighbor a x u = z := by
  rcases x with p|l <;> rcases z with t|r
  · exact False.elim h
  · rcases p with d|⟨u,v⟩ <;> rcases r with _|⟨e,b⟩
    · exact ⟨none,rfl⟩
    · change d = e at h
      subst e
      exact ⟨some b,rfl⟩
    · exact False.elim h
    · refine ⟨e,?_⟩
      rw [neighbor,(affine_iff _ _ _ _).mp h]
  · rcases t with d|⟨u,v⟩ <;> rcases l with _|⟨e,b⟩
    · exact ⟨d,rfl⟩
    · change d = e at h
      subst e
      exact ⟨none,rfl⟩
    · exact False.elim h
    · cases e with
      | none =>
        change u = b at h
        subst u
        exact ⟨some v,rfl⟩
      | some m =>
        change v = a m u+b at h
        subst v
        exact ⟨some u,rfl⟩
  · exact False.elim h

theorem degree (x : V F) :
    (univ.filter (edge a x)).card = Fintype.card F + 1 := by
  have e : univ.filter (edge a x) = univ.image (neighbor a x) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact neighbor_surj x y
    · rintro ⟨u,rfl⟩
      exact neighbor_edge x u
  rw [e,card_image_of_injective _ (neighbor_inj _),card_univ,Fintype.card_option]

end Coordinates

theorem Good.plane (ha : Good a) :
    Plane (edge a) side (Fintype.card F) := by
  refine ⟨?_,?_,Coordinates.side_size,Coordinates.degree,Coordinates.common ha⟩
  · rintro (p|l) (t|r) h <;> exact h
  · rintro (p|l) (t|r) h <;> simp [edge,side] at h ⊢

end Six
