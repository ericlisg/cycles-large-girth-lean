import PatternDefs
import Mathlib.Data.Fin.VecNotation

/-! A closed walk of length 28 on a Fano plane which traverses every incidence. -/
open Finset
namespace Six
namespace FanoTour

private abbrev Label := Fin 7 ⊕ Fin 7

/-- Write the Fano plane cyclically: line L j joins P j, P (j+1) and P (j+3). -/
private def P : Fin 7 → Fin 7 := ![0, 1, 3, 2, 5, 6, 4]
private def L : Fin 7 → Fin 7 := ![0, 3, 5, 6, 2, 4, 1]

/-- The first seven pairs advance by one, the last seven by three. -/
private def pairIdx (i : Fin 28) : Fin 7 :=
  Fin.ofNat 7 (if i.val < 14 then i.val / 2 else 3 * (i.val / 2))

private def label (i : Fin 28) : Label :=
  if i.val % 2 = 0 then .inl (P (pairIdx i)) else .inr (L (pairIdx i))

private def link : Label → Label → Prop
  | .inl x, .inr y => block y x
  | .inr y, .inl x => block y x
  | _, _ => False

private instance (j i : Fin 7) : Decidable (block j i) := by
  unfold block
  split <;> infer_instance

private instance (u v : Label) : Decidable (link u v) := by
  cases u <;> cases v <;> simp only [link] <;> infer_instance

private theorem links : ∀ i, link (label i) (label (succIdx i)) := by decide +kernel

private def prev (i : Fin 28) := Fin.ofNat 28 (i.val + 27)

/-- Find the same vertex in the other half. Here 5 is the inverse of 3 mod 7. -/
private def mate (i : Fin 28) : Fin 28 :=
  let j := (pairIdx i).val
  Fin.ofNat 28 (2 * (if i.val < 14 then 7 + (5 * j) % 7 else j) + i.val % 2)

private def extra (i : Fin 28) : Fin 28 :=
  if i.val % 2 = 0 then prev (mate i) else succIdx (mate i)

private theorem neighbours : ∀ i,
    label (mate i) = label i ∧
    (succIdx (mate i) = extra i ∨ succIdx (extra i) = mate i) ∧
    succIdx (prev i) = i ∧
    label (prev i) ≠ label (succIdx i) ∧
    label (prev i) ≠ label (extra i) ∧
    label (succIdx i) ≠ label (extra i) := by decide +kernel

variable {F : Type} [Field F] {a : F → F → F}
  {p : Fin 7 → Pt F} {l : Fin 7 → Ln F}

private theorem realize (h : ∀ i j, block j i → inc a (p i) (l j))
    (u v : Label) (e : link u v) : edge a (Sum.map p l u) (Sum.map p l v) := by
  cases u <;> cases v
  · exact False.elim e
  · exact h _ _ e
  · exact h _ _ e
  · exact False.elim e

private theorem fits (h : ∀ i j, block j i → inc a (p i) (l j)) :
    Fits univ ringRel (ringSide false) (edge a) side (fun i => Sum.map p l (label i)) := by
  constructor
  · intro i _
    unfold label ringSide
    split <;> rfl
  · rintro i j _ _ (rfl|rfl)
    · exact realize h _ _ (links _)
    · apply realize h
      have e := links j
      revert e
      cases label j <;> cases label (succIdx j) <;> exact id

open scoped Classical in
private theorem core {X : Type} (g : Label → X) (hg : Function.Injective g) :
    Core (arcImage univ ringRel (fun i => g (label i)))
      (univ.image (fun i => g (label i))) := by
  let f := fun i => g (label i)
  refine ⟨image_nonempty.mpr univ_nonempty, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨hm, he, hp, n₁, n₂, n₃⟩ := neighbours i
  have count : ({f (prev i), f (succIdx i), f (extra i)} : Finset X).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, hg.ne n₁, hg.ne n₂, hg.ne n₃, rfl⟩
  have member (j k : Fin 28) (hj : label j = label i) (e : ringRel j k) :
      f k ∈ adj (univ.image f) (arcImage univ ringRel f) (f i) := by
    refine mem_filter.mpr ⟨mem_image_of_mem f (mem_univ _), ?_⟩
    exact ⟨j, mem_univ _, k, mem_univ _, congrArg g hj, rfl, e⟩
  rw [← count]
  apply card_le_card
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨member i _ rfl (.inr hp), member i _ rfl (.inl rfl), member _ _ hm he⟩

end FanoTour

open FanoTour in
/-- A Fano configuration gives a closed 28-walk whose used edges have minimum degree three. -/
theorem fano_rich {F : Type} [Field F] {a : F → F → F} (h : Fano (inc a)) :
    Rich (univ : Finset (Fin 28)) ringRel (ringSide false) (edge a) side := by
  obtain ⟨p, l, hp, hl, hpl⟩ := h
  exact ⟨_, fits hpl, core (Sum.map p l) (Sum.map_injective.mpr ⟨hp, hl⟩)⟩

end Six
