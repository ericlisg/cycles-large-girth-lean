import CoreModel

noncomputable section
open Finset
open scoped Classical
namespace Six
variable {I X : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool}
  {E : X → X → Prop} {c : X → Bool} {q : ℕ}

/-- Number of labelled Fano subplanes. Part colours are fixed. -/
def fanoCount [Fintype X] (E : X → X → Prop) (c : X → Bool) : ℕ :=
  (univ.filter fun u : Label → X => Function.Injective u ∧
    ∀ i, c (u i) = ink i ∧ ∀ j, link i j → E (u i) (u j)).card

theorem Model.count [Fintype I] [DecidableEq I] [Fintype X] {g : Label → I}
    (m : Model s R d g) (E : X → X → Prop) (c : X → Bool) (o : X) :
    (copies s R d E c o).card = fanoCount E c := by
  unfold fanoCount
  apply card_bij (fun f _ => f ∘ g)
  · intro f hf
    have u := mem_copies.mp hf
    refine mem_filter.mpr ⟨mem_univ _,fun i j e => m.inj
      (u.unique (m.mem i) (m.mem j) e),fun i => ⟨?_,?_⟩⟩
    · exact (u.colour _ (m.mem i)).trans (m.colour i)
    · exact fun j e => u.maps (m.mem i) (m.mem j) ((m.edge i j).mpr e)
  · intro f hf h hh eq
    funext x
    by_cases hx : x ∈ s
    · obtain ⟨i,rfl⟩ := m.onto x hx
      exact congrFun eq i
    · rw [(mem_copies.mp hf).outside _ hx,(mem_copies.mp hh).outside _ hx]
  · intro u hu
    obtain ⟨iu,he⟩ := (mem_filter.mp hu).2
    let f := Function.extend g u (fun _ => o)
    have val (i) : f (g i) = u i := m.inj.extend_apply _ _ _
    refine ⟨f,mem_copies.mpr ⟨⟨?_,?_⟩,?_,?_⟩,funext val⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := m.onto x hx
      rw [val,m.colour,(he i).1]
    · intro x y hx hy r
      obtain ⟨i,rfl⟩ := m.onto x hx
      obtain ⟨j,rfl⟩ := m.onto y hy
      rw [val,val]
      exact (he i).2 j ((m.edge i j).mp r)
    · intro x hx y hy e
      obtain ⟨i,rfl⟩ := m.onto x hx
      obtain ⟨j,rfl⟩ := m.onto y hy
      rw [val,val] at e
      exact congrArg g (iu e)
    · intro x hx
      have hn : ¬ ∃ i, g i = x := by
        rintro ⟨i,rfl⟩
        exact hx (m.mem i)
      simp [f,hn]

theorem Plane.core_min [Fintype X] (p : Plane E c q) {T : Finset X}
    (h : Core E T) : 14 ≤ T.card := by
  by_cases e : T.card ≤ 14
  · exact (model_of_core (R:=E) (d:=c) ⟨fun _ _ _ _ => p.symm,fun _ _ _ _ => p.cross⟩ h e (p.thin T)).1.ge
  · omega

theorem Rich.model [Fintype X] (p : Plane E c q) (pat : Pattern s R d)
    (h : Core R s) (hs : s.card ≤ 14) (r : Rich s R d E c) : ∃ g, Model s R d g := by
  obtain ⟨f,hf,core⟩ := r
  have lb := p.core_min (core.mono hf.sub)
  have inj := card_image_iff.mp (le_antisymm card_image_le (hs.trans lb))
  exact (model_of_core pat h hs (hf.thin inj p)).2

theorem has_fano [Fintype X] : 0 < fanoCount E c ↔
    ∃ u : Label → X, Function.Injective u ∧
      ∀ i, c (u i) = ink i ∧ ∀ j, link i j → E (u i) (u j) := by
  simp only [fanoCount,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

theorem fanoCount_pos_iff {F : Type} [Field F] [Fintype F] {a : F → F → F} :
    0 < fanoCount (edge a) side ↔ Fano (inc a) := by
  rw [has_fano]
  constructor
  · rintro ⟨u,iu,he⟩
    have pt (i : Fin 7) : ∃ x, u (.inl i) = Sum.inl x := by
      have hc : side (u (.inl i)) = false := (he (.inl i)).1
      cases e : u (.inl i)
      · exact ⟨_,rfl⟩
      · rw [e] at hc;contradiction
    have ln (j : Fin 7) : ∃ x, u (.inr j) = Sum.inr x := by
      have hc : side (u (.inr j)) = true := (he (.inr j)).1
      cases e : u (.inr j)
      · rw [e] at hc;contradiction
      · exact ⟨_,rfl⟩
    choose p hp using pt
    choose l hl using ln
    refine ⟨p,l,?_,?_,?_⟩
    · intro i j e
      apply Sum.inl.inj (β:=Fin 7)
      apply iu
      rw [hp,hp,e]
    · intro i j e
      apply Sum.inr.inj (α:=Fin 7)
      apply iu
      rw [hl,hl,e]
    · intro i j e
      have h := (he (.inl i)).2 (.inr j) e
      rw [hp,hl] at h
      exact h
  · rintro ⟨p,l,ip,il,h⟩
    refine ⟨Sum.map p l,Sum.map_injective.mpr ⟨ip,il⟩,?_⟩
    rintro (i|i) <;> refine ⟨rfl,?_⟩ <;> rintro (j|j) e
    · contradiction
    · exact h i j e
    · exact h j i e
    · contradiction

end Six
