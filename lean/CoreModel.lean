import Pencil
import FoldPattern

/-! The first pattern on which a plane can have its own count. -/
noncomputable section
open Finset
open scoped Classical
namespace Six
open SmallCore

abbrev Label := Fin 7 ⊕ Fin 7

def ink : Label → Bool
  | .inl _ => false
  | .inr _ => true

def link : Label → Label → Prop
  | .inl i, .inr j => block j i
  | .inr j, .inl i => block j i
  | _, _ => False

private instance (j i : Fin 7) : Decidable (block j i) := by
  unfold block
  split <;> infer_instance

private theorem hasLine : ∀ i, ∃ j, block j i := by decide +kernel
private theorem hasPoint : ∀ j, ∃ i, block j i := by decide +kernel
private theorem rectangle : ∀ i j, ¬ block j i →
    ∃ k t, i ≠ k ∧ j ≠ t ∧ block j k ∧ block t i ∧ block t k := by decide +kernel

variable {I X : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool}
  {E : X → X → Prop} {c : X → Bool} {q : ℕ}

def incidence (s : Finset I) (R : I → I → Prop) (d : I → Bool) (x y : I) : Prop :=
  (x ∈ s ∧ d x = false) ∧ (y ∈ s ∧ d y = true) ∧ R x y

theorem Plane.thin [Fintype X] (p : Plane E c q) (T : Finset X) :
    Thin (incidence T E c) := by
  rintro x y l m hn ⟨⟨_,hx⟩,_,a⟩ ⟨⟨_,hy⟩,_,b⟩ ⟨_,_,u⟩ ⟨_,_,v⟩
  exact (p.pair x y hn (hx.trans hy.symm)).unique ⟨a,b⟩ ⟨u,v⟩

theorem Fits.thin [Fintype X] {f : I → X} (h : Fits s R d E c f)
    (inj : Set.InjOn f ↑s) (p : Plane E c q) : Thin (incidence s R d) := by
  rintro x y l m hn ⟨⟨hx,ux⟩,⟨hl,_⟩,a⟩ ⟨⟨hy,uy⟩,_,b⟩ ⟨_,⟨hm,_⟩,u⟩ ⟨_,_,v⟩
  have diff : f x ≠ f y := fun e => hn (inj hx hy e)
  have same : c (f x) = c (f y) := by rw [h.colour _ hx,h.colour _ hy,ux,uy]
  exact inj hl hm ((p.pair _ _ diff same).unique
    ⟨h.maps hx hl a,h.maps hy hl b⟩ ⟨h.maps hx hm u,h.maps hy hm v⟩)

structure Model (s : Finset I) (R : I → I → Prop) (d : I → Bool) (g : Label → I) : Prop where
  inj : Function.Injective g
  mem : ∀ i, g i ∈ s
  onto : ∀ x ∈ s, ∃ i, g i = x
  colour : ∀ i, d (g i) = ink i
  edge : ∀ i j, R (g i) (g j) ↔ link i j

set_option maxHeartbeats 800000 in
theorem model_of_core (pat : Pattern s R d) (h : Core R s) (hs : s.card ≤ 14)
    (ht : Thin (incidence s R d)) :
    s.card = 14 ∧ ∃ g, Model s R d g := by
  let P := s.filter fun i => d i = false
  let L := s.filter fun i => d i = true
  have size : P.card + L.card = s.card := by
    simpa [P,L] using card_filter_add_card_filter_not (s:=s) (fun i => d i = false)
  have hp (i) (hi : i ∈ P) : 3 ≤ (L.filter (incidence s R d i)).card := by
    obtain ⟨mi,ci⟩ := mem_filter.mp hi
    refine (h.2 i mi).trans (card_le_card ?_)
    intro j hj
    obtain ⟨mj,e⟩ := mem_filter.mp hj
    have cj : d j = true := Bool.eq_true_of_not_eq_false (fun z => pat.cross mi mj e (ci.trans z.symm))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mj,cj⟩,⟨mi,ci⟩,⟨mj,cj⟩,e⟩
  have hl (j) (hj : j ∈ L) :
      3 ≤ (P.filter (fun i => incidence s R d i j)).card := by
    obtain ⟨mj,cj⟩ := mem_filter.mp hj
    refine (h.2 j mj).trans (card_le_card ?_)
    intro i hi
    obtain ⟨mi,e⟩ := mem_filter.mp hi
    have ci : d i = false := Bool.eq_false_of_not_eq_true (fun z => pat.cross mj mi e (cj.trans z.symm))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mi,ci⟩,⟨mi,ci⟩,⟨mj,cj⟩,pat.symm mj mi e⟩
  have ne : P.Nonempty := by
    obtain ⟨i,hi⟩ := h.1
    cases e : d i
    · exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
    · have lb := hl i (mem_filter.mpr ⟨hi,e⟩)
      exact (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) lb)).mono (filter_subset _ _)
  obtain ⟨n,cfg⟩ := SmallCore.size ht (size.le.trans hs) ne hp hl
  obtain ⟨p,l,ip,il,b⟩ := cfg.pattern ne
  have cp (i) : p i ∈ s ∧ d (p i) = false := by
    obtain ⟨j,hj⟩ := hasLine i
    exact (b i j hj).1
  have cl (j) : l j ∈ s ∧ d (l j) = true := by
    obtain ⟨i,hi⟩ := hasPoint j
    exact (b i j hi).2.1
  have iffB (i j) : R (p i) (l j) ↔ block j i := by
    refine ⟨fun e => ?_,fun v => (b i j v).2.2⟩
    by_contra bad
    obtain ⟨k,t,hk,ht',u,v,w⟩ := rectangle i j bad
    exact ht' (il (ht _ _ _ _ (ip.ne hk) ⟨cp i,cl j,e⟩ (b k j u) (b i t v) (b k t w)))
  let g := Sum.elim p l
  have mem : ∀ i, g i ∈ s
    | .inl i => (cp i).1
    | .inr j => (cl j).1
  have col : ∀ i, d (g i) = ink i
    | .inl i => (cp i).2
    | .inr j => (cl j).2
  have inj : Function.Injective g := by
    intro i j e
    have eq := (col i).symm.trans ((congrArg d e).trans (col j))
    cases i <;> cases j
    · exact congrArg Sum.inl (ip e)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (il e)
  refine ⟨by omega,g,inj,mem,?_,col,?_⟩
  · have sub : univ.image g ⊆ s := image_subset_iff.mpr (fun i _ => mem i)
    have eq : univ.image g = s := eq_of_subset_of_card_le sub (by
      rw [card_image_of_injective _ inj,card_univ]
      simpa [Label] using hs)
    intro x hx
    obtain ⟨i,_,e⟩ := mem_image.mp (eq.symm ▸ hx : x ∈ univ.image g)
    exact ⟨i,e⟩
  · have same (i j) (e : ink i = ink j) : ¬ R (g i) (g j) :=
      fun a => pat.cross (mem i) (mem j) a ((col i).trans (e.trans (col j).symm))
    rintro (i|i) (j|j)
    · exact iff_false_intro (same _ _ rfl)
    · exact iffB i j
    · exact (Iff.intro (pat.symm (mem (.inr i)) (mem (.inl j)))
        (pat.symm (mem (.inl j)) (mem (.inr i)))).trans (iffB j i)
    · exact iff_false_intro (same _ _ rfl)

end Six
