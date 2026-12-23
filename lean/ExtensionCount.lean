import PlaneDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Int.Basic

/-! Injective maps of a prescribed two-coloured pattern. The count uses
a fixed value off the active set, so deleting an isolated vertex costs
exactly the order of its part. -/
noncomputable section
open Finset
open scoped Classical
namespace Six
variable {I X : Type} [DecidableEq I] {s : Finset I} {a b : I}
  {R : I → I → Prop} {d : I → Bool} {f : I → X}
  {E : X → X → Prop} {c : X → Bool} {o : X} {q : ℕ}

def adj (s : Finset I) (R : I → I → Prop) (a : I) := s.filter (R a)

structure Pattern (s : Finset I) (R : I → I → Prop) (d : I → Bool) : Prop where
  symm : ∀ ⦃i j⦄, i ∈ s → j ∈ s → R i j → R j i
  cross : ∀ ⦃i j⦄, i ∈ s → j ∈ s → R i j → d i ≠ d j

structure Fits (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) (f : I → X) : Prop where
  colour : ∀ i ∈ s, c (f i) = d i
  maps : ∀ ⦃i j⦄, i ∈ s → j ∈ s → R i j → E (f i) (f j)

structure Copy (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) (o : X) (f : I → X) : Prop
    extends Fits s R d E c f where
  unique : Set.InjOn f ↑s
  outside : ∀ i ∉ s, f i = o

/-- Identify a with b, then keep all vertices other than a. -/
def merge (R : I → I → Prop) (a b : I) (i j : I) : Prop :=
  R i j ∨ i = b ∧ R a j ∨ j = b ∧ R i a

def ready (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) (a : I) (f : I → X) (x : X) : Prop :=
  c x = d a ∧ ∀ i ∈ adj s R a, E x (f i)

variable [Fintype X]
def supply (q n : ℕ) := if n = 0 then q^2+q+1 else if n = 1 then q+1 else 1

theorem supply_card (p : Plane E c q) (r : Pattern (insert a s) R d)
    (h : Copy s R d E c o f) (small : (adj s R a).card ≤ 2) :
    (univ.filter (ready s R d E c a f)).card = supply q (adj s R a).card := by
  let T := adj s R a
  have opp : ∀ i ∈ T, d a ≠ c (f i) := by
    intro i hi
    obtain ⟨his,e⟩ := mem_filter.mp hi
    rw [h.colour i his]
    exact r.cross (mem_insert_self ..) (mem_insert_of_mem his) e
  change _ = supply q T.card
  change T.card ≤ 2 at small
  rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with ht|ht|ht
  · have hz : adj s R a = ∅ := card_eq_zero.mp ht
    rw [ht]
    have eq : univ.filter (ready s R d E c a f) = univ.filter (fun x => c x = d a) := by
      ext x
      simp [ready,hz]
    rw [eq]
    exact p.size _
  · obtain ⟨i,hi⟩ := card_eq_one.mp ht
    have ho := opp i (by rw [hi]; simp)
    have eq : univ.filter (ready s R d E c a f) = univ.filter (E (f i)) := by
      ext x
      change adj s R a = {i} at hi
      simp only [ready,mem_filter,mem_univ,true_and,hi,mem_singleton,forall_eq]
      exact ⟨fun z => p.symm z.2, fun ex => ⟨by
        have hx := p.cross ex
        revert ho hx
        cases d a <;> cases c (f i) <;> cases c x <;> simp,
        p.symm ex⟩⟩
    rw [eq,ht]
    exact p.degree _
  · obtain ⟨i,j,ne,he⟩ := card_eq_two.mp ht
    have hi : i ∈ T := by rw [he]; simp
    have hj : j ∈ T := by rw [he]; simp
    have co : c (f i) = c (f j) := by
      have e₁ := opp i hi
      have e₂ := opp j hj
      revert e₁ e₂
      cases d a <;> cases c (f i) <;> cases c (f j) <;> simp
    have nf : f i ≠ f j := fun e => ne (h.unique (mem_filter.mp hi).1 (mem_filter.mp hj).1 e)
    obtain ⟨z,⟨ei,ej⟩,onlyZ⟩ := p.pair _ _ nf co
    have cz : c z = d a := by
      have hn := (opp i hi).symm
      have hm := p.cross ei
      revert hn hm
      cases c (f i) <;> cases c z <;> cases d a <;> simp
    rw [ht]
    apply card_eq_one.mpr
    refine ⟨z,?_⟩
    ext x
    change adj s R a = {i,j} at he
    simp only [mem_filter,mem_univ,true_and,ready,he,forall_mem_insert,mem_singleton,forall_eq]
    exact ⟨fun v => onlyZ x ⟨p.symm v.2.1,p.symm v.2.2⟩,by rintro rfl; exact ⟨cz,p.symm ei,p.symm ej⟩⟩

theorem copy_merge_iff (p : Plane E c q) (r : Pattern (insert a s) R d)
    (hb : b ∈ s) (hd : d b = d a) :
    Copy s (merge R a b) d E c o f ↔ Copy s R d E c o f ∧ ready s R d E c a f (f b) := by
  constructor
  · intro u
    exact ⟨⟨⟨u.colour,fun _ _ h k e => u.maps h k (.inl e)⟩,u.unique,u.outside⟩,
      (u.colour _ hb).trans hd,fun _ hj =>
      u.maps hb (mem_filter.mp hj).1 (.inr (.inl ⟨rfl,(mem_filter.mp hj).2⟩))⟩
  · rintro ⟨u,_,t⟩
    refine ⟨⟨u.colour,?_⟩,u.unique,u.outside⟩
    intro i j hi hj e
    rcases e with e|⟨rfl,e⟩|⟨rfl,e⟩
    · exact u.maps hi hj e
    · exact t _ (mem_filter.mpr ⟨hj,e⟩)
    · exact p.symm (t _ (mem_filter.mpr ⟨hi,r.symm (mem_insert_of_mem hi) (mem_insert_self ..) e⟩))


variable [Fintype I]
def copies (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) (o : X) :=
  univ.filter (Copy s R d E c o)

@[simp] theorem mem_copies : f ∈ copies s R d E c o ↔ Copy s R d E c o f := by simp [copies]

def mates (s : Finset I) (d : I → Bool) (a : I) := s.filter (fun i => d i = d a)

def free (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) (a : I) (f : I → X) :=
  (univ.filter (ready s R d E c a f)).filter (fun x => x ∉ s.image f)

omit [Fintype I] in
theorem split_choices (p : Plane E c q) (r : Pattern (insert a s) R d)
    (small : (adj s R a).card ≤ 2) (h : Copy s R d E c o f) :
    (free s R d E c a f).card + (∑ b ∈ mates s d a, if ready s R d E c a f (f b)
      then 1 else 0) = supply q (adj s R a).card := by
  let T := univ.filter (ready s R d E c a f)
  let J := (mates s d a).filter fun b => ready s R d E c a f (f b)
  have eq : J.image f = T.filter (fun x => x ∈ s.image f) := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨hb,hr⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,mem_image_of_mem _ (mem_filter.mp hb).1⟩
    · intro hx
      obtain ⟨ht,hi⟩ := mem_filter.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
      have hr := (mem_filter.mp ht).2
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,(h.colour _ hb).symm.trans hr.1⟩,hr⟩,rfl⟩
  have hin : Set.InjOn f ↑J := fun _ hj _ hk =>
    h.unique (mem_filter.mp (mem_filter.mp hj).1).1 (mem_filter.mp (mem_filter.mp hk).1).1
  have hcard : J.card = (T.filter fun x => x ∈ s.image f).card := (card_image_iff.mpr hin).symm.trans (congrArg Finset.card eq)
  rw [←card_filter, hcard,add_comm, ←supply_card p r h small]
  exact card_filter_add_card_filter_not (s:=T) (fun x => x ∈ s.image f)

def setAt (f : I → X) (a : I) (x : X) (i : I) := if i = a then x else f i
omit [Fintype X] [Fintype I] in
@[simp] theorem setAt_same (f : I → X) (a : I) (x : X) : setAt f a x a = x := if_pos rfl
omit [Fintype X] [Fintype I] in
theorem setAt_else (f : I → X) (x : X) (hi : b ≠ a) : setAt f a x b = f b := if_neg hi

omit [Fintype I] in
theorem insert_copy (p : Plane E c q) (r : Pattern (insert a s) R d) (ha : a ∉ s)
    (h : Copy s R d E c o f) {x : X} (hx : x ∈ free s R d E c a f) :
    Copy (insert a s) R d E c o (setAt f a x) := by
  obtain ⟨ht,hn⟩ := mem_filter.mp hx
  obtain ⟨hx,hr⟩ := (mem_filter.mp ht).2
  have he : ∀ i ∈ s, setAt f a x i = f i :=
    fun _ hi => setAt_else f x (ne_of_mem_of_not_mem hi ha)
  have no : ∀ i ∈ s, x ≠ f i := fun _ hi eq => hn (eq.symm ▸ mem_image_of_mem f hi)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [setAt_same]
    · rw [he i hi,h.colour _ hi]
  · intro i j hi hj e
    have t := r.symm hi hj e
    have u := r.cross hi hj e
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
    · exact (u (congrArg d (hi.trans hj.symm))).elim
    · subst i; rw [setAt_same,he j hj]; exact hr j (mem_filter.mpr ⟨hj,e⟩)
    · subst j; rw [setAt_same,he i hi]; exact p.symm (hr i (mem_filter.mpr ⟨hi,t⟩))
    · rw [he i hi,he j hj]; exact h.maps hi hj e
  · intro i hi j hj eq
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact hi.trans hj.symm
    · rw [hi,setAt_same,he _ hj] at eq;exact (no j hj eq).elim
    · rw [hj,setAt_same,he _ hi] at eq;exact (no i hi eq.symm).elim
    · rw [he _ hi,he _ hj] at eq;exact h.unique hi hj eq
  · intro i hi
    rw [setAt_else f _ (show i ≠ a from fun e => hi (mem_insert.mpr (.inl e)))]
    exact h.outside _ (fun h' => hi (mem_insert_of_mem h'))


omit [Fintype I] in
theorem rem_copy (ha : a ∉ s) (h : Copy (insert a s) R d E c o f) :
    Copy s R d E c o (setAt f a o) ∧ f a ∈ free s R d E c a (setAt f a o) := by
  have he : ∀ i ∈ s, setAt f a o i = f i :=
    fun _ hi => setAt_else _ _ (ne_of_mem_of_not_mem hi ha)
  have sub := subset_insert a s
  have mem : a ∈ insert a s := mem_insert_self ..
  constructor
  · refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i hi;rw [he _ hi,h.colour _ (sub hi)]
    · intro i j hi hj e;rw [he _ hi,he _ hj];exact h.maps (sub hi) (sub hj) e
    · intro i hi j hj e;rw [he _ hi,he _ hj] at e;exact h.unique (sub hi) (sub hj) e
    · intro i hi
      by_cases e : i = a
      · rw [e,setAt_same]
      · rw [setAt_else _ _ e]
        exact h.outside i (by simp [e,hi])
  · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.colour _ mem,?_⟩,?_⟩
    · intro i hi
      obtain ⟨k,e⟩ := mem_filter.mp hi
      rw [he _ k]; exact h.maps mem (sub k) e
    · intro m
      obtain ⟨i,hi,e⟩ := mem_image.mp m
      rw [he _ hi] at e
      exact ne_of_mem_of_not_mem hi ha (h.unique (sub hi) mem e)

theorem extend_count (p : Plane E c q) (r : Pattern (insert a s) R d)
    (ha : a ∉ s) (o : X) :
    (copies (insert a s) R d E c o).card =
    ∑ f ∈ copies s R d E c o, (free s R d E c a f).card := by
  rw [← card_sigma]
  refine card_bij' (fun f _ => ⟨setAt f a o, f a⟩)
      (fun z _ => setAt z.1 a z.2) ?_ ?_ ?_ ?_
  · intro f hf
    obtain ⟨he,hx⟩ := rem_copy ha (mem_copies.mp hf)
    exact mem_sigma.mpr ⟨mem_copies.mpr he,hx⟩
  · intro z hz
    obtain ⟨hf,hx⟩ := mem_sigma.mp hz
    exact mem_copies.mpr (insert_copy p r ha (mem_copies.mp hf) hx)
  · intro f hf
    funext i
    by_cases e : i = a <;> simp [setAt,e]
  · rintro ⟨f,x⟩ h
    have hf : f a = o := (mem_copies.mp (mem_sigma.mp h).1).outside a ha
    have eq : setAt (setAt f a x) a o = f := by
      funext i
      by_cases e : i = a <;> simp [setAt,e,hf]
    simp [eq]


theorem extension_identity (p : Plane E c q) (r : Pattern (insert a s) R d)
    (ha : a ∉ s) (small : (adj s R a).card ≤ 2) (o : X) :
    (copies (insert a s) R d E c o).card +
      (∑ b ∈ mates s d a, (copies s (merge R a b) d E c o).card) =
      (copies s R d E c o).card * supply q (adj s R a).card := by
  have eq : ∀ b ∈ mates s d a, (copies s (merge R a b) d E c o).card =
      ∑ f ∈ copies s R d E c o, if ready s R d E c a f (f b) then 1 else 0 := by
    intro b hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    rw [←card_filter]
    apply congrArg Finset.card
    ext f
    rw [mem_filter,mem_copies,mem_copies,copy_merge_iff p r hb hd]
  rw [extend_count p r ha, sum_congr rfl eq, sum_comm (s:=mates s d a), ←sum_add_distrib]
  calc
    _ = ∑ _f ∈ copies s R d E c o, supply q (adj s R a).card := by
      apply sum_congr rfl
      intro f hf
      exact split_choices p r small (mem_copies.mp hf)
    _ = _ := by simp [sum_const]
end Six
