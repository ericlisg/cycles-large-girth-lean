import PatternDefs

noncomputable section
open Finset
open scoped Classical
namespace Six
variable {I X : Type} [DecidableEq I] {s : Finset I} {a b : I}
  {R : I → I → Prop} {d : I → Bool} {f : I → X}
  {E : X → X → Prop} {c : X → Bool} {w : I → ℕ}

/-- When identifying two vertices, add their weights. -/
structure Budget (s : Finset I) (R : I → I → Prop) (w : I → ℕ) : Prop where
  pos : ∀ i ∈ s, 1 ≤ w i
  cover : ∀ i ∈ s, (adj s R i).card ≤ 2 * w i

def addAt (w : I → ℕ) (a b i : I) := w i + if i = b then w a else 0

theorem sum_addAt (w : I → ℕ) (ha : a ∉ s) (hb : b ∈ s) :
    ∑ i ∈ s, addAt w a b i = ∑ i ∈ insert a s, w i := by
  simp [addAt,sum_add_distrib,sum_insert ha,hb,add_comm]

theorem Pattern.restrict (h : Pattern (insert a s) R d) : Pattern s R d :=
  ⟨fun _ _ hi hj => h.symm (mem_insert_of_mem hi) (mem_insert_of_mem hj),
   fun _ _ hi hj => h.cross (mem_insert_of_mem hi) (mem_insert_of_mem hj)⟩

theorem Pattern.fold (h : Pattern (insert a s) R d) (hd : d b = d a) :
    Pattern s (merge R a b) d := by
  have inA := mem_insert_self a s
  constructor
  · intro i j hi hj he
    rcases he with e|⟨e,l⟩|⟨e,l⟩
    · exact .inl (h.restrict.symm hi hj e)
    · exact .inr (.inr ⟨e,h.symm inA (mem_insert_of_mem hj) l⟩)
    · exact .inr (.inl ⟨e,h.symm (mem_insert_of_mem hi) inA l⟩)
  · intro i j hi hj he
    rcases he with e|⟨e,l⟩|⟨e,l⟩
    · exact h.restrict.cross hi hj e
    · rw [e,hd];exact h.cross inA (mem_insert_of_mem hj) l
    · rw [e,hd];exact h.cross (mem_insert_of_mem hi) inA l


theorem adj_sub (s : Finset I) (a : I) (R : I → I → Prop) (i : I) :
    adj s R i ⊆ adj (insert a s) R i := by
  intro j hj
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

theorem Budget.restrict (h : Budget (insert a s) R w) : Budget s R w :=
  ⟨fun _ hi => h.pos _ (mem_insert_of_mem hi), fun i hi =>
    (card_le_card (adj_sub s a R i)).trans (h.cover i (mem_insert_of_mem hi))⟩

theorem Budget.fold (h : Budget (insert a s) R w) (ha : a ∉ s)
    (pat : Pattern (insert a s) R d) (hd : d b = d a) :
    Budget s (merge R a b) (addAt w a b) := by
  refine ⟨fun i hi => le_trans (h.restrict.pos i hi) (Nat.le_add_right _ _),?_⟩
  intro i hi
  by_cases ei : i = b
  · subst i
    have sb : adj s (merge R a b) b ⊆ adj (insert a s) R b ∪ adj (insert a s) R a := by
      intro j hj
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      rcases e with e|⟨_,e⟩|⟨_,e⟩
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_insert_of_mem hj,e⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_insert_of_mem hj,e⟩))
      · exact (pat.cross (mem_insert_of_mem hi) (mem_insert_self ..) e hd).elim
    simp only [addAt,if_true,mul_add]
    exact (card_le_card sb).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h.cover _ (mem_insert_of_mem hi)) (h.cover a (mem_insert_self ..))))
  · have sb : adj s (merge R a b) i ⊆ (adj (insert a s) R i).image
        (fun j => if j = a then b else j) := by
      intro j hj
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      rcases e with e|⟨e,_⟩|⟨e,l⟩
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_insert_of_mem hj,e⟩,if_neg (ne_of_mem_of_not_mem hj ha)⟩
      · exact (ei e).elim
      · exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_insert_self ..,l⟩,by simp [e]⟩
    rw [addAt, if_neg ei,add_zero]
    exact (card_le_card sb).trans (card_image_le.trans (h.cover i (mem_insert_of_mem hi)))

omit [DecidableEq I] in
theorem Budget.core (hw : Budget s R w)
    (hl : ∀ i ∈ s, 3 ≤ (adj s R i).card) : 2*s.card ≤ ∑ i ∈ s, w i := by
  have h : ∑ _i ∈ s, (2:ℕ) ≤ ∑ i ∈ s, w i := by
    apply sum_le_sum
    intro i hi
    have hl' := hw.cover i hi
    have := hl i hi
    omega
  simpa [mul_comm] using h


omit [DecidableEq I] in
theorem Core.mono {T : Finset X} {F : X → X → Prop} (h : Core E T)
    (sub : ∀ x y, E x y → F x y) : Core F T := by
  refine ⟨h.1,fun i hi => le_trans (h.2 _ hi) (card_le_card ?_)⟩
  intro j hj
  obtain ⟨m,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨m,sub _ _ e⟩

omit [DecidableEq I] in
theorem Fits.sub (h : Fits s R d E c f) : ∀ x y, arcImage s R f x y → E x y := by
  rintro x y ⟨i,hi,j,hj,rfl,rfl,e⟩
  exact h.maps hi hj e

theorem Rich.child (r : Pattern (insert a s) R d)
    (small : (adj s R a).card ≤ 2) (h : Rich (insert a s) R d E c) :
    ∃ b ∈ mates s d a, Rich s (merge R a b) d E c := by
  obtain ⟨f,hf,hc⟩ := h
  have ia := mem_insert_self a s
  have noLoop : ¬ R a a := fun e => r.cross ia ia e rfl
  have other : ∃ b ∈ s, f b = f a := by
    by_contra hn
    have lt := hc.2 (f a) (mem_image_of_mem f ia)
    have sub : adj ((insert a s).image f) (arcImage (insert a s) R f) (f a) ⊆
        (adj s R a).image f := by
      intro y hy
      obtain ⟨i,hi,j,hj,fi,fj,e⟩ := (mem_filter.mp hy).2
      have eq : i = a := (mem_insert.mp hi).resolve_right fun m => hn ⟨_,m,fi⟩
      subst i
      have m := (mem_insert.mp hj).resolve_left (fun eq => noLoop (eq ▸ e))
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨m,e⟩,fj⟩
    exact (by decide : ¬ (3:ℕ) ≤ 2) (lt.trans ((card_le_card sub).trans (card_image_le.trans small)))
  obtain ⟨b,hb,eq⟩ := other
  have col : d b = d a := by rw [←hf.colour b (mem_insert_of_mem hb),←hf.colour a ia,eq]
  refine ⟨b,mem_filter.mpr ⟨hb,col⟩,f,⟨fun i hi => hf.colour i (mem_insert_of_mem hi),?_⟩,?_⟩
  · intro i j hi hj e
    rcases e with e|⟨rfl,l⟩|⟨rfl,l⟩
    · exact hf.maps (mem_insert_of_mem hi) (mem_insert_of_mem hj) e
    · rw [eq];exact hf.maps ia (mem_insert_of_mem hj) l
    · rw [eq];exact hf.maps (mem_insert_of_mem hi) ia l
  · have im : (insert a s).image f = s.image f := by
      rw [image_insert,←eq,insert_eq_of_mem (mem_image_of_mem _ hb)]
    refine (show Core (arcImage (insert a s) R f) (s.image f) from im ▸ hc).mono ?_
    rintro x y ⟨i,hi,j,hj,rfl,rfl,e⟩
    rcases mem_insert.mp hi with e₁|hi' <;> rcases mem_insert.mp hj with e₂|hj'
      <;> try subst i
    all_goals try subst j
    · exact (noLoop e).elim
    · exact ⟨_,hb,_,hj',eq,rfl,.inr (.inl ⟨rfl,e⟩)⟩
    · exact ⟨_,hi',_,hb,rfl,eq,.inr (.inr ⟨rfl,e⟩)⟩
    · exact ⟨_,hi',_,hj',rfl,rfl,.inl e⟩
end Six
