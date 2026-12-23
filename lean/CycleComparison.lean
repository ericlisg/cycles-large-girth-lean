import AllGirth

/-! Count ordinary simple cycles as cyclic lists modulo change of
starting point and orientation. Compare directly to any polygon. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
open Process
variable {V W : Type} {h : ℕ} {f g : Root V h}

def orbit (f : Root V h) :=
  (univ.image (fun z => tr z f)) ∪ (univ.image (fun z => Process.flip z f))

lemma mem_orbit : g ∈ orbit f ↔ (∃ z, tr z f = g) ∨ (∃ z, Process.flip z f = g) := by
  simp only [orbit,mem_union,mem_image,mem_univ,true_and]

lemma orbit_self (f : Root V h) : f ∈ orbit f :=
  mem_orbit.mpr (Or.inl ⟨0,by ext; simp [tr]⟩)

lemma orbit_card (hf : Function.Injective f) : (orbit f).card = 2*(2*(h+2)) := by
  have hl : Function.Injective (fun z => tr z f) := by
    intro x y e
    apply hf
    simpa [tr] using congrFun e 0
  have hr : Function.Injective (fun z => Process.flip z f) := by
    intro x y e
    apply hf
    simpa [Process.flip] using congrFun e 0
  have hn : Disjoint (univ.image fun z => tr z f)
      (univ.image fun z => Process.flip z f) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,e⟩ := mem_image.mp hq
    have he : y=x := hf (by simpa [Process.flip,tr] using congrFun e 0)
    subst y
    have hg : x-1=x+1 := hf (congrFun e 1)
    rw [sub_eq_add_neg] at hg
    have ht : (-1:Ix h)=1 := add_left_cancel hg
    have hv := congrArg Fin.val ht
    rw [Fin.val_neg,ix_one] at hv
    split at hv <;> simp at hv
  rw [orbit,card_union_of_disjoint hn,card_image_of_injective _ hl,
    card_image_of_injective _ hr,card_univ,Fintype.card_fin]
  omega

lemma suborbit (he : g ∈ orbit f) : orbit g ⊆ orbit f := by
  intro p hp
  rw [mem_orbit] at he hp ⊢
  rcases he with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases hp with ⟨y,rfl⟩|⟨y,rfl⟩
  · exact Or.inl ⟨x+y,by funext;unfold tr;rw [add_assoc]⟩
  · exact Or.inr ⟨x+y,by funext;unfold tr Process.flip;rw [add_sub_assoc]⟩
  · exact Or.inr ⟨x-y,by funext;unfold tr Process.flip;rw [sub_add_eq_sub_sub]⟩
  · exact Or.inl ⟨x-y,by funext;unfold tr Process.flip;rw [sub_sub_eq_add_sub,sub_add_eq_add_sub]⟩

variable [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}

def cycles (E : V → V → Prop) (h : ℕ) :=
  (tours E (by omega : 0 < 2*(h+2))).image (fun f => orbit (h:=h) f)

theorem count_cycles (sy : ∀ {x y}, E x y → E y x) (h : ℕ) :
    tourMass E h = ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) := by
  let S := tours E (by omega : 0 < 2*(h+2))
  have hn : S.card = ∑ _ ∈ cycles E h, 2*(2*(h+2)) := by
    have he : Set.MapsTo (orbit (V:=V) (h:=h)) S (cycles E h) :=
      fun _ hx => mem_image_of_mem _ hx
    rw [card_eq_sum_card_fiberwise he]
    apply sum_congr rfl
    intro D hd
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hd
    have hp := mem_tours.mp hf
    rw [←orbit_card hp.injective]
    congr 1
    ext g
    rw [mem_filter]
    constructor
    · rintro ⟨_,hh⟩
      rw [←hh];exact orbit_self _
    · intro hg
      have hq : g ∈ S := by
        apply mem_tours.mpr
        rcases mem_orbit.mp hg with ⟨x,rfl⟩|⟨x,rfl⟩
        · exact tr_valid hp x
        · exact flip_valid sy hp x
      exact ⟨hq,eq_of_subset_of_card_le (suborbit hg)
        (by rw [orbit_card hp.injective,orbit_card (mem_tours.mp hq).injective])⟩
  rw [sum_const,smul_eq_mul] at hn
  unfold tourMass
  exact_mod_cast hn

/-- The ordinary count uses h = k-1 and length 2k+2. -/
theorem comparison {q : ℝ} {side : V → Bool} {part : W → Bool}
    (sy : ∀ {u v}, E u v → E v u) (cr : ∀ {u v}, E u v → side u ≠ side v)
    (sy' : ∀ {u v}, F u v → F v u) (cr' : ∀ {u v}, F u v → part u ≠ part v)
    (hh : h=3 ∨ h=5) (hq : 2000 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (hw : (Fintype.card W:ℝ) = 2*n q h)
    (hg : GirthAtLeast E (2*(h+1))) (hf : Polygon F (h+1) q) :
    (cycles E h).card ≤ (cycles F h).card ∧
    ((cycles E h).card = (cycles F h).card ↔ Polygon E (h+1) q) := by
  have hg' := hf.2.2.1
  rw [show 2*(h+1)=2*h+2 by omega] at hg hg'
  obtain ⟨hu,hp,he⟩ := conjecture_five (E:=E) (side:=side) sy cr hh hq hv hg
  have he' := (conjecture_five (E:=F) (side:=part) sy' cr' hh hq hw hg').2.2.mpr hf
  have hn := n_pos (by linarith : 0 ≤ q) h
  have ht : 0 ≤ target q h := by
    have : 0 < q := by linarith
    unfold target; positivity
  have hl := hu.trans (mul_le_of_le_one_right ht hp)
  rw [←he', count_cycles (E:=E) sy,count_cycles (E:=F) sy'] at hl he
  have hr : 0 < 2*(2*((h:ℝ)+2)) := by positivity
  rw [mul_le_mul_iff_left₀ hr,Nat.cast_le] at hl
  rw [mul_left_inj' hr.ne',Nat.cast_inj] at he
  exact ⟨hl,he⟩
theorem unoriented {q : ℝ} {side : V → Bool}
    (sy : ∀ {u v}, E u v → E v u) (cr : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 737+322*(h:ℝ) ≤ q ∨ ((h=3 ∨ h=5) ∧ 2000 ≤ q))
    (hv : (Fintype.card V:ℝ) = 2*n q h) (hg : GirthAtLeast E (2*(h+1))) :
    ((cycles E h).card:ℝ) * (2*(2*((h:ℝ)+2))) ≤ target q h * Real.sqrt (ratio E q h) ∧
    Real.sqrt (ratio E q h) ≤ 1 ∧
    (((cycles E h).card:ℝ) * (2*(2*((h:ℝ)+2))) = target q h ↔ Polygon E (h+1) q) := by
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  rw [←count_cycles (E:=E) sy]
  rcases hq with hq | ⟨ha,hq⟩
  · exact unrestricted (E:=E) (side:=side) sy cr ho hh hq hv hg
  · exact conjecture_five (E:=E) (side:=side) sy cr ha hq hv hg
end GirthCycles.Bounded
