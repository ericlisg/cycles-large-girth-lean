import CycleComparison

/-! Recover the cardinalities of the incidence graph and of both
parts from the diameter, girth, bipartition and regularity alone. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V W : Type} [Fintype V] [Fintype W] {h : ℕ} {q : ℝ}
  {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool}

theorem polygon_order (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hq : 1 < q) (hf : Polygon E (h+1) q) :
    (Fintype.card V:ℝ) = 2*n q h := by
  have hg := hf.2.2.1
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  have gh : HighGirth E h := high_of_girth (E:=E) (side:=side) cr hg
  have hc : opposite side univ ⊆ cover E h := by
    rintro ⟨x,y⟩ ha
    have hxy : side x ≠ side y := (mem_filter.mp ha).2
    rcases reduce_walk sy (hf.2.1.1 x y) with he|⟨i,hi,r,t,p⟩
    · exact (hxy (congrArg side he)).elim
    have he := (parity (E:=E) (side:=side) cr p).mp hxy
    apply mem_cover.mpr
    exact ⟨i,by obtain ⟨k,hk⟩ := he; obtain ⟨l,hl⟩ := ho; omega,he,r,t,p⟩
  have he : edgeMass E = Fintype.card V * (q+1) :=
    (regular_iff (E:=E) (q:=q) (fun x => (hf.1 x).le)).mpr hf.1
  have hp := path_identity (E:=E) (side:=side) (A:=univ) sy cr gh
    (fun _ _ _ => mem_univ _) ho
  rw [sdiff_eq_empty_iff_subset.mpr hc,sum_empty,add_zero,card_univ,
      mass_eq sy gh hf.1 (by omega) le_rfl,he] at hp
  obtain ⟨x,_,_⟩ := hf.2.1.2
  have hpos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hd : 0 < q+1 := by linarith
  have hv : q^(h+1) = Fintype.card V * (q+1)/2 - Fintype.card V + 1 :=
    mul_left_cancel₀ (mul_pos hpos hd).ne' hp
  have hn : n q h * (q-1) = q^(h+1)-1 := geom_sum_mul q (h+1)
  apply mul_right_cancel₀ (sub_pos.mpr hq).ne'
  linarith only [hn,hv]

theorem polygon_part (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hq : 1 < q) (hf : Polygon E (h+1) q) (b : Bool) :
    ((univ.filter (fun x => side x = b)).card:ℝ) = n q h := by
  have ht := polygon_order (E:=E) (side:=side) sy cr ho hq hf
  obtain ⟨x,_,_⟩ := hf.2.1.2
  have hd : 0 < q+1 := by linarith
  have hn : 0 < deg E x := (hf.1 x).symm ▸ hd
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have hxy := cr (mem_nbr.mp hy)
  obtain ⟨z,hz⟩ : ∃ z, side z ≠ b := by
    by_cases hr : side x = b
    · exact ⟨y,fun hr' => hxy (hr.trans hr'.symm)⟩
    exact ⟨x,hr⟩
  have hfilt : (univ.filter (fun t => side z ≠ side t)) = univ.filter (fun t => side t = b) := by
    ext t
    cases h1 : side z <;> cases h2 : side t <;> cases b <;> simp [h1,h2] at hz ⊢
  have hp := half (E:=E) (side:=side) (A:=univ) sy cr
    (fun _ _ _ => mem_univ _) z
  have he : edgeMass E = Fintype.card V * (q+1) :=
    (regular_iff (E:=E) (q:=q) (fun x => (hf.1 x).le)).mpr hf.1
  rw [← sum_filter,hfilt,he,ht] at hp
  simp_rw [hf.1] at hp
  rw [sum_const,nsmul_eq_mul] at hp
  apply mul_right_cancel₀ hd.ne'
  linarith only [hp]

/-- Comparison with an arbitrary polygon satisfying the graph definition.
Neither the size of the polygon nor a bipartition balance assumption is needed. -/
theorem comparison_from_polygon (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (sy' : ∀ {u v}, F u v → F v u) (cr' : ∀ {u v}, F u v → part u ≠ part v)
    (hh : h=3 ∨ h=5) (hq : 2000 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h)
    (hg : GirthAtLeast E (2*(h+1))) (hf : Polygon F (h+1) q) :
    (cycles E h).card ≤ (cycles F h).card ∧
    ((cycles E h).card = (cycles F h).card ↔ Polygon E (h+1) q) := by
  have ho : Odd h := by rcases hh with rfl|rfl; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩
  exact comparison (E:=E) (F:=F) (side:=side) (part:=part) sy cr sy' cr' hh hq hv
    (polygon_order (E:=F) (side:=part) sy' cr' ho (by linarith) hf) hg hf

end GirthCycles.Bounded
