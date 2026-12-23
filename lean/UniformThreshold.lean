import EdgeLoss
import IncidenceBridge

/-! The cycle estimate under the uniform order threshold. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
open Process
variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop}
  {F : W → W → Prop} {side : V → Bool} {part : W → Bool} {h : ℕ} {q : ℝ}

theorem tour_power (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (g : GirthAtLeast E (2*h+2)) :
    tourMass E h ≤ target q h * (ratio E q h)^(edgePower q) ∧
    (ratio E q h)^(edgePower q) ≤ 1 ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cross g
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hp : 0 < q-1 := by linarith
  have hn := n_pos hq0.le h
  have ht : 0 < target q h := by unfold target;positivity
  have hw := edgePower_pos hq
  have he0 (H : V → V → Prop) : 0 ≤ edgeMass H := sum_nonneg fun x _ => degree_nn H x
  have hr0 (H : V → V → Prop) : 0 ≤ ratio H q h := div_nonneg (he0 H) (by positivity)
  have hu : tourMass E h ≤ target q h * (ratio E q h)^(edgePower q) := by
    let G := induced E (active E h)
    have sub : ∀ ⦃x y⦄, G x y → E x y := fun _ _ he => he.1
    have sy' : ∀ {u v}, G u v → G v u := fun he => ⟨sy he.1,he.2.2,he.2.1⟩
    have cr' : ∀ {u v}, G u v → side u ≠ side v := fun he => cross he.1
    have hs : ∀ ⦃u v⦄, G u v → u ∈ active E h := fun _ _ he => he.2.1
    have hg' : HighGirth G h := hg.subgraph (fun he => he.1)
    by_cases hne : (tours E (by omega : 0 < 2*(h+2))).Nonempty
    · let s : Sample (Root V h) := ⟨_,hne⟩
      have m : Model s G := (active_tours E h).symm
      have hb := m.power_entropy sy' cr' hg' hs (active_min sy) ho hh hq hv
      have he : edgeMass G ≤ edgeMass E := sum_le_sum (fun x _ => deg_le sub x)
      apply (m.count_power hq hv hb).trans
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hr0 G)
        (div_le_div_of_nonneg_right he (by positivity : 0 ≤ 2*n q h*(q+1))) hw.le) ht.le
    rw [tourMass,not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    exact mul_nonneg ht.le (rpow_nonneg (hr0 E) _)
  obtain ⟨he,hreg⟩ := moore_high (E:=E) (side:=side) sy cross hg (by linarith) ho hh hv.le
  rw [hv] at he hreg
  have hv' : 0 < 2*n q h*(q+1) := by positivity
  have hr : ratio E q h ≤ 1 := (div_le_one hv').mpr he
  refine ⟨hu,rpow_le_one (hr0 E) hr hw.le,?_,?_⟩
  · intro htop
    rw [htop] at hu
    have hr' : 1 ≤ (ratio E q h)^(edgePower q) :=
      (mul_le_mul_iff_right₀ ht).mp (by simpa only [mul_one] using hu)
    have hfull : ratio E q h = 1 :=
      hr.eq_or_lt.resolve_right fun hl => (rpow_lt_one (hr0 E) hl hw).not_ge hr'
    exact polygon_of_regular (E:=E) (side:=side) sy cross ho hh hq1 hv g
      (hreg.mp ((div_eq_one_iff_eq hv'.ne').mp hfull))
  · intro hpoly
    exact regular_count (E:=E) (side:=side) sy cross ho hh hq1 hv g hpoly.1

theorem cycles_power (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (hg : GirthAtLeast E (2*(h+1))) :
    ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) ≤
      (2*n q h*(q+1)*q^(h+1)*(q-1)^2) * (edgeCount E side / (n q h*(q+1)))^(2-94/(q-1)) ∧
    (edgeCount E side / (n q h*(q+1)))^(2-94/(q-1)) ≤ 1 ∧
    (((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) = 2*n q h*(q+1)*q^(h+1)*(q-1)^2 ↔
      Polygon E (h+1) q) := by
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  have hp := tour_power (E:=E) (side:=side) sy cr ho hh hq hv hg
  have hc := edge_count (E:=E) (side:=side) sy cr
  have hr : ratio E q h = edgeCount E side / (n q h*(q+1)) := by
    unfold ratio
    rw [hc,mul_assoc]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  rw [hr,count_cycles (E:=E) sy] at hp
  exact hp

theorem comparison_uniform (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (sy' : ∀ {u v}, F u v → F v u) (cr' : ∀ {u v}, F u v → part u ≠ part v)
    (hh : h=3 ∨ h=5) (hq : 49 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h)
    (hg : GirthAtLeast E (2*(h+1))) (hf : Polygon F (h+1) q) :
    (cycles E h).card ≤ (cycles F h).card ∧
    ((cycles E h).card = (cycles F h).card ↔ Polygon E (h+1) q) := by
  have ho : Odd h := by rcases hh with rfl|rfl; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩
  obtain ⟨hu,hp,he⟩ := cycles_power (E:=E) (side:=side) sy cr ho (by omega) hq hv hg
  have he' := (polygon_count (E:=F) (side:=part) sy' cr' ho (by omega) (by linarith : 1 < q) hf).2
  have hpos : 0 < q := by linarith
  have hn := n_pos hpos.le h
  have ht : 0 ≤ 2*n q h*(q+1)*q^(h+1)*(q-1)^2 := by positivity
  have hl := hu.trans (mul_le_of_le_one_right ht hp)
  rw [←he'] at hl he
  have hr : 0 < 2*(2*((h:ℝ)+2)) := by positivity
  rw [mul_le_mul_iff_left₀ hr,Nat.cast_le] at hl
  rw [mul_left_inj' hr.ne',Nat.cast_inj] at he
  exact ⟨hl,he⟩

theorem linear_large (sy : ∀ {u v}, E u v → E v u)
    (cr : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 95 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (hg : GirthAtLeast E (2*(h+1))) :
    ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) ≤
      (2*n q h*(q+1)*q^(h+1)*(q-1)^2) * (edgeCount E side / (n q h*(q+1))) := by
  have hu := (cycles_power (E:=E) (side:=side) sy cr ho hh (by linarith : 49 ≤ q) hv hg).1
  have hp : 0 < q := by linarith
  have hn := n_pos hp.le h
  have hm := (moore (E:=E) (side:=side) sy cr ho hh (by linarith : 8 ≤ q) hv.le
    (by rwa [show 2*h+2=2*(h+1) by omega])).1
  rw [hv,edge_count (E:=E) (side:=side) sy cr] at hm
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_self_of_le_one (by positivity) ((div_le_one (by positivity)).mpr ?_)
  · have : 94/(q-1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < q-1)).mpr (by linarith)
    linarith
  · linarith only [hm]


end GirthCycles.Bounded

namespace GirthCycles.Bounded
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {k q : ℕ}

/-- The equal part size setting of Conjecture 5. The comparison graph
needs no separately supplied size or incidence assumptions. -/
theorem balanced_uniform
    (sy : ∀ {x y}, E x y → E y x) (cr : ∀ {x y}, E x y → side x ≠ side y)
    (sy' : ∀ {x y}, F x y → F y x) (cr' : ∀ {x y}, F x y → part x ≠ part y)
    (hk : k=4 ∨ k=6) (hq : 49 ≤ q)
    (size : ∀ b, (univ.filter (fun x => side x = b)).card = ∑ i ∈ range k, q^i)
    (hg : GirthAtLeast E (2*k)) (hf : Polygon F k q) :
    (cycles E (k-1)).card ≤ (cycles F (k-1)).card ∧
    ((cycles E (k-1)).card = (cycles F (k-1)).card ↔
      PartialPlane E side ∧ Polygon E k q) := by
  have ht := (card_filter_add_card_filter_not (s:=univ) (fun x => side x = true)).trans card_univ
  have hn : (univ.filter (fun x => ¬side x = true)) =
      (univ.filter (fun x => side x = false)) := by
    ext x
    cases h : side x <;> simp [h]
  rw [hn,size,size] at ht
  have hi : k-1+1 = k := by omega
  have hv : (Fintype.card V:ℝ) = 2 * n q (k-1) := by
    rw [←ht,n,hi]
    push_cast
    ring
  have hq' : (49:ℝ) ≤ q := by exact_mod_cast hq
  have hg' : GirthAtLeast E (2*(k-1+1)) := by rwa [hi]
  have hf' : Polygon F (k-1+1) q := by rwa [hi]
  obtain ⟨hc,heq⟩ := comparison_uniform (E:=E) (F:=F) (side:=side) (part:=part)
    (h:=k-1) sy cr sy' cr' (by omega) hq' hv hg' hf'
  rw [hi] at heq
  refine ⟨hc,heq.trans ⟨fun hp => ⟨?_,hp⟩,And.right⟩⟩
  exact polygon_plane (E:=E) (side:=side) (q:=q) sy cr (by omega) (by omega) hp

end GirthCycles.Bounded
