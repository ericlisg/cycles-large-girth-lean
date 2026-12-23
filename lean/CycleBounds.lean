import PolygonOrder

/-! Counts in the units of the extremal problem. The edge count counts
each edge once, at its endpoint in the false part. -/
noncomputable section
open Finset
namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool}
  {h : ℕ} {q : ℝ}
def edgeCount (E : V → V → Prop) (side : V → Bool) : ℕ :=
  ∑ x, if side x = false then (nbr E x).card else 0

variable (sy : ∀ {x y}, E x y → E y x)
  (cr : ∀ {x y}, E x y → side x ≠ side y)
include sy cr

theorem edge_count : edgeMass E = 2 * edgeCount E side := by
  let F (x : V) : ℝ := if side x = false then 1 else 0
  have h (x : V) : ∑ y ∈ nbr E x, F y = deg E x - deg E x * F x := by
    have hc (y : V) (hy : y ∈ nbr E x) : F y = 1 - F x := by
      have hx := cr (mem_nbr.mp hy)
      unfold F
      cases h₁ : side x <;> cases h₂ : side y <;> simp [h₁,h₂] at hx ⊢
    rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,mul_sub,mul_one]
    rfl
  have hs : (edgeCount E side : ℝ) = ∑ x, deg E x * F x := by
    unfold edgeCount
    rw [Nat.cast_sum]
    refine sum_congr rfl (fun x _ => ?_)
    cases hx : side x <;> simp [F,hx,deg]
  have he := exchange (E:=E) sy F
  have hz (x : V) : ∑ _y ∈ nbr E x, F x = deg E x * F x := by simp [deg]
  simp only [h,hz,sum_sub_distrib] at he
  rw [hs]
  unfold edgeMass
  linarith only [he]

theorem cycles_bound (ho : Odd h) (hh : 3 ≤ h)
    (hq : 737+322*(h:ℝ) ≤ q ∨ ((h=3 ∨ h=5) ∧ 2000 ≤ q))
    (hv : (Fintype.card V:ℝ) = 2*n q h) (hg : GirthAtLeast E (2*(h+1))) :
    ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) ≤
      (2*n q h*(q+1)*q^(h+1)*(q-1)^2) * Real.sqrt (edgeCount E side / (n q h*(q+1))) ∧
    (edgeCount E side:ℝ) ≤ n q h*(q+1) ∧
    (((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) = 2*n q h*(q+1)*q^(h+1)*(q-1)^2 ↔
      Polygon E (h+1) q) := by
  obtain ⟨h₁,_,h₃⟩ := unoriented (E:=E) (side:=side) sy cr ho hh hq hv hg
  have hc := edge_count (E:=E) (side:=side) sy cr
  have hr : ratio E q h = edgeCount E side / (n q h*(q+1)) := by
    unfold ratio
    rw [hc,mul_assoc]
    exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
  rw [hr] at h₁
  refine ⟨h₁,?_,h₃⟩
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  have h₈ : 8 ≤ q := by rcases hq with ht|ht <;> linarith [Nat.cast_nonneg (α:=ℝ) h]
  have he := (moore (E:=E) (side:=side) sy cr ho hh h₈ hv.le hg).1
  rw [hv,hc] at he
  linarith only [he]

theorem weighted_bound (ho : Odd h) (hh : 3 ≤ h) (hq : 11 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) (hg : GirthAtLeast E (2*(h+1))) :
    weightedCount E q h ≤ 2 * edgeCount E side * q^(h+1) * (q-1)^2 ∧
    ((OppositeCap E q h ∨ MeanCap E q h ∨ EdgeCap E q) →
      ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) ≤ 2 * edgeCount E side * q^(h+1) * (q-1)^2 ∧
      ((Fintype.card V:ℝ) = 2*n q h →
       (((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) = target q h ↔ Polygon E (h+1) q))) := by
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  rw [←edge_count (E:=E) (side:=side) sy cr,←count_cycles (E:=E) sy]
  have hw := weighted_linear (E:=E) (side:=side) sy cr ho hh hq hv hg
  refine ⟨hw,fun ht => ?_⟩
  have hc : OppositeCap E q h ∨ MeanCap E q h := by
    rcases ht with a|a|a
    · exact .inl a
    · exact .inr a
    · exact .inl (edges_opposite (E:=E) sy a)
  exact ⟨(hc.elim (opposite_weight sy hq) (mean_weight sy hq)).trans hw,
    fun he => (linear_cycle (E:=E) (side:=side) sy cr ho hh hq he hg hc).2.2⟩

theorem polygon_count (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q) (hf : Polygon E (h+1) q) :
    (∀ b, ((univ.filter (fun x => side x = b)).card:ℝ) = n q h) ∧
    ((cycles E h).card:ℝ)*(2*(2*((h:ℝ)+2))) = 2*n q h*(q+1)*q^(h+1)*(q-1)^2 := by
  have hg := hf.2.2.1
  rw [show 2*(h+1)=2*h+2 by omega] at hg
  rw [←count_cycles (E:=E) sy]
  exact ⟨polygon_part (E:=E) (side:=side) sy cr ho hq hf,
    regular_count (E:=E) (side:=side) sy cr ho hh hq
      (polygon_order (E:=E) (side:=side) sy cr ho hq hf) hg hf.1⟩

end GirthCycles.Bounded

namespace GirthCycles.Bounded
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool}
  {h : ℕ} {q : ℝ} {A : Finset V}

/-- The first-half count, with possibly negative terms at pendant vertices. -/
theorem path_defect (sy : ∀ {x y}, E x y → E y x)
    (cr : ∀ {x y}, E x y → side x ≠ side y)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) (g : GirthAtLeast E (2*h+2))
    (hs : ∀ ⦃u v⦄, E u v → u ∈ A) :
    mass E (h+2) + (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) =
      edgeMass E * (edgeMass E/2 - A.card + 1) ∧
    edgeMass E * (edgeMass E/2 - A.card + 1) ≤ edgeMass E * q^(h+1) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (h:=h) (side:=side) cr g
  refine ⟨path_identity (E:=E) (side:=side) sy cr hg hs ho,?_⟩
  obtain ⟨B,_,hb⟩ := exists_max_image univ (score E q) univ_nonempty
  have hm : ∀ U, score E q U ≤ score E q B := fun U => hb U (mem_univ U)
  have hpos : 0 ≤ score E q B := by simpa [score,induced_total] using hm ∅
  have he := (hm A).trans (maximal_core (E:=E) (A:=B) (side:=side)
    sy cr hg hq ho hh hv hm hpos).1.le
  have hir : induced E A = E := by
    funext x y
    exact propext ⟨fun hxy => hxy.1, fun hxy => ⟨hxy,hs hxy,hs (sy hxy)⟩⟩
  rw [score,hir] at he
  have ha : (A.card:ℝ) ≤ 2*n q h := le_trans (Nat.cast_le.mpr (card_le_univ A)) hv
  have hn : n q h * (q-1) = q^(h+1) - 1 := by
    unfold n
    exact geom_sum_mul q (h+1)
  apply mul_le_mul_of_nonneg_left _ (by unfold edgeMass deg; exact sum_nonneg fun _ _ => by positivity)
  linarith only [hn,he,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ q-1)]

end GirthCycles.Bounded
