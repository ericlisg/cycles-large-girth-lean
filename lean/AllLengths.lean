import PolygonSize
import PartSizes

/-! Comparison with any polygon for each admissible even length. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace GirthCycles.Bounded

theorem order_upper (q r : ℕ) :
    (∑ i ∈ range (r+1), q^i) ≤ (q+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [geom_sum_succ,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left q ih) (Nat.one_le_pow _ _ (by omega))

theorem polygon_scale {V : Type} [Fintype V] {E : V → V → Prop}
    {side : V → Bool} {m q k : ℕ}
    (sy : ∀ {x y}, E x y → E y x) (cr : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 3 ≤ k) (hm : 2*k ≤ m) (hg : GirthAtLeast E (2*k))
    (hv : Fintype.card V = 2*(∑ i ∈ range k, q^i)) :
    (tours E (show 0 < m by omega)).card ≤ 2*(q+1)^m := by
  let r := k-1
  have hr : 0 < r := by unfold r;omega
  have hkr : r+1=k := by unfold r;omega
  have hg' : GirthAtLeast E (2*r+1) := fun i hi hi' => hg i hi (by omega)
  have hu := bipartite_long_cycle_bound (E:=E) (side:=side) sy cr hr
    (show 2*r < m by omega) hg'
  have hn : Fintype.card V ≤ 2*(q+1)^r := by
    rw [hv,← hkr]
    exact Nat.mul_le_mul_left _ (order_upper q r)
  apply (Nat.pow_le_pow_iff_left hr.ne').mp
  apply (Nat.mul_le_mul_left_iff (show 0 < 2^(m-r) by positivity)).mp
  refine hu.trans ((Nat.pow_le_pow_left hn m).trans ?_)
  rw [mul_pow,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : r ≤ m),
    ←pow_mul,←pow_mul,Nat.mul_comm r m]

theorem compare_all_lengths {V W : Type} [Fintype V] [Fintype W]
    {E : V → V → Prop} {F : W → W → Prop}
    {side : V → Bool} {part : W → Bool} {k m q : ℕ}
    (sy : ∀ {x y}, E x y → E y x) (cr : ∀ {x y}, E x y → side x ≠ side y)
    (sy' : ∀ {x y}, F x y → F y x) (cr' : ∀ {x y}, F x y → part x ≠ part y)
    (hk : 3 ≤ k) (he : Even m) (hm : 2*k ≤ m)
    (hg : GirthAtLeast E (2*k)) (hp : Polygon F k q)
    (hv : Fintype.card V = 2*(∑ i ∈ range k, q^i)) :
    let h : 0 < m := by omega
    (q-m)^m * (tours E h).card ≤ (q+1)^m * (tours F h).card := by
  have hu := polygon_scale (E:=E) (side:=side) sy cr hk hm hg hv
  have hl := polygon_lower_unrestricted (E:=F) (side:=part) sy' cr' hk he hm hp
  exact (Nat.mul_le_mul_left ((q-m)^m) hu).trans
    (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left ((q+1)^m) hl))

theorem comparison_factor {V W : Type} [Fintype V] [Fintype W]
    {E : V → V → Prop} {F : W → W → Prop}
    {side : V → Bool} {part : W → Bool} {k m q : ℕ}
    (sy : ∀ {x y}, E x y → E y x) (cr : ∀ {x y}, E x y → side x ≠ side y)
    (sy' : ∀ {x y}, F x y → F y x) (cr' : ∀ {x y}, F x y → part x ≠ part y)
    (hk : 3 ≤ k) (he : Even m) (hm : 2*k ≤ m) (hq : m < q)
    (hg : GirthAtLeast E (2*k)) (hp : Polygon F k q)
    (hv : Fintype.card V = 2*(∑ i ∈ range k, q^i)) :
    let h : 0 < m := by omega
    ((tours E h).card:ℝ) ≤ (((q:ℝ)+1)/(q-m))^m * (tours F h).card := by
  have hl := compare_all_lengths (E:=E) (F:=F) (side:=side) (part:=part)
    sy cr sy' cr' hk he hm hg hp hv
  dsimp only at hl ⊢
  have hpos : 0 < (q:ℝ)-m := sub_pos.mpr (by exact_mod_cast hq)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  have hs := Nat.cast_le (α:=ℝ) |>.mpr hl
  push_cast [Nat.cast_sub hq.le] at hs
  exact hs

theorem comparison_limit (m : ℕ) :
    Tendsto (fun q : ℕ => (((q:ℝ)+1)/(q-m))^m) atTop (𝓝 1) := by
  have hd : Tendsto (fun q : ℕ => (q:ℝ)-m) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(m:ℝ)) tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun q : ℕ => ((m:ℝ)+1)/((q:ℝ)-m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have h1 : Tendsto (fun q : ℕ => 1+((m:ℝ)+1)/((q:ℝ)-m)) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add h0
  have h2 : Tendsto (fun q : ℕ => ((q:ℝ)+1)/(q-m)) atTop (𝓝 1) := by
    apply h1.congr'
    filter_upwards [eventually_gt_atTop m] with q hq
    have hn : (q:ℝ)-m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
    field_simp
    ring
  simpa using h2.pow m

end GirthCycles.Bounded
