import EdgeReference

/-! Keep the matched paths and the expensive missing pairs disjoint. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V Y : Type} [Fintype V] [Fintype Y] {E : V → V → Prop} {h : ℕ}
  {side : V → Bool} {A : Finset V} {q : ℝ}
  (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy hg in
theorem swap_restricted (ho : Odd h) (p : Code V → ℝ) (c : ℝ) :
    ∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2 ≤
      4 * ∑ a ∈ matched E h, (√(p a) - √c)^2 := by
  let F : Code V → ℝ := fun a => (√(p a)-√c)^2
  have hu (a) (_ : a ∈ matched E h) :
      (√(p a)-√(p a.swap))^2 ≤ 2*(F a + F a.swap) := by
    unfold F
    nlinarith only [sq_nonneg (√(p a)+√(p a.swap)-2*√c)]
  have ht := sum_le_sum hu
  rw [← mul_sum,sum_add_distrib,swap_distribution sy hg ho F] at ht
  change _ ≤ 4 * ∑ a ∈ matched E h, F a
  linarith only [ht]

include sy cross hs hd in
theorem heavy_cost_six (ho : Odd h) :
    (((paths E (h+2)).filter (heavy E h)).card:ℝ) ≤
      (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) * 6 := by
  let B := opposite side A \ cover E h
  let F : (V × V) → Finset (V × V) := fun p =>
    if 2 ≤ prodDeg E p then (nbr E p.1) ×ˢ (nbr E p.2) else ∅
  have hm : ((paths E (h+2)).filter (heavy E h)).card ≤ (B.sigma F).card := by
    apply card_le_card_of_injOn (fun a => ⟨a.1,a.2⟩)
    · rintro ⟨⟨x,y⟩,r,s⟩ ha
      obtain ⟨hp,hc,he⟩ := mem_filter.mp ha
      have p := mem_paths.mp hp
      have hpar := parity (side := side) (E := E) cross p
      have hop := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
      refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hs p.start,hs (sy p.finish)⟩,hop⟩,hc⟩,?_⟩
      change (r,s) ∈ F (x,y)
      unfold F
      rw [if_pos (show 2 ≤ prodDeg E (x,y) from he)]
      exact mem_product.mpr ⟨mem_nbr.mpr p.start,mem_nbr.mpr (sy p.finish)⟩
    · intro a _ b _ he
      exact congrArg (fun p : ((_ : V × V) × (V × V)) => (p.1,p.2)) he
  apply (Nat.cast_le.mpr hm).trans
  rw [card_sigma,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp ha).1).1
  have hu : 1 ≤ deg E a.1-1 := by linarith only [hd _ hx]
  have hv : 1 ≤ deg E a.2-1 := by linarith only [hd _ hy]
  unfold F
  split
  · rename_i ht
    rw [card_product,Nat.cast_mul]
    change deg E a.1 * deg E a.2 ≤ _
    unfold prodDeg at ht ⊢
    have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
    linarith only [hh,ht]
  rw [card_empty,Nat.cast_zero]
  exact mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu hv)) (by norm_num)

include sy cross hg hs hd in
theorem heavy_bound_six (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) :
    (((paths E (h+2)).filter (heavy E h)).card:ℝ) ≤
      (edgeMass E * q^(h+1) - mass E (h+2)) * 6 := by
  have hu := heavy_cost_six (E:=E) (side:=side) sy cross hs hd ho
  have ht := path_cap (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
  linarith only [hu,ht]

include sy cross hg hs hd in
theorem swap_budget (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h)
    (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a)
    (ht : ∑ a ∈ paths E (h+2), p a = 1)
    {c : ℝ} (hc : 0 < c) (hm : edgeMass E * q^(h+1)*c ≤ 1) :
    (∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2) +
      2 * (∑ a ∈ paths E (h+2) with heavy E h a, p a) ≤
    14 * (∑ a ∈ paths E (h+2), p a * (log (p a)-log c)) := by
  have hu := heavy_bound_six (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
  have hx := mul_le_mul_of_nonneg_right hu hc.le
  have hz := sum_le_sum (s:=paths E (h+2)) (fun a ha => hell_remainder (hn a ha) hc)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ht] at hz
  have hb (a) (ha : a ∈ (paths E (h+2)).filter (heavy E h)) :
      p a ≤ 7*(√(p a)-√c)^2 + (7/6)*c := by
    nlinarith only [Real.sq_sqrt (hn a (mem_filter.mp ha).1),Real.sq_sqrt hc.le,
      sq_nonneg (6*√(p a)-7*√c)]
  have hb' := sum_le_sum hb
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hb'
  have hu' : (∑ a ∈ paths E (h+2) with heavy E h a, (√(p a)-√c)^2) +
      (∑ a ∈ matched E h, (√(p a)-√c)^2) ≤
      ∑ a ∈ paths E (h+2), (√(p a)-√c)^2 := by
    rw [matched,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h' : i.1 ∈ cover E h
    · rw [if_neg (show ¬ heavy E h i from fun hh => hh.1 h'),if_pos h',zero_add]
    rw [if_neg h',add_zero]
    split
    · exact le_rfl
    exact sq_nonneg _
  have h0 : 0 ≤ ∑ a ∈ matched E h, (√(p a)-√c)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hi := swap_restricted sy hg ho p c
  unfold mass at hx
  linarith only [hx,hz,hb',hu',h0,hi,hm]

include sy hg cross hs hd in
theorem law_exchange_sharp (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h)
    (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a)
    (ht : ∑ a ∈ paths E (h+2), p a = 1)
    {c : ℝ} (hc : 0 < c) (hm : edgeMass E * q^(h+1)*c ≤ 1)
    (F G : Code V → Y) (agree : ∀ a ∈ matched E h, G a = F a.swap) :
    H2 (distribution E h p G) (distribution E h p F) ≤
     14 * (∑ a ∈ paths E (h+2), p a * (log (p a)-log c)) +
     2 * (∑ a ∈ paths E (h+2) with deg E a.1.1 = 2, p a) := by
  have hs' := swap_budget (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv p hn ht hc hm
  have hu := swap_projection sy hg ho p hn F G agree
  have hb := bad_split (E:=E) sy hs hd p hn
  have h0 : 0 ≤ ∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hs',hu,hb,h0]

theorem degree_two {α u v : ℝ} (ha : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 25*v ≤ u) : α ≤ 2*(√α-√v)^2 + 2/5*(√α-√u)^2 := by
  have hh : 5*√v ≤ √u := by nlinarith [Real.sq_sqrt hv,Real.sq_sqrt hu,Real.sqrt_nonneg u]
  have hl : (4*√α)^2 ≤ (5*(√α-√v) - (√α-√u))^2 := by
    apply pow_le_pow_left₀ (by positivity) _ _
    linarith only [hh]
  rw [mul_pow,Real.sq_sqrt ha] at hl
  nlinarith only [hl,sq_nonneg ((√α-√v)+(√α-√u)),sq_nonneg (√α-√v),sq_nonneg (√α-√u)]

theorem joint_price {a b K L J B P D T S : ℝ}
    (hk : K + L ≤ a + b) (hj : J ≤ K)
    (he : B ≤ 14*D+2*P) (hl : P ≤ 2*L + 2/5*a)
    (ht : T ≤ 5/4*B + 5*J) (hu : 1-a-T ≤ S) :
    1 - 35/2*D - 5*b - 7*a ≤ S := by
  linarith only [hk,hj,he,hl,ht,hu]

namespace Process.Model
variable {s : Sample (Root V h)} (m : Model s E)
include m

include sy cross hg hs hd in
theorem exchange_sharp (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V ≤ 2*n q h)
    (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (nu s E) (mu s) ≤ 14*D s q + 2*low s E := by
  have hp := vol_pos s
  have hq' : 0 < q := by linarith
  have hc : 0 < 1/(vol V*(q+1)*q^(h+1)) := by positivity
  have hb : edgeMass E*q^(h+1)*(1/(vol V*(q+1)*q^(h+1))) ≤ 1 := by
    rw [one_div,← div_eq_mul_inv,div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have he := law_exchange_sharp (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
    (s.law (arc (h+2))) (fun x _ => s.nn _ _) (s.mass _ (fun _ hf => m.long_path hf)) hc hb
    (inner E h) (outer E h) (fun _ _ => rfl)
  rw [m.inner_law sy hg (by omega),m.pushed,m.long_deficit,m.long_low] at he
  exact he

omit m in
theorem low_sharp (hq : 49 ≤ q) :
    low s E ≤ 2*H2 (s.law vertex) (base E q) + 2/5*a s := by
  have hv := vol_pos s
  have hq' : 0 < q := by linarith
  have hs := add_le_add (le_refl (2*H2 (s.law vertex) (base E q)))
    (mul_le_mul_of_nonneg_left (H_vertex s) (by norm_num : (0:ℝ) ≤ 2/5))
  apply le_trans _ hs
  rw [H2,H2,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : deg E x = 2
  · have h : 25*base E q x ≤ U V x := by unfold base U;rw [hx];field_simp;linarith
    rw [if_pos hx,mul_one]
    exact degree_two (s.nn _ _) (U_nn _) (by unfold base;rw [hx];positivity) h
  rw [if_neg hx,mul_zero]
  positivity

end Process.Model
end GirthCycles.Bounded
