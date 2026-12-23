import FullGirth

/-! Joint entropy estimate for the uniform vertex and edge reference measures. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles

theorem H2_weighted {α : Type} [Fintype α] (f g h : α → ℝ) :
    H2 f h ≤ 5/4*H2 f g + 5*H2 g h := by
  unfold H2
  rw [mul_sum, mul_sum, ←sum_add_distrib]
  exact sum_le_sum fun i _ => by
    linarith only [sq_nonneg (√(f i) - 5*√(g i) + 4*√(h i))]

namespace Bounded.Process.Model
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ} (m : Model s E)
include m

/-- On each observed edge the two reference densities multiply to
a constant, so their two relative entropies add exactly to a + b. -/
theorem H_K_joint (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (s.law edge) (K E) + H2 (s.law vertex) (base E q) ≤ a s + b s q := by
  have hv := vol_pos s
  have ht : 0 < vol V*(q+1) := by positivity
  have hd {f} (hf : f ∈ s.S) : 0 < deg E (vertex f) :=
    lt_of_lt_of_le (by norm_num) (deg_edge (m.edge_rel hf))
  have hb : ∑ x, base E q x ≤ 1 := by
    simp only [base,div_eq_mul_inv,←sum_mul]
    rw [← div_eq_mul_inv,div_le_one ht]
    exact hm
  have hK : ∑ p, K E p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x : V, U V x := by
        refine sum_le_sum fun x _ => ?_
        simp only [K,joint]
        rw [←mul_sum]
        exact mul_le_of_le_one_right (U_nn x) (at_sum x)
      _ = 1 := by
        unfold U
        rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div]
        exact div_self hv.ne'
  have hbpos : Covers (s.law vertex) (base E q) := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := s.support hx
    exact div_pos (hd hf) ht
  have ke {f} (hf : f ∈ s.S) : K E (edge f) = (1/vol V)*(1/deg E (vertex f)) := by
    unfold K joint walk
    rw [if_pos (show E (edge f).1 (edge f).2 from m.edge_rel hf)]
    rfl
  have hKpos : Covers (s.law edge) (K E) := by
    intro p hp
    obtain ⟨f,hf,rfl⟩ := s.support hp
    rw [ke hf]
    exact mul_pos (one_div_pos.mpr hv) (one_div_pos.mpr (hd hf))
  have hl (f) (hf : f ∈ s.S) :
      log (K E (edge f)) + log (base E q (vertex f)) =
        -log (vol V) - log (vol V*(q+1)) := by
    have hx := hd hf
    rw [ke hf,base,log_mul (one_div_pos.mpr hv).ne' (one_div_pos.mpr hx).ne',
      log_div hx.ne' ht.ne',one_div,one_div,log_inv,log_inv]
    ring
  have hav := s.congr hl
  rw [s.av_add,s.const] at hav
  have hbnn (x : V) : 0 ≤ base E q x := div_nonneg (degree_nn E x) ht.le
  apply (add_le_add (H2_le_KL (s.prob edge) K_nn hK hKpos)
    (H2_le_KL (s.prob vertex) hbnn hb hbpos)).trans
  rw [KL,KL,s.expect edge (fun p => log (s.law edge p) - log (K E p)),
    s.expect vertex (fun x => log (s.law vertex x) - log (base E q x)),s.av_sub,s.av_sub]
  unfold a b Sample.info
  linarith only [hav]

theorem H_K_sharp (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (s.law edge) (K E) ≤ a s + b s q :=
  (le_add_of_nonneg_right (H2_nonneg _ _)).trans (m.H_K_joint hq hm)

end Bounded.Process.Model
end GirthCycles
