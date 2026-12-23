import CycleBounds
import MarkovWeight
import Price
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
open Sample
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ}

namespace Model
variable (m : Model s E)
include m

/-- Prepending one vertex to an arc costs at most the entropy of the
predecessor conditional on the first edge. -/
theorem prepend (j : ℕ) :
    s.info (arc (j+2)) ≤ s.info (arc (j+1)) + s.info (duo edge u) - s.info edge := by
  have he : s.det (arc (j+1)) edge := by
    intro f g _ _ hfg
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj hfg).1).1 (Prod.mk.inj (Prod.mk.inj hfg).2).1
  have ht := s.submod (g:=u) he
  rw [←m.shiftInfo 1 (duo (arc (j+1)) u)] at ht
  apply le_trans _ ht
  apply s.info_le
  intro f g _ _ hfg
  obtain ⟨h1,h2⟩ := Prod.mk.inj hfg
  have hx : f 0 = g 0 := by simpa [u,tr] using h2
  obtain ⟨h3,h4⟩ := Prod.mk.inj h1
  obtain ⟨h5,h6⟩ := Prod.mk.inj h3
  have hr : f 1 = g 1 := by simpa only [tr,add_zero] using h5
  have hy : f ((j+2:ℕ):Ix h) = g ((j+2:ℕ):Ix h) := by
    change f (1+↑(j+1:ℕ)) = g (1+↑(j+1:ℕ)) at h6
    rwa [show ((j+2:ℕ):Ix h)=1+↑(j+1:ℕ) by push_cast; ring]
  have ht' := (Prod.mk.inj h4).2
  change f (1+(↑(j+1:ℕ)-1)) = g (1+(↑(j+1:ℕ)-1)) at ht'
  rw [show (1:Ix h)+(↑(j+1:ℕ)-1)=↑(j+2:ℕ)-1 by push_cast; ring] at ht'
  exact Prod.ext (Prod.ext hx hy) (Prod.ext hr ht')

theorem chain_bound (j : ℕ) :
    s.info (arc (j+1)) ≤ s.info edge + (j:ℝ)*(s.info (duo edge u) - s.info edge) := by
  induction j with
  | zero => simp [one_info]
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [m.prepend j,ih]

theorem first_half_deficit (hq : 0 < q) :
    b s q - ((h:ℝ)+1)*delta s q ≤ D s q := by
  have hv := vol_pos s
  have ht := m.chain_bound (h+1)
  rw [Nat.cast_succ] at ht
  rw [D,log_mul (by positivity) (by positivity),log_pow,b,delta,Nat.cast_succ]
  linarith only [ht]
end Model

theorem markov_consequences {a b D u h q : ℝ} (hp : 0 < q)
    (hb : 0 ≤ b) (hu : u ≤ (q+1)/q*(a-b))
    (hm : 2*a ≤ b + (h-1)*max (-u) 0) (hd : b - (h+1)*u ≤ D) :
    u ≤ 0 ∧ 2*a ≤ D + 2*u ∧ 2*b ≤ D := by
  have hz : u ≤ 0 := by
    by_contra! hpos
    rw [max_eq_right (by linarith : -u ≤ 0),mul_zero,add_zero] at hm
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (q+1)/q)
      (by linarith : a-b ≤ 0)
    exact hpos.not_ge (hu.trans hn)
  rw [max_eq_left (by linarith : 0 ≤ -u)] at hm
  have ha : 2*a ≤ D + 2*u := by linarith only [hm,hd]
  have hh : u ≤ a-b := by
    by_cases he : 0 ≤ a-b
    · exact hz.trans he
    have hc : 1 ≤ (q+1)/q := (le_div_iff₀ hp).mpr (by linarith)
    linarith only [hu,mul_le_mul_of_nonpos_right hc (le_of_not_ge he)]
  exact ⟨hz,ha,by linarith only [ha,hh]⟩

end GirthCycles.Bounded.Process


namespace GirthCycles.Bounded
open Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ} {side : V → Bool} {A : Finset V}

def edgePower (q : ℝ) := 2 - 94/(q-1)

theorem edgePower_pos (hq : 49 ≤ q) : 0 < edgePower q := by
  unfold edgePower
  rw [sub_pos,div_lt_iff₀ (by linarith : 0 < q-1)]
  linarith

theorem power_close {a b D u S x y : ℝ}
    (hq : 49 ≤ q)
    (hu : u ≤ 0) (ha : 2*a ≤ D + 2*u) (hD : 2*b ≤ D)
    (hS : 1 - 35/2*D - 5*b - 7*a ≤ q*S) (hstrict : S < 1)
    (hnum : x ≤ y - (D - 2*u) + 2*(log (1-S) - log (1-1/q))) :
    x ≤ y - edgePower q*b := by
  have hp : 0 < q := by linarith
  have hp' : 0 < q-1 := by linarith
  have hn : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have ht := log_tangent (sub_pos.mpr hstrict) hn
  have he : (1-S - (1-1/q))/(1-1/q) = (1-q*S)/(q-1) := by field_simp; ring
  rw [he] at ht
  have hbound : 2*((1-q*S)/(q-1)) ≤ (47/(q-1))*D := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hp']
    linarith only [hu,ha,hD,hS]
  have hmul := mul_le_mul_of_nonneg_left hD (edgePower_pos hq).le
  unfold edgePower at hmul ⊢
  have hrel : 94/(q-1) = 2*(47/(q-1)) := by rw [←mul_div_assoc]; norm_num
  rw [hrel] at hmul ⊢
  linarith only [hmul,hbound,ht,hnum,hu]

namespace Process.Model
variable (m : Model s E)
include m

theorem power_entropy
    (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q) (hv : vol V = 2*n q h) :
    log s.N ≤ log (target q h) - edgePower q * b s q := by
  have hq' : 8 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hv' := vol_pos s
  have hm := (moore_high (E:=E) (side:=side) sy cross hg hq' ho hh hv.le).1
  have hb := m.b_nn hp hm
  have hmarkov := m.markov_bound sy hg cross ho hp hv
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at hmarkov
  obtain ⟨hu,ha,hD⟩ := markov_consequences hp hb (m.delta_bound sy hp) hmarkov
    (m.first_half_deficit hp)
  obtain ⟨hs',hn⟩ := m.completion sy hg q
  have hcost := m.cost_sharp sy cross hg hs hd ho hh hq hv.le hm
  apply power_close hq hu ha hD hcost hs'
  have h1 : 0 < q-1 := by linarith
  have he : 1-1/q=(q-1)/q := by rw [sub_div,div_self hp.ne']
  rw [target,← hv,log_mul (by positivity) (by positivity),log_pow,
    he,log_div h1.ne' hp.ne',D]
  norm_num
  linarith only [hn]


theorem count_power (hq : 49 ≤ q) (hv : vol V = 2*n q h)
    (hn : log s.N ≤ log (target q h) - edgePower q * b s q) :
    s.N ≤ target q h * (ratio E q h)^(edgePower q) := by
  have hp : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have hv' := n_pos hp.le h
  have ht : 0 < target q h := by unfold target;positivity
  have he := m.edge_pos
  have hr : 0 < ratio E q h := by unfold ratio;positivity
  have hw := edgePower_pos hq
  apply (log_le_log_iff s.pos (mul_pos ht (rpow_pos_of_pos hr _))).mp
  rw [log_mul ht.ne' (rpow_pos_of_pos hr _).ne',log_rpow hr,ratio,log_div he.ne' (by positivity)]
  rw [b,hv] at hn
  linarith only [hn,mul_le_mul_of_nonneg_left m.edge_entropy hw.le]

end Process.Model
end GirthCycles.Bounded

