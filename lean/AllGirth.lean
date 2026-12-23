import FullGirth

/-! Extension of the opposite-path theorem to arbitrary odd h ≥ 3.
The last gap before the long path bounds every preceding gap by
convexity. The total of the earlier weights is at most 1/8 of the last.
These two facts suffice without introducing an auxiliary random length. -/

/- Arbitrary -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h i : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}

theorem old_mass (ho : Odd i) (hq : 8 ≤ q) :
    8*n q i ≤ (q+1)*q^(i+1) := by
  have hq' : 0 < q := by linarith
  have h2 : 9 ≤ q^2 := by nlinarith
  obtain ⟨r,rfl⟩ := ho
  induction r with
  | zero =>
    have he : n q (2*0+1) = 1+q := by simp [n,Finset.sum_range_succ]
    rw [he]
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (show 8 ≤ q^2 by linarith) (by positivity : 0 ≤ q+1)]
  | succ r ih =>
    rw [show 2*(r+1)+1=2*r+1+2 by omega,n_step,show 2*r+1+2+1=2*r+1+1+2 by omega,pow_add q (2*r+1+1) 2]
    linarith only [ih,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q+1)*q^(2*r+1+1))]

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
  (cross : ∀ {x y}, E x y → side x ≠ side y)
include m sy hg

theorem gap_slope (ho : Odd i) (hi : i ≤ h) (hq : 0 < q) :
    ((i:ℝ)+1)*gap s q i ≤ 2*b s q + ((i:ℝ)-1)*gap s q (i+2) := by
  obtain ⟨r,rfl⟩ := ho
  induction r with
  | zero => norm_num [gap_first]
  | succ r ih =>
    let j := 2*r+1
    have he : 2*(r+1)+1 = j+2 := by unfold j;omega
    rw [he] at hi ⊢
    specialize ih (by unfold j at hi;omega)
    change ((j:ℝ)+1)*gap s q j ≤ 2*b s q + ((j:ℝ)-1)*gap s q (j+2) at ih
    have ht := m.gap_mid sy hg (by unfold j;omega : 2 < j+2) hi hq
    rw [Nat.add_sub_cancel] at ht
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [ih,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (j:ℝ)+1)]

theorem below_next {r : ℝ} (ho : Odd i) (hi : i ≤ h) (hq : 0 < q)
    (hb : b s q ≤ r) (hn : gap s q (i+2) ≤ r) : gap s q i ≤ r := by
  have hu := m.gap_slope sy hg ho hi hq
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast ho.pos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
  linarith only [hu,hb,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h1)]

theorem short_accumulate {r : ℝ} (ho : Odd i) (hi : i ≤ h) (hq : 0 < q)
    (hb : b s q ≤ r) (hn : gap s q i ≤ r) :
    n q i * (1+2*a s-r) ≤ vol V/2 * Rall s E i := by
  obtain ⟨t,rfl⟩ := ho
  induction t with
  | zero =>
    have he : n q (2*0+1) = q+1 := by simp [n,Finset.sum_range_succ,add_comm]
    rw [he,show 2*0+1=1 by decide,Rall_one]
    have hl := m.short_linear sy hg (by decide : 0<1) hi hq
    unfold gap at hn
    norm_num at hn hl
    linarith only [hl,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ q+1)]
  | succ t ih =>
    let j := 2*t+1
    have he : 2*(t+1)+1 = j+2 := by unfold j;omega
    rw [he] at hi hn ⊢
    have hj : Odd j := ⟨t,rfl⟩
    have hh := m.below_next sy hg hj (by omega) hq hb hn
    specialize ih (by unfold j at hi;omega) hh
    change n q j * (1+2*a s-r) ≤ vol V/2 * Rall s E j at ih
    rw [n_step,Rall_step s sy hg hj hi,add_mul,mul_add]
    refine add_le_add ih ?_
    have hl := m.short_linear sy hg (by omega : 0 < j+2) hi hq
    unfold gap at hn
    rw [show j+2-1=j+1 by omega] at hl hn
    linarith only [hl,mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (q+1)*q^(j+1))]

include cross in
theorem penultimate (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V = 2*n q h)
    (hb : 0 ≤ b s q) : 2*a s ≤ gap s q h + b s q/8 := by
  have hq' : 0 < q := by linarith
  have hn := n_pos hq'.le h
  have hs := m.short_budget cross h
  have hh' : vol V/2 = n q h := by linarith
  rcases le_total (b s q) (gap s q h) with hl|hl
  · have ht := m.short_accumulate sy hg ho le_rfl hq' hl le_rfl
    rw [hh'] at ht
    have hu : 1+2*a s-gap s q h ≤ Rall s E h := (mul_le_mul_iff_right₀ hn).mp ht
    linarith only [hu,hs,hb]
  obtain ⟨k,hk⟩ := ho
  let j := 2*(k-1)+1
  have he : h=j+2 := by unfold j;omega
  have hj : Odd j := ⟨k-1,rfl⟩
  have hi : j+2 ≤ h := by omega
  have hv' : n q h = n q j + (q+1)*q^(h-1) := by
    rw [he,n_step,show j+2-1=j+1 by omega]
  have hold := old_mass hj hq
  rw [show j+1=h-1 by omega] at hold
  have hg' : gap s q (j+2) ≤ b s q := by rw [←he];exact hl
  have hlow := m.short_accumulate sy hg hj (by omega) hq' le_rfl
    (m.below_next sy hg hj (by omega) hq' le_rfl hg')
  have hhigh := m.short_linear sy hg (by omega : 0 < h) le_rfl hq'
  have hsum : Rall s E j + R s E h ≤ 1 := by
    have hr := Rall_step s sy hg hj hi
    rw [← he] at hr
    rwa [hr] at hs
  have hu := add_le_add hlow hhigh
  rw [← mul_add] at hu
  have ht := hu.trans (mul_le_mul_of_nonneg_left hsum (by rw [hh'];exact hn.le))
  rw [mul_one,hh',hv'] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (q+1)*q^(h-1))
  unfold gap
  linarith only [ht,mul_le_mul_of_nonneg_right hold hb,mul_nonneg
    (n_pos hq'.le j).le (a_nn s)]

include cross in
theorem arbitrary_gap (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V = 2*n q h)
    (hb : 0 ≤ b s q) :
    (2+4/((h:ℝ)-1))*a s-5/4*b s q ≤ D s q := by
  have h3 : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hp : 0 < (h:ℝ)-1 := by linarith
  have hs := m.gap_slope sy hg ho le_rfl (by linarith : 0 < q)
  rw [gap_last] at hs
  have hu := m.penultimate sy hg cross ho hh hq hv hb
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub,← mul_assoc,show ((h:ℝ)-1)*(2+4/((h:ℝ)-1))=2*((h:ℝ)+1) by field_simp;ring]
  linarith only [hs,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (h:ℝ)+1),
    mul_nonneg (sub_nonneg.mpr h3) hb]
end Model
end GirthCycles.Bounded.Process
end

/- General -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
open Process

namespace Process
theorem coefficients {q k a b D u T : ℝ}
    (hk : 3 ≤ k) (hq : 737+322*k ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : T = D-2*u)
    (hD : (2+4/(k-1))*a-5/4*b ≤ D) (hu : u ≤ (q+1)/q*(a-b)) :
    3/k*a + 3/4*b ≤ T ∧ D ≤ T+9/4*a := by
  have hq' : 0 < q := by linarith
  have hk' : 0 < k := by linarith
  have h1 : 1 ≤ (q+1)/q := (le_div_iff₀ hq').mpr (by linarith)
  have h2 : (q+1)/q ≤ 9/8 := (div_le_iff₀ hq').mpr (by linarith)
  have h3 : 2/q ≤ 1/k := (div_le_div_iff₀ hq' hk').mpr (by linarith)
  have h4 : 4/k ≤ 4/(k-1) := div_le_div_of_nonneg_left (by norm_num)
    (by linarith) (by linarith)
  have h5 : 3/k+2*((q+1)/q) ≤ 2+4/(k-1) := by
    rw [add_div,div_self hq'.ne']
    simp only [div_eq_mul_inv] at h3 h4 ⊢
    linarith only [h3,h4]
  constructor
  · linarith only [hT,hD,hu,mul_le_mul_of_nonneg_right h1 hb,mul_le_mul_of_nonneg_right h5 ha]
  linarith only [hT,hu,hb,mul_le_mul_of_nonneg_right h1 hb,mul_le_mul_of_nonneg_right h2 ha]

theorem general_close {a b D T S q k logNumber logTarget : ℝ}
    (hk : 3 ≤ k) (hq : 737+322*k ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 3/k*a + 3/4*b ≤ T)
    (hD : D ≤ T+9/4*a)
    (hS : 1 - 64*D - 44*b - 17*a ≤ q*S) (hstrict : S < 1)
    (hnum : logNumber ≤ logTarget - T + 2*(log (1-S)-log (1-1/q))) :
    logNumber ≤ logTarget - b/2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hk0 : 0 < k := by linarith
  have h1 : 3/k*a ≤ T := by linarith only [hT,hb]
  have h2 : 3/4*b ≤ T := by linarith only [hT,mul_nonneg (by positivity : 0 ≤ 3/k) ha]
  have h3 : 3*a ≤ T*k := by rwa [div_mul_eq_mul_div,div_le_iff₀ hk0] at h1
  have hn : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq0).mpr (by linarith))
  have ht := log_tangent (sub_pos.mpr hstrict) hn
  have he : (1-S - (1-1/q))/(1-1/q) = (1-q*S)/(q-1) := by
    field_simp
    ring
  rw [he] at ht
  have hbound : (1-q*S)/(q-1) ≤ T/6 := by
    rw [div_le_iff₀ hq1]
    have hp : 0 ≤ T := by linarith
    linarith only [hS,hD,h3,h2,mul_le_mul_of_nonneg_right hq hp]
  linarith only [h2,hnum,ht,hbound]

namespace Model
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}
  (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x)
include m sy cross hg hs hd in
theorem all_entropy (ho : Odd h) (hh : 3 ≤ h) (hq : 737+322*(h:ℝ) ≤ q) (hv : vol V = 2*n q h) :
    log s.N ≤ log (target q h) - b s q/2 := by
  have hk : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hq' : 8 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hv' := vol_pos s
  have hm := (moore_high (E:=E) (side:=side) sy cross hg hq' ho hh hv.le).1
  have hb := m.b_nn hp hm
  have ha := a_nn s
  have hgap := m.arbitrary_gap sy hg cross ho hh hq' hv hb
  obtain ⟨hT,hD⟩ := coefficients hk hq ha hb (show T s q = D s q - 2*delta s q from rfl)
    hgap (m.delta_bound sy hp)
  obtain ⟨hs',hn⟩ := m.completion sy hg q
  have hcost := m.cost sy cross hg hs hd ho hh hq' hv.le hm
  apply general_close hk hq ha hb hT hD hcost hs'
  have h1 : 0 < q-1 := by linarith
  have he : 1-1/q=(q-1)/q := by rw [sub_div,div_self hp.ne']
  rw [target,← hv,log_mul (by positivity) (by positivity),log_pow,
    he,log_div h1.ne' hp.ne',T,D]
  norm_num
  linarith only [hn]
end Model
end Process

/-- Quantitative cycle bound for every odd h ≥ 3. The bound concerns
injective oriented rooted cycles of length 2*(h+2). The diameter, girth
and regularity conclusion is the incidence graph characterization. -/
theorem unrestricted {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
    {side : V → Bool} {q : ℝ}
    (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 737+322*(h:ℝ) ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (g : GirthAtLeast E (2*h+2)) :
    tourMass E h ≤ target q h * √(ratio E q h) ∧ √(ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  have hk : (3:ℝ) ≤ h := by exact_mod_cast hh
  apply from_budget (E:=E) (side:=side) sy cross ho hh (by linarith) hv g
  intro V _ E' side' A s m sy' cr' hg hs hd hv'
  exact m.all_entropy sy' cr' hg hs hd ho hh hq hv'

end GirthCycles.Bounded
end
