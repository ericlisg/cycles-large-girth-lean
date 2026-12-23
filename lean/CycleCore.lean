import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/- CycleSetup -/
section
end

/- CycleEntropy -/
section

/-! Finite relative entropy and squared Hellinger distance. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α : Type} [Fintype α]

/-- Probability distribution on an arbitrary finite type. -/
structure Prob (p : α → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

def Covers (p r : α → ℝ) : Prop := ∀ i, 0 < p i → 0 < r i

def entropy (p : α → ℝ) : ℝ := -(∑ i, p i * log (p i))

def KL (p r : α → ℝ) : ℝ := ∑ i, p i * (log (p i) - log (r i))

def H2 (p r : α → ℝ) : ℝ := ∑ i, (√(p i) - √(r i))^2

lemma H2_nonneg (p r : α → ℝ) : 0 ≤ H2 p r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma H2_comm (p r : α → ℝ) : H2 p r = H2 r p := by
  exact sum_congr rfl fun i _ => by ring

lemma H2_triangle (p r s : α → ℝ) : H2 p s ≤ 2 * (H2 p r + H2 r s) := by
  unfold H2
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (√(p i) + √(s i) - 2 * √(r i))]

lemma log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log a - log b ≤ (a - b) / b := by
  rw [← Real.log_div ha.ne' hb.ne', sub_div, div_self hb.ne']
  exact Real.log_le_sub_one_of_pos (div_pos ha hb)

lemma weighted_log_le {p f : α → ℝ} (hp : Prob p) (hf : Covers p f)
    {b : ℝ} (hb : 0 < b) (h : ∑ i, p i * f i ≤ b) :
    ∑ i, p i * log (f i) ≤ log b := by
  have hpt (i : α) :
      p i * log (f i) ≤ p i * log b + (p i * f i - p i * b) / b := by
    rcases (hp.nn i).eq_or_lt with hzero | hpos
    · simp [← hzero]
    have hl := mul_le_mul_of_nonneg_left (log_tangent (hf i hpos) hb) hpos.le
    rw [mul_sub, ← mul_div_assoc, mul_sub] at hl
    linarith
  have hs := sum_le_sum (s := univ) (fun i _ => hpt i)
  simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, sum_sub_distrib,
    hp.total, one_mul] at hs
  rw [← div_eq_mul_inv] at hs
  exact hs.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hb.le))

lemma KL_lower_mass {p r : α → ℝ} (hp : Prob p) (hr : ∀ i, 0 ≤ r i)
    (hc : Covers p r) {b : ℝ} (hb : 0 < b) (hm : ∑ i, r i ≤ b) :
    -log b ≤ KL p r := by
  have hf : Covers p (fun i => r i / p i) := fun i hi => div_pos (hc i hi) hi
  have h : ∑ i, p i * (r i / p i) ≤ b := by
    refine le_trans (sum_le_sum (fun i _ => ?_)) hm
    rcases (hp.nn i).eq_or_lt with h0 | hpos
    · simpa [← h0] using hr i
    · rw [mul_div_cancel₀ _ hpos.ne']
  have he : KL p r = -∑ i, p i * log (r i / p i) := by
    rw [KL, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases (hp.nn i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [Real.log_div (hc i hpos).ne' hpos.ne']
      ring
  rw [he]
  exact neg_le_neg (weighted_log_le hp hf hb h)

lemma KL_forbidden {p r : α → ℝ} (hp : Prob p) (hr : Prob r)
    (hc : Covers p r) (avoid : α → Prop) [DecidablePred avoid]
    (hz : ∀ i, avoid i → p i = 0) (hm : 0 < ∑ i, if avoid i then 0 else r i) :
    -log (∑ i, if avoid i then 0 else r i) ≤ KL p r := by
  let s := fun i => if avoid i then 0 else r i
  have hnn : ∀ i, 0 ≤ s i := by
    intro i
    by_cases hi : avoid i <;> simp [s,hi,hr.nn]
  have hcover : Covers p s := by
    intro i hi
    have hn : ¬avoid i := fun h => hi.ne' (hz i h)
    simpa [s,hn] using hc i hi
  have he : KL p r = KL p s := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : avoid i
    · simp [hz i hi]
    · simp [s,hi]
  rw [he]
  exact KL_lower_mass hp hnn hcover hm le_rfl

private lemma hell_term {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 0 < u → 0 < v) :
    (√u - √v)^2 ≤ u * (log u - log v) + (v-u) := by
  rcases hu.eq_or_lt with h0 | hpos
  · simp [← h0,sq_sqrt hv]
  have h := log_tangent (Real.sqrt_pos.2 (hc hpos)) (Real.sqrt_pos.2 hpos)
  rw [log_sqrt hv, log_sqrt hu] at h
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.sqrt_pos.2 hpos)).mp h)
    (sqrt_nonneg u)
  rw [mul_assoc, mul_self_sqrt hu] at hm
  nlinarith [sq_sqrt hu, sq_sqrt hv]

lemma H2_le_KL {p r : α → ℝ} (hp : Prob p) (hr : ∀ i, 0 ≤ r i)
    (hm : ∑ i, r i ≤ 1) (hc : Covers p r) : H2 p r ≤ KL p r := by
  have h := sum_le_sum (s := univ)
    fun i _ => hell_term (hp.nn i) (hr i) (hc i)
  rw [sum_add_distrib, sum_sub_distrib, hp.total] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr hm))

end GirthCycles
end
end

/- CycleOverlap -/
section

/-! A one-sided quadratic estimate for the overlap of two probability laws.
The common ambient space may contain any number of extra symbols. -/
noncomputable section
namespace GirthCycles

open Finset Real

private lemma scale_low {p u : ℝ} (hp : 0 ≤ p) (h : p ≤ u) :
    (u-p)^2 ≤ 4*u*(√p-√u)^2 := by
  have hu := hp.trans h
  have he : u - p = (√u + √p) * (√u - √p) := by
    nlinarith [sq_sqrt hu, sq_sqrt hp]
  have hs : (√u + √p)^2 ≤ 4*u := by
    nlinarith [sq_sqrt hu, sq_sqrt hp, sq_nonneg (√u - √p)]
  rw [he, mul_pow, show (√p-√u)^2 = (√u-√p)^2 by ring]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

private lemma mixed {p r u : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (h : p ≤ u) :
    (u-p)*(r-u) ≤ 3*u*((√p-√u)^2+(√r-√u)^2) := by
  have hu := hp.trans h
  have he : r-u = (√r-√u)^2 + 2*√u*(√r-√u) := by
    nlinarith [sq_sqrt hu, sq_sqrt hr]
  have h1 : (u-p)*(√r-√u)^2 ≤ u*(√r-√u)^2 :=
    mul_le_mul_of_nonneg_right (sub_le_self _ hp) (sq_nonneg _)
  have h2 : (u-p)*(2*√u*(√r-√u)) ≤ (u-p)^2/2 + 2*u*(√r-√u)^2 := by
    have ha := sq_nonneg ((u-p)-2*√u*(√r-√u))
    have hb : (2*√u*(√r-√u))^2 = 4*u*(√r-√u)^2 := by
      rw [mul_pow, mul_pow, sq_sqrt hu]
      ring
    linarith only [ha,hb]
  rw [he,mul_add]
  linarith only [h1,h2,scale_low hp h,mul_nonneg hu (sq_nonneg (√p-√u))]

private lemma dot_atom {p r u : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    u*(p+r-u) ≤ p*r + 3*u*((√p-√u)^2+(√r-√u)^2) := by
  rcases le_total p u with h|h
  · linarith only [mixed hp hr h]
  rcases le_total r u with h'|h'
  · linarith only [mixed hr hp h']
  have hnn : 0 ≤ 3*u*((√p-√u)^2+(√r-√u)^2) := by positivity
  linarith only [hnn, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

variable {α : Type} [Fintype α]

/-- Uniform values may vanish on a set of extra symbols. -/
theorem overlap {p r u : α → ℝ} (hp : Prob p) (hr : Prob r) (hu : Prob u)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, u i = a ∨ u i = 0) :
    a - 3*a*(H2 p u + H2 r u) ≤ ∑ i, p i * r i := by
  have atom (i : α) :
      a*(p i+r i-u i) ≤ p i*r i + 3*a*((√(p i)-√(u i))^2+(√(r i)-√(u i))^2) := by
    rcases h i with h'|h'
    · rw [h']
      exact dot_atom (hp.nn i) (hr.nn i) ha
    · simp only [h', sqrt_zero, sub_zero, sq_sqrt (hp.nn i), sq_sqrt (hr.nn i)]
      linarith only [mul_nonneg ha (add_nonneg (hp.nn i) (hr.nn i)),mul_nonneg (hp.nn i) (hr.nn i)]
  have hs := sum_le_sum (s := univ) fun i _ => atom i
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hp.total,hr.total,hu.total,
    sum_add_distrib, ← mul_sum, sum_add_distrib] at hs
  unfold H2
  linarith only [hs]

/-- Lemma 6, with arbitrary extra symbols allowed for either law. -/
theorem overlap_card {p r u : α → ℝ} (hp : Prob p) (hr : Prob r) (hu : Prob u)
    {m : ℝ} (hm : 0 < m) (h : ∀ i, u i = 1/m ∨ u i = 0) :
    1 - 3*(H2 p u + H2 r u) ≤ m * ∑ i, p i * r i := by
  have hs := mul_le_mul_of_nonneg_left (overlap hp hr hu (by positivity) h) hm.le
  rw [mul_sub, mul_one_div_cancel hm.ne',
    ← mul_assoc m, mul_left_comm m (3 : ℝ), mul_one_div_cancel hm.ne',mul_one] at hs
  exact hs

end GirthCycles
end
end

/- CycleNonreturn -/
section

/-! Information forced by forbidding the diagonal of a two-coordinate law.
No assumption is made that a sampled cycle is a Markov chain. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α : Type} [Fintype α]

def collision (Q : α → ℝ) : ℝ := ∑ i, Q i * Q i

lemma collision_entropy {Q : α → ℝ} (hq : Prob Q) {d : ℝ} (hd : 0 < d) :
    log d - entropy Q ≤ d * collision Q - 1 := by
  have atom (i : α) : Q i * log d + Q i * log (Q i) ≤ d * (Q i * Q i) - Q i := by
    rcases (hq.nn i).eq_or_lt with he | hi
    · simp [← he]
    have h := Real.log_le_sub_one_of_pos (mul_pos hd hi)
    rw [Real.log_mul hd.ne' hi.ne'] at h
    linarith only [mul_le_mul_of_nonneg_left h hi.le]
  have hs := sum_le_sum (s := univ) fun i _ => atom i
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← mul_sum, hq.total, one_mul] at hs
  simpa only [collision,entropy,sub_neg_eq_add] using hs

variable [DecidableEq α]

def offProduct (Q : α → ℝ) (p : α × α) : ℝ :=
  if p.1 = p.2 then 0 else Q p.1 * Q p.2

def offLaw (Q : α → ℝ) (p : α × α) : ℝ :=
  offProduct Q p / (1 - collision Q)

lemma offProduct_sum {Q : α → ℝ} (hq : Prob Q) :
    ∑ p, offProduct Q p = 1 - collision Q := by
  have he (i j : α) : offProduct Q (i,j) =
      Q i * Q j - if i = j then Q i * Q i else 0 := by
    by_cases h : i = j <;> simp [offProduct,h]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_sub_distrib, ← mul_sum, hq.total, mul_one, sum_ite_eq,
    mem_univ, if_true,collision]

lemma offProduct_nn {Q : α → ℝ} (hq : Prob Q) (i : α × α) :
    0 ≤ offProduct Q i := by
  unfold offProduct
  split
  · exact le_rfl
  · exact mul_nonneg (hq.nn _) (hq.nn _)

/-- The two neighbors of a sampled vertex have identical marginals and
are distinct. The tangent is at a reference degree, independent of the
size of the actual neighborhood. -/
theorem nonreturn_entropy {Q : α → ℝ} {P : α × α → ℝ} (hq : Prob Q) (hp : Prob P)
    (hfst : ∀ i, ∑ j, P (i,j) = Q i) (hsnd : ∀ j, ∑ i, P (i,j) = Q j)
    (hdiag : ∀ i, P (i,i) = 0) {q : ℝ} (h : 0 < q) :
    H2 P (offLaw Q) ≤ entropy Q + log q +
      ((q+1)/q)*(entropy Q - log (q+1)) - entropy P := by
  have sup (p : α × α) (hpos : 0 < P p) :
      p.1 ≠ p.2 ∧ 0 < Q p.1 ∧ 0 < Q p.2 := by
    rcases p with ⟨i,j⟩
    change i ≠ j ∧ 0 < Q i ∧ 0 < Q j
    refine ⟨fun e => hpos.ne' (by rw [e,hdiag]), ?_, ?_⟩
    · rw [← hfst i]
      exact lt_of_lt_of_le hpos (single_le_sum (f := fun v => P (i,v))
        (fun v _ => hp.nn _) (mem_univ j))
    · rw [← hsnd j]
      exact lt_of_lt_of_le hpos (single_le_sum (f := fun v => P (v,j))
        (fun v _ => hp.nn _) (mem_univ i))
  have hc : Covers P (offProduct Q) := by
    intro p hi
    obtain ⟨hne,hf,hg⟩ := sup p hi
    simp only [offProduct, if_neg hne]
    exact mul_pos hf hg
  have hg : 0 < 1 - collision Q := by
    rw [← offProduct_sum hq]
    have hb : 0 < ∑ i, P i := hp.total.symm ▸ zero_lt_one
    by_contra hn
    have hz (i : α × α) (h : i ∈ univ) : P i ≤ 0 := by
      apply le_of_not_gt
      intro hx
      exact hn (lt_of_lt_of_le (hc i hx) (single_le_sum (fun j _ => offProduct_nn hq j) h))
    exact hb.not_ge (sum_nonpos hz)
  have ho : Prob (offLaw Q) := by
    refine ⟨fun i => div_nonneg (offProduct_nn hq i) hg.le, ?_⟩
    simp only [offLaw,div_eq_mul_inv,← sum_mul,offProduct_sum hq,mul_inv_cancel₀ hg.ne']
  have hl := H2_le_KL hp ho.nn ho.total.le (fun i hi => div_pos (hc i hi) hg)
  have hh (p : α × α) : P p * (log (P p) - log (offLaw Q p)) =
      P p * log (P p) - P p * log (Q p.1) - P p * log (Q p.2) +
        P p * log (1 - collision Q) := by
    rcases (hp.nn p).eq_or_lt with hzero | hi
    · simp [← hzero]
    obtain ⟨hne,hf,hg'⟩ := sup p hi
    simp only [offLaw,offProduct,if_neg hne, Real.log_div (mul_pos hf hg').ne' hg.ne',
      Real.log_mul hf.ne' hg'.ne']
    ring
  have h1 : ∑ p, P p * log (Q p.1) = -entropy Q := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,hfst,entropy, neg_neg]
  have h2 : ∑ p, P p * log (Q p.2) = -entropy Q := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [← sum_mul,hsnd,entropy, neg_neg]
  have h3 : ∑ p, P p * log (P p) = -entropy P := (neg_neg _).symm
  rw [KL, sum_congr rfl (fun i _ => hh i), sum_add_distrib, sum_sub_distrib,
    sum_sub_distrib, h1,h2,h3, ← sum_mul,hp.total,one_mul] at hl
  have hd : 0 < q+1 := by positivity
  have ht := log_tangent hg (div_pos h hd)
  rw [Real.log_div h.ne' hd.ne'] at ht
  have h4 : (1 - collision Q - q/(q+1)) / (q/(q+1)) = (1 - (q+1)*collision Q)/q := by
    field_simp
    ring
  rw [h4] at ht
  have h6 : log (1 - collision Q) - (log q - log (q+1)) ≤
      (entropy Q - log (q+1)) / q := by
    exact ht.trans (div_le_div_of_nonneg_right (by linarith only [collision_entropy hq hd]) h.le)
  have h7 : (q+1)/q * (entropy Q - log (q+1)) =
      (entropy Q - log (q+1)) + (entropy Q - log (q+1))/q := by
    field_simp
  rw [h7]
  linarith only [hl,h6]

end GirthCycles
end
end

/- CycleRigidity -/
section

/-! Entropy rigidity for the two girth parameters in Conjecture 5. -/
noncomputable section
namespace GirthCycles

open Finset Real

def partialSum (f : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, f i

/-- Decreasing increments imply that the average over a shorter prefix
bounds the average over a longer one, also when the sums are negative. -/
lemma prefix_cross {f : ℕ → ℝ} (hf : Antitone f) {j N : ℕ} (hle : j ≤ N) :
    (j : ℝ) * partialSum f N ≤ (N : ℝ) * partialSum f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  have ha : (j : ℝ) * f j ≤ partialSum f j := by
    calc (j : ℝ) * f j = ∑ _i ∈ range j, f j := by simp
         _ ≤ partialSum f j := sum_le_sum fun _ h => hf (mem_range.mp h).le
  have hb : (∑ i ∈ range k, f (j+i)) ≤ (k : ℝ) * f j := by
    calc (∑ i ∈ range k, f (j+i)) ≤ ∑ _i ∈ range k, f j :=
           sum_le_sum fun _ _ => hf (Nat.le_add_right _ _)
         _ = (k : ℝ) * f j := by simp
  unfold partialSum
  rw [sum_range_add, Nat.cast_add]
  unfold partialSum at ha
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) j)]

variable {ι : Type} [Fintype ι]

def meanLen (w : ι → ℝ) (m : ι → ℕ) := ∑ i, w i * (m i : ℝ)

lemma prefix_mix {f : ℕ → ℝ} (hf : Antitone f)
    {w : ι → ℝ} (hw : Prob w) {m : ι → ℕ} {N : ℕ} (hn : ∀ i, m i ≤ N)
    (hm : 0 < meanLen w m) :
    partialSum f N ≤ ((N : ℝ) / meanLen w m) * ∑ i, w i * partialSum f (m i) := by
  have hp (i : ι) : (w i * (m i : ℝ)) * partialSum f N ≤
      (N : ℝ) * (w i * partialSum f (m i)) := by
    linarith only [mul_le_mul_of_nonneg_left (prefix_cross hf (hn i)) (hw.nn i)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
  have h := sum_le_sum (s := univ) fun i _ => hp i
  rw [← sum_mul, ← mul_sum] at h
  exact h

def deficit (f : ℕ → ℝ) (b : ℝ) (N : ℕ) : ℝ := b - partialSum f N - 2 * f 0

/-- Quantitative form of Lemma 2. Here f i is the centered entropy
increment with index i+2, and N is h+1. -/
theorem entropy_rigidity {q : ℝ} (hq : 8 ≤ q) {f : ℕ → ℝ} (hf : Antitone f)
    {w : ι → ℝ} (hw : Prob w) {m : ι → ℕ} {N : ℕ} (hn : ∀ i, m i ≤ N)
    (hm : 0 < meanLen w m)
    (hA : 3/2 ≤ (N : ℝ) / meanLen w m) (hB : (N : ℝ) / meanLen w m ≤ 9/4)
    {a b l c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hmix : ∑ i, w i * partialSum f (m i) = b - 2*a - l)
    (hfirst : f 0 ≤ (q+1)/q * (a-b) - c) :
    3/4*(a+b+l+c) ≤ deficit f b N ∧
      ∀ i < N, |f i| ≤ (2*(N:ℝ)+4)*deficit f b N := by
  have hq' : 0 < q := by linarith only [hq]
  have hq1 : 1 ≤ (q+1)/q := (le_div_iff₀ hq').mpr (by linarith)
  have hq2 : (q+1)/q ≤ 9/8 := (div_le_iff₀ hq').mpr (by linarith only [hq])
  have ht : f 0 ≤ 9/8*a-b-c := by
    linarith only [hfirst, mul_le_mul_of_nonneg_right hq1 hb, mul_le_mul_of_nonneg_right hq2 ha]
  have hprefix := prefix_mix hf hw hn hm
  rw [hmix] at hprefix
  have hdef : 3/4*(a+b+l+c) ≤ deficit f b N := by
    unfold deficit
    linarith only [hprefix, ht, hl, hc, mul_le_mul_of_nonneg_right hB hb,
      mul_le_mul_of_nonneg_right hA ha, mul_le_mul_of_nonneg_right hA hl]
  refine ⟨hdef, ?_⟩
  intro i hi
  have ht' : f 0 ≤ 3/2 * deficit f b N := by linarith only [ht,hdef,hb,hl,hc]
  have hnn : 0 ≤ deficit f b N := by linarith only [hdef,ha,hb,hl,hc]
  have hcst : partialSum f N ≤ f i + (N : ℝ) * (3/2 * deficit f b N) := by
    have hadd : (∑ j ∈ (range N).erase i, f j) ≤
        ∑ _j ∈ (range N).erase i, (3/2 * deficit f b N) :=
      sum_le_sum fun j _ => (hf (Nat.zero_le j)).trans ht'
    have hcnt : (((range N).erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (card_le_card (erase_subset i (range N))).trans_eq (card_range N)
    rw [sum_const,nsmul_eq_mul] at hadd
    unfold partialSum
    rw [← add_sum_erase _ f (mem_range.mpr hi)]
    exact add_le_add_right (hadd.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))) _
  have heq : deficit f b N = b - partialSum f N - 2 * f 0 := rfl
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hnn
  apply abs_le.mpr
  constructor
  · linarith only [hcst,ht',heq,hb,hn']
  · linarith only [hf (Nat.zero_le i),ht',hnn,hn']

end GirthCycles
end
end

/- CycleWeights -/
section

/-! The two exact odd-window mixtures in the quadrangle and hexagon cases. -/
noncomputable section
namespace GirthCycles

open Finset Real

def powers (r : ℕ) (q : ℝ) : ℝ := ∑ i : Fin r, q^(2*i.val)
def weights (r : ℕ) (q : ℝ) (i : Fin r) := q^(2*i.val) / powers r q
def window {r : ℕ} (i : Fin r) := 2*i.val

lemma odd_prob {r : ℕ} {q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    Prob (weights r q) := by
  have hp : 0 < powers r q := by
    have he : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
    exact sum_pos (fun _ _ => by positivity) he
  refine ⟨fun i => div_nonneg (pow_nonneg hq.le _) hp.le,?_⟩
  unfold weights
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hp.ne'

lemma window_le {r : ℕ} (i : Fin r) : window i ≤ 2*r :=
  Nat.mul_le_mul_left _ i.isLt.le

lemma odd_length_two {q : ℝ} (h : 8 ≤ q) :
    0 < meanLen (weights 2 q) window ∧
    3/2 ≤ 4 / meanLen (weights 2 q) window ∧ 4 / meanLen (weights 2 q) window ≤ 9/4 := by
  have hq : 0 < q := by linarith only [h]
  have hm : meanLen (weights 2 q) window = (2*q^2)/(1+q^2) := by
    unfold meanLen weights window powers
    rw [Fin.sum_univ_two]
    simp [Fin.sum_univ_two]
    ring
  rw [hm]
  have hh : 4 / (2*q^2/(1+q^2)) = (2+2*q^2)/q^2 := by field_simp; ring
  rw [hh]
  refine ⟨by positivity, (le_div_iff₀ (by positivity : 0 < q^2)).mpr ?_,
    (div_le_iff₀ (by positivity : 0 < q^2)).mpr ?_⟩
  · nlinarith only [sq_nonneg q]
  · nlinarith only [h, sq_nonneg (q-8)]

lemma odd_length_three {q : ℝ} (h : 8 ≤ q) :
    0 < meanLen (weights 3 q) window ∧
    3/2 ≤ 6 / meanLen (weights 3 q) window ∧ 6 / meanLen (weights 3 q) window ≤ 9/4 := by
  have hq : 0 < q := by linarith only [h]
  have hm : meanLen (weights 3 q) window = (2*q^2+4*q^4)/(1+q^2+q^4) := by
    unfold meanLen weights window powers
    rw [Fin.sum_univ_three]
    simp [Fin.sum_univ_three]
    ring
  rw [hm, div_div_eq_mul_div]
  have hp : 0 < 2*q^2+4*q^4 := by positivity
  refine ⟨by positivity, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · nlinarith only [sq_nonneg q]
  · have hq2 : 64 ≤ q^2 := by nlinarith only [h,sq_nonneg (q-8)]
    nlinarith only [hq2,sq_nonneg (q^2-64)]

theorem two_cases {q : ℝ} (h : 8 ≤ q) {r : ℕ} (hr : r = 2 ∨ r = 3)
    {f : ℕ → ℝ} (hf : Antitone f) {a b l c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hmix : ∑ i : Fin r, weights r q i * partialSum f (window i) = b - 2*a - l)
    (hfirst : f 0 ≤ (q+1)/q * (a-b) - c) :
    3/4*(a+b+l+c) ≤ deficit f b (2*r) ∧
      ∀ i < 2*r, |f i| ≤ (2*((2*r:ℕ):ℝ)+4)*deficit f b (2*r) := by
  have hw : Prob (weights r q) := odd_prob (by omega) (by linarith only [h])
  refine entropy_rigidity h hf hw window_le ?_ ?_ ?_ ha hb hl hc hmix hfirst
  · rcases hr with rfl|rfl
    · exact (odd_length_two h).1
    · exact (odd_length_three h).1
  · rcases hr with rfl|rfl
    · norm_num
      exact (odd_length_two h).2.1
    · norm_num
      exact (odd_length_three h).2.1
  · rcases hr with rfl|rfl
    · norm_num
      exact (odd_length_two h).2.2
    · norm_num
      exact (odd_length_three h).2.2

end GirthCycles
end
end

/- CycleCost -/
section

/-! Terminal extension costs and the reward for ruling out one neighbor.
All alphabets are finite. The distinguished symbol is allowed to have
zero mass under the reference law. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α ι Y : Type} [Fintype α] [Fintype ι] [Fintype Y]

lemma positive_avoidance {p r : α → ℝ} (hp : Prob p) (hr : Prob r)
    (hc : Covers p r) {z : α} (hz : p z = 0) : 0 < 1-r z := by
  classical
  rw [← hr.total, ← sum_erase_eq_sub (mem_univ z)]
  have hm : 0 < ∑ i ∈ univ.erase z, p i := by
    rw [sum_erase_eq_sub (mem_univ z),hp.total,hz,sub_zero]
    exact zero_lt_one
  by_contra hn
  have hle (i : α) (hi : i ∈ univ.erase z) : p i ≤ 0 := by
    apply le_of_not_gt
    intro h
    exact hn (lt_of_lt_of_le (hc i h) (single_le_sum (fun j _ => hr.nn j) hi))
  exact hm.not_ge (sum_nonpos hle)

lemma single_avoidance {p r : α → ℝ} (hp : Prob p) (hr : Prob r)
    (hc : Covers p r) {z : α} (hz : p z = 0) : -log (1-r z) ≤ KL p r := by
  classical
  have hs : (∑ i, if i = z then 0 else r i) = 1-r z := by
    have he (i : α) : (if i = z then 0 else r i) =
        r i - (if i = z then r z else 0) := by
      by_cases h : i = z <;> simp [h]
    simp only [he,sum_sub_distrib,hr.total,sum_ite_eq',mem_univ,if_true]
  rw [← hs]
  exact KL_forbidden hp hr hc (fun i => i = z) (fun _ h => h.symm ▸ hz)
    (hs.symm ▸ positive_avoidance hp hr hc hz)

def crossEntropy (p r : α → ℝ) : ℝ := -(∑ i, p i * log (r i))

/-- After averaging over paths, the lost entropy is at least
minus the log of the mean allowed mass. -/
theorem extension_cost {p : Y → ℝ} (hp : Prob p)
    {P R : Y → α → ℝ} (hP : ∀ y, Prob (P y)) (hR : ∀ y, Prob (R y))
    (hc : ∀ y, Covers (P y) (R y)) (Z : Y → α) (hz : ∀ y, P y (Z y) = 0)
    {b : ℝ} (hb : 0 < b) (hm : 1-b ≤ ∑ y, p y * R y (Z y)) :
    ∑ y, p y * entropy (P y) ≤ (∑ y, p y * crossEntropy (P y) (R y)) + log b := by
  have hf : Covers p (fun y => 1-R y (Z y)) :=
    fun y _ => positive_avoidance (hP y) (hR y) (hc y) (hz y)
  have hav : ∑ y, p y * (1-R y (Z y)) ≤ b := by
    simp only [mul_sub,mul_one,sum_sub_distrib,hp.total]
    linarith only [hm]
  have hlog := weighted_log_le hp hf hb hav
  have hatom (y : Y) : p y * entropy (P y) ≤
      p y * crossEntropy (P y) (R y) + p y * log (1-R y (Z y)) := by
    have he := single_avoidance (hP y) (hR y) (hc y) (hz y)
    rw [KL] at he
    simp only [mul_sub, sum_sub_distrib] at he
    unfold entropy crossEntropy
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [he]) (hp.nn y)
  have hs := sum_le_sum (s := univ) fun y _ => hatom y
  rw [sum_add_distrib] at hs
  exact hs.trans (add_le_add_right hlog _)

private lemma reciprocal {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    (1-(m-q)/q) / q ≤ 1/m := by
  field_simp
  linarith only [sq_nonneg (m-q)]

/-- Error per oriented edge. Good edges use the signed degree correction
and the Hellinger terms. Bad edges are charged their full mass. -/
def edgeError (q m : ℝ) (R Q U : α → ℝ) : ℝ :=
  if q/3 ≤ m ∧ m ≤ 3*q then (m-q)/q + 9*(H2 R U + H2 Q U) else 1

lemma edge_overlap {q m : ℝ} (hq : 0 < q) {R Q U : α → ℝ}
    (hr : Prob R) (hp : Prob Q) (hu : Prob U)
    (h : ∀ i, U i = 1/m ∨ U i = 0) :
    1 - edgeError q m R Q U ≤ q * ∑ i, R i * Q i := by
  unfold edgeError
  split
  next hvalid =>
    have hgood := hvalid.1
    have hm : 0 < m := by linarith only [hq,hgood]
    have hm' : 3*(1/m) ≤ 9/q := by
      field_simp
      linarith only [hgood]
    have hh := mul_le_mul_of_nonneg_right hm' (add_nonneg (H2_nonneg R U) (H2_nonneg Q U))
    have hb := overlap hr hp hu (div_nonneg zero_le_one hm.le) h
    rw [mul_comm q, ← div_le_iff₀ hq]
    have he : 9/q * (H2 R U + H2 Q U) = 9*(H2 R U + H2 Q U)/q := by
      rw [div_mul_eq_mul_div]
    rw [he] at hh
    rw [show 1 - ((m-q)/q + 9*(H2 R U + H2 Q U)) =
          (1 - (m-q)/q) - 9*(H2 R U + H2 Q U) by ring, sub_div]
    linarith only [reciprocal hq hm,hh,hb]
  next hbad =>
    rw [sub_self]
    exact mul_nonneg hq.le (sum_nonneg fun i _ => mul_nonneg (hr.nn i) (hp.nn i))

theorem mean_overlap {q : ℝ} (hq : 0 < q) {w : ι → ℝ} (hw : Prob w)
    {m : ι → ℝ} {R Q U : ι → α → ℝ} (hr : ∀ i, Prob (R i)) (hp : ∀ i, Prob (Q i))
    (hu : ∀ i, Prob (U i)) (h : ∀ i z, U i z = 1/m i ∨ U i z = 0)
    {E : ℝ} (he : ∑ i, w i * edgeError q (m i) (R i) (Q i) (U i) ≤ E) :
    (1-E)/q ≤ ∑ i, w i * ∑ z, R i z * Q i z := by
  have ha (i : ι) : w i - w i * edgeError q (m i) (R i) (Q i) (U i) ≤
      (w i * ∑ z, R i z * Q i z)*q := by
    linarith only [mul_le_mul_of_nonneg_left (edge_overlap hq (hr i) (hp i) (hu i) (h i))
      (hw.nn i)]
  have hs := sum_le_sum (s := univ) fun i _ => ha i
  rw [sum_sub_distrib, hw.total, ← sum_mul] at hs
  exact (div_le_iff₀ hq).mpr ((sub_le_sub_left he 1).trans hs)

end GirthCycles
end
end

/- CycleEndpoint -/
section

/-! Aggregating the conditional laws of the two endpoint exclusions. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α ι Y : Type} [Fintype α] [Fintype ι] [Fintype Y]

/-- One endpoint of a random central path. The sample space Y consists
of paths in the support. The edge classes ι index conditional laws, and
α includes the extra symbol for a missing short path. -/
structure Endpoint (Y ι α : Type) [Fintype Y] [Fintype ι] [Fintype α] where
  path : Y → ℝ
  edge : ι → ℝ
  ext : Y → α → ℝ
  seen : ι → α → ℝ
  avoid : ι → α → ℝ
  flat : ι → α → ℝ
  m : ι → ℝ
  initial : Y → ι
  symbol : Y → α
  pathProb : Prob path
  edgeProb : Prob edge
  extProb : ∀ y, Prob (ext y)
  seenProb : ∀ i, Prob (seen i)
  avoidProb : ∀ i, Prob (avoid i)
  flatProb : ∀ i, Prob (flat i)
  uniform : ∀ i z, flat i z = 1/m i ∨ flat i z = 0
  support : ∀ y, Covers (ext y) (seen (initial y))
  excluded : ∀ y, ext y (symbol y) = 0
  observed : ∀ f : ι → α → ℝ,
    (∑ y, path y * ∑ z, ext y z * f (initial y) z) =
      ∑ i, edge i * ∑ z, seen i z * f i z
  forbidden : ∀ f : ι → α → ℝ,
    (∑ y, path y * f (initial y) (symbol y)) =
      ∑ i, edge i * ∑ z, avoid i z * f i z

namespace Endpoint

def nextEntropy (A : Endpoint Y ι α) := ∑ i, A.edge i * entropy (A.seen i)

def extensionEntropy (A : Endpoint Y ι α) := ∑ y, A.path y * entropy (A.ext y)

def error (A : Endpoint Y ι α) (q : ℝ) :=
  ∑ i, A.edge i * edgeError q (A.m i) (A.avoid i) (A.seen i) (A.flat i)

lemma cross (A : Endpoint Y ι α) :
    (∑ y, A.path y * crossEntropy (A.ext y) (A.seen (A.initial y))) = A.nextEntropy := by
  simpa only [nextEntropy,crossEntropy,entropy,mul_neg,sum_neg_distrib] using
    A.observed (fun i z => -log (A.seen i z))

/-- Entropy loss for excluding one neighbor, expressed directly in terms
of the mean signed degree and Hellinger errors. -/
theorem loss (A : Endpoint Y ι α) {q E : ℝ} (hq : 1 < q) (he : 0 ≤ E)
    (herr : A.error q ≤ E) :
    A.extensionEntropy ≤ A.nextEntropy + log (1-1/q + E/q) := by
  have hq' : 0 < q := by linarith only [hq]
  have hm := mean_overlap hq' A.edgeProb A.avoidProb A.seenProb
    A.flatProb A.uniform herr
  rw [← A.forbidden A.seen] at hm
  have hb : 0 < 1-1/q + E/q := by
    have hl : 1/q < 1 := (div_lt_iff₀ hq').mpr (by linarith only [hq])
    linarith only [hl,div_nonneg he hq'.le]
  have hh : 1-(1-1/q+E/q) ≤ ∑ y, A.path y * A.seen (A.initial y) (A.symbol y) := by
    rw [sub_div] at hm
    linarith only [hm]
  rw [← A.cross]
  exact extension_cost A.pathProb A.extProb (fun y => A.seenProb (A.initial y))
    A.support A.symbol A.excluded hb hh

/-- The total loss can be expressed relative to the exact regular count.
When q - 1 ≥ 8 C, the remaining error costs at most one quarter of T. -/
theorem terminal (A : Endpoint Y ι α) {q C T : ℝ} (hq : 1 < q)
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hsize : 8*C ≤ q-1)
    (herr : A.error q ≤ C*T) :
    2*A.extensionEntropy ≤ 2*A.nextEntropy + 2*log (1-1/q) + T/4 := by
  have hq' : 0 < q := by linarith only [hq]
  have hu : 0 < 1-1/q := sub_pos.mpr ((div_lt_iff₀ hq').mpr (by linarith only [hq]))
  have hv : 0 < 1-1/q + C*T/q := add_pos_of_pos_of_nonneg hu (by positivity)
  have ha := A.loss hq (mul_nonneg hc ht) herr
  have hb := log_tangent hv hu
  have he : (1-1/q+C*T/q - (1-1/q))/(1-1/q) = C*T/(q-1) := by
    rw [add_sub_cancel_left, show 1-1/q = (q-1)/q by field_simp]
    field_simp
  rw [he] at hb
  have hr : C*T/(q-1) ≤ T/8 := by
    rw [div_le_iff₀ (by linarith only [hq] : 0 < q-1)]
    linarith only [mul_le_mul_of_nonneg_right hsize ht]
  linarith only [ha,hb,hr]

end Endpoint

end GirthCycles
end
end

/- CycleAnalytic -/
section

/-! Combining the entropy and projection estimates once a finite path model
has been specified. This statement is conditional on the path hypotheses. -/
noncomputable section
namespace GirthCycles

open Real Finset

variable {α ι Y : Type} [Fintype α] [Fintype ι] [Fintype Y]

/-- Entropy of the central path written in terms of the edge deficit b
and the centered increments f. The polygon parameter k is 2r. -/
def central (q n b : ℝ) (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  log (2*n*(q+1)) - b + (2*r:ℕ)*log q + partialSum f (2*r)

/-- Rooted oriented reference count. -/
def reference (q n : ℝ) (r : ℕ) : ℝ :=
  2*n*(q+1)*q^(2*r)*(q-1)^2

lemma central_identity {q n b : ℝ} (hq : 1 < q) (hn : 0 < n)
    (r : ℕ) (f : ℕ → ℝ) :
    central q n b r f + 2*(log q + f 0) + 2*log (1-1/q) =
      log (reference q n r) - deficit f b (2*r) := by
  have hq' : 0 < q := by linarith only [hq]
  have hm : 0 < q-1 := sub_pos.mpr hq
  have he : 1-1/q = (q-1)/q := by field_simp
  unfold central reference deficit
  rw [he, Real.log_div hm.ne' hq'.ne',
    Real.log_mul (by positivity : 2*n*(q+1)*q^(2*r) ≠ 0) (by positivity),
    Real.log_mul (by positivity : 2*n*(q+1) ≠ 0) (by positivity), log_pow,log_pow]
  push_cast
  ring

/-- The final analytic bound of the manuscript. The inputs include the
entropy of the mixed odd paths, the bound coming from non-return, the
entropy chain bound, and the mean error estimate from the geometric
path comparison. No extremal inequality for the count is assumed. -/
theorem analytic_bound (A : Endpoint Y ι α) {r : ℕ} (hr : r = 2 ∨ r = 3)
    {q n e N C : ℝ} (hq : 8 ≤ q) (hn : 0 < n) (he : 0 < e)
    (he' : e ≤ n*(q+1)) (hN : 0 < N) (hC : 0 ≤ C) (hqC : 8*C ≤ q-1)
    {f : ℕ → ℝ} (hf : Antitone f) {a b l c : ℝ}
    (ha : 0 ≤ a) (hb : log (n*(q+1)/e) ≤ b) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (hmix : ∑ i : Fin r, weights r q i * partialSum f (window i) = b - 2*a - l)
    (hfirst : f 0 ≤ (q+1)/q * (a-b) - c)
    (hnext : A.nextEntropy = log q + f 0)
    (hchain : log N ≤ central q n b r f + 2*A.extensionEntropy)
    (herr : A.error q ≤ C*deficit f b (2*r)) :
    N ≤ reference q n r * √(e/(n*(q+1))) ∧
      (N = reference q n r → a = 0 ∧ b = 0 ∧ l = 0 ∧ c = 0) := by
  have hq1 : 1 < q := by linarith only [hq]
  have hq' : 0 < q := by linarith only [hq]
  have hm : 0 < q-1 := sub_pos.mpr hq1
  have hp : 0 < n*(q+1) := by positivity
  have hb' : 0 ≤ b := le_trans (log_nonneg (by rwa [le_div_iff₀ he,one_mul])) hb
  have ht := (two_cases hq hr hf ha hb' hl hc hmix hfirst).1
  have ht' : 0 ≤ deficit f b (2*r) := by linarith only [ht,ha,hb',hl,hc]
  have hend := A.terminal hq1 hC ht' hqC herr
  rw [hnext] at hend
  have hloss : log N ≤ log (reference q n r) - 3/4*deficit f b (2*r) := by
    linarith only [hchain,hend,central_identity (b := b) hq1 hn r f]
  constructor
  · have href : 0 < reference q n r := by unfold reference; positivity
    have hs : 0 < √(e/(n*(q+1))) := by positivity
    rw [← Real.log_le_log_iff hN (mul_pos href hs),
      Real.log_mul href.ne' hs.ne',log_sqrt (by positivity), Real.log_div he.ne' hp.ne']
    rw [Real.log_div hp.ne' he.ne'] at hb
    linarith only [hloss,ht,ha,hb',hl,hc,hb]
  · intro h
    rw [h] at hloss
    constructor
    · linarith only [hloss,ht,ha,hb',hl,hc]
    constructor
    · linarith only [hloss,ht,ha,hb',hl,hc]
    constructor
    · linarith only [hloss,ht,ha,hb',hl,hc]
    · linarith only [hloss,ht,ha,hb',hl,hc]

end GirthCycles
end
end

/- CycleGeometry -/
section

/-! Geometric comparison of short and long paths, valid in every graph
with the stated lower girth bound, without regularity assumptions. -/
namespace GirthCycles

variable {V : Type} {E : V → V → Prop} {x y z w r s a b : V} {i j h : ℕ}

/-- A non-returning walk of positive length i, from x via first neighbor
r, with final step from s to y. A single edge uses r=y and s=x. -/
inductive Run (E : V → V → Prop) : ℕ → V → V → V → V → Prop
  | one {x y : V} (hxy : E x y) : Run E 1 x y x y
  | step {i : ℕ} {x y z s t : V} (hxy : E x y) (p : Run E i y z s t)
      (hne : x ≠ z) : Run E (i+1) x y s t

/-- No positive non-returning closed walk of length at most 2h. On
bipartite simple graphs this is the girth bound 2h+2. -/
def HighGirth (E : V → V → Prop) (h : ℕ) :=
  ∀ {j x r s}, Run E j x r s x → 2*h < j

def Short (E : V → V → Prop) (h : ℕ) (x y : V) :=
  ∃ j, j ≤ h ∧ Odd j ∧ ∃ r s, Run E j x r s y

namespace Run

lemma positive (p : Run E i x r s y) : 0 < i := by cases p <;> omega

lemma start (p : Run E i x r s y) : E x r := by cases p <;> assumption

lemma finish (p : Run E i x r s y) : E s y := by induction p <;> assumption

lemma length_one (p : Run E 1 x r s y) : r = y ∧ s = x := by
  cases p with
  | one => exact ⟨rfl,rfl⟩
  | step _ p _ => exact (Nat.lt_irrefl 0 p.positive).elim

lemma tail (p : Run E (i+1) x r s y) (hi : 0 < i) :
    ∃ a, Run E i r a s y ∧ x ≠ a := by
  cases p with
  | one => omega
  | step _ p he => exact ⟨_,p,he⟩

lemma append (p : Run E i x r s y) (hy : E y z) (hne : s ≠ z) :
    Run E (i+1) x r y z := by
  induction p with
  | one h => exact .step h (.one hy) hne
  | step h _ ht ih => exact .step h (ih hy hne) ht

lemma reverse (p : Run E i x r s y) (sym : ∀ {a b}, E a b → E b a) :
    Run E i y s r x := by
  induction p with
  | one h => exact .one (sym h)
  | step h _ he ih => exact ih.append (sym h) he.symm

lemma concatenate (p : Run E i x r s y) (p' : Run E j y a b z) (hne : s ≠ a) :
    Run E (i+j) x r b z := by
  induction p with
  | one he =>
    rw [Nat.add_comm]
    exact .step he p' hne
  | step he _ ht ih =>
    rw [Nat.succ_add]
    exact .step he (ih p' hne) ht

lemma monotone {F : V → V → Prop} (p : Run E i x r s y)
    (sub : ∀ {u v}, E u v → F u v) : Run F i x r s y := by
  induction p with
  | one he => exact .one (sub he)
  | step he _ hn ih => exact .step (sub he) ih hn

end Run

lemma HighGirth.subgraph {F : V → V → Prop} (hg : HighGirth E h)
    (sub : ∀ {u v}, F u v → E u v) : HighGirth F h :=
  fun {_ _ _ _} p => hg (p.monotone sub)

namespace HighGirth

variable (hg : HighGirth E h) (sym : ∀ {u v}, E u v → E v u)
include hg sym

lemma first_eq (p : Run E i x r s y) (p' : Run E j x a b y)
    (hlen : i+j ≤ 2*h) : r = a := by
  by_contra he
  exact (hg ((p.reverse sym).concatenate p' he)).not_ge hlen

lemma last_eq (p : Run E i x r s y) (p' : Run E j x a b y)
    (hlen : i+j ≤ 2*h) : s = b :=
  hg.first_eq sym (p.reverse sym) (p'.reverse sym) hlen

lemma length_eq (p : Run E i x r s y) (p' : Run E j x a b y)
    (hlen : i+j ≤ 2*h) : i = j := by
  induction i generalizing j x r a with
  | zero => exact (Nat.lt_irrefl 0 p.positive).elim
  | succ i ih =>
    have hr := hg.first_eq sym p p' hlen
    subst a
    cases j with
    | zero => exact (Nat.lt_irrefl 0 p'.positive).elim
    | succ j =>
      by_cases hi : i = 0
      · subst i
        have he := p.length_one.1
        by_cases hj : j = 0
        · omega
        subst r
        obtain ⟨_,q,_⟩ := p'.tail (by omega)
        have := hg q
        omega
      by_cases hj : j = 0
      · subst j
        have he := p'.length_one.1
        subst r
        obtain ⟨_,q,_⟩ := p.tail (by omega)
        have := hg q
        omega
      obtain ⟨r',q,_⟩ := p.tail (by omega)
      obtain ⟨a',q',_⟩ := p'.tail (by omega)
      exact congrArg Nat.succ (ih q q' (by omega))

lemma excludes_first (p : Run E h x z w y) (p' : Run E (h+2) x r s y) : r ≠ z := by
  intro he
  subst r
  cases h with
  | zero => exact (Nat.lt_irrefl 0 p.positive).elim
  | succ h =>
    obtain ⟨_,t',_⟩ := p'.tail (by omega)
    by_cases h0 : h = 0
    · subst h
      have he := p.length_one.1
      subst z
      have := hg t'
      omega
    obtain ⟨_,t,_⟩ := p.tail (by omega)
    have := hg.length_eq sym t t' (by omega)
    omega

lemma no_backtrack (p : Run E h x z w y) (p' : Run E j r a b s)
    (hxr : E x r) (hr : r ≠ z) (hj : j ≤ h) : b ≠ y := by
  intro he
  subst b
  have hu := Run.step (sym hxr) p hr
  cases j with
  | zero => exact (Nat.lt_irrefl 0 p'.positive).elim
  | succ j =>
    by_cases h0 : j = 0
    · subst j
      have he := p'.length_one.2
      subst y
      have := hg hu
      omega
    obtain ⟨_,v,_⟩ := (p'.reverse sym).tail (by omega)
    have := hg.length_eq sym hu (v.reverse sym) (by omega)
    omega

/-- For fixed short-path endpoints, the exact set of long-path
projections is determined by the short neighboring pairs. -/
theorem bridge (ho : Odd h) (p : Run E h x z w y) :
    Run E (h+2) x r s y ↔
      E x r ∧ E s y ∧ r ≠ z ∧ s ≠ w ∧ Short E h r s := by
  constructor
  · intro u
    have hn := p.positive
    obtain ⟨a,t,_⟩ := u.tail (by omega)
    obtain ⟨b,v,_⟩ := (t.reverse sym).tail hn
    exact ⟨u.start,u.finish,hg.excludes_first sym p u,
      hg.excludes_first sym (p.reverse sym) (u.reverse sym),
      h,le_rfl,ho,a,b,v.reverse sym⟩
  · rintro ⟨hxr,hsy,hr,hs,j,hj,ho',a,b,t⟩
    have hby := hg.no_backtrack sym p t hxr hr hj
    have hax := hg.no_backtrack sym (p.reverse sym) (t.reverse sym) (sym hsy) hs hj
    have v := (Run.step hxr t hax.symm).append hsy hby
    have hgt : h < j+2 := by
      by_contra! hle
      exact hr (hg.first_eq sym v p (by omega))
    obtain ⟨k,hk⟩ := ho
    obtain ⟨l,hl⟩ := ho'
    have he : j = h := by omega
    exact he ▸ v

/-- A long path with a short connection between its endpoints forces
that short connection to have the maximum permitted length. -/
lemma outer_length (ho : Odd h) (p : Run E (h+2) x r s y)
    (q : Run E j x z w y) (hj : j ≤ h) (hj' : Odd j) : j = h := by
  obtain ⟨k,hk⟩ := ho
  obtain ⟨l,hl⟩ := hj'
  by_contra he
  have := hg.length_eq sym p q (by omega)
  omega

end HighGirth

end GirthCycles
end

/- CycleProjection -/
section

/-! Comparing good long paths with choices of two neighbors at the
ends of a good short path. Both counts are indexed by (x,y,r,s). -/

noncomputable section
namespace GirthCycles

open Finset
open scoped Classical

variable {V : Type} {E : V → V → Prop} {h i : ℕ} {x r s y : V}

lemma Run.color (p : Run E i x r s y) (side : V → Bool)
    (cross : ∀ {u v}, E u v → side u ≠ side v) :
    side x = side y ↔ Even i := by
  induction p with
  | one he => simp [cross he]
  | @step i x y z s t hxy _ _ ih =>
    rw [Nat.even_add_one, ← ih]
    have hne := cross hxy
    cases hx : side x <;> cases hy : side y <;> cases ht : side t <;>
      simp_all

lemma Run.cross (p : Run E i x r s y) (side : V → Bool)
    (cross : ∀ {u v}, E u v → side u ≠ side v) (ho : Odd i) : side x ≠ side y :=
  fun he => (Nat.not_even_iff_odd.mpr ho) ((p.color side cross).mp he)

def restricted (E : V → V → Prop) (good : V → Prop) (x y : V) :=
  E x y ∧ good x ∧ good y

abbrev Quad (V : Type) := (V × V) × (V × V)

variable [Fintype V]

def defectSet (E : V → V → Prop) (good : V → Prop) (h : ℕ) (side : V → Bool) :=
  univ.filter fun p : V × V =>
    side p.1 ≠ side p.2 ∧ ¬ Short (restricted E good) h p.1 p.2

def observed (E : V → V → Prop) (good : V → Prop) (h : ℕ) :=
  univ.filter fun t : Quad V =>
    Run (restricted E good) (h+2) t.1.1 t.2.1 t.2.2 t.1.2

def ideal (E : V → V → Prop) (good : V → Prop) (h : ℕ) :=
  univ.filter fun t : Quad V => ∃ z w,
    Run (restricted E good) h t.1.1 z w t.1.2 ∧ E t.1.1 t.2.1 ∧
      E t.2.2 t.1.2 ∧ t.2.1 ≠ z ∧ t.2.2 ≠ w

def near (E : V → V → Prop) (x : V) := univ.filter (E x)

def oriented (E : V → V → Prop) := univ.filter fun p : V × V => E p.1 p.2

def badEdges (E : V → V → Prop) (good : V → Prop) :=
  (oriented E).filter fun p => ¬good p.1

def risk (E : V → V → Prop) (good : V → Prop) (h : ℕ) (side : V → Bool) :=
  (defectSet E good h side).biUnion fun p =>
    if good p.1 ∧ good p.2 then {p} ×ˢ (near E p.1 ×ˢ near E p.2) else ∅

def encode (t : Quad V) : Quad V := ((t.1.2,t.2.2),(t.1.1,t.2.1))

variable {good : V → Prop} {side : V → Bool} {D : ℕ}

lemma card_risk_le (hD : ∀ v, good v → (near E v).card ≤ D) :
    (risk E good h side).card ≤ (defectSet E good h side).card * D^2 := by
  unfold risk
  refine card_biUnion_le.trans ?_
  rw [← sum_const_nat (f := fun _ => D^2) (fun _ _ => rfl)]
  refine sum_le_sum fun p _ => ?_
  split
  next he =>
    simp only [card_product,card_singleton,one_mul,pow_two]
    exact Nat.mul_le_mul (hD _ he.1) (hD _ he.2)
  next => simp

lemma mem_risk (ho : side x ≠ side y) (hn : ¬ Short (restricted E good) h x y)
    (hx : good x) (hy : good y) (hr : E x r) (hs : E y s) :
    ((x,y),(r,s)) ∈ risk E good h side := by
  refine mem_biUnion.mpr ⟨(x,y), ?_, ?_⟩
  · simp [defectSet,ho,hn]
  · simp [hx,hy,near,hr,hs]

variable (hg : HighGirth E h) (sym : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v) (ho : Odd h)
include hg sym cross ho

lemma observed_extra :
    observed E good h \ ideal E good h ⊆ risk E good h side := by
  rintro ⟨⟨x,y⟩,⟨r,s⟩⟩ ht
  obtain ⟨hu,hn⟩ := mem_sdiff.mp ht
  have p : Run (restricted E good) (h+2) x r s y := (mem_filter.mp hu).2
  have hgs : HighGirth (restricted E good) h := hg.subgraph (F := restricted E good) (fun he => he.1)
  have sy : ∀ {u v}, restricted E good u v → restricted E good v u :=
    fun {u v} he => ⟨sym he.1,he.2.2,he.2.1⟩
  have hos : Odd (h+2) := by
    obtain ⟨i,hi⟩ := ho
    exact ⟨i+1,by omega⟩
  refine mem_risk (p.cross side (fun he => cross he.1) hos) ?_
    p.start.2.1 p.finish.2.2 p.start.1 (sym p.finish.1)
  rintro ⟨j,hj,hj',z,w,q⟩
  have he := hgs.outer_length sy ho p q hj hj'
  subst j
  obtain ⟨_,_,hr,hs,_⟩ := (hgs.bridge sy ho q).mp p
  exact hn (mem_filter.mpr ⟨mem_univ _,z,w,q,p.start.1,p.finish.1,hr,hs⟩)

lemma ideal_extra :
    ideal E good h \ observed E good h ⊆
    (risk E good h side).image Prod.swap ∪
    ((badEdges E good ×ˢ oriented E) ∪
      (oriented E ×ˢ badEdges E good)).image encode := by
  rintro ⟨⟨x,y⟩,⟨r,s⟩⟩ ht
  obtain ⟨hu,hn⟩ := mem_sdiff.mp ht
  obtain ⟨z,w,q,hxr,hsy,hr,hs⟩ := (mem_filter.mp hu).2
  have p : Run (restricted E good) h x z w y := q
  have hx : E r x := sym hxr
  have hy : E s y := hsy
  by_cases hgood : good r ∧ good s
  · refine mem_union.mpr (.inl (mem_image.mpr ⟨((r,s),(x,y)),?_,rfl⟩))
    have hc := p.cross side (fun he => cross he.1) ho
    have hcx := cross hx
    have hcy := cross hy
    have hco : side r ≠ side s := by
      intro he
      rw [he] at hcx
      exact hc ((Bool.not_eq.mpr hcx).symm.trans (Bool.not_eq.mpr hcy))
    refine mem_risk hco ?_ hgood.1 hgood.2 hx hy
    intro hshort
    have hgs : HighGirth (restricted E good) h := hg.subgraph (F := restricted E good) (fun he => he.1)
    have sy : ∀ {u v}, restricted E good u v → restricted E good v u :=
      fun {u v} he => ⟨sym he.1,he.2.2,he.2.1⟩
    have hu' : Run (restricted E good) (h+2) x r s y :=
      (hgs.bridge sy ho p).mpr ⟨⟨hxr,p.start.2.1,hgood.1⟩,
        ⟨hy,hgood.2,p.finish.2.2⟩,hr,hs,hshort⟩
    exact hn (mem_filter.mpr ⟨mem_univ _,hu'⟩)
  · refine mem_union.mpr (.inr (mem_image.mpr ⟨((r,x),(s,y)),?_,rfl⟩))
    by_cases hgr : good r
    · have hgs : ¬ good s := fun hg' => hgood ⟨hgr,hg'⟩
      simp [badEdges,oriented,hx,hy,hgs]
    · simp [badEdges,oriented,hx,hy,hgr]

/-- Total number of missing or additional quadruples, with explicit
dependence on uncovered opposite pairs and edges from bad vertices. -/
theorem projection_count (hD : ∀ v, good v → (near E v).card ≤ D) :
    (observed E good h \ ideal E good h).card +
      (ideal E good h \ observed E good h).card ≤
    2 * ((defectSet E good h side).card * D^2) +
      2 * ((badEdges E good).card * (oriented E).card) := by
  have hc := card_risk_le (h := h) (side := side) hD
  have hx := (card_le_card (observed_extra (good := good) hg sym cross ho)).trans hc
  have hy := (card_le_card (ideal_extra (good := good) hg sym cross ho)).trans
    (card_union_le _ _)
  have hz := hy.trans (Nat.add_le_add (card_image_le.trans hc)
    (card_image_le.trans (card_union_le _ _)))
  rw [card_product,card_product,Nat.mul_comm (oriented E).card] at hz
  omega

end GirthCycles
end
end

/- CycleProjectionMass -/
section

/-! Hellinger cost of deleting or adding path choices before projection. -/

noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {α β : Type} [DecidableEq β] {w : ℝ}

def project (A : Finset α) (f : α → β) (w : ℝ) (y : β) : ℝ :=
  w * ((A.filter fun i => f i = y).card : ℝ)

lemma project_nn (A : Finset α) (f : α → β) (hw : 0 ≤ w) (y : β) :
    0 ≤ project A f w y := mul_nonneg hw (Nat.cast_nonneg _)

lemma project_total [Fintype β] (A : Finset α) (f : α → β) (w : ℝ) :
    ∑ y, project A f w y = w * A.card := by
  unfold project
  rw [← mul_sum, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simp

lemma project_diff_le [DecidableEq α] (A B : Finset α) (f : α → β) (hw : 0 ≤ w) (y : β) :
    project A f w y - project B f w y ≤ project (A \ B) f w y := by
  have hsub : (A.filter fun i => f i = y) ⊆
      ((A \ B).filter fun i => f i = y) ∪ (B.filter fun i => f i = y) := by
    intro i hi
    obtain ⟨ha,hy⟩ := mem_filter.mp hi
    by_cases hb : i ∈ B
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,hy⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,hy⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  unfold project
  rw [sub_le_iff_le_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hw

private lemma sqrt_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a ≤ b) :
    (√a - √b)^2 ≤ b-a := by
  have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hle) (sqrt_nonneg a)
  rw [mul_self_sqrt ha] at h
  nlinarith [sq_sqrt ha, sq_sqrt hb]

theorem project_bound [DecidableEq α] [Fintype β] (A B : Finset α) (f : α → β) (hw : 0 ≤ w) :
    H2 (project A f w) (project B f w) ≤
      w * (((A \ B).card + (B \ A).card : ℕ) : ℝ) := by
  rw [Nat.cast_add, mul_add, ← project_total (A \ B) f, ← project_total (B \ A) f,
    ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have ha := project_nn A f hw y
  have hb := project_nn B f hw y
  rcases le_total (project A f w y) (project B f w y) with hl | hl
  · exact (sqrt_cost ha hb hl).trans
      ((project_diff_le B A f hw y).trans (le_add_of_nonneg_left
        (project_nn (A \ B) f hw y)))
  · rw [sub_sq_comm]
    exact (sqrt_cost hb ha hl).trans
      ((project_diff_le A B f hw y).trans (le_add_of_nonneg_right
        (project_nn (B \ A) f hw y)))

variable {V : Type} [Fintype V] {E : V → V → Prop} {good : V → Prop}
    {side : V → Bool} {h D : ℕ}

/-- Delete the penultimate vertex from the four path coordinates. -/
def forgetLast (t : Quad V) := (t.1.1,t.2.1,t.1.2)

/-- Explicit version of the comparison between eta and omega. -/
theorem projection_mass (hg : HighGirth E h) (sym : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v) (ho : Odd h)
    (hD : ∀ v, good v → (near E v).card ≤ D) (hw : 0 ≤ w) :
    H2 (project (observed E good h) forgetLast w)
       (project (ideal E good h) forgetLast w) ≤
    w * (2 * ((defectSet E good h side).card * (D:ℝ)^2) +
      2 * ((badEdges E good).card * ((oriented E).card:ℝ))) := by
  refine (project_bound _ _ _ hw).trans (mul_le_mul_of_nonneg_left ?_ hw)
  exact_mod_cast projection_count hg sym cross ho hD

end GirthCycles
end
end

/- CycleRatio -/
section

/-! Removing the remaining degree factors in the long-path comparison. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {good : V → Prop}
    {side : V → Bool} {h D : ℕ} {x y z w r : V} {m q : ℝ}

def branch (E : V → V → Prop) (x : V) : ℝ := ((near E x).card - 1 : ℕ)

def eligible (E : V → V → Prop) (good : V → Prop) (h : ℕ) (x r y : V) :=
  ∃ z w, Run (restricted E good) h x z w y ∧ E x r ∧ r ≠ z

def splitMass (E : V → V → Prop) (good : V → Prop) (h : ℕ) (m : ℝ)
    (t : V × V × V) : ℝ :=
  if eligible E good h t.1 t.2.1 t.2.2 then m / branch E t.1 else 0

def degreeLoss (E : V → V → Prop) (good : V → Prop) (q : ℝ) (x : V) : ℝ :=
  if good x then (√(branch E x / q) - 1)^2 else 0

lemma degreeLoss_nn (E : V → V → Prop) (good : V → Prop) (q : ℝ) (x : V) :
    0 ≤ degreeLoss E good q x := by
  unfold degreeLoss
  split
  · exact sq_nonneg _
  · exact le_rfl

lemma branch_nn (E : V → V → Prop) (x : V) : 0 ≤ branch E x := Nat.cast_nonneg _

private lemma factor_loss {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 4) (_hv : 0 ≤ v) :
    (√(u*v) - 1)^2 ≤ 8 * ((√u - 1)^2 + (√v - 1)^2) := by
  rw [Real.sqrt_mul hu]
  have h1 := mul_le_mul_of_nonneg_right hu' (sq_nonneg (√v - 1))
  have h2 : (√u * (√v-1))^2 ≤ 4 * (√v-1)^2 := by
    rw [mul_pow, sq_sqrt hu]
    exact h1
  nlinarith [sq_nonneg (√u - 1), sq_nonneg (√u * (√v - 1) - (√u-1))]

private lemma mass_change {u v : ℝ} (hm : 0 ≤ m) (hq : 0 < q) (hu : 0 < u)
    (hu' : u ≤ 4*q) (_hv : 0 ≤ v) :
    u * (√(m/q^2 * v) - √(m/u))^2 ≤
      8 * m * ((√(u/q) - 1)^2 + (√(v/q) - 1)^2) := by
  have he : m/q^2 * v = m/u * (u/q * (v/q)) := by field_simp
  have hf := factor_loss (div_nonneg hu.le hq.le) ((div_le_iff₀ hq).mpr hu')
    (div_nonneg _hv hq.le)
  have hm' := div_nonneg hm hu.le
  rw [he, Real.sqrt_mul hm', ← mul_sub_one, mul_pow, sq_sqrt hm', ← mul_assoc,
    mul_div_cancel₀ _ hu.ne']
  nlinarith [mul_le_mul_of_nonneg_left hf hm]

lemma project_ideal_zero (hn : ¬ eligible E good h x r y) :
    project (ideal E good h) forgetLast m (x,r,y) = 0 := by
  have he : ((ideal E good h).filter fun t => forgetLast t = (x,r,y)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨x',y'⟩,⟨r',s⟩⟩ ht
    obtain ⟨hu,he⟩ := mem_filter.mp ht
    have he' : (x',r',y') = (x,r,y) := he
    have ⟨hx,hr,hy⟩ : x' = x ∧ r' = r ∧ y' = y := by simpa using he'
    subst x'
    subst r'
    subst y'
    obtain ⟨z,w,p,hxr,_,hr,_⟩ := (mem_filter.mp hu).2
    exact hn ⟨z,w,p,hxr,hr⟩
  simp [project,he]

variable (hg : HighGirth E h) (sym : ∀ {u v}, E u v → E v u)
include hg sym

lemma eligible_iff (p : Run (restricted E good) h x z w y) :
    eligible E good h x r y ↔ r ∈ (near E x).erase z := by
  rw [mem_erase,near,mem_filter]
  constructor
  · rintro ⟨z',w',p',hxr,hr⟩
    have he : z' = z := hg.first_eq sym
      (p'.monotone (fun he => he.1)) (p.monotone (fun he => he.1)) (by omega)
    exact ⟨he ▸ hr,mem_univ _,hxr⟩
  · rintro ⟨hr,_,hxr⟩
    exact ⟨z,w,p,hxr,hr⟩

lemma project_ideal_weight (he : eligible E good h x r y) :
    project (ideal E good h) forgetLast m (x,r,y) = m * branch E y := by
  obtain ⟨z,w,p,hxr,hr⟩ := he
  let f : V → Quad V := fun s => ((x,y),(r,s))
  have hfi : Function.Injective f := fun _ _ he => congrArg (fun t => t.2.2) he
  have hw : w ∈ near E y := mem_filter.mpr ⟨mem_univ _,sym p.finish.1⟩
  have heq : ((ideal E good h).filter fun t => forgetLast t = (x,r,y)) =
      ((near E y).erase w).image f := by
    ext ⟨⟨x',y'⟩,⟨r',s⟩⟩
    constructor
    · intro ht
      obtain ⟨hu,he⟩ := mem_filter.mp ht
      have he' : (x',r',y') = (x,r,y) := he
      have ⟨hx,hr,hy⟩ : x' = x ∧ r' = r ∧ y' = y := by simpa using he'
      subst x'
      subst r'
      subst y'
      obtain ⟨z',w',p',_,hsy,_,hs⟩ := (mem_filter.mp hu).2
      have hw' : w' = w := hg.last_eq sym
        (p'.monotone (fun he => he.1)) (p.monotone (fun he => he.1)) (by omega)
      exact mem_image.mpr ⟨s,mem_erase.mpr
        ⟨hw' ▸ hs,mem_filter.mpr ⟨mem_univ _,sym hsy⟩⟩,rfl⟩
    · intro ht
      obtain ⟨s',hs',he⟩ := mem_image.mp ht
      obtain ⟨hneq,hy⟩ := mem_erase.mp hs'
      have hys := (mem_filter.mp hy).2
      rw [← he]
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,z,w,p,hxr,sym hys,hr,hneq⟩,rfl⟩
  rw [project,heq,card_image_of_injective _ hfi,card_erase_of_mem hw]
  rfl

private lemma single_pair_loss (hm : 0 ≤ m) (hq : 0 < q)
    (hd : ∀ v, good v → 0 < branch E v ∧ branch E v ≤ 4*q) (x y : V) :
    ∑ r, (√(project (ideal E good h) forgetLast (m/q^2) (x,r,y)) -
      √(splitMass E good h m (x,r,y)))^2 ≤
      8 * m * (degreeLoss E good q x + degreeLoss E good q y) := by
  by_cases hxy : ∃ z w, Run (restricted E good) h x z w y
  · obtain ⟨z,w,p⟩ := hxy
    have hx : good x := p.start.2.1
    have hy : good y := p.finish.2.2
    have hz : z ∈ near E x := mem_filter.mpr ⟨mem_univ _,p.start.1⟩
    let cost := (√(m/q^2 * branch E y) - √(m / branch E x))^2
    have heq : ∀ r, (√(project (ideal E good h) forgetLast (m/q^2) (x,r,y)) -
        √(splitMass E good h m (x,r,y)))^2 =
        if r ∈ (near E x).erase z then cost else 0 := by
      intro r
      by_cases he : eligible E good h x r y
      · have hr := (eligible_iff hg sym p).mp he
        rw [project_ideal_weight hg sym he]
        simp [splitMass,he,hr,cost]
      · have hr := mt (eligible_iff hg sym p).mpr he
        rw [project_ideal_zero he]
        simp [splitMass,he,hr]
    simp_rw [heq]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      card_erase_of_mem hz]
    simp only [degreeLoss,if_pos hx,if_pos hy]
    exact mass_change hm hq (hd _ hx).1 (hd _ hx).2 (branch_nn E y)
  · have hno : ∀ r, ¬ eligible E good h x r y := by
      rintro r ⟨z,w,p,_⟩
      exact hxy ⟨z,w,p⟩
    have hz : ∀ r, project (ideal E good h) forgetLast (m/q^2) (x,r,y) = 0 :=
      fun r => project_ideal_zero (hno r)
    have hnn := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hm)
      (add_nonneg (degreeLoss_nn E good q x) (degreeLoss_nn E good q y))
    simpa [hz,splitMass,hno] using hnn

theorem ratio_loss (hm : 0 ≤ m) (hq : 0 < q)
    (hd : ∀ v, good v → 0 < branch E v ∧ branch E v ≤ 4*q) :
    H2 (project (ideal E good h) forgetLast (m/q^2)) (splitMass E good h m) ≤
      16 * m * Fintype.card V * (∑ x, degreeLoss E good q x) := by
  unfold H2
  simp only [Fintype.sum_prod_type]
  refine le_trans (b := ∑ x, ∑ y, 8 * m * (degreeLoss E good q x + degreeLoss E good q y)) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => single_pair_loss hg sym hm hq hd x y
  · simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
    exact le_of_eq (by ring)

/-- Hellinger cost of replacing the projected long paths by a short
path and an independent permitted choice of neighbor. -/
theorem projection_ratio (cross : ∀ {u v}, E u v → side u ≠ side v) (ho : Odd h)
    (hD : ∀ v, good v → (near E v).card ≤ D) (hm : 0 ≤ m) (hq : 0 < q)
    (hd : ∀ v, good v → 0 < branch E v ∧ branch E v ≤ 4*q) :
    H2 (project (observed E good h) forgetLast (m/q^2)) (splitMass E good h m) ≤
      2 * (m/q^2 * (2 * ((defectSet E good h side).card * (D:ℝ)^2) +
        2 * ((badEdges E good).card * ((oriented E).card:ℝ))) +
        16 * m * Fintype.card V * (∑ x, degreeLoss E good q x)) := by
  refine (H2_triangle _ (project (ideal E good h) forgetLast (m/q^2)) _).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (projection_mass hg sym cross ho hD (div_nonneg hm (sq_nonneg q)))
    (ratio_loss hg sym hm hq hd)) (by norm_num)

end GirthCycles
end
end

/- CycleKernel -/
section

/-! Stochastic extension, projection, and conditioning for finite Hellinger
distance. All measures may have arbitrary mass unless explicitly normalized. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α β : Type} [Fintype α] [Fintype β]

def joint (p : α → ℝ) (K : α → β → ℝ) (t : α × β) := p t.1 * K t.1 t.2

def scale (a : ℝ) (p : α → ℝ) (x : α) := a*p x

lemma H2_expand {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) :
    H2 p r = (∑ i, p i) + (∑ i, r i) - 2 * ∑ i, √(p i) * √(r i) := by
  rw [H2, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by nlinarith only [sq_sqrt (hp i),sq_sqrt (hr i)]

lemma H2_mass {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) :
    (√(∑ i, p i) - √(∑ i, r i))^2 ≤ H2 p r := by
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset α)
    (fun i => √(p i)) (fun i => √(r i))
  simp only [sq_sqrt (hp _),sq_sqrt (hr _)] at hs
  have ha := sum_nonneg (s := univ) fun i _ => hp i
  have hb := sum_nonneg (s := univ) fun i _ => hr i
  have hle : (∑ i, √(p i)*√(r i)) ≤ √(∑ i, p i)*√(∑ i, r i) := by
    rw [← sqrt_mul ha]
    exact le_trans (le_abs_self _) ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hs))
  rw [H2_expand hp hr]
  nlinarith only [sq_sqrt ha,sq_sqrt hb,hle]

lemma H2_first {P R : α × β → ℝ} (hp : ∀ t, 0 ≤ P t) (hr : ∀ t, 0 ≤ R t) :
    H2 (fun i => ∑ j, P (i,j)) (fun i => ∑ j, R (i,j)) ≤ H2 P R := by
  rw [H2,H2,Fintype.sum_prod_type]
  exact sum_le_sum fun i _ => H2_mass (fun j => hp (i,j)) (fun j => hr (i,j))

lemma H2_scale {p r : α → ℝ} (hp : Prob p) (hr : Prob r) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    H2 (scale a p) (scale b r) = (√a-√b)^2 + (√a*√b)*H2 p r := by
  have he (i : α) : √(a*p i)*√(b*r i) = (√a*√b)*(√(p i)*√(r i)) := by
    rw [sqrt_mul ha,sqrt_mul hb]
    ring
  rw [H2_expand (p := scale a p) (r := scale b r)
    (fun i => mul_nonneg ha (hp.nn i)) (fun i => mul_nonneg hb (hr.nn i)),
    H2_expand hp.nn hr.nn]
  simp only [scale,he,← mul_sum,hp.total,hr.total]
  nlinarith only [sq_sqrt ha,sq_sqrt hb]

lemma H2_joint_right {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (K L : α → β → ℝ) :
    H2 (joint p K) (joint p L) = ∑ i, p i * H2 (K i) (L i) := by
  rw [H2,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [H2,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [joint,sqrt_mul (hp i),← mul_sub,mul_pow,sq_sqrt (hp i)]

lemma H2_joint_left_aux (p r : α → ℝ) {K : α → β → ℝ} (hk : ∀ i j, 0 ≤ K i j) :
    H2 (joint p K) (joint r K) =
      ∑ i, (√(p i)-√(r i))^2 * ∑ j, K i j := by
  rw [H2,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [joint,sqrt_mul' _ (hk i j),← sub_mul,mul_pow,sq_sqrt (hk i j)]

lemma H2_joint_left (p r : α → ℝ) {K : α → β → ℝ} (hk : ∀ i, Prob (K i)) :
    H2 (joint p K) (joint r K) = H2 p r := by
  rw [H2_joint_left_aux p r (fun i => (hk i).nn)]
  simp only [(hk _).total,mul_one,H2]

lemma H2_joint_le (p r : α → ℝ) {K : α → β → ℝ} (hk : ∀ i j, 0 ≤ K i j)
    {d : ℝ} (hd : ∀ i, ∑ j, K i j ≤ d) :
    H2 (joint p K) (joint r K) ≤ H2 p r * d := by
  rw [H2_joint_left_aux p r hk,H2,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)

lemma H2_product {p r : α → ℝ} (hp : Prob p) (hr : Prob r) :
    H2 (joint p (fun _ => p)) (joint r (fun _ => r)) ≤ 4 * H2 p r := by
  refine (H2_triangle _ (joint p (fun _ => r)) _).trans ?_
  rw [H2_joint_right hp.nn, H2_joint_left p r (fun _ => hr),
    ← sum_mul,hp.total,one_mul]
  exact le_of_eq (by ring)

end GirthCycles
end
end

/- CyclePairs -/
section

/-! Replacing two consecutive non-returning choices by uniform neighbors. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {α β : Type} [Fintype α] [Fintype β]

lemma mean_kernel_loss {p r : α → ℝ} {K L : α → β → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hk : ∀ i, Prob (K i)) (hl : ∀ i, Prob (L i)) :
    ∑ i, p i * H2 (K i) (L i) ≤ 4 * H2 (joint p K) (joint r L) := by
  have hb := H2_first (P := joint p K) (R := joint r L)
    (fun x => mul_nonneg (hp x.1) ((hk x.1).nn x.2))
    (fun x => mul_nonneg (hr x.1) ((hl x.1).nn x.2))
  simp only [joint,← mul_sum,(hk _).total,(hl _).total,mul_one] at hb
  rw [← H2_joint_right hp]
  refine (H2_triangle _ (joint r L) _).trans ?_
  rw [H2_joint_left r p hl,H2_comm r]
  linarith only [hb]

variable [DecidableEq α]

lemma marginal_half {Q : α → ℝ} {P : α × α → ℝ} (hq : Prob Q) (hp : Prob P)
    (hfst : ∀ i, ∑ j, P (i,j) = Q i) (hsnd : ∀ j, ∑ i, P (i,j) = Q j)
    (hdiag : ∀ i, P (i,i) = 0) (i : α) : Q i ≤ 1/2 := by
  have hl (j : α) (_hj : j ∈ univ.erase i) : P (i,j) ≤ Q j := by
    rw [← hsnd j]
    exact single_le_sum (f := fun u => P (u,j)) (fun u _ => hp.nn _) (mem_univ i)
  have hs := sum_le_sum hl
  rw [sum_erase_eq_sub (mem_univ i),hfst,hdiag,
    sum_erase_eq_sub (mem_univ i),hq.total] at hs
  linarith only [hs]

omit [DecidableEq α] in
lemma collision_half {Q : α → ℝ} (h : Prob Q) (hQ : ∀ i, Q i ≤ 1/2) :
    1/2 ≤ 1 - collision Q := by
  have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hQ i) (h.nn i)
  rw [← sum_mul,h.total] at hs
  unfold collision
  linarith only [hs]

lemma offLaw_prob {Q : α → ℝ} (h : Prob Q) (hQ : ∀ i, Q i ≤ 1/2) :
    Prob (offLaw Q) := by
  have hpos : 0 < 1 - collision Q := by linarith only [collision_half h hQ]
  refine ⟨fun i => div_nonneg (offProduct_nn h i) hpos.le,?_⟩
  simp only [offLaw,div_eq_mul_inv,← sum_mul,offProduct_sum h,mul_inv_cancel₀ hpos.ne']

lemma offLaw_scaled {Q : α → ℝ} (h : Prob Q) (hQ : ∀ i, Q i ≤ 1/2) :
    scale (1-collision Q) (offLaw Q) = offProduct Q := by
  have hpos : 0 < 1 - collision Q := by linarith only [collision_half h hQ]
  funext i
  exact mul_div_cancel₀ _ hpos.ne'

theorem offLaw_close {Q U : α → ℝ} (hq : Prob Q) (hu : Prob U)
    (qhalf : ∀ i, Q i ≤ 1/2) (uhalf : ∀ i, U i ≤ 1/2) :
    H2 (offLaw Q) (offLaw U) ≤ 8 * H2 Q U := by
  have hq' := collision_half hq qhalf
  have hu' := collision_half hu uhalf
  have hq0 : 0 ≤ 1-collision Q := by linarith only [hq']
  have hu0 : 0 ≤ 1-collision U := by linarith only [hu']
  have hhalf : (1:ℝ)/2 ≤ √(1-collision Q)*√(1-collision U) := by
    rw [← sqrt_mul hq0]
    have hh : (1:ℝ)/2 * (1/2) ≤ (1-collision Q)*(1-collision U) :=
      mul_le_mul hq' hu' (by norm_num) hq0
    exact le_trans (le_of_eq (by rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),
      mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1/2)])) (sqrt_le_sqrt hh)
  have he := H2_scale (offLaw_prob hq qhalf) (offLaw_prob hu uhalf) hq0 hu0
  rw [offLaw_scaled hq qhalf,offLaw_scaled hu uhalf] at he
  have hpr : H2 (offProduct Q) (offProduct U) ≤
      H2 (joint Q (fun _ => Q)) (joint U (fun _ => U)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i.1 = i.2
    · simp only [offProduct,if_pos hi,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · simp only [offProduct,if_neg hi,joint,le_refl]
  linarith only [he, hpr.trans (H2_product hq hu),
    mul_le_mul_of_nonneg_right hhalf (H2_nonneg (offLaw Q) (offLaw U)),
    sq_nonneg (√(1-collision Q)-√(1-collision U))]

/-- The conditional neighbor estimate for one visited vertex. The actual
joint law factors through Q and C, and the comparison through U and D. -/
theorem pair_conditional {Q U : α → ℝ} {P : α × α → ℝ} {C D : α → α → ℝ}
    (hq : Prob Q) (hu : Prob U) (hp : Prob P)
    (hfst : ∀ i, ∑ j, P (i,j) = Q i) (hsnd : ∀ j, ∑ i, P (i,j) = Q j)
    (hdiag : ∀ i, P (i,i) = 0) (uhalf : ∀ i, U i ≤ 1/2)
    (hC : P = joint Q C) (hD : offLaw U = joint U D) (hd : ∀ i, Prob (D i)) :
    ∑ i, Q i * H2 (C i) (D i) ≤ 4 * H2 P (offLaw Q) + 34 * H2 Q U := by
  have qhalf := marginal_half hq hp hfst hsnd hdiag
  have h1 := H2_triangle P (offLaw Q) (offLaw U)
  have h2 := H2_triangle P (offLaw U) (joint Q D)
  rw [hD,H2_joint_left U Q hd,H2_comm U] at h2
  rw [← hD] at h2
  rw [← H2_joint_right hq.nn,← hC]
  linarith only [h1,h2,offLaw_close hq hu qhalf uhalf]

end GirthCycles
end
end

/- CycleClip -/
section

/-! Signed degree correction. Truncation at both ends permits a bound
without any assumption on the maximum degree of the graph. -/
noncomputable section
namespace GirthCycles

open Finset Real

def clip (q m : ℝ) : ℝ :=
  if q/3 ≤ m ∧ m ≤ 3*q then (m-q)/q else 1

lemma degree_diff {q m v : ℝ} (hq : 8 ≤ q) (hv : 0 ≤ v) (he : (q+1)*v = m+1)
    (h : q/3 ≤ m ∧ m ≤ 3*q) :
    (m-q)/q ≤ 2 ∧ ((m-q)/q)^2 ≤ 36 * (√v - 1)^2 := by
  have hq' : 0 < q := by linarith
  have hv3 : v ≤ 3 := by
    by_contra! hn
    nlinarith [h.2]
  have hv2 : √v ≤ 2 := by nlinarith [sq_sqrt hv]
  have ht : ((q+1)/q)^2 ≤ 4 := by
    have ha : 0 ≤ (q+1)/q := by positivity
    have hb : (q+1)/q ≤ 2 := (div_le_iff₀ hq').mpr (by linarith)
    nlinarith
  have hs : (√v+1)^2 ≤ 9 := by nlinarith [sqrt_nonneg v]
  have he' : (m-q)/q = ((q+1)/q * (√v+1)) * (√v-1) := by
    field_simp
    nlinarith [sq_sqrt hv, congrArg (fun a => q*a) (sq_sqrt hv)]
  refine ⟨(div_le_iff₀ hq').mpr (by linarith [h.2]), ?_⟩
  rw [he',mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_mul ht hs (sq_nonneg _) (by norm_num)]) (sq_nonneg _)

lemma outside_range {q m v : ℝ} (hq : 8 ≤ q) (hv : 0 ≤ v) (he : (q+1)*v = m+1)
    (h : ¬(q/3 ≤ m ∧ m ≤ 3*q)) :
    1 ≤ 16 * (√v - 1)^2 := by
  have hd : v ≤ 1/2 ∨ 2 ≤ v := by
    by_contra! hn
    exact h ⟨by nlinarith [hn.1],by nlinarith [hn.2]⟩
  rcases hd with hl | hl
  · have h' : √v ≤ 3/4 := by nlinarith [sq_sqrt hv]
    nlinarith
  · have h' : 5/4 ≤ √v := by nlinarith [sq_sqrt hv, sqrt_nonneg v]
    nlinarith

theorem clip_point {q m v a u : ℝ} (hq : 8 ≤ q) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (he : (q+1)*v = m+1) :
    a * clip q m ≤ (q+1)/q * (u*v - u) +
      3 * (√a - √u)^2 + 64 * (√u - √(u*v))^2 := by
  have hq' : 0 < q := by linarith
  have h₁ : (q+1)/q * (u*v-u) = u*((m-q)/q) := by
    field_simp
    nlinarith [congrArg (fun z => u*z) he]
  have h₂ : (√u - √(u*v))^2 = u * (√v - 1)^2 := by
    rw [Real.sqrt_mul hu, ← sq_sqrt hu]
    simp only [sqrt_sq (sqrt_nonneg u)]
    ring
  rw [h₁,h₂]
  unfold clip
  split
  next hg =>
    obtain ⟨hc,hc'⟩ := degree_diff hq hv he hg
    set f := (m-q)/q
    have hid : a*f = u*f + (√a-√u)^2*f + 2*(√a-√u)*(√u*f) := by
      rw [← sq_sqrt ha, ← sq_sqrt hu]
      simp only [sqrt_sq (sqrt_nonneg _)]
      ring
    have hs : (√u*f)^2 ≤ u*(36*(√v-1)^2) := by
      rw [mul_pow,sq_sqrt hu]
      exact mul_le_mul_of_nonneg_left hc' hu
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (√a-√u)),
      sq_nonneg (√a-√u-√u*f), mul_nonneg hu (sq_nonneg (√v-1))]
  next hb =>
    have hout := mul_le_mul_of_nonneg_left (outside_range hq hv he hb) hu
    have hl : -2 ≤ (m-q)/q := by
      rw [le_div_iff₀ hq']
      nlinarith
    have hle : a ≤ 2*(√a-√u)^2 + 2*u := by
      nlinarith [sq_sqrt ha,sq_sqrt hu,sq_nonneg (√a - 2*√u)]
    linarith [mul_le_mul_of_nonneg_left hl hu, sq_nonneg (√a-√u)]

variable {V α ι Y : Type} [Fintype V] [Fintype α] [Fintype ι] [Fintype Y]

lemma clip_mean {q : ℝ} (hq : 8 ≤ q) {p u v m : V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, (q+1)*v x = m x+1) (hdegree : ∑ x, u x*v x ≤ ∑ x, u x) :
    ∑ x, p x * clip q (m x) ≤ 3 * H2 p u + 64 * H2 u (fun x => u x*v x) := by
  have hq' : 0 < q := by linarith
  have hs := sum_le_sum (s := univ) fun x _ =>
    clip_point hq (hp x) (hu x) (hv x) (he x)
  simp only [sum_add_distrib, ← mul_sum,sum_sub_distrib] at hs
  unfold H2
  linarith only [hs, mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (q+1)/q) (sub_nonpos.mpr hdegree)]

lemma edge_error_bound (q m : ℝ) (R Q U : α → ℝ) :
    edgeError q m R Q U ≤ clip q m + 9*(H2 R U + H2 Q U) := by
  unfold edgeError clip
  split
  · exact le_rfl
  · linarith only [H2_nonneg R U,H2_nonneg Q U]

namespace Endpoint

def discrepancy (A : Endpoint Y ι α) (P : ι → α → ℝ) :=
  ∑ i, A.edge i * H2 (P i) (A.flat i)

/-- The aggregate terminal loss is controlled by four squared distances:
two for vertex distributions and two for the neighbor distributions. -/
theorem error_bound (A : Endpoint Y ι α) {q : ℝ} (hq : 8 ≤ q) {p u v m : V → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∀ x, (q+1)*v x = m x+1) (hdegree : ∑ x, u x*v x ≤ ∑ x, u x)
    (hsource : ∀ f : ℝ → ℝ, (∑ i, A.edge i * f (A.m i)) = ∑ x, p x * f (m x)) :
    A.error q ≤ 3 * H2 p u + 64 * H2 u (fun x => u x*v x) +
      9 * (A.discrepancy A.avoid + A.discrepancy A.seen) := by
  have hs := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (edge_error_bound q (A.m i) (A.avoid i) (A.seen i) (A.flat i)) (A.edgeProb.nn i)
  have hst := clip_mean hq hp hu hv he hdegree
  rw [← hsource (clip q)] at hst
  unfold error discrepancy
  simp only [mul_add,sum_add_distrib] at hs
  simp_rw [mul_left_comm (A.edge _) (9:ℝ), ← mul_sum] at hs
  linarith only [hs,hst]

end Endpoint

end GirthCycles
end
end

/- CyclePaths -/
section

/-! One induction step for constant-weight good paths. The reference
transition is a uniform kernel multiplied by the local forward factor. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def restrictMass (p : α → ℝ) (good : α → Prop) (i : α) : ℝ :=
  if good i then p i else 0

def discarded (p : α → ℝ) (good : α → Prop) := ∑ i, if good i then 0 else p i

lemma H2_restrict {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (r : α → ℝ) (good : α → Prop) :
    H2 p (restrictMass r good) ≤ H2 p r + discarded p good := by
  rw [H2,H2,discarded,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : good i
  · simp [restrictMass,hi]
  · simp only [restrictMass,if_neg hi,sqrt_zero,sub_zero,sq_sqrt (hp i)]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma H2_transition {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {P Q : α → β → ℝ} (hP : ∀ i, Prob (P i)) (hQ : ∀ i, Prob (Q i))
    (hc : ∀ i, Covers (P i) (Q i)) :
    H2 (joint p P) (joint p Q) ≤ ∑ i, p i * KL (P i) (Q i) := by
  rw [H2_joint_right hp]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (H2_le_KL (hP i) (hQ i).nn (hQ i).total.le (hc i)) (hp i)

lemma H2_transition_scale {p : α → ℝ} (hp : ∀ i, 0 ≤ p i)
    {U : α → β → ℝ} (hu : ∀ i, Prob (U i)) {t : α → ℝ} (ht : ∀ i, 0 ≤ t i) :
    H2 (joint p U) (joint p (fun i => scale (t i) (U i))) =
      ∑ i, p i * (√(t i)-1)^2 := by
  rw [H2_joint_right hp]
  refine sum_congr rfl fun i _ => congrArg (fun a => p i * a) ?_
  have he := H2_scale (hu i) (hu i) zero_le_one (ht i)
  have h0 : H2 (U i) (U i) = 0 := by simp [H2]
  have h1 : scale 1 (U i) = U i := by funext j; simp [scale]
  rw [h1,sqrt_one,h0,mul_zero,add_zero,sub_sq_comm] at he
  exact he

/-- The three terms before restriction are the conditional dependence
cost, the uniform-neighbor cost, and the discrepancy of the local degree.
The final two terms propagate the prefix error and discard bad paths. -/
theorem path_step {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) (r : α → ℝ)
    {P Q U : α → β → ℝ} (hP : ∀ i, Prob (P i)) (hQ : ∀ i, Prob (Q i))
    (hc : ∀ i, Covers (P i) (Q i)) (hu : ∀ i, Prob (U i))
    {t : α → ℝ} (ht : ∀ i, 0 ≤ t i) {d : ℝ} (hd : ∀ i, t i ≤ d)
    (good : α × β → Prop) :
    H2 (joint p P) (restrictMass (joint r (fun i => scale (t i) (U i))) good) ≤
      8 * (∑ i, p i * KL (P i) (Q i)) +
      8 * (∑ i, p i * H2 (Q i) (U i)) +
      4 * (∑ i, p i * (√(t i)-1)^2) +
      2 * (H2 p r * d) + discarded (joint p P) good := by
  let K := fun i => scale (t i) (U i)
  have hk : ∀ i j, 0 ≤ K i j := fun i j => mul_nonneg (ht i) ((hu i).nn j)
  have hkd : ∀ i, ∑ j, K i j ≤ d := by
    intro i
    simp only [K,scale,← mul_sum,(hu i).total,mul_one]
    exact hd i
  have hl := H2_joint_le p r hk hkd
  have h₁ := H2_triangle (joint p P) (joint p Q) (joint p U)
  rw [H2_joint_right hp Q U] at h₁
  have h₂ := H2_triangle (joint p P) (joint p U) (joint p K)
  rw [H2_transition_scale hp hu ht] at h₂
  have h₃ := H2_triangle (joint p P) (joint p K) (joint r K)
  have h₄ := H2_restrict (p := joint p P)
    (fun x => mul_nonneg (hp x.1) ((hP x.1).nn x.2)) (joint r K) good
  linarith only [h₁,h₂,h₃,h₄,hl,H2_transition hp hP hQ hc]

end GirthCycles
end
end

/- CyclePush -/
section

/-! Hellinger comparison after projecting the long path to the forbidden
symbol, and the augmented short path to the reversed neighbor pair. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β]

def push (f : α → β) (p : α → ℝ) (j : β) : ℝ := ∑ i, if f i = j then p i else 0

omit [Fintype β] in
lemma push_nn (f : α → β) {p : α → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∀ j, 0 ≤ push f p j := by
  intro j
  refine sum_nonneg fun i _ => ?_
  split
  · exact hp i
  · exact le_rfl

lemma H2_push (f : α → β) {p r : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) :
    H2 (push f p) (push f r) ≤ H2 p r := by
  have hp' (i : α) (j : β) : 0 ≤ if f i = j then p i else 0 := by
    split
    · exact hp i
    · exact le_rfl
  have hr' (i : α) (j : β) : 0 ≤ if f i = j then r i else 0 := by
    split
    · exact hr i
    · exact le_rfl
  have ht (j : β) : (√(push f p j) - √(push f r j))^2 ≤
      ∑ i, if f i = j then (√(p i)-√(r i))^2 else 0 := by
    refine (H2_mass (fun i => hp' i j) (fun i => hr' i j)).trans ?_
    refine sum_le_sum fun i _ => ?_
    by_cases he : f i = j <;> simp [he]
  have hs := sum_le_sum (s := univ) fun j _ => ht j
  rw [sum_comm] at hs
  simpa only [sum_ite_eq,mem_univ,if_true,H2] using hs

variable {S L V T Y ι : Type} [Fintype S] [Fintype L] [Fintype V] [Fintype T]
    [Fintype Y] [Fintype ι]

/-- Propagation from path laws to forbidden neighbors. A long path
projects to one triple. A short path paired with an independent neighbor
choice projects to another. The latter yields the transposed flat law
under the geodesic map. The auxiliary law W is transposition invariant. -/
theorem Endpoint.forbidden_bound (A : Endpoint Y ι α)
    (long : L → β) (short : S × V → β) (symbol : β → T)
    (decode : T → ι × α) (swap : T → T)
    {p g : L → ℝ} {r u : S → ℝ} {K : S → V → ℝ} {R W : T → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, 0 ≤ u i)
    (hk : ∀ i, Prob (K i)) (hR : ∀ i, 0 ≤ R i) (hW : ∀ i, 0 ≤ W i)
    (havoid : push decode (push symbol (push long p)) = joint A.edge A.avoid)
    (hflat : push decode R = joint A.edge A.flat)
    (htrans : push symbol (push short (joint r K)) = push swap R)
    (hsym : push swap W = W) :
    A.discrepancy A.avoid ≤ 4 * H2 p g + 8 * H2 r u +
      8 * H2 (push long g) (push short (joint u K)) + 8 * H2 R W := by
  have hr' : ∀ t, 0 ≤ joint r K t :=
    fun t => mul_nonneg (hr t.1) ((hk t.1).nn t.2)
  have hu' : ∀ t, 0 ≤ joint u K t :=
    fun t => mul_nonneg (hu t.1) ((hk t.1).nn t.2)
  have hc := H2_push short hr' hu'
  rw [H2_joint_left r u hk] at hc
  have hl := H2_push long hp hg
  have h₁ := H2_triangle (push long p) (push long g) (push short (joint r K))
  have h₂ := H2_triangle (push long g) (push short (joint u K)) (push short (joint r K))
  rw [H2_comm (push short (joint u K))] at h₂
  have h₃ := H2_push symbol (push_nn long hp) (push_nn short hr')
  rw [htrans] at h₃
  have h₄ := H2_push swap hR hW
  rw [hsym] at h₄
  have h₅ := H2_triangle (push swap R) W R
  rw [H2_comm W R] at h₅
  have h₆ := H2_triangle (push symbol (push long p)) (push swap R) R
  have h₇ := H2_push decode (push_nn symbol (push_nn long hp)) hR
  rw [havoid,hflat,H2_joint_right A.edgeProb.nn] at h₇
  unfold discrepancy
  linarith only [hc,hl,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end GirthCycles
end
end

/- CycleProfile -/
section

/-! A finite model of the one- and two-step marginals. Its conditional
laws may be chosen arbitrarily off the support of the conditioning law.
The reference vertex law has mass u, and v is the degree ratio. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {V : Type} [Fintype V] [DecidableEq V]

structure Profile (V : Type) [Fintype V] [DecidableEq V] where
  p : V → ℝ
  u : V → ℝ
  v : V → ℝ
  Q : V → V → ℝ
  U : V → V → ℝ
  P : V → V × V → ℝ
  C : V → V → V → ℝ
  D : V → V → V → ℝ
  hp : Prob p
  hu : Prob u
  hv : ∀ x, 0 ≤ v x
  hQ : ∀ x, Prob (Q x)
  hU : ∀ x, Prob (U x)
  hC : ∀ x i, Prob (C x i)
  hD : ∀ x i, Prob (D x i)
  hP : ∀ x, 0 < p x → Prob (P x)
  h1 : ∀ x, 0 < p x → ∀ i, ∑ j, P x (i,j) = Q x i
  h2 : ∀ x, 0 < p x → ∀ j, ∑ i, P x (i,j) = Q x j
  hdiag : ∀ x, 0 < p x → ∀ i, P x (i,i) = 0
  hhalf : ∀ x, 0 < p x → ∀ i, U x i ≤ 1/2
  hcond : ∀ x, 0 < p x → P x = joint (Q x) (C x)
  hflat : ∀ x, 0 < p x → offLaw (U x) = joint (U x) (D x)
  hpos : Covers p u
  hsupport : Covers (joint p Q) (joint (fun x => u x * v x) U)
  hdegree : ∑ x, u x * v x ≤ 1

namespace Profile

variable (M : Profile V)

def vertex (M : Profile V) := KL M.p M.u
def base (M : Profile V) (x : V) := M.u x * M.v x
def edge (M : Profile V) := KL (joint M.p M.Q) (joint M.base M.U)
def pair (M : Profile V) := ∑ x, M.p x * H2 (M.P x) (offLaw (M.Q x))
def first (M : Profile V) := ∑ x, M.p x * entropy (M.Q x)
def nextStep (M : Profile V) :=
  ∑ x, M.p x * (entropy (M.P x) - entropy (M.Q x))
def flatError (M : Profile V) := ∑ x, M.p x * H2 (M.Q x) (M.U x)
def nextError (M : Profile V) :=
  ∑ x, M.p x * ∑ i, M.Q x i * H2 (M.C x i) (M.D x i)

lemma vertex_le : H2 M.p M.u ≤ M.vertex :=
  H2_le_KL M.hp M.hu.nn M.hu.total.le M.hpos

lemma vertex_nn : 0 ≤ M.vertex := (H2_nonneg _ _).trans M.vertex_le

lemma base_nn (x : V) : 0 ≤ M.base x := mul_nonneg (M.hu.nn x) (M.hv x)

lemma joint_prob : Prob (joint M.p M.Q) := by
  refine ⟨fun t => mul_nonneg (M.hp.nn t.1) ((M.hQ t.1).nn t.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint, ← mul_sum,(M.hQ _).total,mul_one,M.hp.total]

lemma base_joint_nn (t : V × V) : 0 ≤ joint M.base M.U t :=
  mul_nonneg (M.base_nn t.1) ((M.hU t.1).nn t.2)

lemma base_total : ∑ t, joint M.base M.U t = ∑ x, M.base x := by
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,(M.hU _).total,mul_one]

lemma edge_le : H2 (joint M.p M.Q) (joint M.base M.U) ≤ M.edge :=
  H2_le_KL M.joint_prob M.base_joint_nn (M.base_total.le.trans M.hdegree) M.hsupport

lemma edge_nn : 0 ≤ M.edge := (H2_nonneg _ _).trans M.edge_le

lemma edge_lower {q n e : ℝ} (hq : 8 ≤ q) (hn : 0 < n) (he : 0 < e)
    (h : ∑ x, M.base x = e/(n*(q+1))) : log (n*(q+1)/e) ≤ M.edge := by
  have hq' : 0 < q := by linarith
  have ht := KL_lower_mass M.joint_prob M.base_joint_nn M.hsupport
    (by positivity : 0 < e/(n*(q+1))) ((M.base_total.trans h).le)
  rw [Real.log_div he.ne' (by positivity)] at ht
  rw [Real.log_div (by positivity) he.ne']
  unfold edge
  linarith only [ht]

lemma base_le : H2 M.u M.base ≤ 2 * (M.vertex + M.edge) := by
  have h := H2_first M.joint_prob.nn M.base_joint_nn
  have he : H2 M.p M.base ≤ M.edge := by
    have hf := h.trans M.edge_le
    simpa only [joint,← mul_sum,(M.hQ _).total,(M.hU _).total,mul_one] using hf
  have ht := H2_triangle M.u M.p M.base
  rw [H2_comm M.u M.p] at ht
  linarith only [ht,he,M.vertex_le]

lemma flat_le : M.flatError ≤ 4 * M.edge :=
  (mean_kernel_loss M.hp.nn M.base_nn M.hQ M.hU).trans
    (mul_le_mul_of_nonneg_left M.edge_le (by norm_num))

lemma pair_nn : 0 ≤ M.pair :=
  sum_nonneg fun x _ => mul_nonneg (M.hp.nn x) (H2_nonneg _ _)

lemma first_bound {q : ℝ} (hq : 0 < q) :
    M.nextStep - log q ≤ (q+1)/q * (M.first - log (q+1)) - M.pair := by
  have atom (x : V) :
      M.p x * (entropy (M.P x) - entropy (M.Q x)) - M.p x * log q ≤
      (q+1)/q * (M.p x * entropy (M.Q x) - M.p x * log (q+1)) -
      M.p x * H2 (M.P x) (offLaw (M.Q x)) := by
    rcases (M.hp.nn x).eq_or_lt with h0|hx
    · simp [← h0]
    have h := nonreturn_entropy (M.hQ x) (M.hP x hx) (M.h1 x hx)
      (M.h2 x hx) (M.hdiag x hx) hq
    linarith only [mul_le_mul_of_nonneg_left h hx.le]
  have hs := sum_le_sum (s := univ) fun x _ => atom x
  simp only [sum_sub_distrib,← sum_mul,← mul_sum,M.hp.total,one_mul] at hs
  exact hs

lemma next_le : M.nextError ≤ 4 * M.pair + 136 * M.edge := by
  have atom (x : V) :
      M.p x * (∑ i, M.Q x i * H2 (M.C x i) (M.D x i)) ≤
      4 * (M.p x * H2 (M.P x) (offLaw (M.Q x))) +
      34 * (M.p x * H2 (M.Q x) (M.U x)) := by
    rcases (M.hp.nn x).eq_or_lt with h0|hx
    · simp [← h0]
    have h := pair_conditional (M.hQ x) (M.hU x) (M.hP x hx) (M.h1 x hx)
      (M.h2 x hx) (M.hdiag x hx) (M.hhalf x hx) (M.hcond x hx) (M.hflat x hx) (M.hD x)
    linarith only [mul_le_mul_of_nonneg_left h hx.le]
  have hs := sum_le_sum (s := univ) fun x _ => atom x
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  have ht := M.flat_le
  unfold flatError at ht
  unfold nextError pair
  linarith only [hs,ht]

end Profile

end GirthCycles
end
end

/- CycleLayout -/
section

/-! Quantitative control of the degree and bad-vertex terms. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

structure Layout (M : Profile V) (E : V → V → Prop) (n q : ℝ) where
  hq : 8 ≤ q
  hn : 0 < n
  size : (Fintype.card V : ℝ) = 2*n
  uniform : ∀ x, M.u x = 1/(2*n)
  degrees : ∀ x, (q+1)*M.v x = (near E x).card
  sym : ∀ {x y}, E x y → E y x

namespace Profile

def good (M : Profile V) (x : V) := (1:ℝ)/2 ≤ M.v x ∧ M.v x ≤ 2

def omitted (M : Profile V) := discarded M.p M.good

def budget (M : Profile V) := M.vertex + M.edge

variable (M : Profile V)

lemma budget_nn : 0 ≤ M.budget := add_nonneg M.vertex_nn M.edge_nn

lemma base_identity (x : V) : (√(M.u x) - √(M.base x))^2 =
    M.u x * (√(M.v x) - 1)^2 := by
  rw [base,sqrt_mul (M.hu.nn x),sub_sq_comm,← mul_sub_one,mul_pow,sq_sqrt (M.hu.nn x)]

lemma omit_point (x : V) (hx : ¬ M.good x) :
    M.u x + M.base x ≤ 32 * (√(M.u x) - √(M.base x))^2 := by
  have hv := M.hv x
  have h : 1 + M.v x ≤ 32 * (√(M.v x) - 1)^2 := by
    unfold good at hx
    have hsq := sq_sqrt hv
    have hn := sqrt_nonneg (M.v x)
    by_cases hl : M.v x < 1/2
    · have hs : √(M.v x) ≤ 3/4 := by nlinarith
      nlinarith
    · have hv' : 2 < M.v x := lt_of_not_ge (fun h' => hx ⟨le_of_not_gt hl,h'⟩)
      have hs : 4/3 ≤ √(M.v x) := by nlinarith
      nlinarith
  rw [M.base_identity,base]
  linarith only [mul_le_mul_of_nonneg_left h (M.hu.nn x)]

lemma base_discarded : discarded M.base M.good ≤ 64 * M.budget := by
  have h : discarded M.base M.good ≤ 32 * H2 M.u M.base := by
    rw [discarded,H2,mul_sum]
    refine sum_le_sum fun x _ => ?_
    split
    next => positivity
    next hb => linarith only [M.omit_point x hb,M.hu.nn x]
  unfold budget
  linarith only [h,M.base_le]

lemma p_over (x : V) : M.p x ≤ 2*M.u x + 2*(√(M.p x) - √(M.u x))^2 := by
  nlinarith only [sq_sqrt (M.hp.nn x),sq_sqrt (M.hu.nn x),
    sq_nonneg (√(M.p x)-2*√(M.u x))]

lemma omitted_le : M.omitted ≤ 130 * M.budget := by
  have h : M.omitted ≤ 64 * H2 M.u M.base + 2 * H2 M.p M.u := by
    rw [omitted,discarded,H2,H2,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    next => positivity
    next hb => linarith only [M.omit_point x hb,M.p_over x,M.base_nn x]
  unfold budget
  linarith only [h,M.base_le,M.vertex_le,M.edge_nn]

end Profile

namespace Layout

variable {M : Profile V} {E : V → V → Prop} {n q : ℝ}
    (H : Layout M E n q)
include H

lemma q_pos : 0 < q := by linarith only [H.hq]

lemma branch_eq (x : V) (hx : M.good x) :
    (q+1)*M.v x = branch E x + 1 := by
  have hd : 1 ≤ ((near E x).card : ℝ) := by
    rw [← H.degrees]
    nlinarith only [H.hq,hx.1]
  have hb : 1 ≤ (near E x).card := by exact_mod_cast hd
  rw [branch,Nat.cast_sub hb,Nat.cast_one,H.degrees,sub_add_cancel]

lemma branch_range (x : V) (hx : M.good x) :
    q/3 ≤ branch E x ∧ branch E x ≤ 3*q := by
  have h := H.branch_eq x hx
  constructor
  · nlinarith only [H.hq,hx.1,h]
  · nlinarith only [H.hq,hx.2,h]

lemma branch_regular (x : V) (hx : M.good x) :
    0 < branch E x ∧ branch E x ≤ 4*q := by
  obtain ⟨hl,hu⟩ := H.branch_range x hx
  constructor <;> linarith only [H.hq,hl,hu]

lemma loss_range (x : V) : degreeLoss E M.good q x ≤ 4 ∧
    degreeLoss E M.good q x ≤ 36*(√(M.v x)-1)^2 := by
  unfold degreeLoss
  split
  next hx =>
    have hb := H.branch_range x hx
    have hv : 0 ≤ branch E x / q := div_nonneg (branch_nn E x) H.q_pos.le
    have hv3 := (div_le_iff₀ H.q_pos).mpr hb.2
    have h₁ := sq_sqrt hv
    have h₂ := sqrt_nonneg (branch E x / q)
    refine ⟨by nlinarith only [hv3,h₁,h₂],?_⟩
    have hd := (degree_diff H.hq (M.hv x) (H.branch_eq x hx) hb).2
    have ht : (branch E x-q)/q =
        (√(branch E x / q) - 1)*(√(branch E x / q)+1) := by
      rw [sub_div,div_self H.q_pos.ne']
      nlinarith only [h₁]
    rw [ht,mul_pow] at hd
    have hs : 1 ≤ (√(branch E x / q)+1)^2 := by nlinarith only [h₂]
    linarith only [hd,mul_le_mul_of_nonneg_left hs (sq_nonneg (√(branch E x / q)-1))]
  next => exact ⟨by norm_num,by positivity⟩

lemma loss_uniform : ∑ x, M.u x * degreeLoss E M.good q x ≤ 72 * M.budget := by
  have h : ∑ x, M.u x * degreeLoss E M.good q x ≤ 36 * H2 M.u M.base := by
    rw [H2,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [M.base_identity]
    linarith only [mul_le_mul_of_nonneg_left (H.loss_range x).2 (M.hu.nn x)]
  unfold Profile.budget
  linarith only [h,M.base_le]

lemma loss_total : ∑ x, degreeLoss E M.good q x ≤ (2*n)*(72 * M.budget) := by
  have hs := H.loss_uniform
  simp only [H.uniform,← mul_sum] at hs
  rw [one_div,inv_mul_eq_div] at hs
  rw [mul_comm]
  exact (div_le_iff₀ (by linarith only [H.hn] : 0 < 2*n)).mp hs

lemma loss_vertex : ∑ x, M.p x * degreeLoss E M.good q x ≤ 152 * M.budget := by
  have h : ∑ x, M.p x * degreeLoss E M.good q x ≤
      2 * (∑ x, M.u x * degreeLoss E M.good q x) + 8 * H2 M.p M.u := by
    rw [H2,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    linarith only [
      mul_le_mul_of_nonneg_right (M.p_over x) (degreeLoss_nn E M.good q x),
      mul_le_mul_of_nonneg_left (H.loss_range x).1 (sq_nonneg (√(M.p x) - √(M.u x)))]
  have hu := H.loss_uniform
  unfold Profile.budget at hu ⊢
  linarith only [h,hu,M.vertex_le,M.edge_nn]

end Layout

end GirthCycles
end
end

/- CycleExceptional -/
section

/-! Converting the exceptional counts in the path comparison into
explicit multiples of the entropy deficit. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

def observedMass {V : Type} [Fintype V] (E : V → V → Prop) (good : V → Prop)
    (h : ℕ) (w : ℝ) := project (observed E good h) forgetLast w

variable {V : Type} [Fintype V] [DecidableEq V] {M : Profile V}
    {E : V → V → Prop} {n q T m : ℝ} {h D : ℕ} {side : V → Bool}

omit [DecidableEq V] in
lemma oriented_count (E : V → V → Prop) :
    ((oriented E).card : ℝ) = ∑ x, ((near E x).card : ℝ) := by
  unfold oriented near
  rw [← sum_boole, Fintype.sum_prod_type]
  simp only [sum_boole]

omit [DecidableEq V] in
lemma badEdges_count (E : V → V → Prop) (good : V → Prop) :
    ((badEdges E good).card : ℝ) = ∑ x, if good x then 0 else ((near E x).card : ℝ) := by
  unfold badEdges oriented near
  rw [filter_filter,← sum_boole,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : good x
  · simp [hx]
  · simp [hx,sum_boole]

namespace Layout

variable (H : Layout M E n q)
include H

lemma weight_edge (x : V) :
    ((near E x).card : ℝ) = (2*n*(q+1))*M.base x := by
  have hn := H.hn
  rw [← H.degrees,Profile.base,H.uniform]
  field_simp

lemma oriented_bound :
    ((oriented E).card : ℝ) ≤ 4*n*q := by
  have hq := H.q_pos
  have hn := H.hn
  rw [oriented_count]
  simp only [H.weight_edge,← mul_sum]
  have ht : ∑ x, M.base x ≤ 1 := M.hdegree
  have hs := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*n*(q+1))
  nlinarith only [hs,hn,H.hq]

lemma badEdges_bound (ht : M.budget ≤ 2*T) :
    ((badEdges E M.good).card : ℝ) ≤ 512*n*q*T := by
  have hT : 0 ≤ T := by linarith only [ht,M.budget_nn]
  have hq := H.q_pos
  have hn := H.hn
  have hcnt : ((badEdges E M.good).card : ℝ) =
      (2*n*(q+1))*discarded M.base M.good := by
    rw [badEdges_count,discarded,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split
    next => rw [mul_zero]
    next => exact H.weight_edge x
  have hs := mul_le_mul_of_nonneg_left M.base_discarded
    (by positivity : 0 ≤ 2*n*(q+1))
  have hd : 2*n*(q+1) ≤ 4*n*q := by nlinarith only [hn,H.hq]
  have hc := mul_le_mul hd (show 64*M.budget ≤ 128*T by linarith only [ht])
    (mul_nonneg (by norm_num) M.budget_nn) (by positivity)
  linarith only [hcnt,hs,hc]

def opposite (side : V → Bool) (n : ℝ) (t : V × V) : ℝ :=
  if side t.1 ≠ side t.2 then 1/(2*n^2) else 0

lemma defect_bound (ht : M.budget ≤ 2*T) {ρ : V × V → ℝ} (hp : Prob ρ)
    (hu : H2 ρ (opposite side n) ≤ 4*T)
    (hb : ∑ t ∈ defectSet E M.good h side, ρ t ≤ 8*M.omitted) :
    ((defectSet E M.good h side).card : ℝ) ≤ 8400*n^2*T := by
  have hn := H.hn
  have hT : 0 ≤ T := by linarith only [ht,M.budget_nn]
  let B := defectSet E M.good h side
  have hB : ∑ t ∈ B, (√(ρ t)-√(opposite side n t))^2 ≤ 4*T :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)).trans hu
  have atom (t : V × V) (ht' : t ∈ B) :
      1/(2*n^2) ≤ 2*ρ t + 2*(√(ρ t)-√(opposite side n t))^2 := by
    have hs := (mem_filter.mp ht').2.1
    rw [opposite,if_pos hs]
    nlinarith only [sq_sqrt (hp.nn t),
      sq_sqrt (by positivity : 0 ≤ 1/(2*n^2)),
      sq_nonneg (2*√(ρ t)-√(1/(2*n^2)))]
  have hs := sum_le_sum atom
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum,
    ← mul_div_assoc,mul_one] at hs
  have he : (B.card : ℝ)/(2*n^2) ≤ 4200*T := by
    linarith only [hs,hB,hb,M.omitted_le,ht,hT]
  have he' := (div_le_iff₀ (by positivity : 0 < 2*n^2)).mp he
  linarith only [he']

end Layout

private lemma geo_scalar {b d a o w r : ℝ} (hn : 0 < n) (hq : 0 < q)
    (ht : 0 ≤ T) (_hm : 0 ≤ m) (hm' : m ≤ 1/n^2)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : 0 ≤ a) (ho : 0 ≤ o) (hw : 0 ≤ w)
    (hb' : b ≤ 8400*n^2*T) (hd' : d ≤ 3*q)
    (ha' : a ≤ 512*n*q*T) (ho' : o ≤ 4*n*q)
    (hw' : w ≤ (2*n)*(72*(2*T)))
    (hh : r ≤ 2*(m/q^2 * (2*(b*d^2) + 2*(a*o)) + 16*m*(2*n)*w)) :
    r ≤ 340000*T := by
  have hbd : b*d^2 ≤ 75600*n^2*q^2*T := by
    have hs := mul_le_mul hd' hd' hd (by positivity)
    linarith only [mul_le_mul hb' hs (mul_nonneg hd hd) (by positivity)]
  have hao : a*o ≤ 2048*n^2*q^2*T := by
    linarith only [mul_le_mul ha' ho' ho (by positivity)]
  have hterm1 : m/q^2 * (2*(b*d^2) + 2*(a*o)) ≤ 155296*T := by
    refine le_trans (mul_le_mul (div_le_div_of_nonneg_right hm' (sq_nonneg q))
      (show 2*(b*d^2) + 2*(a*o) ≤ 155296*n^2*q^2*T by linarith only [hbd,hao])
      (by positivity) (by positivity)) (le_of_eq ?_)
    field_simp
  have hterm2 : 16*m*(2*n)*w ≤ 9216*T := by
    rw [show 16*m*(2*n)*w = 32*n*(m*w) by ring]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hm' hw' hw (by positivity)) (by positivity)) (le_of_eq ?_)
    field_simp
    ring
  linarith only [hh,hterm1,hterm2,ht]

namespace Layout

theorem projection_bound (H : Layout M E n q) (hg : HighGirth E h)
    (cross : ∀ {x y}, E x y → side x ≠ side y) (ho : Odd h)
    (ht : M.budget ≤ 2*T) {ρ : V × V → ℝ} (hp : Prob ρ)
    (hu : H2 ρ (opposite side n) ≤ 4*T)
    (hb : ∑ t ∈ defectSet E M.good h side, ρ t ≤ 8*M.omitted)
    (hD : ∀ x, M.good x → (near E x).card ≤ D) (hD' : (D:ℝ) ≤ 3*q)
    (hm : 0 ≤ m) (hm' : m ≤ 1/n^2) :
    H2 (observedMass E M.good h (m/q^2)) (splitMass E M.good h m)
      ≤ 340000*T := by
  have hT : 0 ≤ T := by linarith only [M.budget_nn,ht]
  have hn := H.hn
  have hl := projection_ratio hg H.sym cross ho hD hm H.q_pos H.branch_regular
  rw [H.size] at hl
  have hs := H.loss_total
  have hloss := hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 72)) (by positivity))
  exact geo_scalar hn H.q_pos hT hm hm'
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (sum_nonneg fun x _ => degreeLoss_nn E M.good q x)
    (H.defect_bound ht hp hu hb) hD' (H.badEdges_bound ht) H.oriented_bound hloss hl

end Layout

end GirthCycles
end
end

/- CycleTrace -/
section

/-! Finite-frequency formulation of the path comparison induction.
The prefix alphabets need not be equal at different lengths. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {M : Profile V}
    {E : V → V → Prop} {n q T : ℝ} {N : ℕ} {f : ℕ → ℝ}

def Profile.goodPair (M : Profile V) (t : V × V) := M.good t.1 ∧ M.good t.2

def Profile.startError (M : Profile V) :=
  H2 (joint M.p M.Q) (restrictMass (joint M.base M.U) M.goodPair)

lemma Profile.start_le (M : Profile V)
    (hs : ∀ y, ∑ x, joint M.p M.Q (x,y) = M.p y) :
    M.startError ≤ M.edge + 2*M.omitted := by
  let P := joint M.p M.Q
  have hs' (x : V) : ∑ y, P (x,y) = M.p x := by
    simp only [P,joint,← mul_sum,(M.hQ x).total,mul_one]
  have h₁ : ∑ t : V × V, (if M.good t.1 then 0 else P t) = M.omitted := by
    rw [Fintype.sum_prod_type,omitted,discarded]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : M.good x <;> simp [hx,hs']
  have h₂ : ∑ t : V × V, (if M.good t.2 then 0 else P t) = M.omitted := by
    rw [Fintype.sum_prod_type,sum_comm,omitted,discarded]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : M.good y <;> simp [hy,P,hs]
  have h₃ : discarded P M.goodPair ≤ M.omitted + M.omitted := by
    have he := congrArg₂ (·+·) h₁ h₂
    rw [← he,← sum_add_distrib,discarded]
    refine sum_le_sum fun t _ => ?_
    have ht : 0 ≤ P t := M.joint_prob.nn t
    by_cases hx : M.good t.1 <;> by_cases hy : M.good t.2 <;>
      simp [goodPair,hx,hy,ht]
  have h₄ := H2_restrict M.joint_prob.nn (joint M.base M.U) M.goodPair
  unfold startError
  linarith only [h₃,h₄,M.edge_le]

/-- The data for one path extension. The kernel P is the true next
letter law, Q conditions on the preceding edge, U is uniform, and the
factor t is the local forward degree divided by the reference q. -/
structure Step (V : Type) where
  X : Type
  [finite : Fintype X]
  p : X → ℝ
  r : X → ℝ
  P : X → V → ℝ
  Q : X → V → ℝ
  U : X → V → ℝ
  t : X → ℝ
  good : X × V → Prop

attribute [instance] Step.finite

namespace Step

def before (S : Step V) := H2 S.p S.r

def after (S : Step V) :=
  H2 (joint S.p S.P)
    (restrictMass (joint S.r (fun i => scale (S.t i) (S.U i))) S.good)

structure Consistent (S : Step V) (M : Profile V) (E : V → V → Prop)
    (q : ℝ) (f : ℕ → ℝ) (i : ℕ) : Prop where
  prefixMass : ∀ j, 0 ≤ S.p j
  trueProb : ∀ j, Prob (S.P j)
  edgeProb : ∀ j, Prob (S.Q j)
  flatProb : ∀ j, Prob (S.U j)
  support : ∀ j, Covers (S.P j) (S.Q j)
  scale_nn : ∀ j, 0 ≤ S.t j
  scale_le : ∀ j, S.t j ≤ 4
  chain : ∑ j, S.p j * KL (S.P j) (S.Q j) = f 0 - f i
  by_edge : ∑ j, S.p j * H2 (S.Q j) (S.U j) = M.nextError
  by_vertex : ∑ j, S.p j * (√(S.t j)-1)^2 = ∑ x, M.p x * degreeLoss E M.good q x
  union_bound : discarded (joint S.p S.P) S.good ≤ 8*M.omitted

lemma propagate {S : Step V} {i : ℕ} (h : S.Consistent M E q f i)
    (H : Layout M E n q) (ht : M.budget ≤ 2*T) (he : M.pair ≤ 2*T)
    (hf : f 0 - f i ≤ 32*T) :
    S.after ≤ 8*S.before + 5792*T := by
  have hs := path_step h.prefixMass S.r h.trueProb h.edgeProb h.support h.flatProb
    h.scale_nn h.scale_le S.good
  rw [h.chain,h.by_edge,h.by_vertex] at hs
  have hb : M.edge ≤ 2*T := by
    unfold Profile.budget at ht
    linarith only [ht,M.vertex_nn]
  unfold after before
  linarith only [hs,hf,h.union_bound,H.loss_vertex,M.next_le,M.omitted_le,ht,he,hb]

end Step

/-- The squared errors are indexed from zero, so error i corresponds to
a path of length i+1. The comparison hypotheses identify the same two
measures written in prefix and in extended-path coordinates. -/
structure Trace (M : Profile V) (E : V → V → Prop) (q : ℝ) (f : ℕ → ℝ) (N : ℕ) where
  error : ℕ → ℝ
  stationary : ∀ y, ∑ x, joint M.p M.Q (x,y) = M.p y
  init : error 0 = M.startError
  step : ∀ i < N, ∃ S : Step V, S.Consistent M E q f i ∧
    S.before = error i ∧ S.after = error (i+1)

theorem Trace.bound (A : Trace M E q f N) (H : Layout M E n q)
    (hN : N ≤ 6) (ht : M.budget ≤ 2*T) (he : M.pair ≤ 2*T)
    (hf : ∀ i < N, |f i| ≤ 16*T) (j : ℕ) (hj : j ≤ N) :
    A.error j ≤ 3000000000*T := by
  have hT : 0 ≤ T := by linarith only [M.budget_nn,ht]
  have hi : A.error j ≤ 3000*(10:ℝ)^j*T := by
    induction j with
    | zero =>
      rw [A.init,pow_zero,mul_one]
      have hb : M.edge ≤ 2*T := by
        unfold Profile.budget at ht
        linarith only [ht,M.vertex_nn]
      linarith only [M.start_le A.stationary,M.omitted_le,ht,hb,hT]
    | succ j ih =>
      obtain ⟨S,hS,h₁,h₂⟩ := A.step j hj
      have hstep := Step.propagate hS H ht he (by
        linarith only [(abs_le.mp (hf 0 (by omega))).2,(abs_le.mp (hf j hj)).1])
      rw [h₁,h₂] at hstep
      have hp : 1 ≤ (10:ℝ)^j := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith only [hstep,ih (by omega),hT,mul_le_mul_of_nonneg_right hp hT]
  have he' : (10:ℝ)^j ≤ 1000000 := by
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (hj.trans hN)).trans
      (by norm_num)
  linarith only [hi,mul_le_mul_of_nonneg_right he' hT]

end GirthCycles
end
end

/- CycleOdd -/
section

/-! Entropy of a mixture of odd-length path endpoints.  The supports are
disjoint by high girth. This lets us use one constant mass on all
opposite pairs in place of separate length-dependent references. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {M : Profile V}
    {E : V → V → Prop} {n q : ℝ} {r : ℕ} {f : ℕ → ℝ} {side : V → Bool}

def paired (p : V → ℝ) (side : V → Bool) (t : V × V) :=
  if side t.1 ≠ side t.2 then 2*p t.1*p t.2 else 0

omit [DecidableEq V] in
lemma paired_prob {p : V → ℝ} (hp : Prob p)
    (hs : ∀ x, (∑ y, if side x ≠ side y then p y else 0) = 1/2) :
    Prob (paired p side) := by
  constructor
  · intro t
    unfold paired
    split
    · exact mul_nonneg (mul_nonneg (by norm_num) (hp.nn _)) (hp.nn _)
    · exact le_rfl
  rw [Fintype.sum_prod_type, ← hp.total]
  refine sum_congr rfl fun x _ => ?_
  have he (y : V) : paired p side (x,y) =
      2*p x*(if side x ≠ side y then p y else 0) := by
    by_cases h : side x ≠ side y <;> simp [paired,h]
  simp only [he, ← mul_sum,hs]
  ring

omit [DecidableEq V] in
lemma opposite_mass (hsize : (Fintype.card V : ℝ) = 2*n) (hn : 0 < n) (side : V → Bool) :
    ∑ t, Layout.opposite side n t ≤ 1 := by
  let a := fun x => if side x = true then (1:ℝ) else 0
  let b := fun x => if side x = false then (1:ℝ) else 0
  have he (x y : V) : Layout.opposite side n (x,y) =
      (a x*b y + b x*a y)*(1/(2*n^2)) := by
    cases hx : side x <;> cases hy : side y <;> simp [a,b,hx,hy,Layout.opposite]
  have ht : (∑ x, a x) + (∑ x, b x) = 2*n := by
    rw [← sum_add_distrib]
    have hab (x : V) : a x+b x = 1 := by cases hx : side x <;> simp [a,b,hx]
    simp [hab,hsize]
  rw [Fintype.sum_prod_type]
  simp only [he,← sum_mul,sum_add_distrib,← mul_sum]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < 2*n^2)]
  nlinarith only [congrArg (fun z : ℝ => z^2) ht,sq_nonneg ((∑ x, a x)-(∑ x, b x))]

/-- Endpoint path frequencies. All conditions involve a fixed length i.
In particular, there is no assumed entropy bound for their mixture. -/
structure OddLaw (M : Profile V) (E : V → V → Prop) (side : V → Bool)
    (n q : ℝ) (r : ℕ) (f : ℕ → ℝ) where
  law : Fin r → V × V → ℝ
  prob : ∀ i, Prob (law i)
  left : ∀ i x, ∑ y, law i (x,y) = M.p x
  right : ∀ i y, ∑ x, law i (x,y) = M.p y
  balance : ∀ x, (∑ y, if side x ≠ side y then M.p y else 0) = 1/2
  support : ∀ i t, 0 < law i t → ∃ a b, Run E (window i+1) t.1 a b t.2
  path_entropy : ∀ i, entropy (law i) =
    log (2*n*(q+1)*q^(window i)) - M.edge + partialSum f (window i)
  uncovered : ∀ i, ∑ t ∈ defectSet E M.good (2*r-1) side, law i t ≤ 8*M.omitted

namespace OddLaw

variable (A : OddLaw M E side n q r f)

def mix (A : OddLaw M E side n q r f) (t : V × V) :=
  ∑ i, weights r q i * A.law i t

def slack (A : OddLaw M E side n q r f) := KL A.mix (paired M.p side)

variable (hw : Prob (weights r q))
include hw

lemma prob_mix : Prob A.mix := by
  refine ⟨fun t => sum_nonneg fun i _ => mul_nonneg (hw.nn i) ((A.prob i).nn t),?_⟩
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,(A.prob _).total,mul_one,hw.total]

lemma mix_left (x : V) : ∑ y, A.mix (x,y) = M.p x := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,A.left,← sum_mul,hw.total,one_mul]

lemma mix_right (y : V) : ∑ x, A.mix (x,y) = M.p y := by
  unfold mix
  rw [sum_comm]
  simp only [← mul_sum,A.right,← sum_mul,hw.total,one_mul]

lemma miss_mix : ∑ t ∈ defectSet E M.good (2*r-1) side, A.mix t ≤ 8*M.omitted := by
  unfold mix
  rw [sum_comm]
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (A.uncovered i) (hw.nn i)
  rw [← sum_mul,hw.total,one_mul] at hs
  simpa only [← mul_sum] using hs

variable (cross : ∀ {x y}, E x y → side x ≠ side y)
include cross

lemma mix_pos (t : V × V) (ht : 0 < A.mix t) :
    0 < M.p t.1 ∧ 0 < M.p t.2 ∧ side t.1 ≠ side t.2 := by
  rcases t with ⟨x,y⟩
  change 0 < M.p x ∧ 0 < M.p y ∧ side x ≠ side y
  refine ⟨?_,?_,?_⟩
  · rw [← A.mix_left hw x]
    exact ht.trans_le (single_le_sum (f := fun v => A.mix (x,v))
      (fun _ _ => (A.prob_mix hw).nn _) (mem_univ y))
  · rw [← A.mix_right hw y]
    exact ht.trans_le (single_le_sum (f := fun v => A.mix (v,y))
      (fun _ _ => (A.prob_mix hw).nn _) (mem_univ x))
  · intro he
    apply ht.not_ge
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw.nn i) ?_
    apply le_of_not_gt
    intro hi
    obtain ⟨a,b,p⟩ := A.support i (x,y) hi
    exact p.cross side cross ⟨i.val,rfl⟩ he

lemma paired_support : Covers A.mix (paired M.p side) := by
  intro t ht
  obtain ⟨hx,hy,hn⟩ := A.mix_pos hw cross t ht
  rw [paired,if_pos hn]
  positivity

lemma slack_nn : 0 ≤ A.slack := by
  have hp := paired_prob M.hp A.balance
  have he := H2_le_KL (A.prob_mix hw) hp.nn hp.total.le (A.paired_support hw cross)
  exact (H2_nonneg _ _).trans he

variable (H : Layout M E n q)
include H

lemma baseline_support : Covers A.mix (Layout.opposite side n) := by
  intro t ht
  rw [Layout.opposite,if_pos (A.mix_pos hw cross t ht).2.2]
  have hn := H.hn
  positivity

lemma baseline_KL : KL A.mix (Layout.opposite side n) = 2*M.vertex+A.slack := by
  let g := fun x => log (M.p x) - log (M.u x)
  have hn := H.hn
  have h₁ : ∑ t, A.mix t * g t.1 = M.vertex := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,A.mix_left hw,Profile.vertex,KL,g]
  have h₂ : ∑ t, A.mix t * g t.2 = M.vertex := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,A.mix_right hw,Profile.vertex,KL,g]
  rw [two_mul, ← h₁, show (∑ t, A.mix t * g t.1) + (∑ t, A.mix t * g t.1) =
      (∑ t, A.mix t * g t.1) + (∑ t, A.mix t * g t.2) by rw [h₁,h₂]]
  rw [slack,KL,KL,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases ((A.prob_mix hw).nn t).eq_or_lt with hz | ht
  · simp [← hz]
  obtain ⟨hx,hy,ho⟩ := A.mix_pos hw cross t ht
  have htwo : (2:ℝ) ≠ 0 := by norm_num
  rw [Layout.opposite,if_pos ho,paired,if_pos ho,
    Real.log_mul (mul_pos (by norm_num) hx).ne' hy.ne',
    Real.log_mul htwo hx.ne']
  simp only [g,H.uniform,one_div,Real.log_inv,Real.log_mul htwo hn.ne',
    Real.log_mul htwo (pow_ne_zero 2 hn.ne'),Real.log_pow]
  push_cast
  ring

lemma baseline_H2 : H2 A.mix (Layout.opposite side n) ≤ 2*M.vertex+A.slack := by
  rw [← A.baseline_KL hw cross H]
  have hn := H.hn
  have hnn (t : V × V) : 0 ≤ Layout.opposite side n t := by
    unfold Layout.opposite
    split <;> positivity
  exact H2_le_KL (A.prob_mix hw) hnn (opposite_mass H.size hn side)
    (A.baseline_support hw cross H)

end OddLaw

end GirthCycles
end
end

/- CycleMixture -/
section

/-! The exact odd-length entropy identity by disjointness of supports. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {M : Profile V}
    {E : V → V → Prop} {n q : ℝ} {r : ℕ} {f : ℕ → ℝ} {side : V → Bool}

namespace OddLaw

variable (A : OddLaw M E side n q r f) (H : Layout M E n q)
    (hg : HighGirth E (2*r-1))
include H hg

lemma mix_single (i : Fin r) (t : V × V) (hi : 0 < A.law i t) :
    A.mix t = weights r q i * A.law i t := by
  obtain ⟨a,b,p⟩ := A.support i t hi
  unfold mix
  refine sum_eq_single_of_mem i (mem_univ _) ?_
  intro j _ hji
  rcases ((A.prob j).nn t).eq_or_lt with hz | hj
  · simp [← hz]
  obtain ⟨a',b',p'⟩ := A.support j t hj
  have he := hg.length_eq H.sym p p' (by unfold window; omega)
  unfold window at he
  exact (hji (Fin.ext (by omega))).elim

variable (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hpow : n = (q+1)*powers r q)
include cross hpow

lemma baseline_atom (i : Fin r) (t : V × V) :
    weights r q i * A.law i t *
      (log (A.mix t) - log (Layout.opposite side n t)) =
    weights r q i * (A.law i t *
      (log (A.law i t) + log (2*n*(q+1)*q^(window i)))) := by
  rcases ((A.prob i).nn t).eq_or_lt with hz|hi
  · simp [← hz]
  obtain ⟨a,b,p⟩ := A.support i t hi
  have hs := p.cross side cross ⟨i.val,rfl⟩
  have hq := H.q_pos
  have hn := H.hn
  have hp : 0 < powers r q := pos_of_mul_pos_right (hpow ▸ hn)
    (by positivity : 0 ≤ q+1)
  have hw : 0 < weights r q i := div_pos (pow_pos hq _) hp
  have he : Layout.opposite side n t = weights r q i / (2*n*(q+1)*q^(window i)) := by
    rw [Layout.opposite,if_pos hs,weights,window]
    field_simp
    nlinarith only [congrArg (fun z : ℝ => n*z) hpow,hpow]
  rw [A.mix_single H hg i t hi,he,Real.log_mul hw.ne' hi.ne',
    Real.log_div hw.ne' (by positivity)]
  ring

theorem entropy_identity (hw : Prob (weights r q)) :
    ∑ i : Fin r, weights r q i * partialSum f (window i) =
      M.edge - 2*M.vertex - A.slack := by
  have hKL := A.baseline_KL hw cross H
  have hf : KL A.mix (Layout.opposite side n) =
      ∑ i, weights r q i*(M.edge-partialSum f (window i)) := by
    have he (t : V × V) :
        A.mix t * (log (A.mix t)-log (Layout.opposite side n t)) =
        ∑ i, weights r q i * (A.law i t *
          (log (A.law i t) + log (2*n*(q+1)*q^(window i)))) := by
      rw [show A.mix t = ∑ i, weights r q i * A.law i t from rfl,sum_mul]
      exact sum_congr rfl fun i _ => A.baseline_atom H hg cross hpow i t
    rw [KL,sum_congr rfl (fun t _ => he t),sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    refine congrArg (fun z => weights r q i * z) ?_
    simp only [mul_add (A.law i _),sum_add_distrib,← sum_mul,(A.prob i).total,one_mul]
    have he' := A.path_entropy i
    unfold entropy at he'
    linarith only [he']
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.total,one_mul] at hf
  linarith only [hf,hKL]

end OddLaw

end GirthCycles
end
end

/- CycleCorrespondence -/
section

/-! From frequency identities for the projected paths to an explicit
upper bound for the total endpoint error. -/
noncomputable section
namespace GirthCycles

open Finset Real
open scoped Classical

variable {V Y ι α : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype ι] [Fintype α]
    {M : Profile V} {E : V → V → Prop} {n q T : ℝ} {r : ℕ}
    {f : ℕ → ℝ} {side : V → Bool}

def shortMass (n q : ℝ) (r : ℕ) := 1/(2*n*(q+1)*q^(2*r-2))

lemma short_mass_le (hq : 8 ≤ q) (hn : 0 < n) (hr : r = 2 ∨ r = 3)
    (hpow : n = (q+1)*powers r q) : shortMass n q r ≤ 1/n^2 := by
  have hq' : 0 < q := by linarith
  have hp : powers r q ≤ 2*q^(2*r-2) := by
    have hs : 64 ≤ q^2 := by nlinarith only [hq]
    rcases hr with rfl|rfl
    · norm_num [powers,Fin.sum_univ_two]
      linarith
    · norm_num [powers,Fin.sum_univ_three]
      nlinarith only [hs,sq_nonneg (q^2-64)]
  have hm : n ≤ 2*(q+1)*q^(2*r-2) := by
    linarith only [hpow,mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ q+1)]
  rw [shortMass,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm hn.le]

/-- Exact identifications of the pushforwards used in the forbidden
neighbor argument. L and S are long and short path alphabets. T is an
ambient space containing both orderings of the neighbor pair. -/
structure Correspondence (M : Profile V) (E : V → V → Prop) (n q : ℝ) (r : ℕ)
    (f : ℕ → ℝ) (A : Endpoint Y ι α) (B : Trace M E q f (2*r)) where
  L : Type
  S : Type
  Z : Type
  [finiteL : Fintype L]
  [finiteS : Fintype S]
  [finiteZ : Fintype Z]
  long : L → V × V × V
  short : S × V → V × V × V
  symbol : V × V × V → Z
  decode : Z → ι × α
  swap : Z → Z
  p : L → ℝ
  g : L → ℝ
  u : S → ℝ
  b : S → ℝ
  K : S → V → ℝ
  R : Z → ℝ
  W : Z → ℝ
  hp : ∀ i, 0 ≤ p i
  hg : ∀ i, 0 ≤ g i
  hu : ∀ i, 0 ≤ u i
  hb : ∀ i, 0 ≤ b i
  hk : ∀ i, Prob (K i)
  hR : ∀ i, 0 ≤ R i
  hW : ∀ i, 0 ≤ W i
  excluded : push decode (push symbol (push long p)) = joint A.edge A.avoid
  flat : push decode R = joint A.edge A.flat
  reversed : push symbol (push short (joint u K)) = push swap R
  symmetric : push swap W = W
  long_law : H2 p g = B.error (2*r)
  short_law : H2 u b = B.error (2*r-2)
  reference_law : H2 R W = M.flatError
  seen_law : A.discrepancy A.seen = M.nextError
  long_count : push long g = observedMass E M.good (2*r-1) (shortMass n q r/q^2)
  short_count : push short (joint b K) = splitMass E M.good (2*r-1) (shortMass n q r)
  source : ∀ F : ℝ → ℝ, (∑ i, A.edge i * F (A.m i)) =
    ∑ x, M.p x * F (((near E x).card : ℝ)-1)

attribute [instance] Correspondence.finiteL Correspondence.finiteS Correspondence.finiteZ

/-- The mean signed endpoint error is at most 330 billion times the
deficit. The constant is independent of all graph orders and path laws. -/
theorem Correspondence.error_bound {A : Endpoint Y ι α} {B : Trace M E q f (2*r)}
    (F : Correspondence M E n q r f A B) (H : Layout M E n q)
    (O : OddLaw M E side n q r f) (hr : r = 2 ∨ r = 3)
    (hpow : n = (q+1)*powers r q) (hg : HighGirth E (2*r-1))
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (ht : M.budget ≤ 2*T) (hp : M.pair ≤ 2*T)
    (ho : 2*M.vertex + O.slack ≤ 4*T) (hf : ∀ i < 2*r, |f i| ≤ 16*T) :
    A.error q ≤ 330000000000*T := by
  have hT : 0 ≤ T := by linarith only [ht,M.budget_nn]
  have hq := H.q_pos
  have hn := H.hn
  have hN : 2*r ≤ 6 := by omega
  have hw : Prob (weights r q) := odd_prob (by omega) hq
  have hodd : Odd (2*r-1) := ⟨r-1,by omega⟩
  have hD : ∀ x, M.good x → (near E x).card ≤ ⌊3*q⌋₊ := by
    intro x hx
    refine Nat.le_floor ?_
    rw [← H.degrees]
    nlinarith only [H.hq,hx.2]
  have hg' := H.projection_bound hg cross hodd ht (O.prob_mix hw)
    ((O.baseline_H2 hw cross H).trans ho) (O.miss_mix hw)
    hD (Nat.floor_le (by positivity)) (by unfold shortMass; positivity)
    (short_mass_le H.hq hn hr hpow)
  have he := A.forbidden_bound F.long F.short F.symbol F.decode F.swap F.hp F.hg
    F.hu F.hb F.hk F.hR F.hW F.excluded F.flat F.reversed F.symmetric
  rw [F.long_law,F.short_law,F.reference_law,F.long_count,F.short_count] at he
  have hL := B.bound H hN ht hp hf (2*r) le_rfl
  have hS := B.bound H hN ht hp hf (2*r-2) (by omega)
  have hv : M.vertex ≤ 2*T := by
    unfold Profile.budget at ht
    linarith only [ht,M.edge_nn]
  have hb : M.edge ≤ 2*T := by
    unfold Profile.budget at ht
    linarith only [ht,M.vertex_nn]
  have h₁ : A.discrepancy A.avoid ≤ 36003000000*T := by
    linarith only [he,hL,hS,hg',M.flat_le,hb,hT]
  have hdeg : ∑ x, M.u x * M.v x ≤ ∑ x, M.u x := by
    rw [M.hu.total]
    exact M.hdegree
  have heq (x : V) : (q+1)*M.v x = (((near E x).card : ℝ)-1)+1 :=
    by rw [H.degrees,sub_add_cancel]
  have h₂ := A.error_bound H.hq M.hp.nn M.hu.nn M.hv heq hdeg F.source
  rw [F.seen_law] at h₂
  change A.error q ≤ 3 * H2 M.p M.u + 64 * H2 M.u M.base +
    9 * (A.discrepancy A.avoid + M.nextError) at h₂
  linarith only [h₁,h₂,M.vertex_le,M.base_le,M.next_le,hv,hb,hp,hT]

end GirthCycles
end
end

/- CycleChain -/
section

/-! Entropy bookkeeping for a finite law and two completing symbols. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {Y ι α V : Type} [Fintype Y] [Fintype ι] [Fintype α] [Fintype V]
    {N : ℝ}

lemma joint_prob {p : Y → ℝ} {K : Y → α → ℝ} (hp : Prob p)
    (hk : ∀ y, Prob (K y)) : Prob (joint p K) := by
  refine ⟨fun t => mul_nonneg (hp.nn t.1) ((hk t.1).nn t.2),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,(hk _).total,mul_one,hp.total]

lemma joint_entropy {p : Y → ℝ} {K : Y → α → ℝ} (hp : Prob p)
    (hk : ∀ y, Prob (K y)) :
    entropy (joint p K) = entropy p + ∑ y, p y * entropy (K y) := by
  have atom (y : Y) (i : α) :
      joint p K (y,i) * log (joint p K (y,i)) =
      p y * log (p y) * K y i + p y * (K y i * log (K y i)) := by
    rcases (hp.nn y).eq_or_lt with hz|hy
    · simp [joint,← hz]
    rcases ((hk y).nn i).eq_or_lt with hz|hi
    · simp [joint,← hz]
    unfold joint
    rw [Real.log_mul hy.ne' hi.ne']
    ring
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp only [atom,sum_add_distrib, ← mul_sum,(hk _).total,mul_one,mul_neg,
    sum_neg_distrib,neg_add]

lemma uniform_entropy {p : Y → ℝ} (hp : Prob p)
    (hn : 0 < N) (hf : ∀ y, 0 < p y → p y = 1/N) : entropy p = log N := by
  have hat (y : Y) : p y * log (p y) = p y * (-log N) := by
    rcases (hp.nn y).eq_or_lt with hz|hy
    · simp [← hz]
    rw [hf y hy,Real.log_div one_ne_zero hn.ne',Real.log_one,zero_sub]
  simp only [entropy,hat,← sum_mul,hp.total,one_mul,neg_neg]

lemma entropy_subadditive {P : Y × α → ℝ} {p : Y → ℝ} {r : α → ℝ}
    (hP : Prob P) (hp : Prob p) (hr : Prob r)
    (h₁ : ∀ i, ∑ j, P (i,j) = p i) (h₂ : ∀ j, ∑ i, P (i,j) = r j) :
    entropy P ≤ entropy p + entropy r := by
  have hs (t : Y × α) (ht : 0 < P t) : 0 < p t.1 ∧ 0 < r t.2 := by
    rcases t with ⟨i,j⟩
    change 0 < p i ∧ 0 < r j
    rw [← h₁,← h₂]
    exact ⟨ht.trans_le (single_le_sum (f := fun v => P (i,v)) (fun _ _ => hP.nn _)
      (mem_univ j)),ht.trans_le (single_le_sum (f := fun u => P (u,j))
      (fun _ _ => hP.nn _) (mem_univ i))⟩
  have hq := joint_prob hp (fun _ => hr)
  have hc : Covers P (joint p (fun _ => r)) :=
    fun t ht => mul_pos (hs t ht).1 (hs t ht).2
  have h := (H2_nonneg _ _).trans (H2_le_KL hP hq.nn hq.total.le hc)
  have he (t : Y × α) :
      P t * (log (P t) - log (joint p (fun _ => r) t)) =
      P t * log (P t) - P t * log (p t.1) - P t * log (r t.2) := by
    rcases (hP.nn t).eq_or_lt with hz|ht
    · simp [← hz]
    rw [joint,Real.log_mul (hs t ht).1.ne' (hs t ht).2.ne']
    ring
  have hleft : ∑ t, P t * log (p t.1) = -entropy p := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,h₁,entropy,neg_neg]
  have hright : ∑ t, P t * log (r t.2) = -entropy r := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,h₂,entropy,neg_neg]
  rw [KL,sum_congr rfl (fun t _ => he t),sum_sub_distrib,sum_sub_distrib,
    hleft,hright] at h
  linarith only [h,show entropy P = -(∑ t, P t * log (P t)) from rfl]

/-- A central path and its two completing letters together distinguish
the rooted oriented cycles. The last conditional marginal equals the
first one after path reversal. -/
structure Completion (A : Endpoint Y ι α) (N : ℝ) where
  reverse : Y ≃ Y
  law : Y → α × α → ℝ
  prob : ∀ y, Prob (law y)
  left : ∀ y i, ∑ j, law y (i,j) = A.ext y i
  right : ∀ y j, ∑ i, law y (i,j) = A.ext (reverse y) j
  symmetry : ∀ y, A.path (reverse y) = A.path y
  equal_mass : ∀ y t, 0 < A.path y * law y t → A.path y * law y t = 1/N

lemma Completion.entropy_bound {A : Endpoint Y ι α} (C : Completion A N)
    (hn : 0 < N) : log N ≤ entropy A.path + 2*A.extensionEntropy := by
  have h := uniform_entropy (joint_prob A.pathProb C.prob) hn
    (fun t => C.equal_mass t.1 t.2)
  rw [joint_entropy A.pathProb C.prob] at h
  have hrev : (∑ y, A.path y * entropy (A.ext (C.reverse y))) = A.extensionEntropy := by
    have he := Equiv.sum_comp C.reverse (fun y => A.path y * entropy (A.ext y))
    simpa only [C.symmetry,Endpoint.extensionEntropy] using he
  have hs := sum_le_sum (s := univ) fun y _ =>
    mul_le_mul_of_nonneg_left
      (entropy_subadditive (C.prob y) (A.extProb y) (A.extProb (C.reverse y))
        (C.left y) (C.right y)) (A.pathProb.nn y)
  simp only [mul_add,sum_add_distrib] at hs
  rw [hrev] at hs
  unfold Endpoint.extensionEntropy at hs ⊢
  linarith only [h,hs]

variable [DecidableEq V]

/-- Computing the first entropy increment from the uniform reference
mass of each oriented edge visited by the law. -/
lemma Profile.first_identity (M : Profile V) {q : ℝ} (hq : 0 < q)
    (h : ∀ x y, 0 < joint M.p M.Q (x,y) → M.v x * M.U x y = 1/(q+1)) :
    M.first = log (q+1) + M.vertex - M.edge := by
  have he (x y : V) :
      joint M.p M.Q (x,y) *
        (log (joint M.p M.Q (x,y)) - log (joint M.base M.U (x,y))) =
      (M.p x * (log (M.p x) - log (M.u x)) + M.p x * log (q+1)) * M.Q x y +
        M.p x * (M.Q x y * log (M.Q x y)) := by
    rcases (M.hp.nn x).eq_or_lt with hz|hx
    · simp [joint,← hz]
    rcases ((M.hQ x).nn y).eq_or_lt with hz|hy
    · simp [joint,← hz]
    have hbase : joint M.base M.U (x,y) = M.u x * (1/(q+1)) := by
      rw [joint,base,mul_assoc,h x y (mul_pos hx hy)]
    rw [hbase,Real.log_mul (M.hpos x hx).ne' (by positivity),one_div,Real.log_inv,
      joint,Real.log_mul hx.ne' hy.ne']
    ring
  unfold first vertex edge
  rw [KL,KL,Fintype.sum_prod_type (α₁ := V) (α₂ := V)]
  simp only [he,sum_add_distrib, ← mul_sum,(M.hQ _).total,mul_one,← sum_mul,
    M.hp.total,one_mul,entropy,mul_neg,sum_neg_distrib]
  ring

end GirthCycles
end
end

/- CycleFrequency -/
section

/-! Main theorem for a finite path-frequency certificate. The input is
the actual finite path model, including the frequency identifications.
The entropy and Hellinger estimates and their combination are derived. -/
noncomputable section
namespace GirthCycles

open Finset Real

variable {V Y ι α : Type} [Fintype V] [DecidableEq V] [Fintype Y] [Fintype ι] [Fintype α]
    {M : Profile V} {E : V → V → Prop} {n q e N : ℝ} {r : ℕ}
    {f : ℕ → ℝ} {side : V → Bool}

theorem Layout.regular (H : Layout M E n q) (ha : M.vertex = 0) (hb : M.edge = 0) :
    ∀ x, ((near E x).card : ℝ) = q+1 := by
  intro x
  have ht : (√(M.u x)-√(M.base x))^2 ≤ H2 M.u M.base :=
    single_le_sum (f := fun z => (√(M.u z)-√(M.base z))^2)
      (fun _ _ => sq_nonneg _) (mem_univ x)
  have hz : √(M.u x) = √(M.base x) := by
    nlinarith only [ht,H2_nonneg M.u M.base,ha,hb,M.base_le]
  have he := congrArg (fun z : ℝ => z^2) hz
  simp only [sq_sqrt (M.hu.nn x),sq_sqrt (M.base_nn x)] at he
  have hn := H.hn
  rw [H.weight_edge, ← he,H.uniform]
  field_simp

/-- Integrated comparison for the two values k = 4 and k = 6. The
increment f i corresponds to adding the last edge of a path of length
i+2. A is the central path with one endpoint law, C its completion,
B the trace of the path discrepancies, and O the odd path marginals. -/
theorem frequency_bound (hr : r = 2 ∨ r = 3) (hq : 2640000000001 ≤ q)
    (hpow : n = (q+1)*powers r q) (he : 0 < e) (hN : 0 < N)
    (H : Layout M E n q) (hg : HighGirth E (2*r-1))
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (edges : ∑ x, M.base x = e/(n*(q+1)))
    (uniform : ∀ x y, 0 < joint M.p M.Q (x,y) → M.v x * M.U x y = 1/(q+1))
    (hf : Antitone f) (hf0 : M.nextStep = log q + f 0)
    (A : Endpoint Y ι α) (C : Completion A N) (B : Trace M E q f (2*r))
    (O : OddLaw M E side n q r f) (F : Correspondence M E n q r f A B)
    (hcentral : entropy A.path = central q n M.edge r f)
    (hnext : A.nextEntropy = M.nextStep) :
    N ≤ reference q n r * √(e/(n*(q+1))) ∧
      (N = reference q n r → ∀ x, ((near E x).card : ℝ) = q+1) := by
  have hw : Prob (weights r q) := odd_prob (by omega) H.q_pos
  have hn := H.hn
  have hq' := H.q_pos
  have hedge : e ≤ n*(q+1) := by
    have hle : ∑ x, M.base x ≤ 1 := M.hdegree
    rw [edges,div_le_iff₀ (by positivity : 0 < n*(q+1)),one_mul] at hle
    exact hle
  have h₁ := M.first_identity H.q_pos uniform
  have hfirst : f 0 ≤ (q+1)/q * (M.vertex-M.edge) - M.pair := by
    have h := M.first_bound H.q_pos
    rw [h₁,hf0] at h
    linarith only [h]
  have hmix := O.entropy_identity H hg cross hpow hw
  have hsl := O.slack_nn hw cross
  obtain ⟨ht,hi⟩ := two_cases H.hq hr hf M.vertex_nn M.edge_nn hsl M.pair_nn hmix hfirst
  let T := deficit f M.edge (2*r)
  have hT : 0 ≤ T := by
    unfold T
    linarith only [ht,M.vertex_nn,M.edge_nn,hsl,M.pair_nn]
  have hb : M.budget ≤ 2*T := by
    unfold Profile.budget T
    linarith only [ht,M.vertex_nn,M.edge_nn,hsl,M.pair_nn]
  have hp : M.pair ≤ 2*T := by
    unfold T
    linarith only [ht,M.vertex_nn,M.edge_nn,hsl,M.pair_nn]
  have ho : 2*M.vertex+O.slack ≤ 4*T := by
    unfold T
    linarith only [ht,M.vertex_nn,M.edge_nn,hsl,M.pair_nn]
  have hfi : ∀ i < 2*r, |f i| ≤ 16*T := by
    intro i h
    exact (hi i h).trans (mul_le_mul_of_nonneg_right
      (by rcases hr with rfl|rfl <;> norm_num) hT)
  have herr := F.error_bound H O hr hpow hg cross hb hp ho hfi
  have hchain := C.entropy_bound hN
  rw [hcentral] at hchain
  have hfinal := analytic_bound A hr H.hq hn he hedge hN (by norm_num : (0:ℝ) ≤ 330000000000)
    (by linarith only [hq]) hf M.vertex_nn (M.edge_lower H.hq hn he edges)
    hsl M.pair_nn hmix hfirst (hnext.trans hf0) hchain herr
  exact ⟨hfinal.1,fun h => H.regular (hfinal.2 h).1 (hfinal.2 h).2.1⟩

end GirthCycles
end
end

/- Checks on the statements and on their dependencies. -/
