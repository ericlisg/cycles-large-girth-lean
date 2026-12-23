import LongCycles

/-! The cycle bound in terms of both shore sizes. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.LongCycles

variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool}
  {m k : ℕ} {hm : 0 < m} {s : Sample (Fin m → V)}

def shore (side : V → Bool) (b : Bool) : ℝ :=
  (univ.filter (fun x => side x = b)).card

theorem occupied (side : V → Bool) (x : V) : 0 < shore side (side x) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

namespace Uniform
variable (u : Uniform s E hm) (cross : ∀ {x y}, E x y → side x ≠ side y)
include u cross

theorem shore_pos (b : Bool) : 0 < shore side b := by
  obtain ⟨f,hf⟩ := s.ne
  have hh := cross ((u.valid hf).adjacent 0 hm)
  have h0 := occupied side (point hm f 0)
  have h1 := occupied side (point hm f (0+1))
  cases h : side (point hm f 0) <;> cases h' : side (point hm f (0+1)) <;>
    cases b <;> simp only [h,h'] at hh h0 h1 <;> first | exact h0 | exact h1 | exact (hh rfl).elim

theorem shore_mean (hk : k < m) :
    s.av (fun f => log (shore side (side (X hm k f)))) =
      (log (shore side false) + log (shore side true))/2 := by
  let F := fun f : Fin m → V => log (shore side (side (X hm k f)))
  have he (f) (hf : f ∈ s.S) :
      F f + F (turn hm f) = log (shore side false) + log (shore side true) := by
    have hh := cross ((u.valid hf).adjacent k hk)
    unfold F X
    rw [turn_at _ _ hk]
    cases h : side (point hm f k) <;> cases h' : side (point hm f (k+1)) <;>
      simp [h,h',add_comm] at hh ⊢
  have ht := s.congr he
  rw [s.av_add,u.change,s.const] at ht
  change s.av F = _
  linarith only [ht]

/-- If the data determine the shore of a vertex, the remaining entropy
is at most the average of the logarithms of the two shore sizes. -/
theorem shore_conditional {Y : Type} [Fintype Y] (hk : k < m)
    (A : (Fin m → V) → Y) (b : Y → Bool)
    (hside : ∀ f ∈ s.S, side (X hm k f) = b (A f)) :
    s.info (duo A (X hm k)) ≤ s.info A +
      (log (shore side false) + log (shore side true))/2 := by
  let r := fun y : Y => fun x : V => if side x = b y then 1/shore side (b y) else 0
  have hn (y x) : 0 ≤ r y x := by
    unfold r; split
    · exact (one_div_pos.mpr (u.shore_pos cross _)).le
    · exact le_rfl
  have he (f) (hf : f ∈ s.S) : r (A f) (X hm k f) = 1/shore side (side (X hm k f)) := by
    unfold r
    rw [if_pos (hside f hf),hside f hf]
  have hp (f) (hf : f ∈ s.S) : 0 < r (A f) (X hm k f) := by
    rw [he f hf];exact one_div_pos.mpr (u.shore_pos cross _)
  have hr (y : Y) : ∑ x, r y x = 1 := by
    unfold r
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change shore side (b y) * (1/shore side (b y)) = 1
    rw [one_div,mul_inv_cancel₀ (u.shore_pos cross _).ne']
  have ht := (s.extend A (X hm k) r (fun _ => 1) hn hp (fun f _ => (hr (A f)).le)).2
  have hl (f) (hf : f ∈ s.S) : log (r (A f) (X hm k f)) =
      (-1) * log (shore side (side (X hm k f))) := by
    rw [he f hf,one_div,log_inv,neg_one_mul]
  rw [s.congr hl,s.av_mul,u.shore_mean cross hk,s.const,log_one] at ht
  linarith only [ht]

theorem shore_root :
    H s hm 0 ≤ log 2 + (log (shore side false) + log (shore side true))/2 := by
  let A := fun f : Fin m → V => side (X hm 0 f)
  have ht := u.shore_conditional cross hm A id (fun _ _ => rfl)
  have hc : s.info A ≤ log 2 := by
    simpa using s.by_size A (fun _ _ => mem_univ _)
  have hd : s.det (duo A (X hm 0)) (X hm 0) := fun _ _ _ _ e => (Prod.mk.inj e).2
  rw [first]
  exact (s.info_le hd).trans (ht.trans (add_le_add_left hc _))

theorem shore_short (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hm3 : 3 ≤ m) (hk : k < m) :
    H s hm k - H s hm 0 ≤ (log (shore side false) + log (shore side true))/2 := by
  have hd : s.det (duo (X hm 0) (X hm k)) (block hm k) := by
    intro f g hf hg' e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have hi := interval sy hg hm3 (u.valid hf) (u.valid hg') hk.le
      (by omega : k-0 ≤ k) h1 h2
    exact block_iff.mpr fun i hi' => hi i (by omega) hi'
  have hs (f) (hf : f ∈ s.S) : side (X hm k f) = endpoint k (side (X hm 0 f)) :=
    side_at (E:=E) (side:=side) (m:=m) (hm:=hm) (f:=f) (k:=k) cross (u.valid hf) hk.le
  have ht := u.shore_conditional cross hk (X hm 0) (fun x => endpoint k (side x)) hs
  rw [first,H]
  linarith only [s.info_le hd,ht]

theorem shore_power (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hk : 0 < k) (hL : 2*k < m) :
    s.N^(2*k) ≤ (2:ℝ)^(2*k)*(shore side false*shore side true)^m := by
  have hi : H s hm (m-k) = log s.N :=
    s.info_inj _ (fun _ _ hf hg' => close sy hg (by omega) (u.valid hf) (u.valid hg'))
  have ht := u.average hk (by omega : k ≤ m-k) (by omega)
  rw [hi] at ht
  have hb := mul_le_mul_of_nonneg_left (u.shore_short cross sy hg (by omega) (by omega))
    (Nat.cast_nonneg (α:=ℝ) (m-k))
  have hv := mul_le_mul_of_nonneg_left (u.shore_root cross) (Nat.cast_nonneg (α:=ℝ) k)
  rw [Nat.cast_sub (by omega)] at ht hb
  have hs := s.pos
  have h0 := u.shore_pos cross false
  have h1 := u.shore_pos cross true
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    log_mul h0.ne' h1.ne',Nat.cast_mul,Nat.cast_ofNat]
  linarith only [ht,hb,hv]

end Uniform
end GirthCycles.Bounded.LongCycles

namespace GirthCycles.Bounded
open LongCycles
variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m : ℕ}

/-- A part-sensitive bound for rooted oriented m-cycles in bipartite graphs. -/
theorem bipartite_product_bound (sy : ∀ {x y}, E x y → E y x)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 0 < k) (hL : 2*k < m) (hg : GirthAtLeast E (2*k+1)) :
    (tours E (show 0 < m by omega)).card^(2*k) ≤
      2^(2*k)*((univ.filter (fun x => side x = false)).card *
        (univ.filter (fun x => side x = true)).card)^m := by
  have hm : 0 < m := by omega
  rcases (tours E hm).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,zero_pow (by omega : 2*k ≠ 0)]
    exact Nat.zero_le _
  let s : Sample (Fin m → V) := ⟨tours E hm,he⟩
  have u : Uniform s E hm := rfl
  have h := u.shore_power cross sy (high (fun _ e => cross e rfl) hg) hk hL
  unfold shore at h
  change ((tours E hm).card:ℝ)^(2*k) ≤ _ at h
  exact_mod_cast h

end GirthCycles.Bounded
end
