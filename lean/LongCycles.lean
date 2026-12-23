import FullGirth

/-! Counting cycles of arbitrary length in the absence of short cycles. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.LongCycles

variable {V : Type} {E : V → V → Prop} {m k i j : ℕ} {hm : 0 < m}
  {f g : Fin m → V}

theorem high (irr : ∀ x, ¬ E x x)
    (hg : GirthAtLeast E (2*k+1)) : HighGirth E k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x r t w
    obtain ⟨a,p,h0,_,_,he⟩ := realization w
    have hclosed := he.trans h0.symm
    by_contra! hsmall
    have hp := w.positive
    have hn3 : 3 ≤ n := by
      by_contra! hn
      rcases (by omega : n = 1 ∨ n = 2) with h1|h2
      · subst n
        have u := p.edge 0 (by decide)
        change E (a 0) (a 1) at u
        rw [hclosed] at u
        exact irr _ u
      · subst n
        exact p.nr 0 (by decide) hclosed.symm
    apply hg n hn3 (by omega) hp _ (p.tour hclosed hp ?_)
    have hu : ∀ i j, i < j → j < n → a i = a j → False := by
      intro i j hij hj hit
      have w := p.segment hij hj.le
      rw [hit] at w
      have := ih (j-i) (by omega) w
      omega
    intro i hi j hj he'
    rcases lt_trichotomy i j with h|h|h
    · exact (hu i j h hj he').elim
    · exact h
    exact (hu j i h hi he'.symm).elim

def block (hm : 0 < m) (j : ℕ) (f : Fin m → V) : Fin (j+1) → V :=
  fun i => point hm f i

theorem block_iff :
    block hm j f = block hm j g ↔ ∀ i ≤ j, point hm f i = point hm g i :=
  ⟨fun e i hi => congrFun e ⟨i,by omega⟩,fun h => funext fun i => h i (by omega)⟩

theorem turn_at (hm : 0 < m) (f : Fin m → V) (hi : i < m) :
    point hm (turn hm f) i = point hm f (i+1) := by
  rw [point_lt _ _ hi]
  exact (point_succ (f:=f) (hm:=hm) ⟨i,hi⟩).symm

theorem interval (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hm3 : 3 ≤ m) (hf : IsTour E hm f) (hg' : IsTour E hm g)
    (hj : j ≤ m) (hk : j-i ≤ k)
    (e₁ : point hm f i = point hm g i) (e₂ : point hm f j = point hm g j) :
    ∀ a, i ≤ a → a ≤ j → point hm f a = point hm g a := by
  intro a
  induction a with
  | zero =>
    intro h _
    rwa [show 0=i by omega]
  | succ a ih =>
    intro h h'
    by_cases ha : i = a+1
    · rwa [← ha]
    have p := (hf.leg hm3).segment (by omega : a < j) hj
    have t := (hg'.leg hm3).segment (by omega : a < j) hj
    rw [ih (by omega) (by omega),e₂] at p
    exact hg.first_eq sy p t (by omega)

theorem close (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hm3 : 3 ≤ m) (hf : IsTour E hm f) (hg' : IsTour E hm g)
    (e : block hm (m-k) f = block hm (m-k) g) : f = g := by
  have he := block_iff.mp e
  have he' : point hm f m = point hm g m := by rw [point_end,point_end,he 0 (by omega)]
  have hu := interval sy hg hm3 hf hg' le_rfl
    (by omega : m-(m-k) ≤ k) (he _ le_rfl) he'
  funext i
  have h : point hm f i = point hm g i := by
    rcases le_total i.val (m-k) with h|h
    · exact he _ h
    · exact hu _ h (by omega)
  rw [point_lt _ _ i.isLt,point_lt _ _ i.isLt] at h
  exact h

variable [Fintype V] {s : Sample (Fin m → V)}
def X (hm : 0 < m) (i : ℕ) (f : Fin m → V) := point hm f i
def H (s : Sample (Fin m → V)) (hm : 0 < m) (j : ℕ) := s.info (block hm j)

omit [Fintype V] in
theorem first (s : Sample (Fin m → V)) (hm : 0 < m) :
    H s hm 0 = s.info (X hm 0) := by
  apply s.info_eq
  · exact fun _ _ _ _ e => block_iff.mp e 0 le_rfl
  · intro f g _ _ e
    apply block_iff.mpr
    intro i hi
    rwa [show i=0 by omega]

def Uniform (s : Sample (Fin m → V)) (E : V → V → Prop) (hm : 0 < m) :=
  s.S = tours E hm

namespace Uniform
variable (u : Uniform s E hm)
include u

theorem valid {f} (hf : f ∈ s.S) : IsTour E hm f :=
  mem_tours.mp (u ▸ hf)

theorem change (F : (Fin m → V) → ℝ) :
    s.av (fun f => F (turn hm f)) = s.av F := by
  unfold Sample.av
  rw [show s.S = tours E hm from u,turn_sum]

theorem law {Y : Type} (F : (Fin m → V) → Y) (y : Y) :
    s.law (fun f => F (turn hm f)) y = s.law F y :=
  u.change (fun f => if F f = y then 1 else 0)

theorem info {Y : Type} (F : (Fin m → V) → Y) :
    s.info (fun f => F (turn hm f)) = s.info F := by
  unfold Sample.info
  simp only [u.law]
  rw [u.change (fun f => log (s.law F (F f)))]

theorem concave (hj : j+2 ≤ m) :
    H s hm (j+2) + H s hm j ≤ 2*H s hm (j+1) := by
  let P := block (V:=V) hm (j+1)
  let R := fun f => P (turn hm f)
  let W := fun f : Fin m → V => block hm j (turn hm f)
  have hP : s.det P W := by
    intro f g _ _ e
    apply block_iff.mpr
    intro i hi
    rw [turn_at _ _ (by omega),turn_at _ _ (by omega)]
    exact block_iff.mp e _ (by omega)
  have hR : s.det R W := by
    intro f g _ _ e
    exact block_iff.mpr fun i _ => block_iff.mp e i (by omega)
  have hA : s.det (duo P R) (block hm (j+2)) := by
    intro f g _ _ e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    apply block_iff.mpr
    intro i hi
    cases i with
    | zero => exact block_iff.mp e₁ _ (by omega)
    | succ i =>
      have he := block_iff.mp e₂ i (by omega)
      rw [turn_at _ _ (by omega),turn_at _ _ (by omega)] at he
      exact he
  have ht := (s.info_le hA).trans (s.overlap hP hR)
  unfold R W at ht
  rw [u.info,u.info] at ht
  unfold P at ht
  unfold H
  linarith only [ht]

theorem average_step (hj : j+1 ≤ m) :
    (j:ℝ)*(H s hm (j+1)-H s hm j) ≤ H s hm j-H s hm 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := u.concave hj
    specialize ih (by omega)
    rw [Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (j:ℝ)+1)]

theorem average (hk : 0 < k) (hkj : k ≤ j) (hj : j ≤ m) :
    (k:ℝ)*(H s hm j-H s hm 0) ≤ (j:ℝ)*(H s hm k-H s hm 0) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases hkj.eq_or_lt with h|h
    · rw [h]
    specialize ih (by omega) (by omega)
    have hstep := u.average_step hj
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hj'
    linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (j:ℝ)+1)]

theorem short_bound (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hm3 : 3 ≤ m) (hk : k ≤ m) (r : V → V → ℝ) (hn : ∀ x y, 0 ≤ r x y)
    (hp : ∀ f ∈ s.S, 0 < r (X hm 0 f) (X hm k f))
    {t : ℝ} (ht : s.av (fun f => ∑ y, r (X hm 0 f) y) = t)
    (he : ∀ f ∈ s.S, r (X hm 0 f) (X hm k f) = 1) :
    H s hm k - H s hm 0 ≤ log t := by
  have hd : s.det (duo (X hm 0) (X hm k)) (block hm k) := by
    intro f g hf hg' e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    have hi := interval sy hg hm3 (u.valid hf) (u.valid hg') hk
      (by omega : k-0 ≤ k) h1 h2
    exact block_iff.mpr fun i hi' => hi i (by omega) hi'
  have hu := (s.extend (X hm 0) (X hm k) r (fun f => ∑ y, r (X hm 0 f) y)
    hn hp (fun _ _ => le_rfl)).2
  have hlog (f) (hf : f ∈ s.S) : log (r (X hm 0 f) (X hm k f)) = 0 :=
    by rw [he f hf,log_one]
  rw [s.congr hlog,s.const,ht] at hu
  rw [first,H]
  linarith only [hu,s.info_le hd]

theorem entropy_bound (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hk : 0 < k) (hL : 2*k < m) {t : ℝ}
    (hb : H s hm k - H s hm 0 ≤ log t) :
    (k:ℝ)*log s.N ≤ k*log (Fintype.card V) + (m-k:ℕ)*log t := by
  have hi : H s hm (m-k) = log s.N :=
    s.info_inj _ (fun _ _ hf hg' => close sy hg (by omega) (u.valid hf) (u.valid hg'))
  have hv : H s hm 0 ≤ log (Fintype.card V) := by
    rw [first]
    simpa using s.by_size (X hm 0) (fun _ _ => mem_univ _)
  have ht := u.average hk (by omega : k ≤ m-k) (by omega)
  rw [hi] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (m-k)),
      mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) k)]

theorem power_bound (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hk : 0 < k) (hL : 2*k < m) (c : ℝ) (hc : 0 < c)
    (hb : H s hm k - H s hm 0 ≤ log ((Fintype.card V:ℝ)/c)) :
    c^(m-k) * s.N^k ≤ (Fintype.card V:ℝ)^m := by
  obtain ⟨f,hf⟩ := s.ne
  have hv : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨X hm 0 f⟩)
  have hs := s.pos
  have he := u.entropy_bound sy hg hk hL hb
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  rw [log_div hv.ne' hc.ne',Nat.cast_sub (by omega)] at he
  rw [Nat.cast_sub (by omega)]
  linarith only [he]

theorem all (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (hk : 0 < k) (hL : 2*k < m) : s.N^k ≤ (Fintype.card V:ℝ)^m := by
  have he : s.av (fun _ => ∑ _ : V, (1:ℝ)) = (Fintype.card V:ℝ)/1 := by simp [s.const]
  have hb := u.short_bound sy hg (by omega) (by omega) (fun _ _ => 1)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) he (fun _ _ => rfl)
  simpa only [one_pow,one_mul] using u.power_bound sy hg hk hL 1 (by norm_num) hb

end Uniform

/-- The side of the endpoint after k steps from the given side. -/
def endpoint (k : ℕ) (b : Bool) : Bool :=
  Nat.rec b (fun _ e => !e) k

theorem endpoint_succ (k : ℕ) (b : Bool) :
    endpoint (k+1) b = !(endpoint k b) := rfl

theorem opposite {a b : Bool} (h : a ≠ b) (k : ℕ) : endpoint k a ≠ endpoint k b := by
  induction k with
  | zero => exact h
  | succ k ih => simpa [endpoint_succ] using ih

variable {side : V → Bool}

omit [Fintype V] in
theorem side_at (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hf : IsTour E hm f) (hk : k ≤ m) :
    side (X hm k f) = endpoint k (side (X hm 0 f)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [endpoint_succ,← ih (by omega)]
    have hh := cross (hf.adjacent k (by omega))
    unfold X
    cases he : side (point hm f k) <;> cases he' : side (point hm f (k+1)) <;>
      simp [he,he'] at hh ⊢

def permitted (side : V → Bool) (k : ℕ) (x y : V) : ℝ :=
  if side y = endpoint k (side x) then 1 else 0

namespace Uniform
variable (u : Uniform s E hm)
include u

theorem mean_side (cross : ∀ {x y}, E x y → side x ≠ side y) (k : ℕ) :
    s.av (fun f => ∑ y, permitted side k (X hm 0 f) y) = (Fintype.card V:ℝ)/2 := by
  let F := fun f : Fin m → V => ∑ y, permitted side k (X hm 0 f) y
  have he (f) (hf : f ∈ s.S) : F f + F (turn hm f) = (Fintype.card V:ℝ) := by
    have hh : side (X hm 0 f) ≠ side (X hm 0 (turn hm f)) := by
      unfold X
      rw [turn_at _ _ hm]
      exact cross ((u.valid hf).adjacent 0 hm)
    have hn := opposite hh k
    unfold F
    rw [← sum_add_distrib]
    have hu (y : V) (_ : y ∈ univ) :
        permitted side k (X hm 0 f) y + permitted side k (X hm 0 (turn hm f)) y = 1 := by
      unfold permitted
      cases ha : endpoint k (side (X hm 0 f)) <;>
        cases hb : endpoint k (side (X hm 0 (turn hm f))) <;>
        cases side y <;> simp [ha,hb] at hn ⊢
    rw [sum_congr rfl hu]
    simp
  have ht := s.congr he
  rw [s.av_add,u.change,s.const] at ht
  change s.av F = _
  linarith only [ht]

theorem bipartite (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E k)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 0 < k) (hL : 2*k < m) :
    (2:ℝ)^(m-k)*s.N^k ≤ (Fintype.card V:ℝ)^m := by
  have he (f) (hf : f ∈ s.S) : permitted side k (X hm 0 f) (X hm k f) = 1 :=
    by
      unfold permitted
      apply if_pos
      exact side_at (E:=E) (side:=side) (m:=m) (hm:=hm) (f:=f) (k:=k) cross (u.valid hf) (by omega)
  have hb := u.short_bound sy hg (by omega) (by omega) (permitted side k)
    (fun _ _ => by unfold permitted;split <;> norm_num)
    (fun f hf => by rw [he f hf];norm_num) (u.mean_side cross k) he
  exact u.power_bound sy hg hk hL 2 (by norm_num) hb

end Uniform
end GirthCycles.Bounded.LongCycles

namespace GirthCycles.Bounded
open LongCycles
variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m : ℕ}

/-- The number of rooted oriented m-cycles is at most N^(m/k)
in every N-vertex graph of girth greater than 2k. -/
theorem long_cycle_bound (sy : ∀ {x y}, E x y → E y x) (irr : ∀ x, ¬ E x x)
    (hk : 0 < k) (hL : 2*k < m) (hg : GirthAtLeast E (2*k+1)) :
    (tours E (show 0 < m by omega)).card^k ≤ (Fintype.card V)^m := by
  have hm : 0 < m := by omega
  rcases (tours E hm).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,zero_pow hk.ne']
    exact Nat.zero_le _
  let s : Sample (Fin m → V) := ⟨tours E hm,he⟩
  have u : Uniform s E hm := rfl
  have h := u.all sy (high irr hg) hk hL
  change ((tours E hm).card:ℝ)^k ≤ (Fintype.card V:ℝ)^m at h
  exact_mod_cast h

/-- For bipartite graphs the corresponding bound is 2*(N/2)^(m/k).
No balance condition is imposed on the two shores. -/
theorem bipartite_long_cycle_bound (sy : ∀ {x y}, E x y → E y x)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 0 < k) (hL : 2*k < m) (hg : GirthAtLeast E (2*k+1)) :
    2^(m-k)*(tours E (show 0 < m by omega)).card^k ≤ (Fintype.card V)^m := by
  have hm : 0 < m := by omega
  rcases (tours E hm).eq_empty_or_nonempty with he|he
  · rw [he,card_empty,zero_pow hk.ne',mul_zero]
    exact Nat.zero_le _
  let s : Sample (Fin m → V) := ⟨tours E hm,he⟩
  have u : Uniform s E hm := rfl
  have h := u.bipartite sy (high (fun _ e => cross e rfl) hg) cross hk hL
  change (2:ℝ)^(m-k)*((tours E hm).card:ℝ)^k ≤ (Fintype.card V:ℝ)^m at h
  exact_mod_cast h

end GirthCycles.Bounded
end
