import OppositePaths
import Mathlib.Algebra.Ring.Fin

/-! The unrestricted cycle theorem by opposite-path exchange.

The final statements use only the graph hypotheses, including the girth
condition in terms of ordinary injective cycles. Sampling, entropy and
all probability kernels are constructed from the graph in this file. -/

/- Sample -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
structure Sample (Ω : Type) where
  S : Finset Ω
  ne : S.Nonempty

namespace Sample
variable {Ω X Y Z : Type} (s : Sample Ω)
def N := (s.S.card:ℝ)
theorem pos : 0 < s.N := Nat.cast_pos.mpr (card_pos.mpr s.ne)
def av (F : Ω → ℝ) := (∑ i ∈ s.S, F i) / s.N
def law (f : Ω → X) (x : X) := s.av (fun i => if f i = x then 1 else 0)
def info (f : Ω → X) := -s.av (fun i => log (s.law f (f i)))
def det (f : Ω → X) (g : Ω → Y) :=
  ∀ ⦃i j⦄, i ∈ s.S → j ∈ s.S → f i = f j → g i = g j

theorem const (b : ℝ) : s.av (fun _ => b) = b := by
  unfold av
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ s.pos.ne'
theorem av_add (f g : Ω → ℝ) : s.av (fun i => f i + g i) = s.av f + s.av g := by
  simp only [av,sum_add_distrib,add_div]
theorem av_sub (f g : Ω → ℝ) : s.av (fun i => f i - g i) = s.av f - s.av g := by
  simp only [av,sum_sub_distrib,sub_div]
theorem av_mul (b : ℝ) (f : Ω → ℝ) : s.av (fun i => b*f i) = b*s.av f := by
  simp only [av,← mul_sum,mul_div_assoc]
theorem av_div (b : ℝ) (f : Ω → ℝ) : s.av (fun i => f i/b) = s.av f/b := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  ring
theorem congr {f g : Ω → ℝ} (h : ∀ i ∈ s.S, f i = g i) : s.av f = s.av g :=
  congrArg (fun t => t/s.N) (sum_congr rfl h)
theorem mono {f g : Ω → ℝ} (h : ∀ i ∈ s.S, f i ≤ g i) : s.av f ≤ s.av g :=
  div_le_div_of_nonneg_right (sum_le_sum h) s.pos.le
theorem av_pos {f : Ω → ℝ} (h : ∀ i ∈ s.S, 0 < f i) : 0 < s.av f :=
  div_pos (sum_pos h s.ne) s.pos
theorem nn (f : Ω → X) (x) : 0 ≤ s.law f x :=
  div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) s.pos.le
theorem seen (f : Ω → X) {i} (hi : i ∈ s.S) : 0 < s.law f (f i) := by
  apply div_pos _ s.pos
  exact sum_pos' (fun _ _ => by split <;> norm_num) ⟨i,hi,by simp⟩
theorem support {f : Ω → X} {x} (h : 0 < s.law f x) : ∃ i ∈ s.S, f i = x := by
  by_contra! hn
  have he : s.law f x = 0 := (s.congr (g:=fun _=>0) (f:=fun i=>if f i=x then 1 else 0)
    (fun i hi => if_neg (hn i hi))).trans (s.const 0)
  exact h.ne' he
theorem at_value (f : Ω → X) {x} (h : ∃ i ∈ s.S, f i = x) : 0 < s.law f x := by
  obtain ⟨i,hi,rfl⟩ := h; exact s.seen f hi

theorem push (f : Ω → X) (g : X → ℝ) {T : Finset X} (ht : ∀ i ∈ s.S, f i ∈ T) :
    ∑ x ∈ T, s.law f x * g x = s.av (fun i => g (f i)) := by
  unfold law av
  simp only [div_eq_mul_inv,mul_assoc,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (f i) (ht i hi)]
  · simp [mul_comm]
  · intro x _ hx; simp [Ne.symm hx]
theorem expect [Fintype X] (f : Ω → X) (g : X → ℝ) :
    ∑ x, s.law f x * g x = s.av (fun i => g (f i)) :=
  s.push f g (fun _ _ => mem_univ _)
theorem prob [Fintype X] (f : Ω → X) : Prob (s.law f) := by
  refine ⟨s.nn f,?_⟩
  simpa only [mul_one,s.const] using s.expect f (fun _ => 1)
theorem mass (f : Ω → X) {T : Finset X} (ht : ∀ i ∈ s.S, f i ∈ T) :
    ∑ x ∈ T, s.law f x = 1 := by
  simpa only [mul_one,s.const] using s.push f (fun _ => 1) ht
theorem log_mean {F : Ω → ℝ} (h : ∀ i ∈ s.S, 0 < F i) :
    s.av (fun i => log (F i)) ≤ log (s.av F) := by
  have hp := s.av_pos h
  have hh := s.mono (fun i hi => log_tangent (h i hi) hp)
  rw [s.av_sub,s.const,s.av_div,s.av_sub,s.const,sub_self,zero_div] at hh
  exact sub_nonpos.mp hh

theorem info_le {f : Ω → X} {g : Ω → Y} (h : s.det f g) : s.info g ≤ s.info f := by
  apply neg_le_neg
  apply s.mono
  intro i hi
  apply Real.log_le_log (s.seen f hi)
  apply s.mono
  intro j hj
  split
  · rename_i he;rw [if_pos (h hj hi he)]
  split <;> norm_num
theorem info_eq {f : Ω → X} {g : Ω → Y} (h : s.det f g) (h' : s.det g f) :
    s.info f = s.info g := le_antisymm (s.info_le h') (s.info_le h)
theorem info_inj (f : Ω → X) (hinj : ∀ ⦃i j⦄, i ∈ s.S → j ∈ s.S → f i = f j → i = j) :
    s.info f = log s.N := by
  have he (i) (hi : i ∈ s.S) : s.law f (f i) = 1/s.N := by
    unfold law av
    rw [sum_eq_single_of_mem i hi]
    · simp
    intro j hj hn;exact if_neg (fun h => hn (hinj hj hi h))
  unfold info
  rw [s.congr (g:=fun _ => log (1/s.N)) (fun i hi => congrArg log (he i hi)),s.const]
  simp

theorem entropy_eq [Fintype X] (f : Ω → X) : entropy (s.law f) = s.info f := by
  unfold entropy info
  rw [s.expect f (fun x => log (s.law f x))]

theorem code [Fintype X] (f : Ω → X) (r : X → ℝ)
    (hn : ∀ x, 0 ≤ r x) (hp : ∀ i ∈ s.S, 0 < r (f i)) :
    0 < ∑ x, r x ∧ s.info f ≤ log (∑ x, r x) - s.av (fun i => log (r (f i))) := by
  obtain ⟨i,hi⟩ := s.ne
  have hpos := sum_pos' (s:=univ) (fun x _ => hn x) ⟨f i,mem_univ _,hp i hi⟩
  have hc : Covers (s.law f) r := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := s.support hx
    exact hp j hj
  have hb := KL_lower_mass (s.prob f) hn hc hpos le_rfl
  rw [KL,s.expect f (fun x => log (s.law f x)-log (r x)),s.av_sub] at hb
  exact ⟨hpos,by unfold info;linarith⟩

theorem by_size [Fintype X] (f : Ω → X) {T : Finset X} (ht : ∀ i ∈ s.S, f i ∈ T) :
    s.info f ≤ log (T.card:ℝ) := by
  let r := fun x => if x ∈ T then (1:ℝ) else 0
  have h := (s.code f r (by intro x; unfold r;split <;> norm_num)
    (fun i hi => by simp [r,ht i hi])).2
  have hz : s.av (fun i => log (r (f i))) = 0 := by
    apply Eq.trans _ (s.const 0)
    exact s.congr fun i hi => by simp [r,ht i hi]
  have hr : ∑ x, r x = (T.card:ℝ) := by
    unfold r
    rw [← sum_filter]
    simp
  rwa [hz,hr,sub_zero] at h

theorem H2_bound [Fintype X] (f : Ω → X) {T : Finset X} (ht : ∀ i ∈ s.S, f i ∈ T)
    {c : ℝ} (hc : 0 < c) (hm : (T.card:ℝ) ≤ c) :
    H2 (s.law f) (fun x => if x ∈ T then 1/c else 0) ≤ log c - s.info f := by
  let r := fun x => if x ∈ T then 1/c else 0
  have hr : ∑ x, r x ≤ 1 := by
    unfold r
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,one_div,← div_eq_mul_inv]
    exact (div_le_one hc).mpr hm
  have hcover : Covers (s.law f) r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := s.support hx
    simp [r,ht i hi,hc]
  apply (H2_le_KL (s.prob f) (r:=r) (by intro i;unfold r;split <;> positivity) hr hcover).trans
  rw [KL,s.expect f (fun x => log (s.law f x)-log (r x)),s.av_sub]
  have he : s.av (fun i => log (r (f i))) = -log c := by
    apply Eq.trans _ (s.const _)
    exact s.congr fun i hi => by simp [r,ht i hi]
  rw [he]
  unfold info
  linarith
end Sample
end GirthCycles.Bounded
end

/- Condition -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
def duo {Ω X Y : Type} (f : Ω → X) (g : Ω → Y) (i : Ω) := (f i,g i)
namespace Sample
variable {Ω X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (s : Sample Ω)
def cond (f : Ω → X) (g : Ω → Y) (x : X) (y : Y) :=
  s.law (duo f g) (x,y) / s.law f x

theorem marginal (f : Ω → X) (g : Ω → Y) (x) :
    ∑ y, s.law (duo f g) (x,y) = s.law f x := by
  have hh := s.expect (duo f g) (fun p => if p.1 = x then (1:ℝ) else 0)
  rw [Fintype.sum_prod_type] at hh
  simp only [mul_ite,mul_one,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,if_true] at hh
  exact hh
omit [Fintype X] [Fintype Y] in
theorem cond_nn (f : Ω → X) (g : Ω → Y) (x y) : 0 ≤ s.cond f g x y :=
  div_nonneg (s.nn _ _) (s.nn _ _)
omit [Fintype X] [Fintype Y] in
theorem cond_pos (f : Ω → X) (g : Ω → Y) {i} (hi : i ∈ s.S) :
    0 < s.cond f g (f i) (g i) := div_pos (s.seen (duo f g) hi) (s.seen f hi)
omit [Fintype X] [Fintype Y] in
theorem cond_support {f : Ω → X} {g : Ω → Y} {x y} (h : 0 < s.cond f g x y) :
    ∃ i ∈ s.S, f i = x ∧ g i = y := by
  have hn : 0 < s.law (duo f g) (x,y) := by
    rcases (s.nn (duo f g) (x,y)).eq_or_lt with he|he
    · unfold cond at h;rw [← he,zero_div] at h;exact (lt_irrefl _ h).elim
    exact he
  obtain ⟨i,hi,e⟩ := s.support hn
  exact ⟨i,hi,Prod.mk.inj e⟩
theorem cond_mul (f : Ω → X) (g : Ω → Y) (x y) :
    s.law f x * s.cond f g x y = s.law (duo f g) (x,y) := by
  rcases (s.nn f x).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact le_antisymm (s.nn _ _) ((single_le_sum (f:=fun z => s.law (duo f g) (x,z))
      (fun z _ => s.nn _ _) (mem_univ y)).trans_eq ((s.marginal f g x).trans h.symm))
  exact mul_div_cancel₀ _ h.ne'
theorem cond_sum (f : Ω → X) (g : Ω → Y) (x) : ∑ y, s.cond f g x y ≤ 1 := by
  unfold cond
  simp only [div_eq_mul_inv,← sum_mul,s.marginal]
  rcases (s.nn f x).eq_or_lt with h|h
  · simp [← h]
  rw [mul_inv_cancel₀ h.ne']
theorem cond_one (f : Ω → X) (g : Ω → Y) {x} (h : 0 < s.law f x) :
    ∑ y, s.cond f g x y = 1 := by
  unfold cond
  simp only [div_eq_mul_inv,← sum_mul,s.marginal,mul_inv_cancel₀ h.ne']
omit [Fintype X] [Fintype Y] in
theorem cond_log (f : Ω → X) (g : Ω → Y) :
    s.av (fun i => log (s.cond f g (f i) (g i))) = s.info f - s.info (duo f g) := by
  have he (i) (hi : i ∈ s.S) : log (s.cond f g (f i) (g i)) =
      log (s.law (duo f g) (duo f g i)) - log (s.law f (f i)) :=
    log_div (s.seen (duo f g) hi).ne' (s.seen f hi).ne'
  rw [s.congr he,s.av_sub,info,info]
  ring
theorem extend (f : Ω → X) (g : Ω → Y) (r : X → Y → ℝ) (h : Ω → ℝ)
    (hn : ∀ x y, 0 ≤ r x y) (hp : ∀ i ∈ s.S, 0 < r (f i) (g i))
    (hu : ∀ i ∈ s.S, ∑ y, r (f i) y ≤ h i) :
    0 < s.av h ∧ s.info (duo f g) ≤ s.info f - s.av (fun i => log (r (f i) (g i))) +
      log (s.av h) := by
  let R := fun p : X × Y => s.law f p.1 * r p.1 p.2
  have hm : ∑ p, R p ≤ s.av h := by
    unfold R
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    rw [s.expect f (fun x => ∑ y, r x y)]
    exact s.mono hu
  obtain ⟨hr,hc⟩ := s.code (duo f g) R (fun p => mul_nonneg (s.nn _ _) (hn _ _))
    (fun i hi => mul_pos (s.seen f hi) (hp i hi))
  have he (i) (hi : i ∈ s.S) : log (R (duo f g i)) =
      log (s.law f (f i)) + log (r (f i) (g i)) :=
    log_mul (s.seen f hi).ne' (hp i hi).ne'
  rw [s.congr he,s.av_add] at hc
  refine ⟨hr.trans_le hm,?_⟩
  unfold info at *
  linarith only [hc,log_le_log hr hm]

omit [Fintype X] [Fintype Z] in
theorem compose {f : Ω → X} {g : Ω → Z} (h : s.det f g) :
    ∃ φ : X → Z, ∀ i ∈ s.S, φ (f i) = g i := by
  obtain ⟨o,ho⟩ := s.ne
  let φ := fun x => if hx : ∃ j ∈ s.S, f j = x then g (Classical.choose hx) else g o
  refine ⟨φ,?_⟩
  intro i hi
  have hx : ∃ j ∈ s.S, f j = f i := ⟨i,hi,rfl⟩
  unfold φ
  rw [dif_pos hx]
  exact h (Classical.choose_spec hx).1 hi (Classical.choose_spec hx).2

theorem submod {f : Ω → X} {g : Ω → Y} {w : Ω → Z} (h : s.det f w) :
    s.info (duo f g) ≤ s.info f + s.info (duo w g) - s.info w := by
  obtain ⟨φ,hφ⟩ := s.compose h
  have hu := (s.extend f g (fun x => s.cond w g (φ x)) (fun _ => 1)
    (fun x => s.cond_nn w g (φ x))
    (fun i hi => by rw [hφ i hi];exact s.cond_pos _ _ hi)
    (fun i _ => s.cond_sum _ _ _)).2
  have he (i) (hi : i ∈ s.S) : log (s.cond w g (φ (f i)) (g i)) =
      log (s.cond w g (w i) (g i)) := by rw [hφ i hi]
  rw [s.congr he,s.cond_log,s.const,log_one] at hu
  linarith only [hu]

theorem overlap {f : Ω → X} {g : Ω → Y} {w : Ω → Z} (h : s.det f w) (h' : s.det g w) :
    s.info (duo f g) ≤ s.info f + s.info g - s.info w := by
  have he : s.info (duo w g) = s.info g :=
    s.info_eq (fun _ _ _ _ e => (Prod.mk.inj e).2) (fun _ _ hi hj e => Prod.ext (h' hi hj e) e)
  rw [← he] -- equality in RHS only
  exact s.submod (g:=g) h
end Sample
end GirthCycles.Bounded
end

/- Symmetries -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded
namespace Process

abbrev Ix (h : ℕ) := Fin (2*(h+2))
abbrev Root (V : Type) (h : ℕ) := Ix h → V
variable {V : Type} {h : ℕ} {E : V → V → Prop}

def halfIx (h : ℕ) : Ix h := ((h+2 : ℕ) : Ix h)
def atIx (i : Ix h) (f : Root V h) := f i
def tr (z : Ix h) (f : Root V h) : Root V h := fun i => f (z+i)
def flip (z : Ix h) (f : Root V h) : Root V h := fun i => f (z-i)
def u (f : Root V h) := f (-1)
def w (f : Root V h) := f (halfIx h+1)
def vertex (f : Root V h) := f 0
def edge (f : Root V h) := (f 0,f 1)
def pairIn (f : Root V h) := (f 0,f (-1))
def arc (j : ℕ) (f : Root V h) : Code V := ((f 0,f j),(f 1,f ((j:Ix h)-1)))
def halfTurn (f : Root V h) : Root V h := flip (halfIx h) f

theorem index_lt {i : ℕ} (hi : i < 2*(h+2)) :
    (i : Ix h) = ⟨i,hi⟩ := Fin.ext ((Fin.val_natCast i (2*(h+2))).trans (Nat.mod_eq_of_lt hi))
theorem ix_one : (1 : Ix h) = ⟨1,by omega⟩ := by simp
theorem ix_zero : (0 : Ix h) = ⟨0,by omega⟩ := rfl

theorem step_eq (i : Ix h) : successor (by omega : 0 < 2*(h+2)) i = i+1 := by
  apply Fin.ext
  rw [Fin.val_add,ix_one]
  unfold successor
  split
  · rename_i hi
    exact (Nat.mod_eq_of_lt hi).symm
  · rename_i hi
    change 0 = (i.val+1) % (2*(h+2))
    rw [show i.val+1=2*(h+2) by omega,Nat.mod_self]

theorem fw (f : Root V h) {i : ℕ} (hi : i < 2*(h+2)) : forward f i = f (i:Ix h) := by
  unfold forward;rw [point_lt _ _ hi,index_lt hi]

theorem arc_code (f : Root V h) : arc (h+2) f = (code f).1 := by
  unfold code arc
  simp only [fw f (by omega : 0 < 2*(h+2)),fw f (by omega : 1 < 2*(h+2)),
    fw f (by omega : h+1 < 2*(h+2)),fw f (by omega : h+2 < 2*(h+2)),
    Nat.cast_zero,zero_add,Nat.cast_succ,add_sub_cancel_right]

theorem code_prime (f : Root V h) : (code f).2 = (u f,w f) := by
  unfold code u w backward halfIx
  simp only
  rw [fw f (by omega),fw f (by omega)]
  have he : ((2*(h+2) - 1 : ℕ) : Ix h) = -1 := by
    rw [index_lt (by omega : 2*(h+2)-1<2*(h+2))]
    apply Fin.ext
    rw [Fin.val_neg,ix_one]
    split
    · rename_i hz;have := congrArg Fin.val hz; simp at this
    · rfl
  rw [he,show 2*(h+2)-(h+1)=h+2+1 by omega,Nat.cast_succ]

theorem edge_iff {f : Root V h} : IsTour E (by omega : 0 < 2*(h+2)) f ↔
    Function.Injective f ∧ ∀ i : Ix h, E (f i) (f (i+1)) := by
  constructor
  · intro hp
    refine ⟨hp.injective,fun i => ?_⟩
    have hh := hp.next i
    unfold turn at hh
    rwa [step_eq] at hh
  · rintro ⟨hi,ha⟩
    refine ⟨hi,fun i ht => ?_⟩
    rw [point_lt _ _ ht]
    change E _ (point _ f ((⟨i,ht⟩ : Ix h).val+1))
    rw [point_succ,step_eq]
    exact ha _

theorem tr_valid {f : Root V h} (hp : IsTour E (by omega : 0 < 2*(h+2)) f) (z) :
    IsTour E (by omega : 0 < 2*(h+2)) (tr z f) := by
  rw [edge_iff] at hp ⊢
  exact ⟨fun i j he => add_left_cancel (hp.1 he),fun i => by
    unfold tr;rw [← add_assoc];exact hp.2 _⟩
theorem flip_valid (sy : ∀ {x y}, E x y → E y x) {f : Root V h}
    (hp : IsTour E (by omega : 0 < 2*(h+2)) f) (z) :
    IsTour E (by omega : 0 < 2*(h+2)) (flip z f) := by
  rw [edge_iff] at hp ⊢
  refine ⟨fun i j he => sub_right_injective (b:=z) (hp.1 he),fun i => sy ?_⟩
  have hm := hp.2 (z-(i+1))
  rw [← sub_sub,sub_add_cancel] at hm
  unfold flip
  rw [← sub_sub]
  exact hm

theorem pair_succ (f : Root V h) : edge (flip 1 f) = (f 1,f 0) := by simp [edge,flip]
theorem pair_back (f : Root V h) : edge (flip 0 f) = pairIn f := by simp [edge,pairIn,flip]
theorem arc_back (f : Root V h) :
    arc (h+2) (halfTurn f) = (((arc (h+2) f).1.swap),((arc (h+2) f).2.swap)) := by
  simp [arc,halfTurn,flip,halfIx]
theorem u_back (f : Root V h) : u (halfTurn f) = w f := by simp [u,w,halfTurn,flip]
theorem edge_code (f : Root V h) : edge f = ((code f).1.1.1,(code f).1.2.1) := by
  rw [← arc_code];rfl

variable [Fintype V] {s : Sample (Root V h)}
def Model (s : Sample (Root V h)) (E : V → V → Prop) :=
  s.S = tours E (by omega : 0 < 2*(h+2))
namespace Model
variable (m : Model s E)
include m

theorem valid {f} (hf : f ∈ s.S) : IsTour E (by omega : 0 < 2*(h+2)) f :=
  mem_tours.mp (m ▸ hf : f ∈ tours E _)
theorem member {f} (hf : IsTour E (by omega : 0 < 2*(h+2)) f) : f ∈ s.S := by
  rw [m];exact mem_tours.mpr hf

omit [Fintype V] m in
theorem change (T : Root V h → Root V h) (hinj : Function.Injective T)
    (hm : ∀ f ∈ s.S, T f ∈ s.S) (F : Root V h → ℝ) :
    s.av (fun f => F (T f)) = s.av F := by
  have he : s.S.image T = s.S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hm) (card_image_of_injOn hinj.injOn).ge
  unfold Sample.av
  exact congrArg (fun a => a/s.N)
    ((sum_image (f:=F) hinj.injOn).symm.trans (congrArg (fun B => ∑ x ∈ B, F x) he))

theorem translate (z : Ix h) (F : Root V h → ℝ) :
    s.av (fun f => F (tr z f)) = s.av F := by
  apply Model.change
  · intro f g he
    funext i
    have hl := congrFun he (-z+i)
    simp [tr,← add_assoc] at hl
    exact hl
  exact fun f hf => m.member (tr_valid (m.valid hf) z)

theorem reverse (sy : ∀ {x y}, E x y → E y x) (z : Ix h) (F : Root V h → ℝ) :
    s.av (fun f => F (flip z f)) = s.av F := by
  apply Model.change
  · intro f g he
    funext i
    have hl := congrFun he (z-i)
    simp [flip] at hl
    exact hl
  exact fun f hf => m.member (flip_valid sy (m.valid hf) z)

theorem shiftLaw {X : Type} (z : Ix h) (F : Root V h → X) (x) :
    s.law (fun f => F (tr z f)) x = s.law F x :=
  m.translate z (fun f => if F f = x then 1 else 0)
theorem shiftInfo {X : Type} (z : Ix h) (F : Root V h → X) :
    s.info (fun f => F (tr z f)) = s.info F := by
  unfold Sample.info
  simp only [m.shiftLaw]
  rw [m.translate z (fun f => log (s.law F (F f)))]
theorem flipLaw {X : Type} (sy : ∀ {x y}, E x y → E y x) (z : Ix h) (F : Root V h → X) (x) :
    s.law (fun f => F (flip z f)) x = s.law F x :=
  m.reverse sy z (fun f => if F f = x then 1 else 0)
theorem flipInfo {X : Type} (sy : ∀ {x y}, E x y → E y x) (z : Ix h) (F : Root V h → X) :
    s.info (fun f => F (flip z f)) = s.info F := by
  unfold Sample.info
  simp only [m.flipLaw sy]
  rw [m.reverse sy z (fun f => log (s.law F (F f)))]

end Model
end Process
end GirthCycles.Bounded
end

/- ArcInfo -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h j : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {f g : Root V h}

omit [Fintype V] in
theorem arc_nat (f : Root V h) (hj : 0 < j) :
    arc j f = ((f 0,f j),(f 1,f ((j-1:ℕ):Ix h))) := by
  unfold arc;rw [Nat.cast_sub hj,Nat.cast_one]
def cut (j : ℕ) (f : Root V h) := (f 0, f j)
omit [Fintype V] in
theorem one_info (s : Sample (Root V h)) : s.info (arc 1) = s.info edge := by
  apply s.info_eq <;> intro f g _ _ e <;>
    simp [arc,edge] at e ⊢ <;> tauto

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
include m

theorem edge_rel {f} (hf : f ∈ s.S) : E (f 0) (f 1) := by
  simpa using (edge_iff.mp (m.valid hf)).2 0

theorem incoming_rel (sy : ∀ {x y}, E x y → E y x) {f} (hf : f ∈ s.S) :
    E (f 0) (u f) := by
  simpa [u] using sy ((edge_iff.mp (m.valid hf)).2 (-1))

theorem distinct_rel {f} (hf : f ∈ s.S) : u f ≠ f 1 := by
  intro e
  have ht : (-1:Ix h) = 1 := (m.valid hf).injective e
  have hv := congrArg Fin.val ht
  rw [Fin.val_neg,ix_one] at hv
  split at hv
  · simp at hv
  · simp at hv

theorem arc_path (hj : 0 < j) (hjh : j ≤ h+2) {f} (hf : f ∈ s.S) :
    arc j f ∈ paths E j := by
  have hl : Leg E (2*(h+2)) (forward f) := (m.valid hf).leg (by omega)
  have ht := hl.segment hj (by omega)
  rw [Nat.sub_zero,fw f (by omega),fw f (by omega),fw f (by omega),fw f (by omega)] at ht
  rw [arc_nat f hj]
  exact mem_paths.mpr (by simpa only [Nat.zero_add,Nat.cast_zero,Nat.cast_one] using ht)

theorem cut_end (hj : 0 < j) (hjh : j ≤ h+2) {f} (hf : f ∈ s.S) :
    cut j f ∈ ends E j :=
  mem_ends.mpr ⟨_,_,mem_paths.mp (m.arc_path hj hjh hf)⟩

include sy hg in
theorem short_eq (hj : j ≤ h) (hf : f ∈ s.S) (hg' : g ∈ s.S) (he : cut j f = cut j g) :
    ∀ i ≤ j, f (i:ℕ) = g (i:ℕ) := by
  have ha : Leg E (2*(h+2)) (forward f) := (m.valid hf).leg (by omega)
  have hb : Leg E (2*(h+2)) (forward g) := (m.valid hg').leg (by omega)
  obtain ⟨e0,ej⟩ := Prod.mk.inj he
  intro i
  induction i with
  | zero => exact fun _ => by simpa only [Nat.cast_zero] using e0
  | succ i ih =>
    intro hi
    have p := ha.segment (show i < j by omega) (by omega)
    have r := hb.segment (show i < j by omega) (by omega)
    rw [fw f (by omega),fw f (by omega),fw f (by omega),fw f (by omega),
      ih (by omega),ej] at p
    rw [fw g (by omega),fw g (by omega),fw g (by omega),fw g (by omega)] at r
    exact hg.first_eq sy p r (by omega)

include sy hg in
theorem cut_info (hj : 0 < j) (hjh : j ≤ h) :
    s.info (cut j) = s.info (arc j) := by
  apply s.info_eq _ (fun _ _ _ _ e => (Prod.mk.inj e).1)
  intro f g hf hg' e
  have hh := m.short_eq sy hg hjh hf hg' e
  have h1 := hh 1 hj
  rw [Nat.cast_one] at h1
  change arc j f = arc j g
  rw [arc_nat f hj,arc_nat g hj]
  exact Prod.ext e (Prod.ext h1 (hh _ (by omega)))

include sy hg in
theorem bend (hj : 2 < j) (hjh : j ≤ h) :
    s.info (arc (j+2)) + s.info (arc (j-2)) ≤ 2*s.info (arc j) := by
  let P := fun f : Root V h => cut j f
  let R := fun f : Root V h => cut j (tr (2:Ix h) f)
  let W := fun f : Root V h => cut (j-2) (tr (2:Ix h) f)
  have hP : s.det P W := by
    intro f g hf hg' e
    have hh := m.short_eq sy hg hjh hf hg' e
    change (f (2+0),f (2+↑(j-2:ℕ))) = (g (2+0),g (2+↑(j-2:ℕ)))
    rw [add_zero,show (2:Ix h)+↑(j-2:ℕ)=↑j by rw [Nat.cast_sub (by omega)];norm_num]
    exact Prod.ext (by simpa only [Nat.cast_ofNat] using hh 2 (by omega)) (hh _ le_rfl)
  have hR : s.det R W := by
    intro f g hf hg' e
    have hh := m.short_eq sy hg hjh (m.member (tr_valid (m.valid hf) 2))
      (m.member (tr_valid (m.valid hg') 2)) e
    exact Prod.ext (Prod.mk.inj e).1 (hh _ (by omega))
  have hA : s.det (duo P R) (arc (j+2)) := by
    intro f g hf hg' e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    have h1 := m.short_eq sy hg hjh hf hg' e₁ 1 (by omega)
    rw [Nat.cast_one] at h1
    have h2 := m.short_eq sy hg hjh (m.member (tr_valid (m.valid hf) 2))
      (m.member (tr_valid (m.valid hg') 2)) e₂ (j-1) (by omega)
    have h3 := (Prod.mk.inj e₂).2
    change f (2+↑(j-1:ℕ)) = g (2+↑(j-1:ℕ)) at h2
    change f (2+↑j) = g (2+↑j) at h3
    rw [show (2:Ix h)+↑(j-1:ℕ)=↑(j+2:ℕ)-1 by
      rw [Nat.cast_sub (by omega),Nat.cast_add];norm_num;ring] at h2
    rw [show (2:Ix h)+↑j=↑(j+2:ℕ) by rw [Nat.cast_add];norm_num;ring] at h3
    exact Prod.ext (Prod.ext (Prod.mk.inj e₁).1 h3) (Prod.ext h1 h2)
  have ht := (s.info_le hA).trans (s.overlap hP hR)
  unfold P R W at ht
  rw [m.shiftInfo,m.shiftInfo,m.cut_info sy hg (by omega : 0 < j) hjh,
    m.cut_info sy hg (by omega : 0 < j-2) (by omega)] at ht
  linarith

include sy hg in
theorem full_info :
    log s.N ≤ 2*s.info (duo (arc (h+2)) u) - s.info (arc (h+2)) := by
  let f := duo (arc (h+2)) (@u V h)
  let g := duo (arc (h+2)) (@w V h)
  have hfull : s.info (duo f g) = log s.N := by
    apply s.info_inj
    intro i j hi hj e
    obtain ⟨ef,eg⟩ := Prod.mk.inj e
    apply code_inj sy hg (m.valid hi) (m.valid hj)
    have h₁ : (code i).1 = (code j).1 := by rw [← arc_code,← arc_code];exact (Prod.mk.inj ef).1
    have h₂ : (code i).2 = (code j).2 := by
      rw [code_prime,code_prime]
      exact Prod.ext (Prod.mk.inj ef).2 (Prod.mk.inj eg).2
    exact Sigma.ext h₁ (heq_of_eq h₂)
  have hs : s.info g = s.info f := by
    rw [← m.flipInfo sy (halfIx h) f]
    change s.info g = s.info (fun i => f (halfTurn i))
    apply s.info_eq <;> intro i j _ _ e <;>
      simp only [g,f,duo,arc_back,u_back,Prod.mk.injEq,Prod.swap_inj] at e ⊢
    · exact ⟨⟨congrArg Prod.fst e.1,congrArg Prod.snd e.1⟩,e.2⟩
    · exact ⟨Prod.ext e.1.1 e.1.2,e.2⟩
  have hh := s.overlap (w:=arc (h+2)) (f:=f) (g:=g)
    (fun _ _ _ _ e => (Prod.mk.inj e).1) (fun _ _ _ _ e => (Prod.mk.inj e).1)
  rw [hfull,hs] at hh
  rw [two_mul]
  exact hh
end Model
end GirthCycles.Bounded.Process
end

/- CutLaw -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h j : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ}

def vol (V : Type) [Fintype V] : ℝ := Fintype.card V
def a (s : Sample (Root V h)) := log (vol V) - s.info vertex
def b (s : Sample (Root V h)) (q : ℝ) := log (vol V*(q+1)) - s.info edge
def D (s : Sample (Root V h)) (q : ℝ) :=
  log (vol V*(q+1)*q^(h+1)) - s.info (arc (h+2))
def delta (s : Sample (Root V h)) (q : ℝ) :=
  s.info (duo edge u) - s.info edge - log q
def T (s : Sample (Root V h)) (q : ℝ) := D s q - 2*delta s q
def rprod (s : Sample (Root V h)) (p : V × V) : ℝ :=
  2 * s.law vertex p.1 * s.law vertex p.2
def R (s : Sample (Root V h)) (E : V → V → Prop) (j : ℕ) : ℝ :=
  ∑ p ∈ ends E j, rprod s p
def Rall (s : Sample (Root V h)) (E : V → V → Prop) (j : ℕ) : ℝ :=
  ∑ p ∈ cover E j, rprod s p

theorem vol_pos (s : Sample (Root V h)) : 0 < vol V := by
  obtain ⟨i,_⟩ := s.ne
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i 0⟩)
theorem a_nn (s : Sample (Root V h)) : 0 ≤ a s := by
  have ht := s.by_size vertex (fun _ _ => mem_univ _)
  rw [card_univ] at ht
  exact sub_nonneg.mpr ht
omit [Fintype V] in
theorem rprod_nn (s : Sample (Root V h)) (p : V × V) : 0 ≤ rprod s p :=
  mul_nonneg (mul_nonneg (by norm_num) (s.nn _ _)) (s.nn _ _)

theorem Rall_one (s : Sample (Root V h)) : Rall s E 1 = R s E 1 := by
  rw [Rall,cover_one];rfl

theorem Rall_step (s : Sample (Root V h)) (sy : ∀ {x y}, E x y → E y x)
    (hg : HighGirth E h) (ho : Odd j) (hj : j+2 ≤ h) :
    Rall s E (j+2) = Rall s E j + R s E (j+2) := by
  obtain ⟨k,hk⟩ := ho
  have hu : cover E (j+2) = cover E j ∪ ends E (j+2) := by
    ext ⟨x,y⟩
    rw [mem_union,mem_ends,mem_cover,mem_cover]
    constructor
    · rintro ⟨i,hi,⟨l,hl⟩,u⟩
      by_cases he : i = j+2
      · exact .inr (he ▸ u)
      exact .inl ⟨i,by omega,⟨l,hl⟩,u⟩
    · rintro (⟨i,hi,ho,p⟩|u)
      · exact ⟨i,by omega,ho,p⟩
      exact ⟨_,le_rfl,⟨k+1,by omega⟩,u⟩
  have hd : Disjoint (cover E j) (ends E (j+2)) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ ha hb
    obtain ⟨i,hi,_,r,s,p⟩ := mem_cover.mp ha
    obtain ⟨a,b,t⟩ := mem_ends.mp hb
    have := hg.length_eq sy p t (by omega)
    omega
  rw [Rall,hu,sum_union hd]
  rfl

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
  (cross : ∀ {x y}, E x y → side x ≠ side y)
include m
include cross in
theorem side_mass (x : V) :
    ∑ y, s.law vertex y * (if side x ≠ side y then 1 else 0) = 1/2 := by
  let F := fun f : Root V h => if side x ≠ side (vertex f) then (1:ℝ) else 0
  have he : s.av (fun f => F f + F (tr 1 f)) = 1 := by
    apply Eq.trans _ (s.const _)
    apply s.congr
    intro f hf
    have hw := cross (m.edge_rel hf)
    unfold F vertex tr
    rw [add_zero]
    cases hs : side x <;> cases ht : side (f 0) <;> cases hu : side (f 1) <;>
      simp [ht,hu] at hw ⊢
  rw [s.av_add,m.translate] at he
  rw [s.expect vertex (fun y => if side x ≠ side y then 1 else 0)]
  change s.av F = 1/2
  linarith

include cross in
theorem short_budget (j : ℕ) : Rall s E j ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (cover_subset (side:=side) cross)
    (fun p _ _ => rprod_nn s p)).trans_eq ?_
  unfold opp
  rw [sum_filter,Fintype.sum_prod_type]
  apply Eq.trans _ (s.prob vertex).total
  apply sum_congr rfl
  intro x _
  calc
    _ = 2*s.law vertex x * ∑ y, s.law vertex y * (if side x ≠ side y then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      simp [rprod,mul_ite]
    _ = _ := by rw [m.side_mass cross];ring

include sy hg in
theorem short_log (hj : 0 < j) (hjh : j ≤ h) :
    0 < R s E j ∧ s.info (arc j) ≤ log (R s E j) - log 2 + 2*s.info vertex := by
  let r := fun p => if p ∈ ends E j then rprod s p else 0
  have hshift : s.law (fun f => f (j:Ix h)) = s.law vertex := by
    funext x
    simpa only [vertex,tr,add_zero] using m.shiftLaw (j:Ix h) vertex x
  have hp (f) (hf : f ∈ s.S) : 0 < s.law vertex (f j) := by
    rw [← hshift];exact s.seen _ hf
  have he (f) (hf : f ∈ s.S) :
      r (cut j f) = 2*s.law vertex (vertex f)*s.law vertex (f j) :=
    if_pos (m.cut_end hj (by omega) hf)
  obtain ⟨hr,hi⟩ := s.code (cut j) r
    (fun p => by unfold r;split;exact rprod_nn s p;exact le_rfl)
    (fun f hf => by rw [he f hf];exact mul_pos (mul_pos (by norm_num) (s.seen _ hf)) (hp f hf))
  have hr' : ∑ p, r p = R s E j := by
    unfold r R
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hr'] at hr hi
  have hl (f) (hf : f ∈ s.S) :
      log (r (cut j f)) = log 2 + log (s.law vertex (vertex f)) + log (s.law vertex (f j)) := by
    rw [he f hf,log_mul (mul_pos (by norm_num) (s.seen _ hf)).ne' (hp f hf).ne',
      log_mul (by norm_num) (s.seen _ hf).ne']
  have hv : s.av (fun f => log (s.law vertex (f (j:Ix h)))) =
      s.av (fun f => log (s.law vertex (vertex f))) := by
    simpa only [vertex,tr,add_zero] using
      m.translate (j:Ix h) (fun f => log (s.law vertex (vertex f)))
  rw [m.cut_info sy hg hj hjh,s.congr hl,s.av_add,s.av_add,s.const,hv] at hi
  exact ⟨hr,by unfold Sample.info at *;linarith only [hi]⟩

include sy hg in
theorem short_linear (hj : 0 < j) (hjh : j ≤ h) (hq : 0 < q) :
    (q+1)*q^(j-1) * (1+2*a s+s.info (arc j)-log (vol V*(q+1)*q^(j-1))) ≤
      (vol V/2)*R s E j := by
  have hv := vol_pos s
  obtain ⟨hr,hi⟩ := m.short_log sy hg hj hjh
  let w := 2*((q+1)*q^(j-1))/vol V
  have hw : 0 < w := by unfold w;positivity
  have he : 1+2*a s+s.info (arc j)-log (vol V*(q+1)*q^(j-1)) ≤
      1+(R s E j-w)/w := by
    have ht := log_tangent hr hw
    have he : log w = log 2 + log ((q+1)*q^(j-1)) - log (vol V) := by
      unfold w
      rw [log_div (by positivity) hv.ne',log_mul (by norm_num) (by positivity)]
    rw [he] at ht
    unfold a
    rw [mul_assoc (vol V),log_mul hv.ne' (by positivity)]
    linarith only [hi,ht]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (q+1)*q^(j-1))).trans_eq ?_
  unfold w
  field_simp
  ring
end Model
end GirthCycles.Bounded.Process
end

/- Defect -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h j : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ}
def gap (s : Sample (Root V h)) (q : ℝ) (j : ℕ) :=
  log (vol V*(q+1)*q^(j-1)) - s.info (arc j)
theorem gap_first (s : Sample (Root V h)) (q : ℝ) : gap s q 1 = b s q := by
  simp [gap,b,one_info]
theorem gap_last (s : Sample (Root V h)) (q : ℝ) : gap s q (h+2) = D s q := rfl

theorem defects_three {x y z a b q : ℝ} (hq : 8 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x = b) (he : 2*y ≤ x+z)
    (hs : (2*a-x)+q^2*(2*a-y) ≤ 0) : 3*a-5/4*b ≤ z := by
  have hq2 : 8 ≤ q^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q^2)
  subst x
  linarith only [hs,mul_le_mul_of_nonneg_left he (sq_nonneg q),
    mul_nonneg (by linarith only [hq2] : 0 ≤ q^2/4-2) hb,
    mul_nonneg (by positivity : 0 ≤ 4+q^2) ha]

theorem defects_five {x y z r a b q : ℝ} (hq : 8 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x = b) (he : 2*y ≤ x+z) (he' : 2*z ≤ y+r)
    (hs : (2*a-x)+q^2*(2*a-y)+q^4*(2*a-z) ≤ 0) : 3*a-5/4*b ≤ r := by
  have hq2 : 8 ≤ q^2 := by nlinarith
  have hq4 : 8*q^2 ≤ q^4 := by nlinarith only [mul_le_mul_of_nonneg_right hq2 (sq_nonneg q)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q^2+2*q^4)
  subst x
  have hy : 3*y ≤ 2*b+r := by linarith
  have hz : 3*z ≤ b+2*r := by linarith
  linarith only [hs,mul_le_mul_of_nonneg_left hy (sq_nonneg q),
    mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ q^4),
    mul_nonneg (by linarith only [hq4,hq2] : 0 ≤ 3/2*q^4-3/4*q^2-3) hb,
    mul_nonneg (by positivity : 0 ≤ 6+3*q^2) ha]

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
  (cross : ∀ {x y}, E x y → side x ≠ side y)
include m sy hg

theorem gap_mid (hj : 2 < j) (hjh : j ≤ h) (hq : 0 < q) :
    2*gap s q j ≤ gap s q (j-2) + gap s q (j+2) := by
  have hv := vol_pos s
  have hh := m.bend sy hg hj hjh
  have he : (↑(j-2-1:ℕ):ℝ)+↑(j+2-1:ℕ) = 2*↑(j-1:ℕ) := by
    exact_mod_cast (by omega : j-2-1+(j+2-1)=2*(j-1))
  unfold gap
  simp only [log_mul (by positivity : vol V*(q+1) ≠ 0) (pow_ne_zero _ hq.ne'),log_pow]
  linarith only [hh,congrArg (fun t => t*log q) he]

theorem short_weight (hj : 0 < j) (hjh : j ≤ h) (hq : 0 < q) :
    q^(j-1)*(1+2*a s-gap s q j) ≤ vol V/(2*(q+1))*R s E j := by
  have ht := m.short_linear sy hg hj hjh hq
  apply le_of_mul_le_mul_left _ (by positivity : 0 < q+1)
  rw [show (q+1)*(vol V/(2*(q+1))*R s E j)=vol V/2*R s E j by field_simp]
  unfold gap
  linarith only [ht]

include cross in
theorem gap_bound (hh : h=3 ∨ h=5) (hq : 8 ≤ q) (hv : vol V = 2*n q h)
    (hb : 0 ≤ b s q) : 3*a s - 5/4*b s q ≤ D s q := by
  have hq' : 0 < q := by linarith
  have hvol := vol_pos s
  have h1 := m.short_weight sy hg (by decide : 0 < 1) (by omega) hq'
  have h3 := m.short_weight sy hg (by decide : 0 < 3) (by omega) hq'
  have e3 : Rall s E 3 = R s E 1 + R s E 3 := by
    rw [Rall_step s sy hg (by exact ⟨0,rfl⟩ : Odd 1) (by omega),Rall_one]
  have hmid := m.gap_mid sy hg (by decide : 2 < 3) (by omega) hq'
  have hs := m.short_budget cross h
  have hn : n q 1 = 1+q := by simp [n,Finset.sum_range_succ]
  have hp : 0 ≤ vol V/(2*(q+1)) := by positivity
  rw [← gap_last]
  rcases hh with rfl|rfl
  · apply defects_three hq (a_nn s) hb (gap_first s q) hmid
    rw [e3] at hs
    rw [n_step q 1,hn] at hv
    have hv' : vol V/(2*(q+1)) = 1+q^2 := by rw [hv];field_simp;ring
    have hh := (add_le_add h1 h3).trans (show _ ≤ vol V/(2*(q+1))*1 by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hs hp)
    rw [mul_one,hv'] at hh
    norm_num at hh
    linarith only [hh]
  · have h5 := m.short_weight sy hg (by decide : 0 < 5) (by omega) hq'
    have hmid' := m.gap_mid sy hg (by decide : 2 < 5) (by omega) hq'
    apply defects_five hq (a_nn s) hb (gap_first s q) hmid hmid'
    rw [Rall_step s sy hg (by exact ⟨1,rfl⟩ : Odd 3) (by omega),e3] at hs
    rw [n_step q 3,n_step q 1,hn] at hv
    have hv' : vol V/(2*(q+1)) = 1+q^2+q^4 := by rw [hv];field_simp;ring
    have hh := (add_le_add (add_le_add h1 h3) h5).trans (show _ ≤ vol V/(2*(q+1))*1 by
      rw [← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left hs hp)
    rw [mul_one,hv'] at hh
    norm_num at hh
    norm_num; linarith only [hh]
end Model
end GirthCycles.Bounded.Process
end

/- Avoid -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded

def ofOption {X : Type} (r : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => r x

theorem avoid_sum {X : Type} [Fintype X] (r : X → ℝ) (t : Option X) :
    (∑ x, if t = some x then 0 else r x) = (∑ x, r x) - ofOption r t := by
  cases t with
  | none => simp [ofOption]
  | some y =>
    suffices he : (∑ x, if some y = some x then (0:ℝ) else r x) +
        (∑ x, if y = x then r x else 0) = ∑ x, r x by
      rw [sum_ite_eq,if_pos (mem_univ _)] at he
      exact eq_sub_iff_add_eq.mpr he
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : y = x <;> simp [h]

theorem Sample.avoid {Ω X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (s : Sample Ω) (f : Ω → X) (g : Ω → Y) (W : Ω → Z) (bad : Z → Option Y)
    (π : Z → X) (he : ∀ i, π (W i) = f i) (havo : ∀ i ∈ s.S, bad (W i) ≠ some (g i)) :
    let B := s.av (fun i => ofOption (s.cond f g (f i)) (bad (W i)))
    B < 1 ∧ s.info (duo W g) ≤ s.info W + (s.info (duo f g) - s.info f) + log (1-B) := by
  let r := fun z y => if bad z = some y then 0 else s.cond f g (π z) y
  have hr (i) (hi : i ∈ s.S) : r (W i) (g i) = s.cond f g (f i) (g i) := by
    unfold r
    rw [he i,if_neg (havo i hi)]
  obtain ⟨hp,hh⟩ := s.extend W g r
    (fun i => 1 - ofOption (s.cond f g (f i)) (bad (W i)))
    (by intro z y;unfold r;split;exact le_rfl;exact s.cond_nn _ _ _ _)
    (by intro i hi;rw [hr i hi];exact s.cond_pos _ _ hi)
    (by
      intro i _
      unfold r
      rw [he i,avoid_sum]
      exact sub_le_sub (s.cond_sum f g (f i)) le_rfl)
  rw [s.av_sub,s.const] at hp hh
  rw [s.congr (fun i hi => congrArg log (hr i hi)),s.cond_log] at hh
  exact ⟨sub_pos.mp hp,by linarith only [hh]⟩

namespace Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ}
def coll (s : Sample (Root V h)) (f : Root V h) := s.cond vertex u (vertex f) (f 1)

theorem concavity_aux {x q : ℝ} (hq : 0 < q) (hx : x < 1) :
    log (1-x) - (log q-log (q+1)) ≤ (1-(q+1)*x)/q := by
  have hp : 0 < q+1 := by positivity
  rw [← log_div hq.ne' hp.ne']
  apply (log_tangent (sub_pos.mpr hx) (div_pos hq hp)).trans_eq
  field_simp
  ring

theorem log_aux {x d : ℝ} (hd : 0 < d) (hx : 0 < x) :
    log x + log d ≤ d*x-1 := by
  have ht := log_tangent hx (by positivity : 0 < 1/d)
  rw [one_div,log_inv,sub_neg_eq_add] at ht
  apply ht.trans_eq
  field_simp

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x)
include m sy

theorem incoming_info : s.info (duo vertex u) = s.info edge := by
  have ht := m.flipInfo sy 0 edge
  simp only [pair_back] at ht
  exact ht

theorem collision_log : s.av (fun f => log (coll s f)) = s.info vertex - s.info edge := by
  have ht := m.reverse sy 0 (fun f => log (s.cond vertex u (vertex f) (u f)))
  rw [s.cond_log,m.incoming_info sy] at ht
  simp only [vertex,u,flip,sub_zero,sub_neg_eq_add,zero_add] at ht
  exact ht
theorem collision_pos {f} (hf : f ∈ s.S) : 0 < coll s f := by
  have ht := s.cond_pos vertex u (m.member (flip_valid sy (m.valid hf) 0))
  simp only [vertex,u,flip,sub_zero,sub_neg_eq_add,zero_add] at ht
  exact ht

theorem delta_bound (hq : 0 < q) :
    delta s q ≤ (q+1)/q*(a s-b s q) := by
  have hv := vol_pos s
  have hp : 0 < q+1 := by positivity
  obtain ⟨h1,h2⟩ := s.avoid vertex u edge (fun p => some p.2) Prod.fst (fun _=>rfl)
    (fun f hf e => m.distinct_rel hf (Option.some.inj e).symm)
  change s.av (coll s) < 1 at h1
  change s.info (duo edge u) ≤ s.info edge + (s.info (duo vertex u)-s.info vertex) +
    log (1 - s.av (coll s)) at h2
  rw [m.incoming_info sy] at h2
  have ht := s.mono (fun f hf => log_aux hp (m.collision_pos sy hf))
  rw [s.av_add,s.av_sub,s.const,s.av_mul,s.const,m.collision_log sy] at ht
  have hw := concavity_aux hq h1
  rw [le_div_iff₀ hq] at hw
  unfold delta a b
  rw [log_mul hv.ne' hp.ne',div_mul_eq_mul_div,le_div_iff₀ hq]
  linarith only [hw,ht,mul_le_mul_of_nonneg_right h2 hq.le]

include sy in
theorem key_bounds (hg : HighGirth E h) (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hh : h=3 ∨ h=5) (hq : 8 ≤ q) (hv : vol V = 2*n q h) (hb : 0 ≤ b s q) :
    3/4*(a s+b s q) ≤ T s q ∧ D s q ≤ 4*T s q := by
  have hq' : 0 < q := by linarith
  have hd := m.gap_bound sy hg cross hh hq hv hb
  have hu := m.delta_bound sy hq'
  have ha := a_nn s
  have h1 : 1 ≤ (q+1)/q := (le_div_iff₀ hq').mpr (by linarith)
  have h2 : (q+1)/q ≤ 9/8 := (div_le_iff₀ hq').mpr (by linarith)
  have ht : 3/4*(a s+b s q) ≤ T s q := by
    unfold T
    linarith only [hd,hu,mul_le_mul_of_nonneg_right h1 hb,mul_le_mul_of_nonneg_right h2 ha]
  refine ⟨ht,?_⟩
  unfold T at *
  linarith only [ht,hu,hb,mul_le_mul_of_nonneg_right h1 hb,mul_le_mul_of_nonneg_right h2 ha]
end Model
end Process
end GirthCycles.Bounded
end

/- Exchange -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}

abbrev Triple (V : Type) := (V × V) × Option V
def geo (E : V → V → Prop) (h : ℕ) (x y : V) : Option V :=
  if ht : ∃ z w, Run E h x z w y then some (Classical.choose ht) else none
def avoid (E : V → V → Prop) (h : ℕ) (a : Code V) := geo E h a.1.1 a.1.2
def localEdge (a : Code V) := (a.1.1,a.2.1)
def outer (E : V → V → Prop) (h : ℕ) (a : Code V) : Triple V :=
  (localEdge a,avoid E h a)
def inner (E : V → V → Prop) (h : ℕ) (a : Code V) : Triple V := outer E h a.swap
def inc (f : Root V h) : Triple V := (edge f,some (u f))
def mu (s : Sample (Root V h)) := s.law inc
def nu (s : Sample (Root V h)) (E : V → V → Prop) :=
  s.law (fun f => outer E h (arc (h+2) f))
def scoreQ (s : Sample (Root V h)) (t : Triple V) := ofOption (s.cond edge u t.1) t.2
def S (s : Sample (Root V h)) (E : V → V → Prop) :=
  ∑ t, nu s E t * scoreQ s t
def low (s : Sample (Root V h)) (E : V → V → Prop) :=
  ∑ x : V, s.law vertex x * (if deg E x=2 then 1 else 0)

theorem geo_of_run (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
    {x y z w} (hr : Run E h x z w y) : geo E h x y = some z := by
  have ht : ∃ z w, Run E h x z w y := ⟨z,w,hr⟩
  unfold geo
  rw [dif_pos ht]
  obtain ⟨w',hr'⟩ := Classical.choose_spec ht
  exact congrArg some (hg.first_eq sy hr' hr (by omega))

theorem run_of_geo {x y z} (he : geo E h x y = some z) : ∃ w, Run E h x z w y := by
  unfold geo at he
  split at he
  · rename_i ht
    rw [← Option.some.inj he]
    exact Classical.choose_spec ht
  contradiction

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x)
include m
theorem long_path {f} (hf : f ∈ s.S) : arc (h+2) f ∈ paths E (h+2) :=
  m.arc_path (by omega) le_rfl hf

include sy hg in
theorem inner_eval (hh : 0 < h) {f} (hf : f ∈ s.S) :
    inner E h (arc (h+2) f) = inc (flip 1 f) := by
  have hl : Leg E (2*(h+2)) (forward f) := (m.valid hf).leg (by omega)
  have ht := hl.segment (by omega : 1 < h+1) (by omega)
  rw [Nat.add_sub_cancel,fw f (by omega),fw f (by omega),
    fw f (by omega),fw f (by omega)] at ht
  unfold inc
  rw [pair_succ]
  unfold inner outer avoid localEdge u flip
  rw [arc_nat f (by omega : 0 < h+2)]
  simp only [Prod.fst_swap,Prod.snd_swap,sub_neg_eq_add]
  have he := geo_of_run sy hg ht
  simp only [Nat.cast_one,Nat.cast_add] at he
  rw [show h+2-1=h+1 by omega,Nat.cast_add,Nat.cast_one]
  exact Prod.ext rfl he

include sy hg in
theorem avoids_geo {f} (hf : f ∈ s.S) : avoid E h (arc (h+2) f) ≠ some (u f) := by
  intro he
  obtain ⟨t,ht⟩ := run_of_geo he
  have hpair := (mem_sigma.mp (code_mem sy (m.valid hf))).2
  rw [code_prime,← arc_code] at hpair
  have hr := (mem_options.mp hpair).1
  exact (hg.excludes_first sy ht hr) rfl

theorem pushed {Y : Type} [Fintype Y] (F : Code V → Y) :
    distribution E h (s.law (arc (h+2))) F = s.law (fun f => F (arc (h+2) f)) := by
  funext t
  have ht := s.push (arc (h+2)) (fun i => if F i=t then 1 else 0)
    (fun _ hf => m.long_path hf)
  simp only [mul_ite,mul_one,mul_zero] at ht
  exact ht

include sy hg in
theorem inner_law (hh : 0 < h) :
    distribution E h (s.law (arc (h+2))) (inner E h) = mu s := by
  rw [m.pushed]
  funext t
  unfold mu
  rw [← m.flipLaw sy 1 inc]
  unfold Sample.law
  exact s.congr (fun f hf => by simp only [m.inner_eval sy hg hh hf];split <;> simp_all only)

theorem long_low :
    (∑ i ∈ paths E (h+2) with deg E i.1.1 = 2, s.law (arc (h+2)) i) = low s E := by
  have ht := s.push (arc (h+2)) (fun i => if deg E i.1.1 = 2 then 1 else 0)
    (fun _ hf => m.long_path hf)
  simp only [mul_ite,mul_one,mul_zero] at ht
  rw [sum_filter,ht,low,s.expect vertex (fun x => if deg E x = 2 then 1 else 0)]
  rfl

theorem long_deficit (q : ℝ) :
    (∑ i ∈ paths E (h+2), s.law (arc (h+2)) i *
      (log (s.law (arc (h+2)) i)-log (1/(vol V*(q+1)*q^(h+1))))) = D s q := by
  rw [s.push (arc (h+2)) (fun i => log (s.law (arc (h+2)) i)-log (1/(vol V*(q+1)*q^(h+1))))
    (fun _ hf => m.long_path hf),s.av_sub,s.const,one_div,log_inv]
  unfold D Sample.info
  ring

include sy cross hg hs hd in
theorem exchange (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V ≤ 2*n q h)
    (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (nu s E) (mu s) ≤ 32*D s q + 2*low s E := by
  have hp := vol_pos s
  have hq' : 0 < q := by linarith
  have hc : 0 < 1/(vol V*(q+1)*q^(h+1)) := by positivity
  have hb : edgeMass E*q^(h+1)*(1/(vol V*(q+1)*q^(h+1))) ≤ 1 := by
    rw [one_div,← div_eq_mul_inv,div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have he := law_exchange (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
    (s.law (arc (h+2))) (fun x _ => s.nn _ _) (s.mass _ (fun _ hf => m.long_path hf)) hc hb
    (inner E h) (outer E h) (fun _ _ => rfl)
  rw [m.inner_law sy hg (by omega),m.pushed,m.long_deficit,m.long_low] at he
  exact he

include sy hg in
theorem completion (q : ℝ) :
    S s E < 1 ∧
    log s.N ≤ s.info (arc (h+2)) + 2*(delta s q + log q) + 2*log (1-S s E) := by
  have he := s.avoid edge u (arc (h+2)) (avoid E h) localEdge (fun _ => rfl)
    (fun _ hf => m.avoids_geo sy hg hf)
  have ht : S s E =
      s.av (fun f => ofOption (s.cond edge u (edge f)) (avoid E h (arc (h+2) f))) :=
    s.expect (fun f => outer E h (arc (h+2) f)) (scoreQ s)
  rw [ht]
  refine ⟨he.1,?_⟩
  unfold delta
  linarith only [he.2,m.full_info sy hg]

end Model
end GirthCycles.Bounded.Process
end

/- Reference -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ} {A : Finset V}

def U (V : Type) [Fintype V] (_ : V) := 1/vol V
def base (E : V → V → Prop) (q : ℝ) (x : V) := deg E x/(vol V*(q+1))
def directed (E : V → V → Prop) := univ.filter fun p : V × V => E p.1 p.2
def uniformEdge (E : V → V → Prop) (q : ℝ) (p : V × V) :=
  if E p.1 p.2 then 1/(vol V*(q+1)) else 0
def walk (E : V → V → Prop) (x y : V) := if E x y then 1/deg E x else 0
def K (E : V → V → Prop) := joint (U V) (walk E)

theorem sum_at (E : V → V → Prop) (x : V) (r : ℝ) :
    ∑ y, (if E x y then r else 0) = deg E x * r := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl
theorem dir_size (E : V → V → Prop) : ((directed E).card:ℝ) = edgeMass E := by
  have hc : (∑ _ ∈ directed E, (1:ℝ)) = ((directed E).card:ℝ) := by simp
  rw [← hc,directed,sum_filter,Fintype.sum_prod_type]
  simp only [sum_at,mul_one,edgeMass]
theorem ref_first (E : V → V → Prop) (q : ℝ) (x : V) :
    ∑ y, uniformEdge E q (x,y) = base E q x := by
  unfold uniformEdge base
  rw [sum_at,one_div,← div_eq_mul_inv]
theorem degree_nn (E : V → V → Prop) (x : V) : 0 ≤ deg E x := Nat.cast_nonneg _
theorem at_nn (x y : V) : 0 ≤ walk E x y := by
  unfold walk;split
  · exact div_nonneg zero_le_one (degree_nn _ _)
  · exact le_rfl
theorem at_sum (x : V) : ∑ y, walk E x y ≤ 1 := by
  unfold walk
  rw [sum_at]
  rcases (degree_nn E x).eq_or_lt with he|he
  · simp [←he]
  rw [mul_one_div,div_self he.ne']
theorem active_sum (x : V) (hx : 2 ≤ deg E x) : ∑ y, walk E x y = 1 := by
  unfold walk
  rw [sum_at,mul_one_div,div_self (by linarith : deg E x ≠ 0)]
theorem uniform_joint (E : V → V → Prop) (q : ℝ) :
    uniformEdge E q = joint (base E q) (walk E) := by
  funext ⟨x,y⟩
  unfold uniformEdge joint base walk
  by_cases he : E x y
  · have hx : 0 < deg E x := lt_of_lt_of_le (by norm_num) (deg_edge he)
    rw [if_pos he,if_pos he,div_mul_div_comm,mul_one,mul_comm (vol V*(q+1))]
    exact (mul_div_mul_left (1:ℝ) (vol V*(q+1)) hx.ne').symm.trans (by rw [mul_one])
  simp only [if_neg he,mul_zero]
theorem U_nn (x : V) : 0 ≤ U V x := by unfold U vol; positivity
theorem K_nn (p : V × V) : 0 ≤ K E p := mul_nonneg (U_nn _) (at_nn _ _)
theorem H_vertex (s : Sample (Root V h)) : H2 (s.law vertex) (U V) ≤ a s := by
  have hr := s.H2_bound vertex (fun _ _ => mem_univ _)
    (vol_pos s) (by rw [card_univ];exact le_rfl)
  simp only [mem_univ,if_true] at hr
  exact hr
namespace Model
variable (m : Model s E)
include m
theorem edge_mem {f} (hf : f ∈ s.S) : edge f ∈ directed E :=
  mem_filter.mpr ⟨mem_univ _,m.edge_rel hf⟩
theorem edge_entropy : s.info edge ≤ log (edgeMass E) := by
  rw [← dir_size]
  exact s.by_size edge (fun _ hf => m.edge_mem hf)
theorem edge_pos : 0 < edgeMass E := by
  obtain ⟨f,hf⟩ := s.ne
  rw [← dir_size]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,m.edge_mem hf⟩)
theorem H_edge (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (s.law edge) (uniformEdge E q) ≤ b s q := by
  have hp := vol_pos s
  have hr := s.H2_bound edge (fun _ hf => m.edge_mem hf)
    (by positivity : 0 < vol V*(q+1)) ((dir_size E).le.trans hm)
  simp only [directed,mem_filter,mem_univ,true_and] at hr
  exact hr
theorem b_nn (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) : 0 ≤ b s q :=
  (H2_nonneg _ _).trans (m.H_edge hq hm)
theorem H_base (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (s.law vertex) (base E q) ≤ b s q := by
  have hp := vol_pos s
  have hn (p : V × V) : 0 ≤ uniformEdge E q p := by
    unfold uniformEdge;split <;> positivity
  have ht := (H2_first (s.nn edge) hn).trans (m.H_edge hq hm)
  have he (x : V) : ∑ y, s.law edge (x,y) = s.law vertex x :=
    s.marginal vertex (fun f => f 1) x
  simp only [he,ref_first] at ht
  exact ht
theorem H_K (hq : 0 < q) (hm : edgeMass E ≤ vol V*(q+1)) :
    H2 (s.law edge) (K E) ≤ 6*b s q + 4*a s := by
  have ht := H2_triangle (base E q) (s.law vertex) (U V)
  rw [H2_comm (base E q) (s.law vertex)] at ht
  have hu : H2 (uniformEdge E q) (K E) ≤ H2 (base E q) (U V) := by
    rw [uniform_joint]
    exact (H2_joint_le _ _ (at_nn (E:=E)) at_sum).trans_eq (mul_one _)
  apply (H2_triangle _ (uniformEdge E q) _).trans
  linarith only [ht,hu,H_vertex s,m.H_base hq hm,m.H_edge hq hm]
theorem low_bound (hq : 8 ≤ q) (hm : edgeMass E ≤ vol V*(q+1)) :
    low s E ≤ 8*b s q+2*a s := by
  have hv := vol_pos s
  have hq' : 0 < q := by linarith
  have hs := add_le_add (mul_le_mul_of_nonneg_left (m.H_base hq' hm) (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left (H_vertex s) (by norm_num : (0:ℝ) ≤ 2))
  apply le_trans _ hs
  rw [H2,H2,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : deg E x = 2
  · have h : 4*base E q x ≤ U V x := by unfold base U;rw [hx];field_simp;linarith
    rw [if_pos hx,mul_one]
    exact small_degree (s.nn _ _) (U_nn _) (by unfold base;rw [hx];positivity) h
  rw [if_neg hx,mul_zero]
  positivity
end Model
end GirthCycles.Bounded.Process
end

/- Completion -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ} {A : Finset V}

def others (E : V → V → Prop) (e : V × V) := (nbr E e.1).erase e.2
def fallback (E : V → V → Prop) (e : V × V) (z : V) :=
  if z ∈ others E e then (1:ℝ)/(others E e).card else 0
def Q (s : Sample (Root V h)) (E : V → V → Prop) (e : V × V) :=
  ofOption (if s.law edge e=0 then fallback E e else s.cond edge u e)
def wt (E : V → V → Prop) (t : Triple V) : ℝ :=
  ofOption (fun z => if z ∈ others E t.1 then K E t.1 else 0) t.2
def refTriple (s : Sample (Root V h)) (E : V → V → Prop) := joint (K E) (Q s E)

theorem wt_nn (t : Triple V) : 0 ≤ wt E t := by
  rcases t with ⟨e,_|z⟩
  · exact le_rfl
  simp only [wt,ofOption];split;exact K_nn _;exact le_rfl
theorem fallback_nn (e : V × V) (z) : 0 ≤ fallback E e z := by
  unfold fallback;split <;> positivity
theorem fallback_total (e : V × V) :
    ∑ z, fallback E e z = (others E e).card * ((1:ℝ)/(others E e).card) := by
  unfold fallback
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
theorem others_size {e : V × V} (he : E e.1 e.2) :
    ((others E e).card:ℝ) = deg E e.1 - 1 := erase_one (mem_nbr.mpr he)
theorem Q_nn (s : Sample (Root V h)) (E : V → V → Prop) (e : V × V) (z) :
    0 ≤ Q s E e z := by
  cases z
  · exact le_rfl
  simp only [Q,ofOption];split;exact fallback_nn _ _;exact s.cond_nn _ _ _ _
theorem Q_le (s : Sample (Root V h)) (E : V → V → Prop) (e : V × V) :
    ∑ z, Q s E e z ≤ 1 := by
  rw [Fintype.sum_option]
  simp only [Q,ofOption,zero_add]
  split
  · rw [fallback_total,mul_one_div]
    rcases (Nat.cast_nonneg (α:=ℝ) (others E e).card).eq_or_lt with h|h
    · simp [←h]
    rw [div_self h.ne']
  exact s.cond_sum _ _ _
theorem Q_active (s : Sample (Root V h)) {e : V × V}
    (he : E e.1 e.2) (hd : 2 ≤ deg E e.1) : ∑ z, Q s E e z = 1 := by
  rw [Fintype.sum_option]
  simp only [Q,ofOption,zero_add]
  split
  · rw [fallback_total,mul_one_div,others_size he,div_self (by linarith : deg E e.1 - 1 ≠ 0)]
  · rename_i hn
    exact s.cond_one _ _ ((s.nn _ _).lt_of_ne (Ne.symm hn))

theorem mu_form (s : Sample (Root V h)) (E : V → V → Prop) :
    mu s = joint (s.law edge) (Q s E) := by
  funext ⟨e,z⟩
  cases z with
  | none =>
    have h0 : mu s (e,none) = 0 := by
      apply Eq.trans _ (s.const 0)
      exact s.congr (fun i _ => if_neg (by simp [inc]))
    rw [h0];simp [joint,Q,ofOption]
  | some z =>
    have h0 : mu s (e,some z) = s.law (duo edge u) (e,z) := by
      apply s.congr
      intro i _
      simp [inc,duo]
    rw [h0,← s.cond_mul]
    simp only [joint,Q,ofOption]
    split
    · rename_i hz;simp [hz]
    · rfl

theorem H_mu_le (s : Sample (Root V h)) (E : V → V → Prop) :
    H2 (mu s) (refTriple s E) ≤ H2 (s.law edge) (K E) := by
  rw [mu_form s E]
  exact (H2_joint_le _ _ (Q_nn s E) (Q_le s E)).trans_eq (mul_one _)

theorem K_zero {e : V × V} (he : ¬ E e.1 e.2) : K E e = 0 := by
  simp [K,joint,walk,he]
theorem K_active {x : V} (hd : 2 ≤ deg E x) :
    ∑ y, K E (x,y) = U V x := by
  simp only [K,joint]
  rw [← mul_sum,active_sum _ hd,mul_one]
theorem K_sum (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x) :
    ∑ e, K E e = A.card / vol V := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x ∈ A, U V x := by
      have he : ∑ x ∈ A, ∑ y, K E (x,y) = ∑ x, ∑ y, K E (x,y) := by
        apply sum_subset (subset_univ _)
        intro x _ hx
        exact sum_eq_zero fun y _ => K_zero (fun h => hx (hs h))
      rw [← he]
      exact sum_congr rfl fun x hx => K_active (hd x hx)
    _ = _ := by unfold U;rw [sum_const,nsmul_eq_mul,mul_one_div]
theorem ref_total (s : Sample (Root V h))
    (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x) :
    ∑ t, refTriple s E t = A.card / vol V := by
  rw [← K_sum hs hd,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  simp only [refTriple,joint]
  rw [← mul_sum]
  by_cases he : E e.1 e.2
  · rw [Q_active s he (hd _ (hs he)),mul_one]
  rw [K_zero he,zero_mul]
theorem wt_edge (e : V × V) :
    ∑ z, wt E (e,z) = K E e * (deg E e.1-1) := by
  rw [Fintype.sum_option]
  simp only [wt,ofOption,zero_add]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  by_cases he : E e.1 e.2
  · rw [others_size he,mul_comm]
  rw [K_zero he,mul_zero,zero_mul]

theorem wt_sum (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x) :
    ∑ t, wt E t = (edgeMass E-A.card)/vol V := by
  have he : ∑ e : V × V, K E e * deg E e.1 = edgeMass E/vol V := by
    rw [Fintype.sum_prod_type,edgeMass]
    simp only [← sum_mul]
    rw [← show ∑ x ∈ A, deg E x = ∑ x, deg E x by
      simpa using support_sum hs (fun _ => 1)]
    have hx : ∑ x ∈ A, (∑ y, K E (x,y)) * deg E x =
        ∑ x, (∑ y, K E (x,y)) * deg E x := by
      apply sum_subset (subset_univ _)
      intro x _ hn
      rw [sum_eq_zero (fun y _ => K_zero (e:=(x,y)) (fun h => hn (hs h))),zero_mul]
    rw [← hx,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun x hx => by rw [K_active (hd _ hx),U,one_div,mul_comm]
  rw [Fintype.sum_prod_type]
  simp only [wt_edge,mul_sub,mul_one,sum_sub_distrib,he,K_sum hs hd,sub_div]
end GirthCycles.Bounded.Process
end

/- Budget -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}

theorem spent (s : Sample (Root V h)) (E : V → V → Prop) :
    ∑ t, nu s E t * Q s E t.1 t.2 = S s E := by
  unfold S
  apply sum_congr rfl
  intro t _
  rcases (s.nn (fun f => outer E h (arc (h+2) f)) t).eq_or_lt with he|he
  · change 0 = nu s E t at he
    simp only [← he,zero_mul]
  obtain ⟨f,hf,rfl⟩ := s.support he
  simp only [Q,scoreQ]
  split
  · rename_i hn;exact ((s.seen edge hf).ne' hn).elim
  · rfl

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x)
include m
include sy in
theorem other_zero {e : V × V} {z : V} (hno : z ∉ others E e) :
    s.cond edge u e z = 0 := by
  by_contra hn
  obtain ⟨f,hf,rfl,rfl⟩ := s.cond_support ((s.cond_nn edge u e z).lt_of_ne (Ne.symm hn))
  exact hno (mem_erase.mpr ⟨m.distinct_rel hf,mem_nbr.mpr (m.incoming_rel sy hf)⟩)

include sy in
theorem factor :
    (fun t : Triple V => wt E t * Q s E t.1 t.2) = refTriple s E := by
  funext ⟨e,z⟩
  cases z with
  | none => simp [refTriple,joint,wt,Q,ofOption]
  | some z =>
    simp only [refTriple,joint,wt,Q,ofOption]
    by_cases hz : z ∈ others E e
    · rw [if_pos hz]
    rw [if_neg hz,zero_mul]
    split
    · simp [fallback,hz]
    · rw [m.other_zero sy hz,mul_zero]

include hs in
theorem supported : 1-a s ≤ (A.card:ℝ)/vol V := by
  have he (f) (hf : f ∈ s.S) : vertex f ∈ A := hs (m.edge_rel hf)
  obtain ⟨f,hf⟩ := s.ne
  have hp : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,he f hf⟩)
  have hv := vol_pos s
  have ht := log_tangent hp hv
  rw [sub_div,div_self hv.ne'] at ht
  unfold a
  linarith only [ht,s.by_size _ he]

include sy hs hd in
theorem global_overlap (hq : 0 < q) (hm : edgeMass E ≤ A.card*(q+1)) :
    1-a s-H2 (nu s E) (refTriple s E) ≤ q*S s E := by
  have hv := vol_pos s
  have ha : (A.card:ℝ) ≤ vol V := Nat.cast_le.mpr (card_le_univ A)
  have hb : ∑ t, wt E t ≤ q := by
    rw [wt_sum hs hd,div_le_iff₀ hv]
    linarith only [hm,mul_le_mul_of_nonneg_right ha hq.le]
  have ht := overlap_global (wt E) (nu s E) (fun t => Q s E t.1 t.2)
    wt_nn (s.prob _) (fun t => Q_nn _ _ _ _) hq hb
  rw [m.factor sy,ref_total s hs hd,spent] at ht
  exact le_trans (sub_le_sub (m.supported hs) le_rfl) ht

include sy cross hg hs hd in
theorem cost (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V ≤ 2*n q h)
    (hm : edgeMass E ≤ vol V*(q+1)) :
    1 - 64*D s q - 44*b s q - 17*a s ≤ q*S s E := by
  have hq' : 0 < q := by linarith
  have hma : edgeMass E ≤ A.card*(q+1) := by
    rcases le_total (edgeMass E) (A.card*(q+1)) with hl|hl
    · exact hl
    exact (core_saturation (E:=E) (side:=side) sy cross hg hs hd hq ho hh hv hl).1.le
  have hk := (H_mu_le s E).trans (m.H_K hq' hm)
  have he := m.exchange sy cross hg hs hd ho hh hq hv hm
  have hl := m.low_bound hq hm
  have ht := H2_triangle (nu s E) (mu s) (refTriple s E)
  have hu := m.global_overlap sy hs hd hq' hma
  linarith only [hk,he,hl,ht,hu]

include sy cross hg hs hd in
theorem entropy (ho : Odd h) (hh : h=3 ∨ h=5) (hq : 2000 ≤ q) (hv : vol V = 2*n q h) :
    log s.N ≤ log (target q h) - b s q/2 := by
  have hq' : 8 ≤ q := by linarith
  have hp : 0 < q := by linarith
  have hv' := vol_pos s
  have hm := (moore_high (E:=E) (side:=side) sy cross hg hq' ho (by omega) hv.le).1
  have hb := m.b_nn hp hm
  have ha := a_nn s
  obtain ⟨hT,hD⟩ := m.key_bounds sy hg cross hh hq' hv hb
  obtain ⟨hs',hn⟩ := m.completion sy hg q
  have hcost := m.cost sy cross hg hs hd ho (by omega) hq' hv.le hm
  have hbudget : 1-315*T s q ≤ q*S s E := by linarith only [hcost,hD,hT,ha,hb]
  have hnum : log s.N ≤ log (target q h) - T s q +
      2*(log (1-S s E)-log (1-1/q)) := by
    have h1 : 0 < q-1 := by linarith
    have he : 1-1/q=(q-1)/q := by rw [sub_div,div_self hp.ne']
    rw [target,← hv,log_mul (by positivity) (by positivity),log_pow,
      he,log_div h1.ne' hp.ne',T,D]
    norm_num
    linarith only [hn]
  exact entropy_close ha hb hT hbudget hs' hnum hq

end Model
end GirthCycles.Bounded.Process
end

/- Resolve -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
open Process
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {side : V → Bool} {q : ℝ} {A : Finset V}

theorem Process.Model.count_bound {s : Sample (Root V h)} (m : Model s E)
    (hq : 8 ≤ q) (hv : vol V = 2*n q h)
    (hn : log s.N ≤ log (target q h) - b s q/2) :
    s.N ≤ target q h * √(ratio E q h) := by
  have hp : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have hv' := n_pos hp.le h
  have ht : 0 < target q h := by unfold target;positivity
  have he := m.edge_pos
  have hr : 0 < ratio E q h := by unfold ratio;positivity
  apply (log_le_log_iff s.pos (mul_pos ht (sqrt_pos.mpr hr))).mp
  rw [log_mul ht.ne' (sqrt_pos.mpr hr).ne',log_sqrt hr.le,ratio,log_div he.ne' (by positivity)]
  rw [b,hv] at hn
  linarith only [hn,m.edge_entropy]

def CycleBudget (h : ℕ) (q : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {A : Finset V}
    {s : Sample (Root V h)}, Model s E →
    (∀ {x y}, E x y → E y x) → (∀ {x y}, E x y → side x ≠ side y) →
    HighGirth E h → (∀ ⦃x y⦄, E x y → x ∈ A) → (∀ x ∈ A, 2 ≤ deg E x) →
    vol V = 2*n q h → log s.N ≤ log (target q h) - b s q/2

theorem from_budget (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (g : GirthAtLeast E (2*h+2))
    (hbudget : CycleBudget h q) :
    tourMass E h ≤ target q h * √(ratio E q h) ∧ √(ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cross g
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hp : 0 < q-1 := by linarith
  have hn := n_pos hq0.le h
  have ht : 0 < target q h := by unfold target;positivity
  have hu : tourMass E h ≤ target q h * √(ratio E q h) := by
    let G := induced E (active E h)
    have sub : ∀ ⦃x y⦄, G x y → E x y := fun _ _ he => he.1
    have sy' : ∀ {u v}, G u v → G v u := fun he => ⟨sy he.1,he.2.2,he.2.1⟩
    have cr' : ∀ {u v}, G u v → side u ≠ side v := fun he => cross he.1
    have hs : ∀ ⦃u v⦄, G u v → u ∈ active E h := fun _ _ he => he.2.1
    have hg' : HighGirth G h := hg.subgraph (fun he => he.1)
    by_cases hne : (tours E (by omega : 0 < 2*(h+2))).Nonempty
    · let s : Sample (Root V h) := ⟨_,hne⟩
      have m : Model s G := (active_tours E h).symm
      have hw := hbudget (V:=V) (E:=G) (side:=side) (A:=active E h) (s:=s)
        m sy' cr' hg' hs (active_min sy) hv
      have he : edgeMass G ≤ edgeMass E := sum_le_sum (fun x _ => deg_le sub x)
      apply (m.count_bound hq hv hw).trans
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_right he
        (by positivity : 0 ≤ 2*n q h*(q+1)))) ht.le
    rw [tourMass,not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨he,hreg⟩ := moore_high (E:=E) (side:=side) sy cross hg hq ho hh hv.le
  rw [hv] at he hreg
  have hv' : 0 < 2*n q h*(q+1) := by positivity
  have hr : √(ratio E q h) ≤ 1 := sqrt_le_one.mpr ((div_le_one hv').mpr he)
  refine ⟨hu,hr,?_,?_⟩
  · intro htop
    rw [htop] at hu
    have hr' : 1 ≤ √(ratio E q h) :=
      (mul_le_mul_iff_right₀ ht).mp (by simpa only [mul_one] using hu)
    have hr0 : 0 ≤ ratio E q h := div_nonneg (sum_nonneg fun x _ => degree_nn E x) hv'.le
    have heq := sq_sqrt hr0
    rw [le_antisymm hr hr',one_pow,ratio] at heq
    exact polygon_of_regular (E:=E) (side:=side) sy cross ho hh hq1 hv g
      (hreg.mp ((div_eq_one_iff_eq hv'.ne').mp heq.symm))
  · intro hpoly
    exact regular_count (E:=E) (side:=side) sy cross ho hh hq1 hv g hpoly.1

/-- Both parameters in Conjecture 5 of De Winter, Lazebnik and Verstraëte.
The factor on the left of the unlabelled count is 2L. -/
theorem conjecture_five (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (hh : h=3 ∨ h=5) (hq : 2000 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2*n q h) (g : GirthAtLeast E (2*h+2)) :
    tourMass E h ≤ target q h * √(ratio E q h) ∧ √(ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  have ho : Odd h := hh.elim (fun he => ⟨1,by omega⟩) (fun he => ⟨2,by omega⟩)
  apply from_budget (E:=E) (side:=side) sy cross ho (by omega) (by linarith) hv g
  intro V _ E' side' A s m sy' cr' hg hs hd hv'
  exact m.entropy sy' cr' hg hs hd ho hh hq hv'

end GirthCycles.Bounded
end
