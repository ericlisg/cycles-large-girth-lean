import FullGirth

/-! Stationary edge extension for odd paths. -/
noncomputable section
open Real Finset
open scoped Classical Fin.CommRing
namespace GirthCycles.Bounded.Process
variable {V : Type} [Fintype V] {h i k : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {side : V → Bool} {q : ℝ}

/-- Weight at an edge x → y, with k further steps to a terminal vertex. -/
def potential (s : Sample (Root V h)) (E : V → V → Prop) : ℕ → V → V → ℝ :=
  Nat.rec (motive := fun _ => V → V → ℝ) (fun _ y => s.law vertex y)
    (fun _ F x y => ∑ z ∈ (nbr E y).erase x, F y z)

theorem potential_succ (s : Sample (Root V h)) (E : V → V → Prop) (k : ℕ) (x y : V) :
    potential s E (k+1) x y = ∑ z ∈ (nbr E y).erase x, potential s E k y z := rfl

theorem potential_nn (s : Sample (Root V h)) (E : V → V → Prop) (k : ℕ) (x y : V) :
    0 ≤ potential s E k x y := by
  induction k generalizing x y with
  | zero => exact s.nn _ _
  | succ k ih =>
    rw [potential_succ]
    exact sum_nonneg fun z _ => ih y z

theorem potential_sum (s : Sample (Root V h)) (sy : ∀ {x y}, E x y → E y x)
    (hg : HighGirth E h) (hi : 0 < i) (hk : i+k ≤ h) :
    (∑ a ∈ paths E i, 2*s.law vertex a.1.1 * potential s E k a.2.2 a.1.2) =
    R s E (i+k) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero]
    refine sum_bij (fun a _ => a.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨x,y⟩,r,t⟩ ha
      exact mem_ends.mpr ⟨_,_,mem_paths.mp ha⟩
    · rintro ⟨⟨x,y⟩,r,t⟩ ha ⟨⟨x',y'⟩,r',t'⟩ hb he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have p := mem_paths.mp ha
      have w := mem_paths.mp hb
      rw [hg.first_eq sy p w (by omega),hg.last_eq sy p w (by omega)]
    · rintro ⟨x,y⟩ ha
      obtain ⟨r,t,p⟩ := mem_ends.mp ha
      exact ⟨((x,y),(r,t)),mem_paths.mpr p,rfl⟩
  | succ k ih =>
    rw [show i+k.succ=i+1+k by omega,← ih (by omega : 0 < i+1) (by omega)]
    have he (a : Code V) :
        2*s.law vertex a.1.1 * potential s E (k+1) a.2.2 a.1.2 =
        ∑ z ∈ ext E a, 2*s.law vertex a.1.1 * potential s E k a.1.2 z := by
      rw [potential_succ,mul_sum]; rfl
    simp only [he]
    rw [sum_sigma' (paths E i) (ext E)
      (fun a z => 2*s.law vertex a.1.1 * potential s E k a.1.2 z)]
    refine sum_bij (fun b _ => ((b.1.1.1,b.2),(b.1.2.1,b.1.1.2))) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨⟨x,y⟩,r,t⟩,z⟩ hb
      obtain ⟨ha,hz⟩ := mem_sigma.mp hb
      obtain ⟨hn,he⟩ := mem_erase.mp hz
      exact mem_paths.mpr ((mem_paths.mp ha).append (mem_nbr.mp he) hn.symm)
    · rintro ⟨⟨⟨x,y⟩,r,t⟩,z⟩ ha ⟨⟨⟨x',y'⟩,r',t'⟩,z'⟩ hb he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := Prod.mk.inj he |>.imp Prod.mk.inj Prod.mk.inj
      have p := mem_paths.mp (mem_sigma.mp ha).1
      have w := mem_paths.mp (mem_sigma.mp hb).1
      have ht := hg.last_eq sy p w (by omega)
      subst t'
      rfl
    · rintro ⟨⟨x,z⟩,r,y⟩ hp
      have p := mem_paths.mp hp
      obtain ⟨t,w,hz⟩ := (p.reverse sy).tail hi
      exact ⟨⟨((x,y),(r,t)),z⟩,mem_sigma.mpr
        ⟨mem_paths.mpr (w.reverse sy),mem_erase.mpr ⟨hz,mem_nbr.mpr p.finish⟩⟩,rfl⟩

theorem potential_edges (s : Sample (Root V h)) (sy : ∀ {x y}, E x y → E y x)
    (hg : HighGirth E h) (hk : k+1 ≤ h) :
    (∑ x, ∑ y ∈ nbr E x, 2*s.law vertex x * potential s E k x y) =
    R s E (k+1) := by
  rw [show k+1=1+k by omega,← potential_sum s sy hg (by decide : 0 < 1) (by omega)]
  rw [sum_sigma' _ _ (fun x y => 2*s.law vertex x * potential s E k x y)]
  refine sum_bij (fun p _ => ((p.1,p.2),(p.2,p.1))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_paths.mpr (.one (mem_nbr.mp (mem_sigma.mp hp).2))
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp at he
    obtain ⟨⟨rfl,rfl⟩,_⟩ := he
    rfl
  · rintro ⟨⟨x,y⟩,r,t⟩ hp
    have p := mem_paths.mp hp
    obtain ⟨rfl,rfl⟩ := p.length_one
    exact ⟨⟨_,_⟩,mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr p.start⟩,rfl⟩

namespace Model
variable (m : Model s E) (sy : ∀ {x y}, E x y → E y x) (hg : HighGirth E h)
  (cross : ∀ {x y}, E x y → side x ≠ side y)
include m sy

theorem potential_pos (k : ℕ) {f} (hf : f ∈ s.S) :
    0 < potential s E k (f 1) (f 0) := by
  induction k generalizing f with
  | zero => exact s.seen vertex hf
  | succ k ih =>
    have ht := ih (m.member (tr_valid (m.valid hf) (-1)))
    simp only [tr,neg_add_cancel,add_zero] at ht
    rw [potential_succ]
    exact sum_pos' (fun z _ => potential_nn s E k _ z)
      ⟨_,mem_erase.mpr ⟨m.distinct_rel hf,mem_nbr.mpr (m.incoming_rel sy hf)⟩,ht⟩

/-- Normalize the next step by the total weight of all continuations.
Only edges seen by the cycle law require positive denominators. -/
theorem potential_growth (k : ℕ) :
    s.info (duo edge u) - s.info edge +
      s.av (fun f => log (potential s E k (f 1) (f 0))) ≤
    s.av (fun f => log (potential s E (k+1) (f 1) (f 0))) := by
  let r := fun p : V × V => fun z : V =>
    (if z ∈ (nbr E p.1).erase p.2 then potential s E k p.1 z else 0) /
      potential s E (k+1) p.2 p.1
  have hr (p : V × V) (z : V) : 0 ≤ r p z := by
    apply div_nonneg _ (potential_nn _ _ _ _ _)
    split
    · exact potential_nn _ _ _ _ _
    · exact le_rfl
  have he (f) (hf : f ∈ s.S) :
      r (edge f) (u f) = potential s E k (f 0) (u f) / potential s E (k+1) (f 1) (f 0) := by
    unfold r edge
    rw [if_pos (mem_erase.mpr ⟨m.distinct_rel hf,mem_nbr.mpr (m.incoming_rel sy hf)⟩)]
  have ht (f) (hf : f ∈ s.S) : 0 < potential s E k (f 0) (u f) := by
    simpa only [u,tr,neg_add_cancel,add_zero] using
      m.potential_pos sy k (m.member (tr_valid (m.valid hf) (-1)))
  have hp (f) (hf : f ∈ s.S) : 0 < r (edge f) (u f) := by
    rw [he f hf]
    exact div_pos (ht f hf) (m.potential_pos sy _ hf)
  have hu (f) (hf : f ∈ s.S) : ∑ z, r (edge f) z ≤ 1 := by
    unfold r edge
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,← sum_filter,filter_mem_eq_inter,univ_inter]
    change potential s E (k+1) (f 1) (f 0) / potential s E (k+1) (f 1) (f 0) ≤ 1
    rw [div_self (m.potential_pos sy _ hf).ne']
  obtain ⟨_,hi⟩ := s.extend edge u r (fun _ => 1) hr hp hu
  have hl (f) (hf : f ∈ s.S) : log (r (edge f) (u f)) =
      log (potential s E k (f 0) (u f)) - log (potential s E (k+1) (f 1) (f 0)) := by
    rw [he f hf,log_div (ht f hf).ne' (m.potential_pos sy _ hf).ne']
  have hs : s.av (fun f => log (potential s E k (f 0) (u f))) =
      s.av (fun f => log (potential s E k (f 1) (f 0))) := by
    simpa only [u,tr,neg_add_cancel,add_zero] using
      m.translate (-1) (fun f => log (potential s E k (f 1) (f 0)))
  rw [s.const,log_one,s.congr hl,s.av_sub,hs] at hi
  linarith only [hi]

theorem potential_entropy (k : ℕ) :
    k*(s.info (duo edge u) - s.info edge) - s.info vertex ≤
      s.av (fun f => log (potential s E k (f 1) (f 0))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_sub,Sample.info,neg_neg]
    exact le_rfl
  | succ k ih =>
    rw [Nat.cast_succ]
    linarith only [ih,m.potential_growth sy k]

include hg in
theorem markov_log (hk : k+1 ≤ h) :
    0 < R s E (k+1) ∧ s.info edge + k*(s.info (duo edge u) - s.info edge) ≤
      log (R s E (k+1)) - log 2 + 2*s.info vertex := by
  let r := fun p : V × V => if E p.2 p.1 then
    2*s.law vertex p.2 * potential s E k p.2 p.1 else 0
  have hn (p) : 0 ≤ r p := by
    unfold r; split
    · exact mul_nonneg (mul_nonneg (by norm_num) (s.nn _ _)) (potential_nn _ _ _ _ _)
    · exact le_rfl
  have he (f) (hf : f ∈ s.S) : r (edge f) =
      2*s.law vertex (f 1) * potential s E k (f 1) (f 0) := if_pos (sy (m.edge_rel hf))
  have hp (f) (hf : f ∈ s.S) : 0 < s.law vertex (f 1) := by
    simpa only [vertex,tr,add_zero] using s.seen vertex (m.member (tr_valid (m.valid hf) 1))
  obtain ⟨hr,hi⟩ := s.code edge r hn (fun f hf => by
    rw [he f hf]
    exact mul_pos (mul_pos (by norm_num) (hp f hf)) (m.potential_pos sy k hf))
  have hsum : ∑ p, r p = R s E (k+1) := by
    rw [← potential_edges s sy hg hk,Fintype.sum_prod_type,sum_comm]
    simp only [r,nbr,sum_filter]
  rw [hsum] at hr hi
  have hl (f) (hf : f ∈ s.S) : log (r (edge f)) =
      log 2 + log (s.law vertex (f 1)) + log (potential s E k (f 1) (f 0)) := by
    rw [he f hf,log_mul (mul_pos (by norm_num) (hp f hf)).ne' (m.potential_pos sy k hf).ne',
      log_mul (by norm_num) (hp f hf).ne']
  have hs : s.av (fun f => log (s.law vertex (f 1))) = -s.info vertex := by
    simpa only [Sample.info,neg_neg,vertex,tr,add_zero] using
      m.translate 1 (fun f => log (s.law vertex (vertex f)))
  rw [s.congr hl,s.av_add,s.av_add,s.const,hs] at hi
  exact ⟨hr,by linarith only [hi,m.potential_entropy sy k]⟩

include hg in
theorem markov_linear (hk : k+1 ≤ h) (hq : 0 < q) :
    (q+1)*q^k * (1 + 2*a s - b s q - ((h-1:ℕ):ℝ)*max (-delta s q) 0) ≤
      (vol V/2)*R s E (k+1) := by
  have hv := vol_pos s
  obtain ⟨hr,hi⟩ := m.markov_log sy hg hk
  let w := 2*((q+1)*q^k)/vol V
  have hw : 0 < w := by unfold w;positivity
  have hm : (k:ℝ)*(-delta s q) ≤ ((h-1:ℕ):ℝ)*max (-delta s q) 0 := by
    have hkh : (k:ℝ) ≤ ((h-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ h-1 by omega)
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right hkh (le_max_right _ _))
  have he : 1 + 2*a s - b s q - ((h-1:ℕ):ℝ)*max (-delta s q) 0 ≤
      1+(R s E (k+1)-w)/w := by
    have ht := log_tangent hr hw
    have hw' : log w = log 2 + (log (q+1) + k * log q) - log (vol V) := by
      unfold w
      rw [log_div (by positivity) hv.ne',log_mul (by norm_num) (by positivity),
          log_mul (by positivity) (by positivity),log_pow]
    rw [hw'] at ht
    unfold a b
    rw [log_mul hv.ne' (by positivity)]
    unfold delta at hm ⊢
    linarith only [hi,ht,hm]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (q+1)*q^k)).trans_eq ?_
  unfold w
  field_simp
  ring

include hg in
theorem markov_accumulate (ho : Odd i) (hi : i ≤ h) (hq : 0 < q) :
    n q i * (1 + 2*a s - b s q - ((h-1:ℕ):ℝ)*max (-delta s q) 0) ≤
      vol V/2 * Rall s E i := by
  obtain ⟨t,rfl⟩ := ho
  induction t with
  | zero =>
    have he : n q (2*0+1) = q+1 := by simp [n,Finset.sum_range_succ,add_comm]
    rw [he,show 2*0+1=1 by decide,Rall_one]
    simpa only [pow_zero,mul_one] using m.markov_linear sy hg (k:=0) hi hq
  | succ t ih =>
    let j := 2*t+1
    have he : 2*(t+1)+1 = j+2 := by unfold j;omega
    rw [he] at hi ⊢
    have hj : Odd j := ⟨t,rfl⟩
    specialize ih (by unfold j at hi;omega)
    rw [n_step,Rall_step s sy hg hj hi,add_mul,mul_add]
    exact add_le_add ih (m.markov_linear sy hg (k:=j+1) hi hq)

include hg cross in
theorem markov_bound (ho : Odd h) (hq : 0 < q) (hv : vol V = 2*n q h) :
    2*a s ≤ b s q + ((h-1:ℕ):ℝ)*max (-delta s q) 0 := by
  have hn := n_pos hq.le h
  have hs := m.short_budget cross h
  have ht := m.markov_accumulate sy hg ho le_rfl hq
  rw [show vol V/2 = n q h by linarith only [hv]] at ht
  have hu := (mul_le_mul_iff_right₀ hn).mp ht
  linarith only [hu,hs]

end Model
end GirthCycles.Bounded.Process
end
