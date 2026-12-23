import ModelCount
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-! Removing a vertex of degree at most two either lowers the total
weight or identifies two vertices. At total weight at most 28, only the identified
patterns can contribute to the Fano coefficient. -/
noncomputable section
open Finset
open scoped Classical
namespace Six
variable {I X Y : Type} [Fintype I] [DecidableEq I] {s : Finset I} {a : I}
  {R : I → I → Prop} {d : I → Bool} {w : I → ℕ} {k : ℕ}

def Formula (s : Finset I) (R : I → I → Prop) (d : I → Bool) (k : ℕ) : Prop :=
  ∃ A : Polynomial ℤ, ∀ {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool}
    {q : ℕ}, Plane E c q → ∀ o, ((copies s R d E c o).card : ℤ) =
    A.eval (q : ℤ) + (-1 : ℤ)^s.card * k * fanoCount E c

def Coefficient (s : Finset I) (R : I → I → Prop) (d : I → Bool) (w : I → ℕ)
    (k : ℕ) : Prop :=
  Formula s R d k ∧ ((∑ i ∈ s, w i) < 28 → k = 0) ∧
  ∀ {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
    Plane E c q → Rich s R d E c → 0 < k

theorem empty_count [Fintype X] (E : X → X → Prop) (c : X → Bool) (o : X) :
    (copies (∅ : Finset I) R d E c o).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨fun _ => o,?_⟩
  ext f
  rw [mem_copies,mem_singleton]
  exact ⟨fun h => funext (fun i => h.outside i (notMem_empty i)),
    fun e => e.symm ▸ ⟨⟨by simp,by simp⟩,by simp,fun _ _ => rfl⟩⟩

theorem core_coefficient (pat : Pattern s R d) (hw : Budget s R w)
    (h : Core R s) (hs : (∑ i ∈ s, w i) ≤ 28) : ∃ k, Coefficient s R d w k := by
  have lb := hw.core h.2
  have ub : s.card ≤ 14 := by omega
  by_cases thin : SmallCore.Thin (incidence s R d)
  · obtain ⟨eq,g,m⟩ := model_of_core pat h ub thin
    refine ⟨1,?_,by omega,fun _ _ => by decide⟩
    refine ⟨0,?_⟩
    intro X _ E c q _ o
    rw [m.count,eq]
    norm_num
  · have zero {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ}
        (p : Plane E c q) (o : X) : (copies s R d E c o).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      have u := mem_copies.mp hf
      exact thin (u.toFits.thin u.unique p)
    refine ⟨0,?_,fun _ => rfl,?_⟩
    · refine ⟨0,?_⟩
      intro X _ E c q p o
      simp [zero p o]
    · intro X _ E c q p r
      obtain ⟨f,hf,hc⟩ := r
      have lb' := p.core_min (hc.mono hf.sub)
      have inj := card_image_iff.mp (le_antisymm card_image_le (ub.trans lb'))
      exact (thin (hf.thin inj p)).elim

theorem Formula.step (pat : Pattern (insert a s) R d) (ha : a ∉ s)
    (small : (adj s R a).card ≤ 2) (del : Formula s R d 0)
    (u : I → ℕ) (children : ∀ b ∈ mates s d a, Formula s (merge R a b) d (u b)) :
    Formula (insert a s) R d (∑ b ∈ mates s d a, u b) := by
  obtain ⟨A,del⟩ := del
  unfold Formula at children
  choose! B hB using children
  let n := (adj s R a).card
  let D : Polynomial ℤ := if n = 0 then Polynomial.X^2+Polynomial.X+1
    else if n = 1 then Polynomial.X+1 else 1
  refine ⟨A * D - ∑ b ∈ mates s d a, B b,?_⟩
  intro X _ E c q p o
  have value : D.eval (q : ℤ) = (supply q (adj s R a).card : ℤ) := by
    unfold D supply
    change _ = ((if n = 0 then q^2+q+1 else if n = 1 then q+1 else 1 : ℕ) : ℤ)
    split_ifs <;> simp
  have eq := del p o
  simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at eq
  have ex := congrArg (Nat.cast : ℕ → ℤ) (extension_identity p pat ha small o)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,eq] at ex
  have sums := sum_congr (s₁:=mates s d a) rfl (fun b hb => hB b hb p o)
  rw [sum_add_distrib,←sum_mul,←mul_sum] at sums
  rw [Polynomial.eval_sub,Polynomial.eval_mul,value,Polynomial.eval_finsetSum,
    card_insert_of_notMem ha,pow_succ,mul_neg_one,neg_mul,neg_mul,Nat.cast_sum]
  omega

theorem pattern_coefficient (pat : Pattern s R d) (hw : Budget s R w)
    (hs : (∑ i ∈ s, w i) ≤ 28) : ∃ k, Coefficient s R d w k := by
  induction s using Finset.strongInductionOn generalizing R w with
  | _ s ih =>
    rcases eq_empty_or_nonempty s with rfl | ne
    · refine ⟨0,?_,fun _ => rfl,?_⟩
      · refine ⟨1,?_⟩
        intro X _ E c q _ o
        simp [empty_count]
      · rintro X _ E c q _ ⟨f,_,hn,_⟩
        simp at hn
    by_cases low : ∃ a ∈ s, (adj s R a).card ≤ 2
    · obtain ⟨a,ha,small⟩ := low
      let t := s.erase a
      have ht : t ⊂ s := erase_ssubset ha
      have hne : a ∉ t := notMem_erase _ _
      have event : s = insert a t := (insert_erase ha).symm
      have bound : (adj t R a).card ≤ 2 :=
        le_trans (card_le_card (adj_sub t a R a)) (event ▸ small)
      rw [event] at pat hw hs ⊢
      have lt : (∑ i ∈ t, w i) < 28 := by
        have := hw.pos a (mem_insert_self ..)
        rw [sum_insert hne] at hs
        omega
      obtain ⟨k,dk,hk,_⟩ := ih t ht pat.restrict hw.restrict lt.le
      have z := hk lt
      subst k
      have child (b) (hb : b ∈ mates t d a) :
          ∃ n, Coefficient t (merge R a b) d (addAt w a b) n := by
        obtain ⟨m,e⟩ := mem_filter.mp hb
        exact ih t ht (pat.fold e) (hw.fold hne pat e) (by rw [sum_addAt w hne m];exact hs)
      choose! u hu using child
      refine ⟨_,Formula.step pat hne bound dk u (fun b hb => (hu b hb).1),?_,?_⟩
      · intro lighter
        apply sum_eq_zero
        intro b hb
        apply (hu b hb).2.1
        rw [sum_addAt w hne (mem_filter.mp hb).1]
        exact lighter
      · intro X _ E c q p r
        obtain ⟨b,hb,hr⟩ := Rich.child pat bound r
        exact lt_of_lt_of_le ((hu b hb).2.2 p hr)
          (single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) hb)
    · apply core_coefficient pat hw _ hs
      refine ⟨ne,fun i hi => ?_⟩
      have hn : ¬ (adj s R i).card ≤ 2 := fun h => low ⟨i,hi,h⟩
      omega

end Six
