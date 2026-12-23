import PlaneDefs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.IntegralDomain

/-! A tower of odd fields of order 9^(3^t).  We construct the tower by
iterating the same elementary degree-three extension used in the proof.
The explicit construction avoids requiring any classification of planes. -/
noncomputable section
open Polynomial
open scoped Classical
namespace Six

private theorem z3dom : IsDomain (ZMod 3) := by
  let _ : NoZeroDivisors (ZMod 3) := ⟨by decide⟩
  exact NoZeroDivisors.to_isDomain _

private theorem rootless {F : Type} [Field F] (p : F[X])
    (hp : p.Monic) (hpos : 0 < p.natDegree) (hdeg : p.natDegree ≤ 3)
    (hn : ∀ x : F, p.eval x ≠ 0) : Irreducible p := by
  refine (hp.irreducible_iff_natDegree).mpr ⟨?_, ?_⟩
  · rintro rfl
    simp at hpos
  intro f g hf hg e
  have hd : p.natDegree = f.natDegree+g.natDegree := by
    rw [← e,natDegree_mul hf.ne_zero hg.ne_zero]
  by_contra! he
  have hcase : f.natDegree=1 ∨ g.natDegree=1 := by omega
  rcases hcase with h|h
  · have h' := hf.eq_X_add_C h
    apply hn (-f.coeff 0)
    rw [←e,eval_mul,show f.eval (-f.coeff 0) = 0 by
      simpa using congrArg (eval (-f.coeff 0)) h']
    simp
  · have h' := hg.eq_X_add_C h
    apply hn (-g.coeff 0)
    rw [←e,eval_mul,show g.eval (-g.coeff 0) = 0 by
      simpa using congrArg (eval (-g.coeff 0)) h']
    simp

private theorem extension {F : Type} [Field F] [Fintype F] [CharP F 3]
    (p : F[X]) (hp : Irreducible p) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E), CharP E 3 ∧
      Fintype.card E = Fintype.card F ^ p.natDegree ∧
      ∃ (φ : F →+* E) (x : E), p.eval₂ φ x = 0 := by
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let b := (AdjoinRoot.powerBasis hp.ne_zero).basis
  let _ := Fintype.ofEquiv _ b.equivFun.toEquiv.symm
  refine ⟨AdjoinRoot p,inferInstance,inferInstance,?_,?_,
    AdjoinRoot.of p,AdjoinRoot.root p,AdjoinRoot.eval₂_root p⟩
  · constructor
    intro m
    rw [← CharP.cast_eq_zero_iff F 3 m]
    simpa only [map_natCast,map_zero] using
      ((AdjoinRoot.of p).injective.eq_iff (a := (m:F)) (b := 0))
  · rw [Module.card_fintype b,Fintype.card_fin,AdjoinRoot.powerBasis_dim]

private theorem nine :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), CharP F 3 ∧
      Fintype.card F = 9 ∧ ∃ i : F, i^2 = -1 := by
  let _ : IsDomain (ZMod 3) := z3dom
  let _ : Field (ZMod 3) := Fintype.fieldOfDomain _
  let p := X^2 - C (-1:ZMod 3)
  have hd : p.natDegree=2 := natDegree_X_pow_sub_C
  have hp : Irreducible p := by
    refine rootless p (monic_X_pow_sub_C _ (by decide)) (by omega) (by omega) ?_
    intro x
    simp only [p,eval_sub,eval_pow,eval_X,eval_C]
    exact (by decide : ∀ y : ZMod 3, y ^ 2 - (-1) ≠ 0) x
  obtain ⟨F,iF,fF,hF,hc,φ,i,hi⟩ := extension p hp
  refine ⟨F,iF,fF,hF,?_,i,?_⟩
  · rw [hc,hd,ZMod.card]
    decide
  · rw [← add_eq_zero_iff_eq_neg]
    simpa [p] using hi

private theorem cube {F : Type} [Field F] [Fintype F] [CharP F 3] (i : F) (hi : i^2 = -1) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E), CharP E 3 ∧
      Fintype.card E = Fintype.card F ^ 3 ∧ ∃ j : E, j^2 = -1 := by
  have hs : ¬ Function.Surjective (fun x : F => x^3 - x) := by
    intro hs
    have hh := Finite.injective_iff_surjective.mpr hs
    exact zero_ne_one (hh (a₁:=0) (a₂:=1) (by simp))
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨a,ha⟩ := hs
  let p := (X^3 - C a) - X
  have hd : p.natDegree=3 := by
    rw [show p = _ from rfl,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow_sub_C]
    simp
  have hm : p.Monic := (monic_X_pow_sub_C a (n:=3) (by decide)).sub_of_left (by
      rw [degree_X_pow_sub_C (by decide),degree_X]
      norm_num)
  have hp : Irreducible p := by
    refine rootless p hm (by omega) (by omega) ?_
    intro x
    simp only [p,eval_sub,eval_X,eval_pow,eval_C]
    intro hx
    apply ha x
    rw [sub_right_comm] at hx
    exact sub_eq_zero.mp hx
  obtain ⟨E,iE,fE,hE,hc,φ,_⟩ := extension p hp
  refine ⟨E,iE,fE,hE,hd ▸ hc,φ i,?_⟩
  rw [← map_pow,hi,map_neg,map_one]

/-- Iterating degree-three Artin–Schreier extensions keeps the element
of square minus one and keeps the cardinality congruent to nine mod 16. -/
theorem field_tower (t : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), CharP F 3 ∧
      Fintype.card F = 9^(3^t) ∧ ∃ i : F, i^2 = -1 := by
  induction t with
  | zero => simpa using nine
  | succ t ih =>
    obtain ⟨F,iF,fF,hF,hc,i,hi⟩ := ih
    obtain ⟨E,iE,fE,hE,he,hi⟩ := cube i hi
    refine ⟨E,iE,fE,hE,?_,hi⟩
    rw [he,hc,pow_succ 3 t,pow_mul]

theorem tower_mod (t : ℕ) : (9:ℕ)^(3^t) % 16 = 9 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ 3 t,pow_mul,Nat.pow_mod,ih]

theorem tower_large (t : ℕ) : t < (9:ℕ)^(3^t) := by
  exact lt_trans (Nat.lt_pow_self (show 1 < 3 by decide))
    (Nat.lt_pow_self (show 1 < 9 by decide))

end Six
