import SixTower
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Twisting the nonsquare slopes by the cubic Frobenius. -/
noncomputable section
open scoped Classical
namespace Six
variable {F : Type} [Field F]

/-- On square slopes use the ordinary field action. On the other slopes
precompose by Frobenius. Square classes are preserved at each nonzero input. -/
def twist (m x : F) : F := if IsSquare m then m*x else m*x^3

private theorem square_transfer {m n x : F} (hm : IsSquare m) (hx : x ≠ 0)
    (h : m*x = n*x^3) : IsSquare n := by
  have e : m = n*x^2 := by
    apply mul_right_cancel₀ hx
    rw [h, mul_assoc, ← pow_succ]
  have h' := hm.div (IsSquare.sq x)
  rwa [e, mul_div_cancel_right₀ _ (pow_ne_zero _ hx)] at h'

theorem twist_good [CharP F 3] : Good (twist (F:=F)) := by
  constructor
  · intro m x y
    unfold twist
    by_cases h : IsSquare m <;> simp [h,sub_pow_char,mul_sub]
  · intro x hx m n h
    change twist m x = twist n x at h
    unfold twist at h
    split_ifs at h with hm hn hn
    · exact mul_right_cancel₀ hx h
    · exact (hn (square_transfer hm hx h)).elim
    · exact (hm (square_transfer hn hx h.symm)).elim
    · exact mul_right_cancel₀ (pow_ne_zero _ hx) h

variable [CharP F 3]

private theorem charThree : (3:F) = 0 := by
  simpa using CharP.cast_eq_zero F 3

private theorem diff : (1:F) ≠ -1 := by
  intro h
  have hh := add_eq_zero_iff_eq_neg.mpr h
  have h3 : (3:F) = 0 := charThree
  apply one_ne_zero (α:=F)
  linear_combination h3 - hh

omit [CharP F 3] in
private theorem i_ne_zero (i : F) (hi : i^2 = -1) : i ≠ 0 := by
  rintro rfl
  simp at hi

private theorem i_ne_one (i : F) (hi : i^2 = -1) : i ≠ 1 := by
  rintro rfl
  exact diff (by simpa using hi : (1:F) = -1)

private theorem i_ne_minus_one (i : F) (hi : i^2 = -1) : i ≠ -1 := by
  rintro rfl
  exact diff (by simpa using hi : (1:F) = -1)

private theorem i_square (i : F) (hi : i^2 = -1) : IsSquare i := by
  refine ⟨1-i,?_⟩
  have h3 : (3:F) = 0 := charThree
  linear_combination i * h3 - hi

private theorem i_plus_one_ne (i : F) (hi : i^2 = -1) : 1+i ≠ 0 := by
  rw [add_comm,Ne,add_eq_zero_iff_eq_neg]
  exact i_ne_minus_one i hi

/-- A square root of 1+i would have order 16 in the multiplicative group. -/
theorem twist_nonsquare [Fintype F] (hc : Fintype.card F % 16 = 9)
    (i : F) (hi : i^2 = -1) : ¬ IsSquare (1+i) := by
  have h3 : (3:F) = 0 := charThree
  have hu : (1+i)^2 = -i := by linear_combination hi + i * h3
  have hv : (1+i)^4 = -1 := by rw [show 4=2*2 from rfl,pow_mul,hu,neg_sq,hi]
  rintro ⟨u,he⟩
  have hne : u ≠ 0 := by
    rintro rfl
    exact i_plus_one_ne i hi (by simpa using he)
  have h8 : u^8 = -1 := by
    rw [← sq] at he
    rw [show 8=2*4 from rfl,pow_mul,←he,hv]
  have h16 : u^16 = 1 := by
    rw [show 16=8*2 from rfl,pow_mul,h8,neg_sq,one_pow]
  have h : u^(Fintype.card F-1) = 1 := by
    have e := congrArg (fun z : Fˣ => (z:F)) (pow_card_eq_one (x:=Units.mk0 u hne))
    simpa only [Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one,Fintype.card_units] using e
  have hc' : Fintype.card F - 1 = 16*(Fintype.card F/16)+8 := by omega
  rw [hc',pow_add,pow_mul,h16,one_pow,one_mul,h8] at h
  exact diff h.symm

/-- The seven points. Only point 1 lies on the line at infinity. -/
def fpt (i : F) : Fin 7 → Pt F
  | 0 => .inr (0,0)
  | 1 => .inl none
  | 2 => .inr (0,1)
  | 3 => .inr (1,1+i)
  | 4 => .inr (i,1-i)
  | 5 => .inr (1,0)
  | 6 => .inr (i,0)

/-- Three vertical lines and four graphs. Only line 1 uses the twist. -/
def fln (i : F) : Fin 7 → Ln F
  | 0 => some (none,0)
  | 1 => some (some (1+i),0)
  | 2 => some (some 0,0)
  | 3 => some (none,1)
  | 4 => some (none,i)
  | 5 => some (some i,1)
  | 6 => some (some (-1),1)

set_option maxHeartbeats 600000 in
private theorem fpt_injective (i : F) (hi : i^2 = -1) : Function.Injective (fpt i) := by
  have h0 := i_ne_zero i hi
  have h1 := i_ne_one i hi
  have hp := i_plus_one_ne i hi
  have hm : 1-i ≠ 0 := sub_ne_zero.mpr h1.symm
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp [fpt,h0,h0.symm,h1,h1.symm,hp,hp.symm,hm,hm.symm] at h ⊢

set_option maxHeartbeats 600000 in
private theorem fln_injective (i : F) (hi : i^2 = -1) : Function.Injective (fln i) := by
  have h0 := i_ne_zero i hi
  have h1 := i_ne_one i hi
  have hp := i_plus_one_ne i hi
  have hn := i_ne_minus_one i hi
  intro a b h
  fin_cases a <;> fin_cases b <;>
    simp [fln,h0,h0.symm,h1,h1.symm,hp,hp.symm,hn,hn.symm] at h ⊢

set_option maxHeartbeats 1000000 in
private theorem fano_incidence (i : F) (hi : i^2 = -1) (hn : ¬ IsSquare (1+i))
    (x y : Fin 7) (h : block y x) : inc twist (fpt i x) (fln i y) := by
  have sq0 : IsSquare (0:F) := ⟨0,(mul_zero _).symm⟩
  have sqi := i_square i hi
  have sqn : IsSquare (-1:F) := ⟨i,by rw [←sq,hi]⟩
  have h3 : i^3 = -i := by rw [pow_succ,hi,neg_one_mul]
  have rot : (1+i)*i^3 = 1-i := by rw [h3]; linear_combination -hi
  fin_cases y <;> fin_cases x <;>
    simp [block] at h <;> simp [fpt,fln,inc,twist,sq0,sqi,sqn,hn,rot,sub_eq_add_neg]
  · exact add_comm _ _
  · rw [←sq,hi,neg_add_cancel]
  · exact add_comm _ _

theorem twist_fano [Fintype F] (hc : Fintype.card F % 16 = 9) (i : F) (hi : i^2 = -1) :
    Fano (inc (twist (F:=F))) :=
  ⟨fpt i, fln i, fpt_injective i hi, fln_injective i hi,
    fano_incidence i hi (twist_nonsquare hc i hi)⟩

/-- The twisted plane contains a Fano subplane at each step of the tower. -/
theorem hall_order (t : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), CharP F 3 ∧
      Fintype.card F = 9^(3^t) ∧ ∃ a : F → F → F, Good a ∧ Fano (inc a) := by
  obtain ⟨K,kK,fK,hK,hc,i,hi⟩ := field_tower t
  have h9 : Fintype.card K % 16 = 9 := by rw [hc,tower_mod]
  exact ⟨K,kK,fK,hK,hc,twist,twist_good,twist_fano h9 i hi⟩

theorem hall_family (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), CharP F 3 ∧
      N < Fintype.card F ∧ ∃ a : F → F → F, Good a ∧ Fano (inc a) := by
  obtain ⟨K,kK,fK,hK,hc,h⟩ := hall_order N
  exact ⟨K,kK,fK,hK,hc.symm ▸ tower_large N,h⟩

end Six
