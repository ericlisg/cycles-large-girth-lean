import PlaneDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The seven Fano triples cannot occur in a plane over a field in which 2 is
nonzero. We need only evaluate three of the line equations at the points.
No transitivity theorem for projective linear groups is needed.
-/
noncomputable section
namespace Six
open scoped Classical

namespace Coordinates
variable {F : Type} [Field F]

abbrev Triple (F : Type) := F × F × F

def point : Pt F → Triple F
  | .inl none => (0,1,0)
  | .inl (some m) => (1,m,0)
  | .inr (x,y) => (x,y,1)

def line : Ln F → Triple F
  | none => (0,0,1)
  | some (none,b) => (1,0,-b)
  | some (some m,b) => (-m,1,-b)

def dot (u v : Triple F) : F := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

abbrev classicalInc (p : Pt F) (l : Ln F) := inc (fun m x => m*x) p l

lemma vanishes (p : Pt F) (l : Ln F) :
    dot (line l) (point p) = 0 ↔ classicalInc p l := by
  rcases p with (_|m)|⟨x,y⟩ <;>
    rcases l with _|⟨_|n,b⟩ <;>
    simp [classicalInc, inc, dot, line, point]
  · rw [add_comm, ←sub_eq_add_neg, sub_eq_zero]
  · rw [←sub_eq_add_neg, sub_eq_zero]
  · constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h

def det (x y z : Triple F) : F :=
  x.1 * (y.2.1*z.2.2 - y.2.2*z.2.1) +
  y.1 * (z.2.1*x.2.2 - z.2.2*x.2.1) +
  z.1 * (x.2.1*y.2.2 - x.2.2*y.2.1)

def change (a b c x : Triple F) : Triple F := (dot a x, dot b x, dot c x)

set_option maxHeartbeats 1200000 in
lemma det_change (a b c x y z : Triple F) :
    det (change a b c x) (change a b c y) (change a b c z) =
      det a b c * det x y z := by
  simp only [det, change, dot]
  ring

lemma through (x y z : Triple F) (l : Ln F)
    (hx : dot (line l) x = 0) (hy : dot (line l) y = 0) (hz : dot (line l) z = 0) :
    det x y z = 0 := by
  have h (b c : Triple F) : det (line l) b c * det x y z = 0 := by
    rw [← det_change]
    simp [change, det, hx, hy, hz]
  rcases l with _|⟨_|m,b⟩
  · simpa [line,det] using h (1,0,0) (0,1,0)
  · simpa [line,det] using h (0,1,0) (0,0,1)
  · simpa [line,det] using h (0,0,1) (1,0,0)

lemma image_collinear (a b c : Triple F) {p q r : Pt F} {l : Ln F}
    (hp : classicalInc p l) (hq : classicalInc q l) (hr : classicalInc r l) :
    det (change a b c (point p)) (change a b c (point q)) (change a b c (point r)) = 0 := by
  rw [det_change, through _ _ _ l ((vanishes _ _).mpr hp)
    ((vanishes _ _).mpr hq) ((vanishes _ _).mpr hr), mul_zero]

/-- The diagonal constraint for values of three independent line forms
on the remaining points of a putative Fano subplane. -/
lemma obstruction (h₂ : (2 : F) ≠ 0) {a b c d e f x y z : F}
    (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hz : z ≠ 0)
    (h₂₅ : e*z = y*f) (h₁₄ : c*z = x*d) (h₃₂ : a*y = x*b)
    (h₆ : a*e*d + c*b*f = 0) : False := by
  have h : a*e*d = c*b*f := by
    apply mul_right_cancel₀ hz
    calc
      _ = a*d*(e*z) := by ring
      _ = a*d*(y*f) := by rw [h₂₅]
      _ = d*f*(a*y) := by ring
      _ = d*f*(x*b) := by rw [h₃₂]
      _ = b*f*(x*d) := by ring
      _ = b*f*(c*z) := by rw [h₁₄]
      _ = _ := by ring
  apply mul_ne_zero h₂ (mul_ne_zero (mul_ne_zero ha he) hd)
  rw [two_mul]
  simpa only [← h] using h₆

end Coordinates

open Coordinates

variable {F : Type} [Field F]

/-- Four of the seven Fano lines force twice a nonzero monomial to vanish.
The other three lines furnish the coordinate functions. -/
theorem no_classical_fano (h₂ : (2:F) ≠ 0)
    (hu : ∀ (x y : Pt F) (l m : Ln F), x ≠ y →
      classicalInc x l → classicalInc y l → classicalInc x m → classicalInc y m → l = m) :
    ¬ Fano (inc (fun m x : F => m*x)) := by
  rintro ⟨p,l,hp,hl,h⟩
  let val (j i : Fin 7) := dot (line (l j)) (point (p i))
  have zero (j i : Fin 7) (hb : block j i) : val j i = 0 := (vanishes _ _).mpr (h i j hb)
  have nz (j i k t : Fin 7) (htj : j ≠ t) (hki : i ≠ k) (hjk : block j k)
      (hti : block t i) (htk : block t k) : val j i ≠ 0 := by
    intro e
    exact htj (hl (hu (p i) (p k) (l j) (l t) (hp.ne hki)
      ((vanishes _ _).mp e) (h k j hjk) (h i t hti) (h k t htk)))
  let A := val 3
  let B := val 1
  let C := val 0
  have col (i j k t : Fin 7) (hi : block t i) (hj : block t j) (hk : block t k) :
      det (A i,B i,C i) (A j,B j,C j) (A k,B k,C k) = 0 :=
    image_collinear (line (l 3)) (line (l 1)) (line (l 0)) (h i t hi) (h j t hj) (h k t hk)
  have a₁ : A 1 = 0 := zero 3 1 (by simp [block])
  have a₃ : A 3 = 0 := zero 3 3 (by simp [block])
  have a₅ : A 5 = 0 := zero 3 5 (by simp [block])
  have b₀ : B 0 = 0 := zero 1 0 (by simp [block])
  have b₃ : B 3 = 0 := zero 1 3 (by simp [block])
  have b₄ : B 4 = 0 := zero 1 4 (by simp [block])
  have c₀ : C 0 = 0 := zero 0 0 (by simp [block])
  have c₁ : C 1 = 0 := zero 0 1 (by simp [block])
  have c₂ : C 2 = 0 := zero 0 2 (by simp [block])
  have ha₀ : A 0 ≠ 0 := by apply nz 3 0 1 0 <;> simp [block]
  have hb₁ : B 1 ≠ 0 := by apply nz 1 1 0 0 <;> simp [block]
  have hc₃ : C 3 ≠ 0 := by apply nz 0 3 0 1 <;> simp [block]
  have ha₂ : A 2 ≠ 0 := by apply nz 3 2 1 0 <;> simp [block]
  have hb₅ : B 5 ≠ 0 := by apply nz 1 5 0 2 <;> simp [block]
  have hc₄ : C 4 ≠ 0 := by apply nz 0 4 0 1 <;> simp [block]
  have hc₆ : C 6 ≠ 0 := by apply nz 0 6 0 2 <;> simp [block]
  apply obstruction (b:=B 2) (c:=A 4) (f:=C 5) (x:=A 6) (y:=B 6)
    h₂ ha₂ hc₄ hb₅ hc₆
  · apply mul_left_cancel₀ ha₀
    have e := col 0 5 6 2 (by simp [block]) (by simp [block]) (by simp [block])
    simp only [det,b₀,c₀,a₅] at e
    linear_combination e
  · apply mul_left_cancel₀ hb₁
    have e := col 1 4 6 4 (by simp [block]) (by simp [block]) (by simp [block])
    simp only [det,a₁,c₁,b₄] at e
    linear_combination -e
  · apply mul_left_cancel₀ hc₃
    have e := col 2 3 6 5 (by simp [block]) (by simp [block]) (by simp [block])
    simp only [det,c₂,a₃,b₃] at e
    linear_combination -e
  · have e := col 2 4 5 6 (by simp [block]) (by simp [block]) (by simp [block])
    simp only [det,c₂,b₄,a₅] at e
    linear_combination -e

theorem unique_lines_of_plane [Fintype F] {a : F → F → F} {q : ℕ}
    (hp : Plane (edge a) side q) (x y : Pt F) (l m : Ln F) (h : x ≠ y)
    (hxl : inc a x l) (hyl : inc a y l) (hxm : inc a x m) (hym : inc a y m) :
    l = m := by
  have hpair := hp.pair (.inl x) (.inl y) (fun e => h (Sum.inl.inj e)) rfl
  exact Sum.inr.inj (hpair.unique (y₁ := .inr l) (y₂ := .inr m) ⟨hxl,hyl⟩ ⟨hxm,hym⟩)

theorem no_fano_of_plane [Fintype F] {q : ℕ} (h₂ : (2:F) ≠ 0)
    (hp : Plane (edge (fun m x : F => m*x)) side q) :
    ¬ Fano (inc (fun m x : F => m*x)) :=
  no_classical_fano h₂ (unique_lines_of_plane hp)
end Six
