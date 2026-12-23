import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Basic

noncomputable section
open Finset
open scoped Classical
namespace Six
abbrev Pt (F : Type) := (Option F) ⊕ (F × F)
abbrev Ln (F : Type) := Option (Option F × F)
abbrev V (F : Type) := Pt F ⊕ Ln F
variable {F : Type}
def side : V F → Bool
| .inl _ => false
| .inr _ => true

def block : Fin 7 → Fin 7 → Prop
| 0, i => i=0 ∨ i=1 ∨ i=2
| 1, i => i=0 ∨ i=3 ∨ i=4
| 2, i => i=0 ∨ i=5 ∨ i=6
| 3, i => i=1 ∨ i=3 ∨ i=5
| 4, i => i=1 ∨ i=4 ∨ i=6
| 5, i => i=2 ∨ i=3 ∨ i=6
| 6, i => i=2 ∨ i=4 ∨ i=5

def Fano (R : Pt F → Ln F → Prop) : Prop :=
  ∃ (p : Fin 7 → Pt F) (l : Fin 7 → Ln F), Function.Injective p ∧ Function.Injective l ∧
    ∀ i j, block j i → R (p i) (l j)

variable [Field F]
def inc (a : F → F → F) : Pt F → Ln F → Prop
| .inl _, none => True
| .inl d, some (e,_) => d = e
| .inr _, none => False
| .inr (x,_), some (none,b) => x = b
| .inr (x,y), some (some m,b) => y = a m x + b

def edge (a : F → F → F) : V F → V F → Prop
| .inl p, .inr l => inc a p l
| .inr l, .inl p => inc a p l
| _, _ => False

def Good (a : F → F → F) : Prop :=
  (∀ m x y, a m (x-y) = a m x - a m y) ∧
  (∀ x : F, x ≠ 0 → Function.Injective (fun m => a m x))

structure Plane {X : Type} [Fintype X] (E : X → X → Prop) (c : X → Bool) (q : ℕ) : Prop where
  symm : ∀ {x y}, E x y → E y x
  cross : ∀ {x y}, E x y → c x ≠ c y
  size : ∀ b, (univ.filter fun x => c x = b).card = q^2+q+1
  degree : ∀ x, (univ.filter (E x)).card = q+1
  pair : ∀ x y, x ≠ y → c x = c y → ∃! z, E x z ∧ E y z
-- Generate these equation lemmas once in the defining module.
attribute [local simp] block inc
end Six
