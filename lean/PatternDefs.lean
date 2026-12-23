import ExtensionCount
noncomputable section
open Finset
open scoped Classical
namespace Six
def Core {X : Type} (E : X → X → Prop) (T : Finset X) : Prop :=
  T.Nonempty ∧ ∀ i ∈ T, 3 ≤ (adj T E i).card
def arcImage {I X : Type} (s : Finset I) (R : I → I → Prop) (f : I → X) (x y : X) : Prop :=
  ∃ i ∈ s, ∃ j ∈ s, f i = x ∧ f j = y ∧ R i j
def Rich {I X : Type} (s : Finset I) (R : I → I → Prop) (d : I → Bool)
    (E : X → X → Prop) (c : X → Bool) : Prop :=
  ∃ f : I → X, Fits s R d E c f ∧ Core (arcImage s R f) (s.image f)
def succIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def ringRel {n : ℕ} (i j : Fin n) : Prop := succIdx i = j ∨ succIdx j = i
def ringSide {n : ℕ} (b : Bool) (i : Fin n) : Bool := if i.val % 2 = 0 then b else !b
end Six
