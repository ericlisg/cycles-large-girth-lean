import CycleBounds

namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool}
  {h : ℕ} {q : ℝ}

/-- In either choice of roles for the two parts, every line has a point
and distinct points lie together on at most one line. -/
theorem incidence_axioms (sy : ∀ {x y}, E x y → E y x)
    (cr : ∀ {x y}, E x y → side x ≠ side y)
    (hh : 2 ≤ h) (hq : 1 < q) (hf : Polygon E (h+1) q) :
    (∀ x, ∃ y, side x ≠ side y ∧ E x y) ∧
    (∀ ⦃x y u v⦄, x ≠ y → E x u → E y u → E x v → E y v → u = v) := by
  constructor
  · intro x
    have hx : 0 < deg E x := by rw [hf.1 x]; linarith
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hx)
    exact ⟨y,cr (mem_nbr.mp hy),mem_nbr.mp hy⟩
  · intro x y u v hxy hxu hyu hxv hyv
    have hg : HighGirth E h := high_of_girth (E:=E) (h:=h) (side:=side)
      cr (by rw [show 2*h+2=2*(h+1) by omega];exact hf.2.2.1)
    have pu : Run E 2 x u u y := .step hxu (.one (sy hyu)) hxy
    have pv : Run E 2 x v v y := .step hxv (.one (sy hyv)) hxy
    exact hg.first_eq sy pu pv (by omega)

end GirthCycles.Bounded


namespace GirthCycles.Bounded
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {k q : ℕ}

/-- In the false part vertices are points, in the true part they are lines.
Symmetry and crossing are separate hypotheses on the graph. -/
def PartialPlane (E : V → V → Prop) (side : V → Bool) : Prop :=
  (∀ l, side l = true → ∃ x, side x = false ∧ E x l) ∧
  (∀ x y l m, side x = false → side y = false → side l = true → side m = true →
    x ≠ y → E x l → E y l → E x m → E y m → l = m)

theorem polygon_plane (sy : ∀ {x y}, E x y → E y x)
    (cr : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 3 ≤ k) (hq : 1 < q) (hp : Polygon E k q) : PartialPlane E side := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp' : Polygon E (k-1+1) q := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨he,hu⟩ := incidence_axioms (E:=E) (side:=side) (h:=k-1) sy cr (by omega) hq' hp'
  constructor
  · intro l hl
    obtain ⟨x,hx,hxl⟩ := he l
    refine ⟨x,?_,sy hxl⟩
    cases hs : side x <;> simp [hl,hs] at hx ⊢
  · intro x y l m _ _ _ _ hxy hxl hyl hxm hym
    exact hu hxy hxl hyl hxm hym

end GirthCycles.Bounded
