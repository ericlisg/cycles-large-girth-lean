import PolygonLower

/-! A lower bound on the order of a polygon for arbitrary parity of k. -/
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m q : ℕ}

/-- Count directed paths of length k-1 with the degree of the final vertex
as weight. For each initial vertex the permissible endpoint part carries
half of the total degree, whether k-1 is even or odd. -/
theorem polygon_lower_order (sy : ∀ {x y}, E x y → E y x)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 3 ≤ k) (hp : Polygon E k q) :
    2*q^(k-1) ≤ Fintype.card V := by
  have hg : HighGirth E (k-1) := by
    apply high_of_girth (E:=E) (side:=side) cross
    rw [show 2*(k-1)+2=2*k by omega]
    exact hp.2.2.1
  let F (p : V × V) := if (side p.1 ≠ side p.2 ↔ Odd (k-1)) then deg E p.2 else 0
  have hr (x : V) : ∑ y, F (x,y) = edgeMass E/2 := by
    have hh := half (E:=E) (side:=side) (A:=univ) sy cross (fun _ _ _ => mem_univ _) x
    by_cases ho : Odd (k-1)
    · simpa [F,ho] using hh
    have hz (y : V) : F (x,y) = deg E y - (if side x ≠ side y then deg E y else 0) := by
      by_cases hy : side x ≠ side y <;> simp [F,ho,hy]
    simp only [hz,sum_sub_distrib,hh]
    unfold edgeMass
    ring
  have hu : (∑ p ∈ ends E (k-1), F p) ≤ ∑ p, F p := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro p _ _
    unfold F
    split
    · exact Process.degree_nn _ _
    exact le_rfl
  have he (p : V × V) (h : p ∈ ends E (k-1)) : F p = (q:ℝ)+1 := by
    obtain ⟨r,t,hw⟩ := mem_ends.mp h
    unfold F
    rw [if_pos (parity (E:=E) (side:=side) cross hw),hp.1]
  have ht : edgeMass E = (Fintype.card V:ℝ)*(q+1) :=
    (regular_iff (E:=E) (q:=q) (fun x => (hp.1 x).le)).mpr hp.1
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,ends_card sy hg le_rfl,
    mass_eq sy hg hp.1 (by omega) (by omega),Fintype.sum_prod_type] at hu
  simp only [hr,sum_const,card_univ,nsmul_eq_mul,ht] at hu
  obtain ⟨x,_,_⟩ := hp.2.1.2
  have hv : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hf : 2*(q:ℝ)^(k-1) ≤ Fintype.card V := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card V:ℝ)*(q+1))
    rw [show k-1=k-1-1+1 by omega, pow_succ]
    linarith only [hu, show 0 ≤ (Fintype.card V:ℝ)*(q+1)*(q:ℝ)^(k-1-1) by positivity]
  exact_mod_cast hf

/-- No order assumption on the polygon is needed for the lower bound. -/
theorem polygon_lower_unrestricted (sy : ∀ {x y}, E x y → E y x)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 3 ≤ k) (he : Even m) (hm : 2*k ≤ m) (hp : Polygon E k q) :
    2*(q-m)^m ≤ (tours E (show 0 < m by omega)).card := by
  have hg : HighGirth E (k-1) := by
    apply high_of_girth (E:=E) (side:=side) cross
    rw [show 2*(k-1)+2=2*k by omega]
    exact hp.2.2.1
  have h := PolygonLower.total_count (E:=E) (side:=side) sy cross hg hk hp.2.1 he hm hp.1
  have hv : 2*(q-m)^(k-1) ≤ Fintype.card V :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le q m) (k-1))).trans
      (polygon_lower_order (E:=E) (side:=side) sy cross hk hp)
  have h' := (Nat.mul_le_mul_right ((q-m)^(m-k+1)) hv).trans h
  rw [mul_assoc,←pow_add,show k-1+(m-k+1)=m by omega] at h'
  exact h'

end GirthCycles.Bounded

