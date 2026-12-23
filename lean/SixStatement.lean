import PlanePolygon

/-! Conjecture 6 of De Winter, Lazebnik and Verstraëte, and the obstruction
at k = 3, t = 14. The few intermediate predicates below only abbreviate
the quantifiers in the published question. -/
noncomputable section
open Finset
open scoped Classical
open GirthCycles.Bounded
namespace Six

variable {X Y : Type} [Fintype X] [Fintype Y] {E : X → X → Prop} {c : X → Bool}
  {q k t : ℕ}

/-- The argument h of cycles counts length 2(h+2). Here t is the half-length.
Every use in the conjecture has t ≥ k ≥ 3. -/
def cycleCount (E : X → X → Prop) (t : ℕ) : ℕ := (cycles E (t-2)).card

/-- Rotations and reversals account for exactly 4t tours per ordinary cycle. -/
theorem tour_conversion (sy : ∀ {x y}, E x y → E y x) (ht : 3 ≤ t) :
    (tours E (by omega : 0 < 2*t)).card = cycleCount E t * (4*t) := by
  obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
  have h := count_cycles (E:=E) sy j
  unfold tourMass at h
  have e : (tours E (by omega : 0 < 2*(j+2))).card =
      (cycles E j).card * (2*(2*(j+2))) := by exact_mod_cast h
  unfold cycleCount
  rw [show j + 2 - 2 = j by omega, show 4*(j+2) = 2*(2*(j+2)) by omega]
  exact e

/-- The competing graph has the two prescribed part sizes. -/
structure Eligible (k q : ℕ) (E : X → X → Prop) (c : X → Bool) : Prop where
  symm : ∀ {x y}, E x y → E y x
  cross : ∀ {x y}, E x y → c x ≠ c y
  size : ∀ b, (univ.filter fun x => c x = b).card = ∑ i ∈ range k, q^i
  girth : GirthAtLeast E (2*k)

/-- The incidence structure in the original definition, including exact
diameter, girth and regularity. It may have any finite vertex type. -/
structure IsPolygon (k q : ℕ) (E : X → X → Prop) (c : X → Bool) : Prop where
  symm : ∀ {x y}, E x y → E y x
  cross : ∀ {x y}, E x y → c x ≠ c y
  incidence : PartialPlane E c
  geometry : Polygon E k (q:ℝ)

def PolygonExists (k q : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (E : X → X → Prop) (c : X → Bool), IsPolygon k q E c

/-- The bound and its proposed equality condition. Any polygon of the given
order qualifies in the equality condition. -/
def ExactMaximum (k t q M : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] (E : X → X → Prop) (c : X → Bool),
    Eligible k q E c →
    cycleCount E t ≤ M ∧ (cycleCount E t = M ↔ IsPolygon k q E c)

def HasReference (k t q : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (F : Y → Y → Prop) (d : Y → Bool),
    IsPolygon k q F d ∧ ExactMaximum k t q (cycleCount F t)

/-- Even the reading that allows a choice of the reference polygon
depending on the parameters, with the cutoff allowed to depend on k and t. -/
def ConjectureSix : Prop :=
  ∀ k : ℕ, k = 3 ∨ k = 4 ∨ k = 6 → ∀ t : ℕ, k ≤ t →
    ∃ B : ℕ, ∀ q : ℕ, B ≤ q → 2 ≤ q → PolygonExists k q → HasReference k t q

/-- The inequality alone if a reference polygon may be specified arbitrarily. -/
def ArbitraryReferenceBound : Prop :=
  ∀ k : ℕ, k = 3 ∨ k = 4 ∨ k = 6 → ∀ t : ℕ, k ≤ t →
    ∃ B : ℕ, ∀ q : ℕ, B ≤ q → 2 ≤ q →
      ∀ (Y : Type) [Fintype Y] (F : Y → Y → Prop) (d : Y → Bool), IsPolygon k q F d →
      ∀ (X : Type) [Fintype X] (E : X → X → Prop) (c : X → Bool), Eligible k q E c →
        cycleCount E t ≤ cycleCount F t

/-- Two eligible incidence graphs at the same order with different numbers
of ordinary 28-cycles. -/
def Separated (q : ℕ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (E F : X → X → Prop) (c : X → Bool),
    Eligible 3 q E c ∧ IsPolygon 3 q E c ∧
    Eligible 3 q F c ∧ IsPolygon 3 q F c ∧ cycleCount E 14 < cycleCount F 14

theorem Plane.eligible (p : Plane E c q) : Eligible 3 q E c := by
  refine ⟨p.symm,p.cross,?_,p.girthSix⟩
  intro b
  rw [p.size]
  simp only [sum_range_succ,range_zero,sum_empty,pow_zero,pow_one]
  ring

theorem Plane.isPolygon (p : Plane E c q) (hq : 2 ≤ q) : IsPolygon 3 q E c :=
  ⟨p.symm,p.cross,p.partialPlane hq,p.polygon hq⟩

theorem separated_of_tours {F : X → X → Prop} (hq : 2 ≤ q)
    (p : Plane E c q) (r : Plane F c q)
    (h : (tours E (by decide : 0 < 28)).card < (tours F (by decide : 0 < 28)).card) :
    Separated q := by
  refine ⟨X,_,E,F,c,p.eligible,p.isPolygon hq,r.eligible,r.isPolygon hq,?_⟩
  have u := tour_conversion (E:=E) (t:=14) p.symm (by decide)
  have v := tour_conversion (E:=F) (t:=14) r.symm (by decide)
  change (tours E (by decide : 0 < 28)).card = cycleCount E 14 * 56 at u
  change (tours F (by decide : 0 < 28)).card = cycleCount F 14 * 56 at v
  omega

theorem Separated.exists_polygon (s : Separated q) : PolygonExists 3 q := by
  obtain ⟨X,i,E,_,c,_,p,_⟩ := s
  exact ⟨X,i,E,c,p⟩

/-- No common value, even if one ignores all graphs outside the equality class. -/
theorem Separated.no_common (s : Separated q) :
    ¬ ∃ M : ℕ, ∀ (X : Type) [Fintype X] (E : X → X → Prop) (c : X → Bool),
      Eligible 3 q E c → IsPolygon 3 q E c → cycleCount E 14 = M := by
  obtain ⟨X,_,E,F,c,hE,pE,hF,pF,h⟩ := s
  rintro ⟨M,hM⟩
  exact h.ne ((hM X E c hE pE).trans (hM X F c hF pF).symm)

theorem Separated.no_reference (s : Separated q) : ¬ HasReference 3 14 q := by
  rintro ⟨Y,_,F,d,_,h⟩
  apply s.no_common
  exact ⟨cycleCount F 14,fun X _ E c g => (h X E c g).2.mpr⟩

/-- The exact quantifier order of the supply needed for a disproof. -/
def UnboundedSeparation : Prop := ∀ N : ℕ, ∃ q : ℕ, N < q ∧ 2 ≤ q ∧ Separated q

theorem unbounded_of_tours
    (supply : ∀ N : ℕ, ∃ (X : Type) (_ : Fintype X) (E F : X → X → Prop)
        (c : X → Bool) (q : ℕ), N < q ∧ 2 ≤ q ∧ Plane E c q ∧ Plane F c q ∧
        (tours E (by decide : 0<28)).card < (tours F (by decide : 0<28)).card) :
    UnboundedSeparation := by
  intro N
  obtain ⟨X,_,E,F,c,q,hn,hq,p,r,h⟩ := supply N
  exact ⟨q,hn,hq,separated_of_tours hq p r h⟩

theorem UnboundedSeparation.refute (h : UnboundedSeparation) : ¬ ConjectureSix := by
  intro conjecture
  obtain ⟨B,hB⟩ := conjecture 3 (.inl rfl) 14 (by decide)
  obtain ⟨q,hb,hq,s⟩ := h B
  exact s.no_reference (hB q hb.le hq s.exists_polygon)

theorem UnboundedSeparation.refute_any (h : UnboundedSeparation) :
    ¬ ArbitraryReferenceBound := by
  intro conjecture
  obtain ⟨B,hB⟩ := conjecture 3 (.inl rfl) 14 (by decide)
  obtain ⟨q,hb,hq,X,_,E,F,c,_,pE,hF,_,hs⟩ := h B
  exact hs.not_ge (hB q hb.le hq X E c pE X F c hF)

end Six
