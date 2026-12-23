import CycleCore
import Mathlib.Data.Fintype.Pi

/-! Sharp cycle counts for bounded and locally bounded branching.

This development derives the indicated sharp inequalities from graph hypotheses.
The final theorems are GirthCycles.Bounded.sharp_bounded (q ≥ 8),
GirthCycles.Bounded.sharp_local (q ≥ 329), and regular_count (q > 1).
The edge bound moore and geometric theorem polygon_of_regular require no local constraint.
All lengths 2h+4 with odd h ≥ 3 are included. -/

/- Projection -/
/-! Counting paths below, at and above the uniqueness threshold. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {h i j : ℕ} {x r s y : V}

def nbr (E : V → V → Prop) (x : V) : Finset V := univ.filter (E x)
def deg (E : V → V → Prop) (x : V) : ℝ := (nbr E x).card
def edgeMass (E : V → V → Prop) : ℝ := ∑ x, deg E x

@[simp] theorem mem_nbr : y ∈ nbr E x ↔ E x y := by simp [nbr]

abbrev Code (V : Type) := (V × V) × (V × V)

def paths (E : V → V → Prop) (j : ℕ) : Finset (Code V) :=
  univ.filter (fun v => Run E j v.1.1 v.2.1 v.2.2 v.1.2)

def mass (E : V → V → Prop) (j : ℕ) : ℝ := (paths E j).card

@[simp] theorem mem_paths : ((x,y),(r,s)) ∈ paths E j ↔ Run E j x r s y := by
  simp [paths]

theorem mass_one : mass E 1 = edgeMass E := by
  have h : (univ.sigma (fun x => nbr E x)).card = (paths E 1).card := by
    refine card_bij (fun p _ => ((p.1,p.2),(p.2,p.1))) ?_ ?_ ?_
    · intro p hp
      exact mem_paths.mpr (.one (mem_nbr.mp (mem_sigma.mp hp).2))
    · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
      simp at he
      obtain ⟨⟨rfl,rfl⟩,_⟩ := he
      rfl
    · rintro ⟨⟨x,y⟩,r,s⟩ hp
      have t := mem_paths.mp hp
      obtain ⟨rfl,rfl⟩ := t.length_one
      exact ⟨⟨_,_⟩,mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr t.start⟩,rfl⟩
  simp [mass,← h,card_sigma,edgeMass,deg]

def ext (E : V → V → Prop) (a : Code V) : Finset V :=
  (nbr E a.1.2).erase a.2.2

variable (sy : ∀ {a b}, E a b → E b a)

include sy in
theorem ext_card {a : Code V} (ha : a ∈ paths E j) :
    ((ext E a).card:ℝ) = deg E a.1.2 - 1 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  have hm : s ∈ nbr E y := mem_nbr.mpr (sy (mem_paths.mp ha).finish)
  unfold ext deg
  simp only [card_erase_of_mem hm]
  rw [Nat.cast_sub (card_pos.mpr ⟨s,hm⟩), Nat.cast_one]

variable (hg : HighGirth E h)

include sy hg in
theorem mass_step (hi : 0 < i) (hi' : i ≤ h+1) :
    mass E (i+1) = ∑ a ∈ paths E i, (deg E a.1.2 - 1) := by
  have hh : ((paths E i).sigma (ext E)).card = (paths E (i+1)).card := by
    refine card_bij
      (fun b _ => ((b.1.1.1,b.2),(b.1.2.1,b.1.1.2))) ?_ ?_ ?_
    · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ hb
      obtain ⟨ha,hz⟩ := mem_sigma.mp hb
      obtain ⟨hn,he⟩ := mem_erase.mp hz
      exact mem_paths.mpr ((mem_paths.mp ha).append (mem_nbr.mp he) hn.symm)
    · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ ha ⟨⟨⟨x',y'⟩,r',s'⟩,z'⟩ hb he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := Prod.mk.inj he |>.imp Prod.mk.inj Prod.mk.inj
      have p := mem_paths.mp (mem_sigma.mp ha).1
      have q := mem_paths.mp (mem_sigma.mp hb).1
      have hs : s = s' := by
        cases i with
        | zero => omega
        | succ i =>
          by_cases hi0 : i = 0
          · subst i
            exact p.length_one.2.trans q.length_one.2.symm
          obtain ⟨a,t,_⟩ := p.tail (by omega)
          obtain ⟨b,u,_⟩ := q.tail (by omega)
          exact hg.last_eq sy t u (by omega)
      subst s'
      rfl
    · rintro ⟨⟨x,z⟩,r,y⟩ hp
      have p := mem_paths.mp hp
      obtain ⟨s,t,hz⟩ := (p.reverse sy).tail hi
      exact ⟨⟨((x,y),(r,s)),z⟩,mem_sigma.mpr
        ⟨mem_paths.mpr (t.reverse sy),mem_erase.mpr ⟨hz,mem_nbr.mpr p.finish⟩⟩,rfl⟩
  unfold mass
  rw [← hh,card_sigma,Nat.cast_sum]
  exact sum_congr rfl fun _ ha => ext_card sy ha

def ends (E : V → V → Prop) (j : ℕ) : Finset (V × V) :=
  univ.filter fun a => ∃ r s, Run E j a.1 r s a.2

def cover (E : V → V → Prop) (j : ℕ) : Finset (V × V) :=
  univ.filter fun a => Short E j a.1 a.2

@[simp] theorem mem_ends : (x,y) ∈ ends E i ↔ ∃ r s, Run E i x r s y := by simp [ends]
@[simp] theorem mem_cover : (x,y) ∈ cover E i ↔ Short E i x y := by simp [cover]

include sy hg in
theorem ends_card (hi : i ≤ h) : ((ends E i).card:ℝ) = mass E i := by
  unfold mass
  congr 1
  symm
  refine card_bij (fun a _ => a.1) ?_ ?_ ?_
  · rintro ⟨⟨x,y⟩,r,s⟩ ha
    exact mem_ends.mpr ⟨_,_,mem_paths.mp ha⟩
  · rintro ⟨⟨x,y⟩,r,s⟩ ha ⟨⟨x',y'⟩,r',s'⟩ hb he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have p := mem_paths.mp ha
    have t := mem_paths.mp hb
    rw [hg.first_eq sy p t (by omega),hg.last_eq sy p t (by omega)]
  · rintro ⟨x,y⟩ ha
    obtain ⟨r,s,p⟩ := mem_ends.mp ha
    exact ⟨((x,y),(r,s)),mem_paths.mpr p,rfl⟩

theorem cover_one : cover E 1 = ends E 1 := by
  ext ⟨x,y⟩
  rw [mem_cover,mem_ends]
  constructor
  · rintro ⟨j,hj,_,r,s,p⟩
    have := p.positive
    have he : j = 1 := by omega
    exact ⟨_,_,he ▸ p⟩
  · exact fun hr => ⟨1,le_rfl,by exact ⟨0,rfl⟩,hr⟩

include sy hg in
theorem cover_step (ho : Odd i) (hi : i+2 ≤ h) :
    ((cover E (i+2)).card:ℝ) = (cover E i).card + mass E (i+2) := by
  obtain ⟨k,hk⟩ := ho
  have hu : cover E (i+2) = cover E i ∪ ends E (i+2) := by
    ext ⟨x,y⟩
    rw [mem_union,mem_ends,mem_cover,mem_cover]
    constructor
    · rintro ⟨j,hj,⟨l,hl⟩,u⟩
      by_cases he : j = i+2
      · exact .inr (he ▸ u)
      exact .inl ⟨j,by omega,⟨l,hl⟩,u⟩
    · rintro (⟨j,hj,ho,p⟩|u)
      · exact ⟨j,by omega,ho,p⟩
      exact ⟨_,le_rfl,⟨k+1,by omega⟩,u⟩
  have hd : Disjoint (cover E i) (ends E (i+2)) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ ha hb
    obtain ⟨j,hj,_,r,s,p⟩ := mem_cover.mp ha
    obtain ⟨a,b,t⟩ := mem_ends.mp hb
    have := hg.length_eq sy p t (by omega)
    omega
  rw [hu,card_union_of_disjoint hd,Nat.cast_add, ends_card sy hg hi]

end GirthCycles.Bounded
end

/- Deficit -/
/-! Every missing short path costs many potential long paths. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {h i j : ℕ} {x r s y : V}
  {q : ℝ} {side : V → Bool}

def opp (side : V → Bool) : Finset (V × V) :=
  univ.filter (fun a => side a.1 ≠ side a.2)

@[simp] theorem mem_opp : (x,y) ∈ opp side ↔ side x ≠ side y := by simp [opp]

theorem opp_card (side : V → Bool) :
    2 * ((opp side).card:ℝ) ≤ (Fintype.card V:ℝ)^2 := by
  let A := univ.filter (fun x => side x = true)
  let B := univ.filter (fun x => ¬side x = true)
  have he : opp side = A ×ˢ B ∪ B ×ˢ A := by
    ext ⟨x,y⟩
    simp only [mem_opp,mem_union,mem_product,A,B,mem_filter,mem_univ,true_and]
    cases side x <;> cases side y <;> simp
  have hd : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ hp hq
    exact (mem_filter.mp (mem_product.mp hq).1).2 (mem_filter.mp (mem_product.mp hp).1).2
  have hc : A.card + B.card = Fintype.card V :=
    (card_filter_add_card_filter_not (s := univ) (fun x => side x = true)).trans card_univ
  rw [he,card_union_of_disjoint hd,card_product,card_product,← hc]
  push_cast
  nlinarith [sq_nonneg ((A.card:ℝ)-B.card)]

variable (cross : ∀ {a b}, E a b → side a ≠ side b)

omit [Fintype V] in
include cross in
theorem parity (p : Run E i x r s y) : side x ≠ side y ↔ Odd i := by
  induction p with
  | one he => exact iff_of_true (cross he) ⟨0,rfl⟩
  | @step i x y z s t he _ _ ih =>
    have ha : side x ≠ side t ↔ ¬ side y ≠ side t := by
      have hn := cross he
      cases hx : side x <;> cases hy : side y <;> cases ht : side t <;>
        simp [hx,hy] at hn ⊢
    rw [ha,ih]
    constructor
    · intro hi
      obtain (⟨k,hk⟩|ho) := Nat.even_or_odd i
      · exact ⟨k,by omega⟩
      exact (hi ho).elim
    · rintro ⟨k,hk⟩ ⟨l,hl⟩
      omega

include cross in
theorem cover_subset : cover E j ⊆ opp side := by
  rintro ⟨x,y⟩ ha
  obtain ⟨i,_,ho,r,s,p⟩ := mem_cover.mp ha
  have he := parity (x := x) (y := y) (side := side) (E := E) cross p
  exact mem_opp.mpr (he.mpr ho)

def n (q : ℝ) (j : ℕ) := ∑ i ∈ range (j+1), q^i
def deficit (E : V → V → Prop) (q : ℝ) (j : ℕ) :=
  Fintype.card V * (q+1) * q^(j-1) - mass E j

theorem n_step (q : ℝ) (i : ℕ) : n q (i+2) = n q i + (q+1)*q^(i+1) := by
  unfold n
  rw [sum_range_succ,sum_range_succ _ (i+1),pow_succ _ (i+1)]
  ring

theorem edgeMass_le (hd : ∀ a, deg E a ≤ q+1) :
    edgeMass E ≤ Fintype.card V * (q+1) := by
  simpa [edgeMass,mul_add] using sum_le_sum (s := univ) (fun i _ => hd i)

theorem regular_iff (hd : ∀ a, deg E a ≤ q+1) :
    edgeMass E = Fintype.card V * (q+1) ↔ ∀ a, deg E a = q+1 := by
  simpa [edgeMass,mul_add] using sum_eq_sum_iff_of_le (s := univ) (fun i _ => hd i)

variable (sy : ∀ {a b}, E a b → E b a) (hg : HighGirth E h)
  (hd : ∀ a, deg E a ≤ q+1)

include sy hg hd in
theorem mass_le_step (hi : 0 < i) (hi' : i ≤ h+1) :
    mass E (i+1) ≤ mass E i * q := by
  rw [mass_step sy hg hi hi']
  simpa [mass] using sum_le_sum (s := paths E i)
    (fun a _ => show deg E a.1.2 - 1 ≤ q by linarith [hd a.1.2])

include sy hg in
theorem mass_eq (hr : ∀ a, deg E a = q+1) (hi : 0 < i) (hi' : i ≤ h+2) :
    mass E i = Fintype.card V * (q+1) * q^(i-1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst i
      simp [mass_one,edgeMass,hr,mul_add]
    have hstep : mass E (i+1) = mass E i * q := by
      rw [mass_step sy hg (by omega) (by omega)]
      simp [hr,mass]
    rw [hstep,ih (by omega) (by omega),mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    rfl

include sy hg hd in
theorem mass_le_edges (hq : 0 ≤ q) (hi : 0 < i) (hi' : i ≤ h+2) :
    mass E i ≤ edgeMass E * q^(i-1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst i
      simp [mass_one]
    apply (mass_le_step sy hg hd (by omega) (by omega)).trans
    apply (mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) hq).trans
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]

include sy hg hd in
theorem deficit_nn (hq : 0 ≤ q) (hi : 0 < i) (hi' : i ≤ h+2) :
    0 ≤ deficit E q i :=
  sub_nonneg.mpr ((mass_le_edges sy hg hd hq hi hi').trans
    (mul_le_mul_of_nonneg_right (edgeMass_le hd) (pow_nonneg hq _)))

include sy hg hd in
theorem deficit_step (hi : 0 < i) (hi' : i ≤ h+1) :
    deficit E q i * q ≤ deficit E q (i+1) := by
  unfold deficit
  rw [sub_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
  exact sub_le_sub_left (mass_le_step sy hg hd hi hi') _

include sy hg hd in
theorem deficit_double (hq : 0 ≤ q) (hi : 0 < i) (hi' : i ≤ h) :
    deficit E q i * q^2 ≤ deficit E q (i+2) := by
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (deficit_step sy hg hd hi (by omega)) hq).trans
    (deficit_step sy hg hd (by omega) (by omega))

/- The geometric-series bound on all missing short paths. -/
include sy hg hd in
theorem cover_deficit (hq : 0 ≤ q) (ho : Odd i) (hi : i ≤ h) :
    (q^2-1) * (Fintype.card V * n q i - (cover E i).card) ≤ deficit E q i * q^2 := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero =>
    have hh := deficit_nn sy hg hd hq (i := 1) (by decide) (by omega)
    have he : n q 1 = q+1 := by simp [n,sum_range_succ,add_comm]
    change (q^2-1) * (Fintype.card V * n q 1 - (cover E 1).card) ≤ deficit E q 1 * q^2
    rw [he,cover_one,ends_card sy hg (by simpa using hi)]
    unfold deficit at *
    simp only [Nat.sub_self,pow_zero,mul_one] at *
    linarith only [hh]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega] at hi ⊢
    have hstep := deficit_double sy hg hd hq (i := 2*k+1) (by omega) (by omega)
    have prev := ih (by omega)
    rw [cover_step sy hg ⟨k,rfl⟩ hi,n_step]
    have he : deficit E q (2*k+1+2) =
        Fintype.card V * (q+1) * q^(2*k+1+1) - mass E (2*k+1+2) := rfl
    rw [he] at hstep ⊢
    linarith only [prev,hstep]

include cross sy hg hd in
theorem missing_le (hq : 1 ≤ q) (ho : Odd h) (hv : (Fintype.card V:ℝ) = 2 * n q h) :
    (q^2-1) * ((opp side \ cover E h).card:ℝ) ≤ deficit E q (h+2) := by
  have hsub : cover E h ⊆ opp side := cover_subset cross
  rw [card_sdiff,inter_eq_left.mpr hsub,Nat.cast_sub (card_le_card hsub)]
  have hc : ((opp side).card:ℝ) ≤ Fintype.card V * n q h := by
    have he := opp_card side
    rw [hv] at he ⊢
    nlinarith
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hc (le_refl ((cover E h).card:ℝ)))
    (by nlinarith : 0 ≤ q^2-1)).trans
  apply (cover_deficit sy hg hd (by linarith) ho le_rfl).trans
  exact deficit_double sy hg hd (by linarith) (by obtain ⟨k,hk⟩ := ho;omega) le_rfl

end GirthCycles.Bounded
end

/- Dual -/
/-! Counting pairs of opposite paths. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h i j : ℕ}
  {x r s y z w u v : V} {q : ℝ} {side : V → Bool}

def options (E : V → V → Prop) (h : ℕ) (a : Code V) : Finset (V × V) :=
  univ.filter fun b => Run E (h+2) a.1.1 b.1 b.2 a.1.2 ∧ b.1 ≠ a.2.1 ∧ b.2 ≠ a.2.2

@[simp] theorem mem_options :
    (u,v) ∈ options E h ((x,y),(r,s)) ↔ Run E (h+2) x u v y ∧ u ≠ r ∧ v ≠ s :=
  by simp [options]

def pairs (E : V → V → Prop) (h : ℕ) : Finset ((_ : Code V) × (V × V)) :=
  (paths E (h+2)).sigma (options E h)

def pairMass (E : V → V → Prop) (h : ℕ) : ℝ := (pairs E h).card

theorem pairMass_sum : pairMass E h = ∑ a ∈ paths E (h+2), ((options E h a).card : ℝ) := by
  simp only [pairMass,pairs,card_sigma,Nat.cast_sum]

omit [Fintype V] in
theorem erase_one {a : V} {A : Finset V} (ha : a ∈ A) :
    ((A.erase a).card:ℝ) = (A.card:ℝ)-1 := by
  rw [card_erase_of_mem ha,Nat.cast_sub (card_pos.mpr ⟨_,ha⟩),Nat.cast_one]

def doubleErase (E : V → V → Prop) (x r z : V) := ((nbr E x).erase r).erase z

theorem double_card (hr : E x r) (hz : E x z) (hne : r ≠ z) :
    ((doubleErase E x r z).card:ℝ) = deg E x - 2 := by
  unfold doubleErase deg
  rw [erase_one (mem_erase.mpr ⟨hne.symm,mem_nbr.mpr hz⟩), erase_one (mem_nbr.mpr hr)]
  ring

variable (sy : ∀ {a b}, E a b → E b a)
  (cross : ∀ {a b}, E a b → side a ≠ side b)
  (hg : HighGirth E h) (hd : ∀ a, deg E a ≤ q+1)

include sy hd in
theorem options_all {a : Code V} (ha : a ∈ paths E (h+2)) :
    ((options E h a).card:ℝ) ≤ q^2 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  have p := mem_paths.mp ha
  have hu : options E h ((x,y),(r,s)) ⊆ (nbr E x).erase r ×ˢ (nbr E y).erase s := by
    rintro ⟨u,v⟩ hv
    obtain ⟨t,hr,hs⟩ := mem_options.mp hv
    exact mem_product.mpr ⟨mem_erase.mpr ⟨hr,mem_nbr.mpr t.start⟩,
      mem_erase.mpr ⟨hs,mem_nbr.mpr (sy t.finish)⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hu)).trans
  rw [card_product,Nat.cast_mul,sq]
  have hs : ∀ {x y}, E x y → (((nbr E x).erase y).card:ℝ) ≤ q := by
    intro a b he
    rw [erase_one (mem_nbr.mpr he)]
    exact sub_le_iff_le_add.mpr (hd a)
  exact mul_le_mul (hs p.start) (hs (sy p.finish)) (by positivity)
    (le_trans (by positivity) (hs p.start))

include sy hg in
theorem options_le (_p : Run E (h+2) x r s y) (t : Run E h x z w y) :
    options E h ((x,y),(r,s)) ⊆ doubleErase E x r z ×ˢ doubleErase E y s w := by
  rintro ⟨u,v⟩ hv
  obtain ⟨a,hr,hs⟩ := mem_options.mp hv
  exact mem_product.mpr
    ⟨mem_erase.mpr ⟨hg.excludes_first sy t a,mem_erase.mpr ⟨hr,mem_nbr.mpr a.start⟩⟩,
     mem_erase.mpr ⟨hg.excludes_first sy (t.reverse sy) (a.reverse sy),
       mem_erase.mpr ⟨hs,mem_nbr.mpr (sy a.finish)⟩⟩⟩

include sy hg hd in
theorem options_good (ho : Odd h) {a : Code V} (ha : a ∈ paths E (h+2))
    (hc : a.1 ∈ cover E h) : ((options E h a).card:ℝ) ≤ (q-1)^2 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  obtain ⟨j,hj,ho',z,w,t⟩ := mem_cover.mp hc
  have p := mem_paths.mp ha
  have hlen := hg.outer_length sy ho p t hj ho'
  subst j
  apply (Nat.cast_le.mpr (card_le_card (options_le sy hg p t))).trans
  rw [card_product,Nat.cast_mul,sq]
  have ha' : ∀ {x r z}, E x r → E x z → r ≠ z → ((doubleErase E x r z).card:ℝ) ≤ q-1 := by
    intro a b c hb hc hn
    rw [double_card hb hc hn]
    linarith [hd a]
  have hl := ha' p.start t.start (hg.excludes_first sy t p)
  have hr := ha' (sy p.finish) (sy t.finish)
    (hg.excludes_first sy (t.reverse sy) (p.reverse sy))
  exact mul_le_mul hl hr (by positivity) (le_trans (by positivity) hl)

include sy hg cross in
theorem options_regular (ho : Odd h) (hr : ∀ a, deg E a = q+1)
    (hc : opp side ⊆ cover E h) {a : Code V} (ha : a ∈ paths E (h+2)) :
    ((options E h a).card:ℝ) = (q-1)^2 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  have p := mem_paths.mp ha
  have hpar := parity (side := side) (E := E) cross p
  have hxy := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
  obtain ⟨j,hj,ho',z,w,t⟩ := mem_cover.mp (hc (mem_opp.mpr hxy))
  have hlen := hg.outer_length sy ho p t hj ho'
  subst j
  have eq : options E h ((x,y),(r,s)) = doubleErase E x r z ×ˢ doubleErase E y s w := by
    apply Subset.antisymm (options_le sy hg p t)
    rintro ⟨u,v⟩ hv
    obtain ⟨hu,hv⟩ := mem_product.mp hv
    obtain ⟨huz,hu⟩ := mem_erase.mp hu
    obtain ⟨hvw,hv⟩ := mem_erase.mp hv
    obtain ⟨hur,hxu⟩ := mem_erase.mp hu
    obtain ⟨hvs,hyv⟩ := mem_erase.mp hv
    have eu := mem_nbr.mp hxu
    have ev := mem_nbr.mp hyv
    have huv : side u ≠ side v := by
      have h1 := cross eu
      have h2 := cross ev
      intro e
      rw [← e] at h2
      have : side x = side y := by
        cases hx : side x <;> cases hy : side y <;> cases hu : side u <;>
          simp [hx,hy,hu] at h1 h2 ⊢
      exact hxy this
    exact mem_options.mpr ⟨(hg.bridge sy ho t).mpr
      ⟨eu,sy ev,huz,hvw,mem_cover.mp (hc (mem_opp.mpr huv))⟩,hur,hvs⟩
  rw [eq,card_product,Nat.cast_mul,
    double_card p.start t.start (hg.excludes_first sy t p),
    double_card (sy p.finish) (sy t.finish) (hg.excludes_first sy (t.reverse sy) (p.reverse sy)),
    hr,hr]
  ring

end GirthCycles.Bounded
end

/- Charge -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b}, E a b → E b a)
  (cross : ∀ {a b}, E a b → side a ≠ side b)
  (hg : HighGirth E h) (hd : ∀ a, deg E a ≤ q+1)

def bad (E : V → V → Prop) (h : ℕ) :=
  (paths E (h+2)).filter fun a => a.1 ∉ cover E h

include sy cross hd in
theorem bad_card (ho : Odd h) :
    ((bad E h).card:ℝ) ≤ ((opp side \ cover E h).card:ℝ) * (q+1)^2 := by
  let B := opp side \ cover E h
  let F : (V × V) → Finset (V × V) := fun p => (nbr E p.1) ×ˢ (nbr E p.2)
  have hm : (bad E h).card ≤ (B.sigma F).card := by
    apply card_le_card_of_injOn (fun a => ⟨a.1,a.2⟩)
    · rintro ⟨⟨x,y⟩,r,s⟩ ha
      obtain ⟨hp,hc⟩ := mem_filter.mp ha
      have p := mem_paths.mp hp
      have hpar := parity (side := side) (E := E) cross p
      have hs := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
      exact mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_opp.mpr hs,hc⟩,
        mem_product.mpr ⟨mem_nbr.mpr p.start,mem_nbr.mpr (sy p.finish)⟩⟩
    · intro a _ b _ he
      exact congrArg (fun p : ((_ : V × V) × (V × V)) => (p.1,p.2)) he
  apply (Nat.cast_le.mpr hm).trans
  rw [card_sigma,Nat.cast_sum]
  have hu (p : V × V) : ((F p).card:ℝ) ≤ (q+1)^2 := by
    unfold F
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hd _) (hd _) (by positivity)
      (le_trans (by unfold deg;positivity) (hd p.1))
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := B) (fun a _ => hu a)

include sy hd in
theorem pair_crude : pairMass E h ≤ mass E (h+2) * q^2 := by
  rw [pairMass_sum]
  simpa only [sum_const,nsmul_eq_mul,mass] using
    sum_le_sum (s := paths E (h+2)) (fun _ ha => options_all sy hd ha)

include sy cross hg hd in
theorem pair_charge (ho : Odd h) (hq : 1 ≤ q) :
    pairMass E h ≤ mass E (h+2) * (q-1)^2 +
      ((opp side \ cover E h).card:ℝ) * (q+1)^2 * (2*q-1) := by
  rw [pairMass_sum]
  have hu (a : Code V) (ha : a ∈ paths E (h+2)) :
      ((options E h a).card:ℝ) ≤ (q-1)^2 + if a.1 ∉ cover E h then 2*q-1 else 0 := by
    split
    · linarith only [options_all sy hd ha]
    · rw [add_zero]
      exact options_good sy hg hd ho ha (by by_contra hh;contradiction)
  apply (sum_le_sum hu).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (bad_card (E := E) (q := q) (h := h) (side := side) sy cross hd ho) (by linarith))

theorem coefficient (hq : 8 ≤ q) :
    7 * ((q+1)^2 * (2*q-1)) ≤ 3 * ((q^2-1)*(q-1)^2) := by
  have he : 3 * ((q^2-1)*(q-1)^2) - 7 * ((q+1)^2 * (2*q-1)) =
    (q+1)*(3*(q-8)^3 + 49*(q-8)^2 + 210*(q-8) + 84) := by ring
  apply sub_nonneg.mp
  rw [he]
  have h : 0 ≤ q - 8 := by linarith
  have hh : 0 ≤ q := by linarith
  positivity

include sy cross hg hd in
theorem pair_refined (ho : Odd h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h) :
    7 * pairMass E h ≤ (4 * mass E (h+2) + 3 * (Fintype.card V * (q+1) * q^(h+1))) * (q-1)^2 := by
  have hh := pair_charge (E := E) (q := q) (h := h) (side := side) sy cross hg hd ho (by linarith only [hq] : 1 ≤ q)
  have hd' := missing_le (E := E) (q := q) (h := h) (side := side) cross sy hg hd (by linarith only [hq] : 1 ≤ q) ho hv
  have hu := mul_le_mul_of_nonneg_left (coefficient hq)
    (Nat.cast_nonneg (α := ℝ) (opp side \ cover E h).card)
  have ht := mul_le_mul_of_nonneg_right hd' (sq_nonneg (q-1))
  unfold deficit at ht
  rw [show h+2-1=h+1 by omega] at ht
  linarith only [hh,hu,ht]

include sy cross hg hd in
theorem cover_full (ho : Odd h) (hq : 1 < q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (hr : ∀ a, deg E a = q+1) :
    opp side ⊆ cover E h := by
  have ht := missing_le (E := E) (q := q) (h := h) (side := side) cross sy hg hd hq.le ho hv
  unfold deficit at ht
  rw [mass_eq sy hg hr (by omega) le_rfl,sub_self] at ht
  intro a ha
  by_contra hbad
  have hc : 0 < ((opp side \ cover E h).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨a,mem_sdiff.mpr ⟨ha,hbad⟩⟩)
  exact ht.not_gt (mul_pos (by nlinarith) hc)

include sy cross hg in
theorem pair_regular (ho : Odd h) (hq : 1 < q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (hr : ∀ a, deg E a = q+1) :
    pairMass E h = Fintype.card V * (q+1) * q^(h+1) * (q-1)^2 := by
  have hc := cover_full (E := E) (q := q) (h := h) (side := side) sy cross hg (fun a => (hr a).le) ho hq hv hr
  rw [pairMass_sum]
  have he := sum_congr (s₁ := paths E (h+2)) rfl
    (fun a ha => options_regular (E := E) (q := q) (h := h) (side := side) sy cross hg ho hr hc (a := a) ha)
  rw [he,sum_const,nsmul_eq_mul]
  change mass E (h+2) * (q-1)^2 = _
  rw [mass_eq sy hg hr (by omega) le_rfl]
  rfl
end GirthCycles.Bounded
end

/- Bound -/
/-! A sharp bound without a regularity hypothesis when the maximum degree
is at most the degree in the comparison example. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded

theorem interpolate {R A q x : ℝ} (hq : 8 ≤ q) (hA : 0 ≤ A)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : R ≤ x*A*q^2) (hf : 7*R ≤ (4*(x*A)+3*A)*(q-1)^2) :
    R ≤ A*(q-1)^2*Real.sqrt x := by
  have ht := Real.sqrt_nonneg x
  have he := Real.sq_sqrt hx0
  rcases le_total (Real.sqrt x) (3/4) with hlo|hhi
  · have h1 : Real.sqrt x * q^2 ≤ (q-1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlo (sq_nonneg q),mul_nonneg
        (show 0 ≤ q-8 by linarith) (show 0 ≤ q by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA ht)
    rw [← he] at hc
    linarith only [h2,hc]
  · have ht1 := Real.sqrt_le_one.mpr hx1
    have h1 : 4*x+3 ≤ 7 * Real.sqrt x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr ht1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (sq_nonneg (q-1)))
    linarith only [h2,hf]

theorem n_pos {q : ℝ} (hq : 0 ≤ q) (i : ℕ) : 0 < n q i := by
  unfold n
  apply sum_pos' (fun j _ => pow_nonneg hq j)
  exact ⟨0,mem_range.mpr (by omega),by simp⟩

variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b}, E a b → E b a)
  (cross : ∀ {a b}, E a b → side a ≠ side b)
  (hg : HighGirth E h) (hd : ∀ a, deg E a ≤ q+1)

def target (q : ℝ) (h : ℕ) : ℝ := 2 * n q h * (q+1) * q^(h+1) * (q-1)^2
def ratio (E : V → V → Prop) (q : ℝ) (h : ℕ) : ℝ := edgeMass E / (2 * n q h * (q+1))

set_option maxHeartbeats 800000 in
include sy cross hg hd in
theorem sharp_pair (ho : Odd h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h) :
    pairMass E h ≤ target q h * Real.sqrt (ratio E q h) ∧
    Real.sqrt (ratio E q h) ≤ 1 ∧
    (pairMass E h = target q h ↔ ∀ a, deg E a = q+1) := by
  have hq' : 0 < q := by linarith
  have hn := n_pos hq'.le h
  have he : 0 ≤ edgeMass E := by unfold edgeMass deg;exact sum_nonneg fun _ _ => by positivity
  have hA : 0 < 2 * n q h * (q+1) := by positivity
  have hA' := edgeMass_le (E:=E) (q:=q) hd
  rw [hv] at hA'
  have hx0 : 0 ≤ ratio E q h := div_nonneg he hA.le
  have hx1 : ratio E q h ≤ 1 := (div_le_one hA).mpr hA'
  have ht := Real.sqrt_le_one.mpr hx1
  have hm : mass E (h+2) ≤ ratio E q h * (2 * n q h * (q+1) * q^(h+1)) := by
    unfold ratio
    rw [← mul_assoc,div_mul_cancel₀ _ hA.ne']
    exact mass_le_edges (E:=E) (q:=q) (h:=h) (i:=h+2) sy hg hd hq'.le (by omega) le_rfl
  have hcr := (pair_crude (q:=q) (E:=E) (h := h) sy hd).trans (mul_le_mul_of_nonneg_right hm (sq_nonneg q))
  have hrf := pair_refined (E := E) (q := q) (h := h) (side := side) sy cross hg hd ho hq hv
  rw [hv] at hrf
  have hrl := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
    (le_refl (3*(2*n q h*(q+1)*q^(h+1))))) (sq_nonneg (q-1))
  have hmain : pairMass E h ≤ target q h * Real.sqrt (ratio E q h) :=
    interpolate (R:=pairMass E h) (x:=ratio E q h) (A:=2*n q h*(q+1)*q^(h+1)) hq (by positivity) hx0 hx1 hcr (hrf.trans hrl)
  refine ⟨hmain,ht,?_,?_⟩
  · intro htop
    have hq1 : 0 < q-1 := by linarith
    have htgt : 0 < target q h := by unfold target;positivity
    rw [htop] at hmain
    have ht1 : 1 ≤ Real.sqrt (ratio E q h) := by
      apply (mul_le_mul_iff_right₀ htgt).mp
      simpa only [mul_one] using hmain
    have hx := Real.sq_sqrt hx0
    rw [le_antisymm ht ht1,one_pow] at hx
    apply (regular_iff (E:=E) (q:=q) hd).mp
    rw [hv]
    exact (div_eq_one_iff_eq hA.ne').mp hx.symm
  · intro hr
    have hh := pair_regular (E := E) (q := q) (h := h) (side := side) sy cross hg ho (by linarith : 1 < q) hv hr
    rw [hv] at hh
    exact hh
end GirthCycles.Bounded
end

/- Leg -/
/-! A walk with its full vertex sequence and a two-ended code. -/
namespace GirthCycles.Bounded
variable {V : Type} {E : V → V → Prop} {h m i j : ℕ}
  {x r s y : V} {a b : ℕ → V}

structure Leg (E : V → V → Prop) (m : ℕ) (a : ℕ → V) : Prop where
  edge : ∀ i, i < m → E (a i) (a (i+1))
  nr : ∀ i, i+2 ≤ m → a i ≠ a (i+2)

theorem Leg.segment (p : Leg E m a) (hi : i < j) (hj : j ≤ m) :
    Run E (j-i) (a i) (a (i+1)) (a (j-1)) (a j) := by
  suffices aux : ∀ len : ℕ, ∀ l, l < j → l+len=j →
      Run E len (a l) (a (l+1)) (a (j-1)) (a j) from aux (j-i) i hi (by omega)
  intro len
  induction len with
  | zero => intros;omega
  | succ k ih =>
    intro l hl hl'
    by_cases hk : k = 0
    · subst k
      rw [show j=l+1 by omega,Nat.add_sub_cancel]
      exact Run.one (p.edge l (by omega))
    exact Run.step (p.edge l (by omega)) (ih (l+1) (by omega) (by omega))
      (p.nr l (by omega))

theorem Leg.run (p : Leg E m a) (hm : 0 < m) :
    Run E m (a 0) (a 1) (a (m-1)) (a m) := p.segment hm le_rfl

theorem realization (p : Run E m x r s y) :
    ∃ a, Leg E m a ∧ a 0 = x ∧ a 1 = r ∧ a (m-1) = s ∧ a m = y := by
  induction p with
  | @one x y he =>
    refine ⟨fun i => if i = 0 then x else y, ⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact he
    · intros;omega
  | @step i x y z s t he p hn ih =>
    obtain ⟨a,ha,h0,h1,hs,ht⟩ := ih
    let b : ℕ → V := fun | 0 => x | i+1 => a i
    refine ⟨b, ⟨?_,?_⟩,rfl,h0,?_,ht⟩
    · rintro (_|k) hk
      · change E x (a 0)
        rwa [h0]
      · exact ha.edge k (by omega)
    · rintro (_|k) hk
      · change x ≠ a 1
        rwa [h1]
      · exact ha.nr k (by omega)
    · have hp := p.positive
      change b i = s
      conv => lhs;arg 1;rw [show i = i-1+1 by omega]
      exact hs

variable (sy : ∀ {u v}, E u v → E v u) (hg : HighGirth E h)

include hg in
theorem Leg.distinct (p : Leg E m a) (hm : m ≤ 2*h) (hi : i ≤ m) (hj : j ≤ m)
    (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hl|hl|hl
  · have u := p.segment hl hj
    rw [he] at u
    have := hg u
    omega
  · exact hl
  have u := p.segment hl hi
  rw [he] at u
  have := hg u
  omega

include sy hg in
theorem leg_eq (p : Leg E (h+2) a) (u : Leg E (h+2) b)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hs : a (h+1) = b (h+1)) (he : a (h+2) = b (h+2)) :
    ∀ j ≤ h+2, a j = b j := by
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    by_cases hj0 : j = 0
    · subst j;exact h1
    by_cases hj1 : j = h+1
    · subst j;exact he
    have pa := p.segment (show j < h+1 by omega) (by omega)
    rw [ih (by omega),hs] at pa
    exact hg.first_eq sy pa (u.segment (show j < h+1 by omega) (by omega)) (by omega)

/- Different first and last neighbors force disjoint interiors. -/
include sy hg in
theorem only_ends (hh : 2 ≤ h) (p : Leg E (h+2) a) (u : Leg E (h+2) b)
    (h0 : a 0 = b 0) (h1 : a 1 ≠ b 1)
    (hs : a (h+1) ≠ b (h+1)) (he : a (h+2) = b (h+2))
    (hi : i ≤ h+2) (hj : j ≤ h+2) (hit : a i = b j) :
    i = 0 ∧ j = 0 ∨ i = h+2 ∧ j = h+2 := by
  by_cases hi0 : i = 0
  · subst i
    exact .inl ⟨rfl,u.distinct hg (by omega) hj (by omega) (hit.symm.trans h0)⟩
  by_cases hj0 : j = 0
  · subst j
    exact .inl ⟨p.distinct hg (by omega) hi (by omega) (hit.trans h0.symm),rfl⟩
  by_cases hi' : i = h+2
  · subst i
    exact .inr ⟨rfl,u.distinct hg (by omega) hj le_rfl (hit.symm.trans he)⟩
  by_cases hj' : j = h+2
  · subst j
    exact .inr ⟨p.distinct hg (by omega) hi le_rfl (hit.trans he.symm),rfl⟩
  exfalso
  by_cases hl : i+j ≤ 2*h
  · have pa := p.segment (show 0 < i by omega) hi
    rw [h0,hit] at pa
    exact h1 (hg.first_eq sy pa (u.segment (show 0 < j by omega) hj) hl)
  have pa := p.segment (show i < h+2 by omega) le_rfl
  rw [hit,he] at pa
  exact hs (hg.last_eq sy pa (u.segment (show j < h+2 by omega) le_rfl) (by omega))

end GirthCycles.Bounded

/- Tour -/
/-! Simple rooted oriented cycles as injective maps on a finite index set. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} {E : V → V → Prop} {h m i j : ℕ}
  {x r s y : V} {a b : ℕ → V} {side : V → Bool}

def point (hm : 0 < m) (f : Fin m → V) (i : ℕ) := if hi : i < m then f ⟨i,hi⟩ else f ⟨0,hm⟩

theorem point_lt (hm : 0 < m) (f : Fin m → V) (hi : i < m) :
    point hm f i = f ⟨i,hi⟩ := dif_pos hi

theorem point_end (hm : 0 < m) (f : Fin m → V) : point hm f m = point hm f 0 := by
  simp [point,hm]

structure IsTour (E : V → V → Prop) (hm : 0 < m) (f : Fin m → V) : Prop where
  injective : Function.Injective f
  adjacent : ∀ i, i < m → E (point hm f i) (point hm f (i+1))

def tours [Fintype V] (E : V → V → Prop) (hm : 0 < m) : Finset (Fin m → V) :=
  univ.filter (IsTour E hm)

@[simp] theorem mem_tours [Fintype V] {hm : 0 < m} {f : Fin m → V} :
    f ∈ tours E hm ↔ IsTour E hm f := by simp [tours]

variable {hm : 0 < m} {f : Fin m → V}

theorem IsTour.eq_index (t : IsTour E hm f) (hi : i < m) (hj : j < m)
    (he : point hm f i = point hm f j) : i = j := by
  rw [point_lt _ _ hi,point_lt _ _ hj] at he
  exact congrArg Fin.val (t.injective he)

theorem IsTour.leg (t : IsTour E hm f) (hm3 : 3 ≤ m) : Leg E m (point hm f) := by
  refine ⟨t.adjacent,?_⟩
  intro i hi he
  rcases lt_or_eq_of_le hi with hlt|heq
  · have := t.eq_index (by omega) hlt he
    omega
  · rw [heq,point_end] at he
    have := t.eq_index (by omega) hm he
    omega

theorem Leg.tour (p : Leg E m a) (h0 : a m = a 0) (hm : 0 < m)
    (hinj : ∀ i < m, ∀ j < m, a i = a j → i = j) :
    IsTour E hm (fun i => a i.val) := by
  refine ⟨fun i j he => Fin.ext (hinj i i.isLt j j.isLt he),?_⟩
  intro i hi
  rw [point_lt _ _ hi]
  by_cases hh : i+1 < m
  · rw [point_lt _ _ hh]
    exact p.edge i hi
  · have he := p.edge i hi
    rw [show i+1=m by omega,h0] at he
    rw [show i+1=m by omega,point_end,point_lt _ _ hm]
    exact he

def GirthAtLeast (E : V → V → Prop) (g : ℕ) :=
  ∀ m, 3 ≤ m → m < g → ∀ hm : 0 < m, ∀ f : Fin m → V, ¬ IsTour E hm f

theorem high_of_girth (cross : ∀ {a b}, E a b → side a ≠ side b)
    (g : GirthAtLeast E (2*h+2)) : HighGirth E h := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x r s t
    obtain ⟨a,p,h0,_,_,he⟩ := realization t
    have hclosed := he.trans h0.symm
    by_contra! hsmall
    have hp := t.positive
    have hm3 : 3 ≤ m := by
      by_contra! hm
      rcases (by omega : m = 1 ∨ m = 2) with h1|h2
      · subst m
        have u := cross (p.edge 0 (by decide))
        exact u (congrArg side hclosed.symm)
      · subst m
        exact p.nr 0 (by decide) hclosed.symm
    apply g m hm3 (by omega) hp _ (p.tour hclosed hp ?_)
    have hu : ∀ i j, i < j → j < m → a i = a j → False := by
      intro i j hij hj hit
      have w := p.segment hij hj.le
      rw [hit] at w
      have := ih (j-i) (by omega) w
      omega
    intro i hi j hj he'
    rcases lt_trichotomy i j with h|h|h
    · exact (hu i j h hj he').elim
    · exact h
    exact (hu j i h hi he'.symm).elim

end GirthCycles.Bounded
end

/- Paste -/
namespace GirthCycles.Bounded
variable {V : Type} {E : V → V → Prop} {h m i j : ℕ}
  {a b : ℕ → V}

structure Opposing (E : V → V → Prop) (h : ℕ) (a b : ℕ → V) : Prop where
  pa : Leg E (h+2) a
  pb : Leg E (h+2) b
  commonStart : a 0 = b 0
  first : a 1 ≠ b 1
  last : a (h+1) ≠ b (h+1)
  commonEnd : a (h+2) = b (h+2)

def paste (h : ℕ) (a b : ℕ → V) (i : ℕ) : V :=
  if i ≤ h+2 then a i else b (2*(h+2)-i)

lemma paste_left (hi : i ≤ h+2) : paste h a b i = a i := if_pos hi

lemma Opposing.right (p : Opposing E h a b) (hi : h+2 ≤ i) :
    paste h a b i = b (2*(h+2)-i) := by
  rcases hi.eq_or_lt with he|hl
  · subst i
    rw [paste_left le_rfl,show 2*(h+2)-(h+2) = h+2 by omega,p.commonEnd]
  exact if_neg hl.not_ge

lemma Opposing.closed (p : Opposing E h a b) : paste h a b (2*(h+2)) = paste h a b 0 := by
  rw [p.right (by omega),paste_left (by omega),Nat.sub_self,p.commonStart]

variable (sy : ∀ {u v}, E u v → E v u) (hg : HighGirth E h)

include sy in
lemma Opposing.join (p : Opposing E h a b) : Leg E (2*(h+2)) (paste h a b) := by
  constructor
  · intro i hi
    by_cases hl : i < h+2
    · rw [paste_left hl.le,paste_left hl]
      exact p.pa.edge i hl
    rw [p.right (by omega),p.right (by omega)]
    have hh := sy (p.pb.edge (2*(h+2)-(i+1)) (by omega))
    rwa [show 2*(h+2)-(i+1)+1=2*(h+2)-i by omega] at hh
  · intro i hi
    by_cases hl : i+2 ≤ h+2
    · rw [paste_left (by omega),paste_left hl]
      exact p.pa.nr i hl
    by_cases hr : h+2 ≤ i
    · rw [p.right hr,p.right (by omega)]
      have hh := (p.pb.nr (2*(h+2)-(i+2)) (by omega)).symm
      rwa [show 2*(h+2)-(i+2)+2=2*(h+2)-i by omega] at hh
    rw [paste_left (by omega),p.right (by omega),show 2*(h+2)-(i+2)=h+1 by omega,
      show i=h+1 by omega]
    exact p.last

include sy hg in
lemma Opposing.full (p : Opposing E h a b) (hh : 2 ≤ h) :
    IsTour E (by omega : 0 < 2*(h+2)) (fun i => paste h a b i.val) := by
  apply (p.join sy).tour p.closed
  intro i hi j hj he
  by_cases hi' : i ≤ h+2
  · rw [paste_left hi'] at he
    by_cases hj' : j ≤ h+2
    · rw [paste_left hj'] at he
      exact p.pa.distinct hg (by omega) hi' hj' he
    rw [p.right (by omega)] at he
    have := only_ends sy hg hh p.pa p.pb p.commonStart p.first p.last p.commonEnd
      hi' (by omega : 2*(h+2)-j ≤ h+2) he
    omega
  rw [p.right (by omega)] at he
  by_cases hj' : j ≤ h+2
  · rw [paste_left hj'] at he
    have := only_ends sy hg hh p.pa p.pb p.commonStart p.first p.last p.commonEnd
      hj' (by omega : 2*(h+2)-i ≤ h+2) he.symm
    omega
  rw [p.right (by omega)] at he
  have := p.pb.distinct hg (by omega) (by omega : 2*(h+2)-i ≤ h+2)
    (by omega : 2*(h+2)-j ≤ h+2) he
  omega

variable {f : Fin (2*(h+2)) → V}

def forward (f : Fin (2*(h+2)) → V) := point (by omega : 0 < 2*(h+2)) f

def backward (f : Fin (2*(h+2)) → V) (i : ℕ) := forward f (2*(h+2)-i)

lemma backward_zero : backward f 0 = forward f 0 := point_end _ _

lemma backward_end : backward f (h+2) = forward f (h+2) := by
  unfold backward
  rw [show 2*(h+2)-(h+2)=h+2 by omega]

include sy in
lemma IsTour.split (p : IsTour E (by omega : 0 < 2*(h+2)) f) : Opposing E h (forward f) (backward f) := by
  have t : Leg E (2*(h+2)) (forward f) := p.leg (by omega)
  refine ⟨⟨fun i hi => t.edge i (by omega),fun i hi => t.nr i (by omega)⟩,
    ⟨?_,?_⟩,backward_zero.symm,?_,?_,backward_end.symm⟩
  · intro i hi
    have u := sy (t.edge (2*(h+2)-(i+1)) (by omega))
    rw [show 2*(h+2)-(i+1)+1=2*(h+2)-i by omega] at u
    exact u
  · intro i hi
    have u := (t.nr (2*(h+2)-(i+2)) (by omega)).symm
    rw [show 2*(h+2)-(i+2)+2=2*(h+2)-i by omega] at u
    exact u
  · intro he
    have := p.eq_index (by omega : 1 < 2*(h+2)) (by omega : 2*(h+2)-1 < 2*(h+2)) he
    omega
  · intro he
    have := p.eq_index (by omega : h+1 < 2*(h+2)) (by omega : 2*(h+2)-(h+1) < 2*(h+2)) he
    omega

lemma forward_paste (hi : i ≤ h+2) :
    forward (fun j : Fin (2*(h+2)) => paste h a b j.val) i = a i := by
  unfold forward
  rw [point_lt _ _ (by omega)]
  exact paste_left hi

lemma Opposing.backward_paste (p : Opposing E h a b) (hi : i ≤ h+2) :
    backward (fun j : Fin (2*(h+2)) => paste h a b j.val) i = b i := by
  by_cases hi0 : i = 0
  · subst i
    rw [backward_zero,forward_paste (by omega),p.commonStart]
  unfold backward forward
  rw [point_lt _ _ (by omega)]
  change paste h a b (2*(h+2)-i) = _
  rw [p.right (by omega),show 2*(h+2)-(2*(h+2)-i)=i by omega]
end GirthCycles.Bounded

/- Cycles -/
/-! The six recorded vertices determine the cycle, and every counted pair
of opposing paths gives a simple cycle. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {a b : ℕ → V} {f g : Fin (2*(h+2)) → V}

def code (f : Fin (2*(h+2)) → V) : ((_ : Code V) × (V × V)) :=
  ⟨((forward f 0,forward f (h+2)),(forward f 1,forward f (h+1))),
    (backward f 1,backward f (h+1))⟩

variable (sy : ∀ {u v}, E u v → E v u) (hg : HighGirth E h)

include sy in
theorem code_mem (p : IsTour E (by omega : 0 < 2*(h+2)) f) : code f ∈ pairs E h := by
  have u := p.split sy
  have pb := u.pb.run (by omega)
  rw [← u.commonStart,← u.commonEnd] at pb
  exact mem_sigma.mpr ⟨mem_paths.mpr (u.pa.run (by omega)),
    mem_options.mpr ⟨pb,u.first.symm,u.last.symm⟩⟩

include sy hg in
omit [Fintype V] in
theorem code_inj (p : IsTour E (by omega : 0 < 2*(h+2)) f)
    (u : IsTour E (by omega : 0 < 2*(h+2)) g)
    (he : code f = code g) : f = g := by
  have hf := p.split sy
  have hg' := u.split sy
  have e0 := congrArg (fun x : ((_ : Code V) × (V × V)) => x.1.1.1) he
  have em := congrArg (fun x : ((_ : Code V) × (V × V)) => x.1.1.2) he
  have e1 := congrArg (fun x : ((_ : Code V) × (V × V)) => x.1.2.1) he
  have es := congrArg (fun x : ((_ : Code V) × (V × V)) => x.1.2.2) he
  have e1' := congrArg (fun x : ((_ : Code V) × (V × V)) => x.2.1) he
  have es' := congrArg (fun x : ((_ : Code V) × (V × V)) => x.2.2) he
  have ha := leg_eq sy hg hf.pa hg'.pa e0 e1 es em
  have hb := leg_eq sy hg hf.pb hg'.pb
    (hf.commonStart.symm.trans (e0.trans hg'.commonStart)) e1' es'
    (hf.commonEnd.symm.trans (em.trans hg'.commonEnd))
  funext i
  suffices eq : forward f i.val = forward g i.val by
    unfold forward at eq
    rw [point_lt _ _ i.isLt,point_lt _ _ i.isLt] at eq
    exact eq
  by_cases hi : i.val ≤ h+2
  · exact ha i.val hi
  have hh := hb (2*(h+2)-i.val) (by omega)
  unfold backward at hh
  rw [show 2*(h+2)-(2*(h+2)-i.val)=i.val by omega] at hh
  exact hh

include sy hg in
theorem code_surj (hh : 2 ≤ h) (w : (_ : Code V) × (V × V)) (hw : w ∈ pairs E h) :
    ∃ f : Fin (2*(h+2)) → V, IsTour E (by omega : 0 < 2*(h+2)) f ∧ code f = w := by
  rcases w with ⟨⟨⟨x,y⟩,r,s⟩,u,v⟩
  obtain ⟨ha,hb⟩ := mem_sigma.mp hw
  obtain ⟨p,hur,hvs⟩ := mem_options.mp hb
  obtain ⟨a,pa,ax,ar,as',ay⟩ := realization (mem_paths.mp ha)
  obtain ⟨b,pb,bx,bu,bv,by'⟩ := realization p
  have hleg : Opposing E h a b := by
    refine ⟨pa,pb,ax.trans bx.symm,?_,?_,ay.trans by'.symm⟩
    · rw [ar,bu]
      exact hur.symm
    · change a (h+2-1) ≠ b (h+2-1)
      rw [as',bv]
      exact hvs.symm
  refine ⟨_,hleg.full sy hg hh,?_⟩
  unfold code
  rw [forward_paste (by omega),forward_paste le_rfl,forward_paste (by omega),
    forward_paste (by omega),hleg.backward_paste (by omega),hleg.backward_paste (by omega)]
  change a (h+1) = s at as'
  change b (h+1) = v at bv
  rw [ax,ay,ar,as',bu,bv]

def tourMass (E : V → V → Prop) (h : ℕ) : ℝ :=
  (tours E (by omega : 0 < 2*(h+2))).card

include sy hg in
theorem cycle_count (hh : 2 ≤ h) : tourMass E h = pairMass E h := by
  unfold tourMass pairMass
  congr 1
  refine card_bij (fun f _ => code f) ?_ ?_ ?_
  · exact fun f hf => code_mem sy (mem_tours.mp hf)
  · exact fun f hf g hg' he => code_inj sy hg (mem_tours.mp hf) (mem_tours.mp hg') he
  intro w hw
  obtain ⟨f,hf,he⟩ := code_surj sy hg hh w hw
  exact ⟨f,mem_tours.mpr hf,he⟩

end GirthCycles.Bounded
end

/- Graph -/
/-! The graph theorem for bounded maximum degree. There is no input distribution,
walk encoding, regularity condition, or assumption that a polygon exists. -/
noncomputable section
namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}

/-- For any odd h ≥ 3 and q ≥ 8, a bipartite graph of order
2(1+q+…+q^h), girth at least 2h+2, and maximum degree at most q+1
has the sharp rooted oriented cycle bound at length 2h+4,
with an edge penalty. Equality in the outer bound is exactly regularity. -/
theorem sharp_bounded (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2))
    (hd : ∀ a, deg E a ≤ q+1) :
    tourMass E h ≤ target q h * Real.sqrt (ratio E q h) ∧
    Real.sqrt (ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ ∀ a, deg E a = q+1) := by
  have hg : HighGirth E h := high_of_girth (E := E) (h := h) (side := side) cross g
  rw [cycle_count sy hg (by omega)]
  exact sharp_pair (E := E) (h := h) (side := side) (q := q) sy cross hg hd ho hq hv

/-- The exact enumeration for regular graphs holds already at q > 1. -/
theorem regular_count (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2))
    (hr : ∀ a, deg E a = q+1) : tourMass E h = target q h := by
  have hg : HighGirth E h := high_of_girth (E := E) (h := h) (side := side) cross g
  rw [cycle_count sy hg (by omega),
    pair_regular (E := E) (h := h) (side := side) (q := q) sy cross hg ho hq hv hr,hv]
  rfl

end GirthCycles.Bounded
end

/- Price -/
/-! A reciprocal weight for incident edges. -/
noncomputable section
open Real
namespace GirthCycles.Bounded

def price (q a : ℝ) : ℝ := (q^2+(q-2)*a)/(a*(q-2+a))
def fee (q t : ℝ) : ℝ := (price q (√t))^2

variable {q a b u v t z : ℝ}

theorem price_pos (hq : 8 ≤ q) (ha : 1 ≤ a) : 0 < price q a := by
  have : 0 < q-2 := by linarith
  have : 0 < a := by linarith
  unfold price
  positivity

theorem price_pair (hq : 8 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : a*b ≤ q^2) : 1 ≤ price q a * price q b := by
  have hq2 : 0 < q-2 := by linarith
  have hq' : 0 < q := by linarith
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  unfold price
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  have hh := mul_nonneg (sub_nonneg.mpr hp)
    (show 0 ≤ q^2 + a*b + (q-2)*(a+b) by positivity)
  linarith only [hh]

theorem price_good (hq : 8 ≤ q) (ha : 1 ≤ a) : price q a * (a-1) ≤ q-1 := by
  have : 0 < q-2 := by linarith
  have : 0 < a := by linarith
  unfold price
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (q-a)]

theorem price_all (hq : 8 ≤ q) (ha : 1 ≤ a) : price q a * a ≤ q+2 := by
  have : 0 < q-2 := by linarith
  have ha' : 0 < a := by linarith
  unfold price
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha'.le (show 0 ≤ 4*(a-1) by linarith)]

theorem price_far (hq : 8 ≤ q) (ha : 3*q ≤ a) : price q a * a ≤ q-1 := by
  have : 0 < q-2 := by linarith
  have ha' : 0 < a := by linarith
  unfold price
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg ha'.le (show 0 ≤ a-3*q+2 by linarith)]

theorem fee_nonneg (q t : ℝ) : 0 ≤ fee q t := sq_nonneg _

theorem fee_all (hq : 8 ≤ q) (hp : 1 ≤ t) : fee q t * t ≤ (q+2)^2 := by
  have hs : 1 ≤ √t := Real.one_le_sqrt.mpr hp
  have hh := price_all hq hs
  have hle := pow_le_pow_left₀ (mul_nonneg (price_pos hq hs).le (Real.sqrt_nonneg _)) hh 2
  rw [mul_pow,Real.sq_sqrt (by linarith)] at hle
  exact hle

theorem fee_far (hq : 8 ≤ q) (hp : 9*q^2 ≤ t) : fee q t * t ≤ (q-1)^2 := by
  have hs : 3*q ≤ √t := Real.le_sqrt_of_sq_le (by linarith)
  have hh := price_far hq hs
  have hle := pow_le_pow_left₀
    (mul_nonneg (price_pos hq (show 1 ≤ √t by linarith)).le (Real.sqrt_nonneg _)) hh 2
  rw [mul_pow,Real.sq_sqrt (by nlinarith)] at hle
  exact hle

theorem fee_good (hq : 8 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    fee q (u*v) * ((u-1)*(v-1)) ≤ (q-1)^2 := by
  have ht : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu hv
  have hs : 1 ≤ √(u*v) := Real.one_le_sqrt.mpr ht
  have he := Real.sq_sqrt (show 0 ≤ u*v by linarith)
  have ham : 2*√(u*v) ≤ u+v := by nlinarith [sq_nonneg (u-v),Real.sqrt_nonneg (u*v)]
  have hle : (u-1)*(v-1) ≤ (√(u*v)-1)^2 := by linarith
  apply (mul_le_mul_of_nonneg_left hle (fee_nonneg q _)).trans
  unfold fee
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (price_pos hq hs).le (sub_nonneg.mpr hs))
    (price_good hq hs) _

theorem fee_pair (hq : 8 ≤ q) (ht : 1 ≤ t) (hz : 1 ≤ z) (hp : t*z ≤ q^2*q^2) :
    2 ≤ fee q t + fee q z := by
  have ht' : 1 ≤ √t := Real.one_le_sqrt.mpr ht
  have hz' : 1 ≤ √z := Real.one_le_sqrt.mpr hz
  have hs : √t*√z ≤ q^2 := by
    rw [← Real.sqrt_mul (by linarith)]
    have := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_mul_self (sq_nonneg _)] at this
    exact this
  have he := price_pair hq ht' hz' hs
  unfold fee
  linarith only [he,sq_nonneg (price q (√t)-price q (√z))]

theorem fraction (hq : 8 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : u*v ≤ q^2) :
    2 ≤ (q+1)/(u+1) + (q+1)/(v+1) ∧
      (2 = (q+1)/(u+1) + (q+1)/(v+1) → u = q) := by
  have h1 : 0 < u+1 := by linarith
  have h2 : 0 < v+1 := by linarith
  have hm := Real.sqrt_nonneg (u*v)
  have he := Real.sq_sqrt (mul_nonneg hu hv)
  have he' : √(u*v) ≤ q := by nlinarith
  have h3 : 2*√(u*v) ≤ u+v := by nlinarith [sq_nonneg (u-v)]
  have h4 : 0 ≤ (q-1)*(u+v-2*√(u*v)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (q-√(u*v))*(√(u*v)+1) := mul_nonneg (by linarith) (by linarith)
  have hs : (q+1)/(u+1) + (q+1)/(v+1) = ((q+1)*(v+1)+(q+1)*(u+1))/((u+1)*(v+1)) := by
    field_simp
  rw [hs,le_div_iff₀ (mul_pos h1 h2),eq_div_iff (mul_pos h1 h2).ne']
  refine ⟨by linarith only [h4,h5,he],?_⟩
  intro hh
  have ha : (q-√(u*v))*(√(u*v)+1) = 0 := by linarith only [hh,h4,h5,he]
  have hb : (q-1)*(u+v-2*√(u*v)) = 0 := by linarith only [hh,h4,h5,he]
  have hc := (mul_eq_zero.mp ha).resolve_right (by linarith)
  have hd := (mul_eq_zero.mp hb).resolve_left (by linarith)
  have hq' : √(u*v) = q := by linarith
  rw [hq'] at hd he
  have hv' : v = 2*q-u := by linarith
  rw [hv'] at he
  nlinarith [sq_nonneg (u-q)]

end GirthCycles.Bounded
end

/- Edge -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ} {x y : V}
  {q : ℝ} {side : V → Bool}

/-- Pointwise bound on the product of forward degrees on each edge. -/
def EdgeCap (E : V → V → Prop) (q : ℝ) :=
  ∀ ⦃x y⦄, E x y → (deg E x - 1)*(deg E y - 1) ≤ q^2

theorem deg_edge (he : E x y) : 1 ≤ deg E x := by
  unfold deg
  exact_mod_cast (show 1 ≤ (nbr E x).card from card_pos.mpr ⟨y,mem_nbr.mpr he⟩)

theorem deg_two (he : E x y) {z : V} (hz : E x z) (hn : y ≠ z) : 2 ≤ deg E x := by
  have hs := Nat.cast_nonneg (α := ℝ) (doubleErase E x y z).card
  rw [double_card he hz hn] at hs
  exact sub_nonneg.mp hs

variable (sy : ∀ {u v}, E u v → E v u)
  (cross : ∀ {u v}, E u v → side u ≠ side v) (hg : HighGirth E h)
  (cap : EdgeCap E q)

include sy cap in
theorem edge_ineq (hq : 8 ≤ q) (he : E x y) :
    2 ≤ (q+1)/deg E x + (q+1)/deg E y ∧
      (2 = (q+1)/deg E x + (q+1)/deg E y → deg E x = q+1) := by
  have hf := fraction hq (sub_nonneg.mpr (deg_edge he))
    (sub_nonneg.mpr (deg_edge (sy he))) (cap he)
  rw [sub_add_cancel,sub_add_cancel] at hf
  exact ⟨hf.1,fun hh => sub_eq_iff_eq_add.mp (hf.2 hh)⟩

include sy in
theorem exchange (f : V → ℝ) : (∑ x, ∑ y ∈ nbr E x, f y) = ∑ x, ∑ _y ∈ nbr E x, f x := by
  unfold nbr
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
    if_congr (Iff.intro sy sy) rfl rfl

include sy cap in
theorem edge_total (hq : 8 ≤ q) :
    edgeMass E ≤ Fintype.card V * (q+1) ∧
    (edgeMass E = Fintype.card V * (q+1) → ∀ a, deg E a = q+1) := by
  let f : V → ℝ := fun x => (q+1)/deg E x
  let P : V → ℝ := fun x => ∑ _y ∈ nbr E x, f x
  have he (x) : P x = deg E x * f x := by simp [P,deg]
  have hs (x) : P x ≤ q+1 := by
    rw [he]
    by_cases hx : deg E x = 0
    · rw [hx,zero_mul]; linarith
    exact le_of_eq (mul_div_cancel₀ _ hx)
  have hu := sum_le_sum (s := univ) (fun x _ => hs x)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  let A : V → ℝ := fun x => ∑ y ∈ nbr E x, (f x + f y)
  let B : V → ℝ := fun x => ∑ _y ∈ nbr E x, (2:ℝ)
  have hb : ∑ x, B x = edgeMass E * 2 := by simp [B,edgeMass,deg,sum_mul]
  have ha : ∑ x, A x = (∑ x, P x) * 2 := by
    unfold A
    rw [show (∑ x, ∑ y ∈ nbr E x, (f x + f y)) =
        (∑ x, ∑ _y ∈ nbr E x, f x) + ∑ x, ∑ y ∈ nbr E x, f y by
          simp only [sum_add_distrib],exchange sy f]
    exact (mul_two _).symm
  have hl (x) (y) (hy : y ∈ nbr E x) : 2 ≤ f x + f y :=
    (edge_ineq sy cap hq (mem_nbr.mp hy)).1
  have hle (x) (_ : x ∈ univ) : B x ≤ A x := sum_le_sum (hl x)
  have hm := sum_le_sum hle
  rw [hb,ha] at hm
  refine ⟨by linarith only [hu,hm],?_⟩
  intro heq x
  have hsat : P x = q+1 := by
    apply (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hs i)).mp _ x (mem_univ x)
    rw [sum_const,card_univ,nsmul_eq_mul]
    linarith only [hu,hm,heq]
  have hex : (nbr E x).Nonempty := by
    by_contra h
    have hx := not_nonempty_iff_eq_empty.mp h
    unfold P at hsat
    rw [hx,sum_empty] at hsat
    linarith
  obtain ⟨y,hy⟩ := hex
  have eqx : B x = A x := by
    apply (sum_eq_sum_iff_of_le hle).mp _ x (mem_univ x)
    rw [hb,ha]
    linarith only [hu,hm,heq]
  exact (edge_ineq sy cap hq (mem_nbr.mp hy)).2
    ((sum_eq_sum_iff_of_le (hl x)).mp eqx y hy)

include sy hg in
theorem extension_sum (hi : 0 < i) (hi' : i ≤ h) :
    mass E (i+2) = ∑ a ∈ paths E i, ∑ z ∈ ext E a, (deg E z - 1) := by
  rw [mass_step sy hg (by omega) (by omega)]
  symm
  rw [sum_sigma' (f := fun (_ : Code V) (z : V) => deg E z - 1)]
  refine sum_bij
    (fun b _ => ((b.1.1.1,b.2),(b.1.2.1,b.1.1.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ hb
    obtain ⟨ha,hz⟩ := mem_sigma.mp hb
    obtain ⟨hn,he⟩ := mem_erase.mp hz
    exact mem_paths.mpr ((mem_paths.mp ha).append (mem_nbr.mp he) hn.symm)
  · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ ha ⟨⟨⟨x',y'⟩,r',s'⟩,z'⟩ hb he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := Prod.mk.inj he |>.imp Prod.mk.inj Prod.mk.inj
    have p := mem_paths.mp (mem_sigma.mp ha).1
    have q := mem_paths.mp (mem_sigma.mp hb).1
    have hs : s = s' := by
      cases i with
      | zero => omega
      | succ i =>
        by_cases hi0 : i = 0
        · subst i
          exact p.length_one.2.trans q.length_one.2.symm
        obtain ⟨a,t,_⟩ := p.tail (by omega)
        obtain ⟨b,u,_⟩ := q.tail (by omega)
        exact hg.last_eq sy t u (by omega)
    subst s'
    rfl
  · rintro ⟨⟨x,z⟩,r,y⟩ hp
    have p := mem_paths.mp hp
    obtain ⟨s,t,hz⟩ := (p.reverse sy).tail hi
    exact ⟨⟨((x,y),(r,s)),z⟩,mem_sigma.mpr
      ⟨mem_paths.mpr (t.reverse sy),mem_erase.mpr ⟨hz,mem_nbr.mpr p.finish⟩⟩,rfl⟩

include sy cap hg in
theorem jump (hi : 0 < i) (hi' : i ≤ h) :
    mass E (i+2) ≤ mass E i * q^2 := by
  rw [extension_sum sy hg hi hi']
  have hu (a) (ha : a ∈ paths E i) : (∑ z ∈ ext E a, (deg E z-1)) ≤ q^2 := by
    rcases (ext E a).eq_empty_or_nonempty with h|h
    · rw [h,sum_empty];exact sq_nonneg _
    have hpos : 0 < ((ext E a).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    have hh (z) (hz : z ∈ ext E a) :
        ((ext E a).card:ℝ) * (deg E z-1) ≤ q^2 := by
      rw [ext_card sy ha]
      exact cap (mem_nbr.mp (mem_erase.mp hz).2)
    have ham := sum_le_sum hh
    rw [← mul_sum,sum_const,nsmul_eq_mul] at ham
    exact (mul_le_mul_iff_right₀ hpos).mp ham
  simpa only [sum_const,nsmul_eq_mul,mass] using sum_le_sum hu

include sy cap hg in
theorem jump_deficit (hi : 0 < i) (hi' : i ≤ h) :
    deficit E q i * q^2 ≤ deficit E q (i+2) := by
  unfold deficit
  rw [sub_mul,mul_assoc,← pow_add,show i-1+2=i+2-1 by omega]
  exact sub_le_sub_left (jump sy hg cap hi hi') _

include sy cap hg in
theorem jump_edges (ho : Odd i) (hi : i ≤ h+2) :
    mass E i ≤ edgeMass E * q^(i-1) := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => simp [mass_one]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega] at hi ⊢
    apply (jump sy hg cap (by omega) (by omega)).trans
    apply (mul_le_mul_of_nonneg_right (ih (by omega)) (sq_nonneg _)).trans
    rw [mul_assoc,← pow_add];exact le_rfl

/- The geometric-series bound on all missing short paths. -/
include sy hg cap in
theorem cover_local (hq : 8 ≤ q) (ho : Odd i) (hi : i ≤ h) :
    (q^2-1) * (Fintype.card V * n q i - (cover E i).card) ≤ deficit E q i * q^2 := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero =>
    have hh : 0 ≤ deficit E q 1 := by simp [deficit,mass_one,(edge_total sy cap hq).1]
    have he : n q 1 = q+1 := by simp [n,sum_range_succ,add_comm]
    change (q^2-1) * (Fintype.card V * n q 1 - (cover E 1).card) ≤ deficit E q 1 * q^2
    rw [he,cover_one,ends_card sy hg (by simpa using hi)]
    unfold deficit at *
    simp only [Nat.sub_self,pow_zero,mul_one] at *
    linarith only [hh]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega] at hi ⊢
    have hstep := jump_deficit sy hg cap (i := 2*k+1) (by omega) (by omega)
    have prev := ih (by omega)
    rw [cover_step sy hg ⟨k,rfl⟩ hi,n_step]
    have he : deficit E q (2*k+1+2) =
        Fintype.card V * (q+1) * q^(2*k+1+1) - mass E (2*k+1+2) := rfl
    rw [he] at hstep ⊢
    linarith only [prev,hstep]

include cross sy hg cap in
theorem missing_local (hq : 8 ≤ q) (ho : Odd h) (hv : (Fintype.card V:ℝ) = 2 * n q h) :
    (q^2-1) * ((opp side \ cover E h).card:ℝ) ≤ deficit E q (h+2) := by
  have hsub : cover E h ⊆ opp side := cover_subset cross
  rw [card_sdiff,inter_eq_left.mpr hsub,Nat.cast_sub (card_le_card hsub)]
  have hc : ((opp side).card:ℝ) ≤ Fintype.card V * n q h := by
    have he := opp_card side
    rw [hv] at he ⊢
    nlinarith
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hc (le_refl ((cover E h).card:ℝ)))
    (by nlinarith : 0 ≤ q^2-1)).trans
  apply (cover_local sy hg cap hq ho le_rfl).trans
  exact jump_deficit sy hg cap (by obtain ⟨k,hk⟩ := ho;omega) le_rfl

end GirthCycles.Bounded
end

/- Rotation -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} {E : V → V → Prop} {h m : ℕ} {q : ℝ}
  {hm : 0 < m} {f : Fin m → V}

def successor (hm : 0 < m) (i : Fin m) : Fin m :=
  if hi : i.val+1 < m then ⟨i.val+1,hi⟩ else ⟨0,hm⟩

theorem successor_bij (hm : 0 < m) : Function.Bijective (successor hm) := by
  apply Finite.injective_iff_bijective.mp
  intro i j he
  have := congrArg Fin.val he
  apply Fin.ext
  unfold successor at this
  split at this <;> split at this <;> simp only at this <;> omega

def turn (hm : 0 < m) (f : Fin m → V) : Fin m → V := fun i => f (successor hm i)

theorem turn_inj (hm : 0 < m) : Function.Injective (turn hm (V := V)) := by
  intro f g he
  funext i
  obtain ⟨j,rfl⟩ := (successor_bij hm).2 i
  exact congrFun he j

theorem point_succ (i : Fin m) : point hm f (i.val+1) = f (successor hm i) := by
  unfold point successor
  split <;> rfl

theorem IsTour.next (t : IsTour E hm f) (i : Fin m) : E (f i) (turn hm f i) := by
  have hh := t.adjacent i i.isLt
  rw [point_lt _ _ i.isLt,point_succ] at hh
  exact hh

theorem IsTour.turn (t : IsTour E hm f) : IsTour E hm (Bounded.turn hm f) := by
  refine ⟨t.injective.comp (successor_bij hm).1,?_⟩
  intro i hi
  rw [point_lt _ _ hi]
  change E _ (point hm _ ((⟨i,hi⟩ : Fin m).val+1))
  rw [point_succ]
  exact t.next (successor hm ⟨i,hi⟩)

variable [Fintype V]

theorem turn_sum (hm : 0 < m) (F : (Fin m → V) → ℝ) :
    ∑ f ∈ tours E hm, F (turn hm f) = ∑ f ∈ tours E hm, F f := by
  have hinj := (turn_inj (V:=V) hm).injOn (s := ↑(tours E hm))
  have he : (tours E hm).image (turn hm) = tours E hm := by
    apply eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact mem_tours.mpr (mem_tours.mp hg).turn
    exact (card_image_of_injOn hinj).ge
  exact ((sum_image (f:=F) hinj).symm).trans (congrArg (fun s => ∑ f ∈ s, F f) he)

def prodDeg (E : V → V → Prop) (p : V × V) := (deg E p.1 - 1)*(deg E p.2 - 1)

def expense (E : V → V → Prop) (q : ℝ) (h : ℕ) :=
  ∑ p ∈ paths E (h+2), fee q (prodDeg E p.1) * (options E h p).card

def tourFee (E : V → V → Prop) (q : ℝ) (f : Fin (2*(h+2)) → V) :=
  fee q (prodDeg E (code f).1.1)

variable (sy : ∀ {u v}, E u v → E v u) (hg : HighGirth E h) (cap : EdgeCap E q)

include sy in
theorem degree_end {a : Code V} (ha : a ∈ paths E (h+2)) (hb : (options E h a).Nonempty) :
    2 ≤ deg E a.1.1 ∧ 2 ≤ deg E a.1.2 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  have p := mem_paths.mp ha
  obtain ⟨⟨u,v⟩,hu⟩ := hb
  obtain ⟨t,hur,hvs⟩ := mem_options.mp hu
  exact ⟨deg_two t.start p.start hur, deg_two (sy t.finish) (sy p.finish) hvs⟩

include sy in
theorem pos_end {f : Fin (2*(h+2)) → V} (p : IsTour E (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 2*(h+2)) f) :
    1 ≤ prodDeg E (code f).1.1 := by
  obtain ⟨ha,hb⟩ := mem_sigma.mp (code_mem sy p)
  have he := degree_end sy ha ⟨_,hb⟩
  exact one_le_mul_of_one_le_of_one_le (by linarith only [he.1] : 1 ≤ deg E (code f).1.1.1-1)
    (by linarith only [he.2] : 1 ≤ deg E (code f).1.1.2-1)

include sy cap in
theorem pair_fee (hq : 8 ≤ q) {f : Fin (2*(h+2)) → V}
    (p : IsTour E (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 2*(h+2)) f) :
    2 ≤ tourFee E q f + tourFee E q (turn (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 2*(h+2)) f) := by
  let hm : 0 < 2*(h+2) := by omega
  have hn (i : ℕ) (hi : i < 2*(h+2)) : E (forward f i) (forward (turn hm f) i) := by
    unfold forward
    rw [point_lt _ _ hi,point_lt _ _ hi]
    exact p.next ⟨i,hi⟩
  apply fee_pair hq (pos_end sy p) (pos_end sy p.turn)
  let u := forward f 0
  let v := forward f (h+2)
  let u' := forward (turn hm f) 0
  let v' := forward (turn hm f) (h+2)
  have hu : E u u' := hn 0 (by omega)
  have hv : E v v' := hn (h+2) (by omega)
  change ((deg E u-1)*(deg E v-1))*((deg E u'-1)*(deg E v'-1)) ≤ _
  rw [mul_mul_mul_comm]
  exact mul_le_mul (cap hu) (cap hv) (mul_nonneg (sub_nonneg.mpr (deg_edge hv))
    (sub_nonneg.mpr (deg_edge (sy hv)))) (sq_nonneg q)

include sy hg in
theorem expense_eq (hh : 2 ≤ h) :
    expense E q h = ∑ f ∈ tours E (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 2*(h+2)), tourFee E q f := by
  let F : ((_ : Code V) × (V × V)) → ℝ := fun w => fee q (prodDeg E w.1.1)
  have he : expense E q h = ∑ w ∈ pairs E h, F w := by
    unfold pairs
    rw [sum_sigma]
    unfold expense
    exact sum_congr rfl fun a _ => by simp [F,mul_comm]
  rw [he]
  symm
  refine sum_bij (fun f _ => code f) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun f hf => code_mem sy (mem_tours.mp hf)
  · exact fun f hf g hg' he => code_inj sy hg (mem_tours.mp hf) (mem_tours.mp hg') he
  intro w hw
  obtain ⟨f,hf,he⟩ := code_surj sy hg hh w hw
  exact ⟨f,mem_tours.mpr hf,he⟩

include sy hg cap in
theorem tour_le_expense (hh : 2 ≤ h) (hq : 8 ≤ q) : tourMass E h ≤ expense E q h := by
  have hu := sum_le_sum (s := tours E (by exact Nat.mul_pos (by decide) (Nat.succ_pos _) : 0 < 2*(h+2)))
    (fun f hf => pair_fee sy cap hq (mem_tours.mp hf))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,turn_sum] at hu
  rw [expense_eq sy hg hh]
  unfold tourMass
  linarith only [hu]

end GirthCycles.Bounded
end

/- Expense -/
/-! Geodesic exclusions and exceptional-pair charging with weights. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b}, E a b → E b a)
  (cross : ∀ {a b}, E a b → side a ≠ side b)
  (hg : HighGirth E h) (cap : EdgeCap E q)

include sy in
theorem option_product {a : Code V} (ha : a ∈ paths E (h+2)) :
    ((options E h a).card:ℝ) ≤ prodDeg E a.1 := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  have p := mem_paths.mp ha
  have hu : options E h ((x,y),(r,s)) ⊆ (nbr E x).erase r ×ˢ (nbr E y).erase s := by
    rintro ⟨u,v⟩ hv
    obtain ⟨t,hr,hs⟩ := mem_options.mp hv
    exact mem_product.mpr ⟨mem_erase.mpr ⟨hr,mem_nbr.mpr t.start⟩,
      mem_erase.mpr ⟨hs,mem_nbr.mpr (sy t.finish)⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hu)).trans
  rw [card_product,Nat.cast_mul,erase_one (mem_nbr.mpr p.start),
    erase_one (mem_nbr.mpr (sy p.finish))]
  exact le_rfl

include sy hg in
theorem option_short {a : Code V} (ho : Odd h) (ha : a ∈ paths E (h+2))
    (hc : a.1 ∈ cover E h) :
    ((options E h a).card:ℝ) ≤ (deg E a.1.1-2)*(deg E a.1.2-2) := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  obtain ⟨j,hj,ho',z,w,t⟩ := mem_cover.mp hc
  have p := mem_paths.mp ha
  have hlen := hg.outer_length sy ho p t hj ho'
  subst j
  apply (Nat.cast_le.mpr (card_le_card (options_le sy hg p t))).trans
  rw [card_product,Nat.cast_mul,
    double_card p.start t.start (hg.excludes_first sy t p),
    double_card (sy p.finish) (sy t.finish) (hg.excludes_first sy (t.reverse sy) (p.reverse sy))]

def exception (E : V → V → Prop) (q : ℝ) (h : ℕ) (a : Code V) :=
  a.1 ∉ cover E h ∧ prodDeg E a.1 ≤ 9*q^2 ∧ 2 ≤ deg E a.1.1 ∧ 2 ≤ deg E a.1.2

include sy in
theorem fee_raw (hq : 8 ≤ q) {a : Code V} (ha : a ∈ paths E (h+2)) :
    fee q (prodDeg E a.1) * (options E h a).card ≤ (q+2)^2 := by
  rcases (options E h a).eq_empty_or_nonempty with h0|hp
  · rw [h0,card_empty,Nat.cast_zero,mul_zero];exact sq_nonneg _
  obtain ⟨hu,hv⟩ := degree_end sy ha hp
  exact (mul_le_mul_of_nonneg_left (option_product sy ha) (fee_nonneg q _)).trans
    (fee_all hq (one_le_mul_of_one_le_of_one_le
      (by linarith : 1 ≤ deg E a.1.1-1) (by linarith : 1 ≤ deg E a.1.2-1)))

include sy hg in
theorem fee_charge (hq : 8 ≤ q) (ho : Odd h) {a : Code V} (ha : a ∈ paths E (h+2)) :
    fee q (prodDeg E a.1) * (options E h a).card ≤
      (q-1)^2 + if exception E q h a then 7*q else 0 := by
  split
  · linarith only [fee_raw sy hq ha,hq]
  rename_i hn
  rw [add_zero]
  rcases (options E h a).eq_empty_or_nonempty with h0|hp
  · rw [h0,card_empty,Nat.cast_zero,mul_zero];exact sq_nonneg _
  obtain ⟨hu,hv⟩ := degree_end sy ha hp
  by_cases hc : a.1 ∈ cover E h
  · apply (mul_le_mul_of_nonneg_left (option_short sy hg ho ha hc) (fee_nonneg q _)).trans
    rw [show deg E a.1.1-2=deg E a.1.1-1-1 by ring,show deg E a.1.2-2=deg E a.1.2-1-1 by ring]
    exact fee_good hq (by linarith) (by linarith)
  have hbig : 9*q^2 ≤ prodDeg E a.1 := le_of_not_ge (fun hle => hn ⟨hc,hle,hu,hv⟩)
  exact (mul_le_mul_of_nonneg_left (option_product sy ha) (fee_nonneg q _)).trans
    (fee_far hq hbig)

include sy cross in
theorem exception_count (hq : 8 ≤ q) (ho : Odd h) :
    (((paths E (h+2)).filter (exception E q h)).card:ℝ) ≤
      ((opp side \ cover E h).card:ℝ) * (20*q^2) := by
  let B := opp side \ cover E h
  let eligible : V × V → Prop :=
    fun p => prodDeg E p ≤ 9*q^2 ∧ 2 ≤ deg E p.1 ∧ 2 ≤ deg E p.2
  let F : (V × V) → Finset (V × V) := fun p =>
    if eligible p then (nbr E p.1) ×ˢ (nbr E p.2) else ∅
  have hm : ((paths E (h+2)).filter (exception E q h)).card ≤ (B.sigma F).card := by
    apply card_le_card_of_injOn (fun a => ⟨a.1,a.2⟩)
    · rintro ⟨⟨x,y⟩,r,s⟩ ha
      obtain ⟨hp,hc,he⟩ := mem_filter.mp ha
      have p := mem_paths.mp hp
      have hpar := parity (side := side) (E := E) cross p
      have hs := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
      refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_opp.mpr hs,hc⟩,?_⟩
      change (r,s) ∈ F (x,y)
      unfold F
      rw [if_pos (show eligible (x,y) from he)]
      exact mem_product.mpr ⟨mem_nbr.mpr p.start,mem_nbr.mpr (sy p.finish)⟩
    · intro a _ b _ he
      exact congrArg (fun p : ((_ : V × V) × (V × V)) => (p.1,p.2)) he
  apply (Nat.cast_le.mpr hm).trans
  rw [card_sigma,Nat.cast_sum]
  have hu (p : V × V) : ((F p).card:ℝ) ≤ 20*q^2 := by
    unfold F
    split
    · rename_i hp
      obtain ⟨hm,hx,hy⟩ := hp
      rw [card_product,Nat.cast_mul]
      change deg E p.1 * deg E p.2 ≤ _
      unfold prodDeg at hm
      nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
        show 1 ≤ q^2 by nlinarith]
    · simp only [card_empty,Nat.cast_zero];positivity
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := B) (fun a _ => hu a)

include sy in
theorem expense_raw (hq : 8 ≤ q) :
    expense E q h ≤ mass E (h+2) * (q+2)^2 := by
  simpa only [sum_const,nsmul_eq_mul,mass,expense] using
    sum_le_sum (s := paths E (h+2)) (fun _ ha => fee_raw sy hq ha)

include sy cross hg in
theorem expense_charge (hq : 8 ≤ q) (ho : Odd h) :
    expense E q h ≤ mass E (h+2) * (q-1)^2 +
      ((opp side \ cover E h).card:ℝ) * (20*q^2) * (7*q) := by
  apply (sum_le_sum (s := paths E (h+2)) (fun _ ha => fee_charge sy hg hq ho ha)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (exception_count sy cross hq ho) (by linarith))

end GirthCycles.Bounded
end

/- LocalBound -/
/-! A sharp bound under a local condition allowing degrees up to q²+1 in
the minimum-degree-two case and arbitrarily large pendant stars. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded

theorem local_interpolate {R A q x : ℝ} (hq : 329 ≤ q) (hA : 0 ≤ A)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : R ≤ x*A*(q+2)^2) (hf : 7*R ≤ (4*(x*A)+3*A)*(q-1)^2) :
    R ≤ A*(q-1)^2*Real.sqrt x := by
  have ht := Real.sqrt_nonneg x
  have he := Real.sq_sqrt hx0
  rcases le_total (Real.sqrt x) (3/4) with hlo|hhi
  · have h1 : Real.sqrt x * (q+2)^2 ≤ (q-1)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hlo (sq_nonneg (q+2)),
        mul_nonneg (show 0 ≤ q-329 by linarith) (show 0 ≤ q by linarith)]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA ht)
    rw [← he] at hc
    linarith only [h2,hc]
  · have ht1 := Real.sqrt_le_one.mpr hx1
    have h1 : 4*x+3 ≤ 7 * Real.sqrt x := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr ht1)]
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA (sq_nonneg (q-1)))
    linarith only [h2,hf]

theorem local_coefficient {q : ℝ} (hq : 329 ≤ q) :
    7 * (20*q^2 * (7*q)) ≤ 3 * ((q^2-1)*(q-1)^2) := by
  have h := mul_nonneg (pow_nonneg (by linarith : 0 ≤ q) 3) (by linarith : 0 ≤ 3*q-986)
  linarith only [h,hq]

variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b}, E a b → E b a)
  (cross : ∀ {a b}, E a b → side a ≠ side b)
  (hg : HighGirth E h) (cap : EdgeCap E q)

include sy cross hg cap in
theorem expense_refined (ho : Odd h) (hq : 329 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h) :
    7 * expense E q h ≤ (4 * mass E (h+2) + 3 * (Fintype.card V * (q+1) * q^(h+1))) * (q-1)^2 := by
  have h8 : 8 ≤ q := by linarith
  have hh := expense_charge (E:=E) (h:=h) (q:=q) (side:=side) sy cross hg h8 ho
  have hd' := missing_local (E:=E) (h:=h) (q:=q) (side:=side) sy cross hg cap h8 ho hv
  have hu := mul_le_mul_of_nonneg_left (local_coefficient hq)
    (Nat.cast_nonneg (α := ℝ) (opp side \ cover E h).card)
  have ht := mul_le_mul_of_nonneg_right hd' (sq_nonneg (q-1))
  unfold deficit at ht
  rw [show h+2-1=h+1 by omega] at ht
  linarith only [hh,hu,ht]

/-- A local sufficient condition for the theorem of the paper. Unlike a
maximum-degree restriction, it admits unbalanced biregular graphs. -/
theorem sharp_local (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 329 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2))
    (cap : EdgeCap E q) :
    tourMass E h ≤ target q h * Real.sqrt (ratio E q h) ∧
    Real.sqrt (ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ ∀ a, deg E a = q+1) := by
  have hg : HighGirth E h := high_of_girth (E := E) (h := h) (side := side) cross g
  have h8 : 8 ≤ q := by linarith
  have hq' : 0 < q := by linarith
  have hn := n_pos hq'.le h
  have he : 0 ≤ edgeMass E := by unfold edgeMass deg;exact sum_nonneg fun _ _ => by positivity
  have hA : 0 < 2 * n q h * (q+1) := by positivity
  obtain ⟨hA',hreg⟩ := edge_total (E:=E) (q:=q) sy cap h8
  rw [hv] at hA' hreg
  have hx0 : 0 ≤ ratio E q h := div_nonneg he hA.le
  have hx1 : ratio E q h ≤ 1 := (div_le_one hA).mpr hA'
  have ht := Real.sqrt_le_one.mpr hx1
  have hm : mass E (h+2) ≤ ratio E q h * (2 * n q h * (q+1) * q^(h+1)) := by
    unfold ratio
    rw [← mul_assoc,div_mul_cancel₀ _ hA.ne']
    apply jump_edges (E:=E) (q:=q) (h:=h) (i:=h+2) sy hg cap _ le_rfl
    obtain ⟨k,hk⟩ := ho
    exact ⟨k+1,by omega⟩
  have hcr := (expense_raw (q:=q) (E:=E) (h := h) sy h8).trans
    (mul_le_mul_of_nonneg_right hm (sq_nonneg (q+2)))
  have hrf := expense_refined (E:=E) (h:=h) (q:=q) (side:=side) sy cross hg cap ho hq hv
  rw [hv] at hrf
  have hrl := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
    (le_refl (3*(2*n q h*(q+1)*q^(h+1))))) (sq_nonneg (q-1))
  have hmain : tourMass E h ≤ target q h * Real.sqrt (ratio E q h) :=
    (tour_le_expense (E:=E) (h:=h) (q:=q) sy hg cap (by omega) h8).trans
      (local_interpolate (R:=expense E q h) (x:=ratio E q h)
        (A:=2*n q h*(q+1)*q^(h+1)) hq (by positivity) hx0 hx1 hcr (hrf.trans hrl))
  refine ⟨hmain,ht,?_,?_⟩
  · intro htop
    have hq1 : 0 < q-1 := by linarith
    have htgt : 0 < target q h := by unfold target;positivity
    rw [htop] at hmain
    have ht1 : 1 ≤ Real.sqrt (ratio E q h) := by
      apply (mul_le_mul_iff_right₀ htgt).mp
      simpa only [mul_one] using hmain
    have hx := Real.sq_sqrt hx0
    rw [le_antisymm ht ht1,one_pow] at hx
    exact hreg ((div_eq_one_iff_eq hA.ne').mp hx.symm)
  · intro hr
    exact regular_count (E := E) (h := h) (side := side) (q := q)
      sy cross ho hh (by linarith) hv g hr

end GirthCycles.Bounded
end

/- PathLaw -/
/-! Variational non-returning-walk count by repeated log averaging. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ} {x y : V}
  {q : ℝ} {F : V → V → ℝ}

def evalEnd (E : V → V → Prop) (i : ℕ) (F : V → V → ℝ) :=
  ∑ a ∈ paths E i, F a.2.2 a.1.2

def averageStep (E : V → V → Prop) (q : ℝ) (F : V → V → ℝ) (x y : V) :=
  (∑ z ∈ (nbr E y).erase x, F y z) / q

def logSum (E : V → V → Prop) (F : V → V → ℝ) :=
  ∑ x, ∑ y ∈ nbr E x, log (F x y)

def drift (E : V → V → Prop) (q : ℝ) :=
  ∑ x, deg E x * (log (deg E x-1) - log q)

theorem eval_one : evalEnd E 1 F = ∑ x, ∑ y ∈ nbr E x, F x y := by
  unfold evalEnd
  symm
  rw [sum_sigma' _ _ F]
  refine sum_bij (fun p _ => ((p.1,p.2),(p.2,p.1))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_paths.mpr (.one (mem_nbr.mp (mem_sigma.mp hp).2))
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
    simp at he
    obtain ⟨⟨rfl,rfl⟩,_⟩ := he
    rfl
  · rintro ⟨⟨x,y⟩,r,s⟩ hp
    have t := mem_paths.mp hp
    obtain ⟨rfl,rfl⟩ := t.length_one
    exact ⟨⟨_,_⟩,mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr t.start⟩,rfl⟩

variable (sy : ∀ {u v}, E u v → E v u)
  (hg : HighGirth E h) (hd : ∀ ⦃u v⦄, E u v → 2 ≤ deg E u)
  (hp : ∀ ⦃u v⦄, E u v → 0 < F u v)

include sy hg in
theorem eval_step (hq : 0 < q) (hi : 0 < i) (hi' : i ≤ h) :
    evalEnd E (i+1) F = evalEnd E i (averageStep E q F) * q := by
  unfold evalEnd
  symm
  rw [sum_mul]
  have he (a : Code V) : averageStep E q F a.2.2 a.1.2 * q = ∑ z ∈ ext E a, F a.1.2 z :=
    div_mul_cancel₀ _ hq.ne'
  simp only [he]
  rw [sum_sigma' (paths E i) (ext E) (fun (a : Code V) (z : V) => F a.1.2 z)]
  refine sum_bij
    (fun b _ => ((b.1.1.1,b.2),(b.1.2.1,b.1.1.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ hb
    obtain ⟨ha,hz⟩ := mem_sigma.mp hb
    obtain ⟨hn,he⟩ := mem_erase.mp hz
    exact mem_paths.mpr ((mem_paths.mp ha).append (mem_nbr.mp he) hn.symm)
  · rintro ⟨⟨⟨x,y⟩,r,s⟩,z⟩ ha ⟨⟨⟨x',y'⟩,r',s'⟩,z'⟩ hb he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := Prod.mk.inj he |>.imp Prod.mk.inj Prod.mk.inj
    have p := mem_paths.mp (mem_sigma.mp ha).1
    have q := mem_paths.mp (mem_sigma.mp hb).1
    have hs : s = s' := by
      cases i with
      | zero => omega
      | succ i =>
        by_cases hi0 : i = 0
        · subst i
          exact p.length_one.2.trans q.length_one.2.symm
        obtain ⟨a,t,_⟩ := p.tail (by omega)
        obtain ⟨b,u,_⟩ := q.tail (by omega)
        exact hg.last_eq sy t u (by omega)
    subst s'
    rfl
  · rintro ⟨⟨x,z⟩,r,y⟩ hp
    have p := mem_paths.mp hp
    obtain ⟨s,t,hz⟩ := (p.reverse sy).tail hi
    exact ⟨⟨((x,y),(r,s)),z⟩,mem_sigma.mpr
      ⟨mem_paths.mpr (t.reverse sy),mem_erase.mpr ⟨hz,mem_nbr.mpr p.finish⟩⟩,rfl⟩

include sy hd hp in
theorem step_positive (hq : 0 < q) (he : E x y) : 0 < averageStep E q F x y := by
  apply div_pos _ hq
  apply sum_pos (fun z hz => hp (mem_nbr.mp (mem_erase.mp hz).2))
  have hx : 0 < (((nbr E y).erase x).card:ℝ) := by
    rw [erase_one (mem_nbr.mpr (sy he))]
    change 0 < deg E y-1
    linarith [hd (sy he)]
  exact card_pos.mp (Nat.cast_pos.mp hx)

include hd hp in
theorem step_log (hq : 0 < q) (he : E x y) :
    (∑ z ∈ (nbr E x).erase y, log (F x z)) / (deg E x - 1) +
      (log (deg E x - 1) - log q) ≤ log (averageStep E q F y x) := by
  let A := (nbr E x).erase y
  let S := ∑ z ∈ A, F x z
  let d := deg E x - 1
  have hd' : 0 < d := by unfold d;linarith [hd he]
  have hcard : (A.card:ℝ) = d := erase_one (mem_nbr.mpr he)
  have hs : 0 < S := by
    apply sum_pos (fun z hz => hp (mem_nbr.mp (mem_erase.mp hz).2))
    exact card_pos.mp (Nat.cast_pos.mp (hcard.symm ▸ hd'))
  have hm := div_pos hs hd'
  have hu (z) (hz : z ∈ A) : log (F x z) - log (S/d) ≤ (F x z - S/d) / (S/d) :=
    log_tangent (hp (mem_nbr.mp (mem_erase.mp hz).2)) hm
  have ht := sum_le_sum hu
  simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard] at ht
  rw [mul_assoc d S d⁻¹] at ht
  change (∑ z ∈ A, log (F x z)) - d*log (S*d⁻¹) ≤ (S-d*(S*d⁻¹))*(S*d⁻¹)⁻¹ at ht
  rw [← div_eq_mul_inv,mul_div_cancel₀ _ hd'.ne',sub_self,zero_mul] at ht
  have hb := (div_le_iff₀ hd').mpr (by rw [mul_comm];exact sub_nonpos.mp ht :
    (∑ z ∈ A, log (F x z)) ≤ log (S/d) * d)
  rw [Real.log_div hs.ne' hd'.ne'] at hb
  change (∑ z ∈ A, log (F x z))/d + (log d - log q) ≤ log (S/q)
  rw [Real.log_div hs.ne' hq.ne']
  linarith only [hb]

include hp hd in
theorem local_log (hq : 0 < q) (x : V) :
    (∑ z ∈ nbr E x, log (F x z)) + deg E x * (log (deg E x - 1) - log q) ≤
    ∑ y ∈ nbr E x, log (averageStep E q F y x) := by
  rcases (nbr E x).eq_empty_or_nonempty with h0|hx
  · simp [deg,h0]
  obtain ⟨u,hu⟩ := hx
  have hd' : 0 < deg E x - 1 := by linarith [hd (mem_nbr.mp hu)]
  have ht := sum_le_sum (s := nbr E x) (fun y hy => step_log hd hp hq (mem_nbr.mp hy))
  apply le_trans _ ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ le_rfl
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,le_div_iff₀ hd']
  have he := sum_congr (s₁ := nbr E x) rfl (fun y hy => sum_erase_eq_sub
    (f:=fun z => log (F x z)) hy)
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold deg
  exact le_of_eq (by ring)

include sy hp hd in
theorem log_step (hq : 0 < q) : logSum E F + drift E q ≤ logSum E (averageStep E q F) := by
  have ht := sum_le_sum (s := univ) (fun x _ => local_log hd hp hq x)
  rw [sum_add_distrib] at ht
  apply ht.trans
  apply le_of_eq
  unfold logSum
  unfold nbr
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (Iff.intro sy sy) rfl rfl

include sy hg hp hd in
theorem variational (hq : 0 < q) (hi : i ≤ h) :
    (edgeMass E + logSum E F + i * drift E q) * q^i ≤ evalEnd E (i+1) F := by
  induction i generalizing F with
  | zero =>
    rw [eval_one,Nat.cast_zero,zero_mul,add_zero,pow_zero,mul_one]
    unfold edgeMass logSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have ht := sum_le_sum (s := nbr E x)
      (fun y hy => Real.log_le_sub_one_of_pos (hp (mem_nbr.mp hy)))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
    unfold deg
    linarith only [ht]
  | succ i ih =>
    rw [eval_step sy hg hq (by omega) hi,pow_succ,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hq.le
    have hs : ∀ ⦃u v⦄, E u v → 0 < averageStep E q F u v := by
      intro u v he
      exact step_positive sy hd hp hq he
    apply le_trans _ (ih hs (by omega))
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq.le _)
    rw [Nat.cast_succ]
    linarith only [log_step sy hd hp hq]

include sy hg hd in
theorem walk_lower (hq : 0 < q) (hi : i ≤ h) :
    (edgeMass E + i * drift E q) * q^i ≤ mass E (i+1) := by
  have ht := variational (E:=E) (F:=fun _ _ => 1) sy hg hd
    (fun _ _ _ => zero_lt_one) hq hi
  simpa [evalEnd,mass,logSum] using ht

end GirthCycles.Bounded
end

/- Density -/
/-! Comparing endpoint coverage with the order of a bipartite core. -/
noncomputable section
open Finset Real
open scoped Classical
namespace GirthCycles.Bounded

theorem drift_tangent {q d : ℝ} (hq : 8 ≤ q) (hd : 2 ≤ d) :
    (d-(q+1)) * ((q+1)/q) ≤ d * (log (d-1)-log q) ∧
    ((d-(q+1)) * ((q+1)/q) = d * (log (d-1)-log q) → d = q+1) := by
  have hq0 : 0 < q := by linarith
  have hd0 : 0 < d-1 := by linarith
  have ha := div_pos hd0 hq0
  let t := √((d-1)/q)
  have ht : 0 < t := sqrt_pos.mpr ha
  have hh : t^2 * q = d-1 := by unfold t;rw [sq_sqrt ha.le,div_mul_cancel₀ _ hq0.ne']
  have hu : 2 < (q-1)*t := by
    have hv : 4*q < ((q-1)*t)^2*q := by
      rw [mul_pow,mul_assoc,hh]
      nlinarith [mul_le_mul_of_nonneg_left
        (by linarith : 1 ≤ d-1) (sq_nonneg (q-1))]
    have hw := (mul_lt_mul_iff_left₀ hq0).mp hv
    nlinarith [mul_nonneg (by linarith : 0 ≤ q-1) ht.le]
  have hlog : log (d-1)-log q = 2 * log t := by
    unfold t
    rw [log_sqrt ha.le,Real.log_div hd0.ne' hq0.ne']
    ring
  have h1 : 0 ≤ t*log t - (t-1) := by
    have hz := log_tangent zero_lt_one ht
    rw [log_one,le_div_iff₀ ht] at hz
    linarith
  have h2 := mul_nonneg (by linarith : 0 ≤ 2*d) h1
  have h3 := mul_nonneg (sq_nonneg (t-1)) (sub_nonneg.mpr hu.le)
  have he : (d*(log (d-1)-log q) - (d-(q+1))*((q+1)/q))*t =
      2*d*(t*log t-(t-1)) + (t-1)^2*((q-1)*t-2) := by
    rw [hlog,show d=t^2*q+1 by linarith]
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    apply (mul_nonneg_iff_of_pos_right ht).mp
    rw [he]
    exact add_nonneg h2 h3
  intro heq
  have he0 : (t-1)^2*((q-1)*t-2) = 0 := by
    rw [heq, sub_self, zero_mul] at he
    linarith only [h2,h3,he]
  have ht0 := (mul_eq_zero.mp he0).resolve_right (by linarith)
  have ht1 : t = 1 := by nlinarith
  rw [ht1,one_pow,one_mul] at hh
  linarith

variable {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ}
  {q : ℝ} {side : V → Bool} {A : Finset V}
  (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include hs in
theorem support_sum (F : V → ℝ) : ∑ x ∈ A, deg E x * F x = ∑ x, deg E x * F x := by
  apply sum_subset (subset_univ _)
  intro x _ hx
  have hzero : nbr E x = ∅ := eq_empty_of_forall_notMem
    (fun y hy => hx (hs (mem_nbr.mp hy)))
  simp [deg,hzero]

include hs hd in
theorem drift_nonneg (hq : 8 ≤ q) (he : A.card * (q+1) ≤ edgeMass E) :
    0 ≤ drift E q ∧ (drift E q = 0 → ∀ x ∈ A, deg E x = q+1) := by
  have hq0 : 0 < q := by linarith
  have hu (x) (hx : x ∈ A) := (drift_tangent hq (hd x hx)).1
  have hh : 0 ≤ ∑ x ∈ A, (deg E x-(q+1))*((q+1)/q) := by
    have hz : ∑ x ∈ A, deg E x = edgeMass E := by
      simpa [edgeMass] using support_sum (E:=E) (A:=A) hs (fun _ => 1)
    rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,hz]
    exact mul_nonneg (sub_nonneg.mpr he) (by positivity)
  unfold drift
  rw [← support_sum hs (fun x => log (deg E x-1)-log q)]
  refine ⟨hh.trans (sum_le_sum hu),?_⟩
  intro heq x hx
  have he' := le_antisymm (sum_le_sum hu) (heq.symm ▸ hh)
  exact (drift_tangent hq (hd x hx)).2 ((sum_eq_sum_iff_of_le hu).mp he' x hx)

include sy cross hs in
theorem cover_upper : 2 * ((cover E i).card:ℝ) ≤ (A.card:ℝ)^2 := by
  let U := A.filter (fun x => side x = true)
  let W := A.filter (fun x => ¬side x = true)
  have he : cover E i ⊆ U ×ˢ W ∪ W ×ˢ U := by
    rintro ⟨x,y⟩ ha
    have hxy : side x ≠ side y := mem_opp.mp (cover_subset (E:=E) (j:=i) (side:=side) cross ha)
    obtain ⟨_,_,_,_,_,p⟩ := mem_cover.mp ha
    have hx := hs p.start
    have hy := hs (sy p.finish)
    simp only [mem_union,mem_product,U,W,mem_filter,hx,hy,true_and]
    cases hl : side x <;> cases hr : side y <;> simp [hl,hr] at hxy ⊢
  have hd : Disjoint (U ×ˢ W) (W ×ˢ U) := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ hp hq
    exact (mem_filter.mp (mem_product.mp hq).1).2 (mem_filter.mp (mem_product.mp hp).1).2
  have hc : U.card + W.card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun x => side x = true)
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card he)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [card_union_of_disjoint hd,card_product,card_product,← hc]
  push_cast
  nlinarith [sq_nonneg ((U.card:ℝ)-W.card)]

include sy hg hs hd in
theorem cover_lower (hq : 8 ≤ q) (he : A.card * (q+1) ≤ edgeMass E)
    (ho : Odd i) (hi : i ≤ h) :
    A.card*n q i + (edgeMass E - A.card*(q+1)) + ((i-1:ℕ):ℝ)*drift E q*q^(i-1)
       ≤ (cover E i).card := by
  have hq0 : 0 < q := by linarith
  have hpos := (drift_nonneg (E:=E) (A:=A) hs hd hq he).1
  have hmin : ∀ ⦃u v⦄, E u v → 2 ≤ deg E u := by intro u v ha;exact hd u (hs ha)
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero =>
    have hh : n q 1 = q+1 := by simp [n,sum_range_succ,add_comm]
    change A.card*n q 1 + (edgeMass E - A.card*(q+1)) + ((0:ℕ):ℝ)*drift E q*q^0 ≤
      (cover E 1).card
    rw [hh,cover_one,ends_card sy hg (by omega),mass_one,Nat.cast_zero]
    linarith
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega] at hi ⊢
    let i := 2*k+1
    have hw := walk_lower (E:=E) (h:=h) (q:=q) (i:=i+1) sy hg hmin hq0 (by unfold i; omega)
    have hprev : A.card*n q i + (edgeMass E - A.card*(q+1)) ≤ (cover E i).card := by
      exact le_trans (le_add_of_nonneg_right (by positivity)) (ih (by omega))
    rw [cover_step sy hg ⟨k,rfl⟩ hi,n_step]
    have he' := mul_le_mul_of_nonneg_right he (pow_nonneg hq0.le (i+1))
    change (A.card:ℝ) * (n q i + (q+1)*q^(i+1)) + (edgeMass E-A.card*(q+1)) +
        ((i+1:ℕ):ℝ)*drift E q*q^(i+1) ≤ (cover E i).card + mass E (i+2)
    linarith only [he',hprev,hw]

include sy cross hg hs hd in
theorem core_saturation (hq : 8 ≤ q) (ho : Odd h) (hh : 3 ≤ h)
    (hv : (Fintype.card V:ℝ) ≤ 2 * n q h) (he : A.card * (q+1) ≤ edgeMass E) :
    edgeMass E = A.card * (q+1) ∧ ∀ x ∈ A, deg E x = q+1 := by
  have ha : (A.card:ℝ) ≤ 2*n q h :=
    le_trans (Nat.cast_le.mpr (card_le_univ A)) hv
  have hu : ((cover E h).card:ℝ) ≤ A.card * n q h := by
    have ht := cover_upper (E:=E) (A:=A) (side:=side) (i:=h) sy cross hs
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) A.card)]
  have hl := cover_lower (E:=E) (h:=h) (i:=h) (A:=A) sy hg hs hd hq he ho le_rfl
  obtain ⟨hn,hreg⟩ := drift_nonneg (E:=E) (A:=A) hs hd hq he
  have hq0 : 0 < q := by linarith
  have hi : 0 < ((h-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 ≤ ((h-1:ℕ):ℝ) * drift E q * q^(h-1) := by positivity
  refine ⟨by linarith only [he,hl,hu,hp],hreg ?_⟩
  by_contra hne
  have := hn.lt_of_ne (Ne.symm hne)
  have ht : 0 < ((h-1:ℕ):ℝ) * drift E q * q^(h-1) := by positivity
  linarith only [he,hl,hu,ht]
end GirthCycles.Bounded
end

/- Trimming -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {q : ℝ}
  {A : Finset V} {side : V → Bool}

def induced (E : V → V → Prop) (A : Finset V) (x y : V) :=
  E x y ∧ x ∈ A ∧ y ∈ A

def indicator (E : V → V → Prop) (x y : V) : ℝ := if E x y then 1 else 0

def score (E : V → V → Prop) (q : ℝ) (A : Finset V) :=
  edgeMass (induced E A) - A.card * (q+1)

theorem induced_univ (E : V → V → Prop) :
    induced E univ = E := by
  funext x y
  simp [induced]

theorem induced_degree {x : V} (hx : x ∈ A) :
    deg (induced E A) x = ∑ y ∈ A, indicator E x y := by
  have he : nbr (induced E A) x = A.filter (E x) := by
    ext y
    simp [nbr,induced,hx,and_comm]
  unfold deg
  rw [he,card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one,sum_filter,indicator]

theorem induced_total (E : V → V → Prop) (A : Finset V) :
    edgeMass (induced E A) = ∑ x ∈ A, ∑ y ∈ A, indicator E x y := by
  have hs : ∀ ⦃u v⦄, induced E A u v → u ∈ A := fun _ _ h => h.2.1
  have he : ∑ x ∈ A, deg (induced E A) x = edgeMass (induced E A) := by
    unfold edgeMass
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hzero : nbr (induced E A) x = ∅ :=
      eq_empty_of_forall_notMem fun _ hy => hx (hs (mem_nbr.mp hy))
    simp [deg,hzero]
  rw [← he]
  exact sum_congr rfl fun _ hx => induced_degree hx

variable (sy : ∀ {u v}, E u v → E v u)
  (cross : ∀ {u v}, E u v → side u ≠ side v)

include sy cross in
theorem erase_score {x : V} (hx : x ∈ A) :
    score E q (A.erase x) = score E q A - 2 * deg (induced E A) x + (q+1) := by
  have hdiag : indicator E x x = 0 := if_neg (fun he => (cross he) rfl)
  have he (i : V) : indicator E i x = indicator E x i := by
    unfold indicator
    exact if_congr (Iff.intro sy sy) rfl rfl
  unfold score
  rw [induced_total,induced_total,erase_one hx,
    sum_erase_eq_sub hx,sum_erase_eq_sub hx]
  have hrow := sum_congr (s₁ := A) rfl (fun i _ => sum_erase_eq_sub (f := indicator E i) hx)
  rw [hrow,sum_sub_distrib]
  simp only [he,hdiag]
  rw [induced_degree hx]
  ring

include sy cross in
theorem minimum_degree (hq : 8 ≤ q)
    (hm : ∀ B, score E q B ≤ score E q A) :
    ∀ x ∈ A, 2 ≤ deg (induced E A) x := by
  intro x hx
  have hh := hm (A.erase x)
  rw [erase_score (E:=E) (side:=side) (q:=q) sy cross hx] at hh
  linarith

end GirthCycles.Bounded
end

/- Moore -/
/-! The bipartite Moore inequality with its equality case, without a
maximum-degree, minimum-degree or local branching hypothesis. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded

variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool} {A : Finset V}
  (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h)

include sy cross hg in
theorem maximal_core (hq : 8 ≤ q) (ho : Odd h) (hh : 3 ≤ h)
    (hv : (Fintype.card V:ℝ) ≤ 2 * n q h)
    (hm : ∀ B, score E q B ≤ score E q A)
    (ha : 0 ≤ score E q A) :
    score E q A = 0 ∧ ∀ x ∈ A, deg (induced E A) x = q+1 := by
  have hs : ∀ ⦃u v⦄, induced E A u v → u ∈ A := fun _ _ he => he.2.1
  have sy' : ∀ {u v}, induced E A u v → induced E A v u :=
    fun he => ⟨sy he.1,he.2.2,he.2.1⟩
  have cr' : ∀ {u v}, induced E A u v → side u ≠ side v := fun he => cross he.1
  have hg' : HighGirth (induced E A) h := hg.subgraph (fun he => he.1)
  have hd := minimum_degree (E:=E) (side:=side) (A:=A) (q:=q) sy cross hq hm
  have hsat := core_saturation (E:=induced E A) (A:=A) (h:=h) (q:=q) (side:=side)
    sy' cr' hg' hs hd hq ho hh hv (sub_nonneg.mp ha)
  exact ⟨sub_eq_zero.mpr hsat.1,hsat.2⟩

include sy cross hg in
theorem moore_high (hq : 8 ≤ q) (ho : Odd h) (hh : 3 ≤ h)
    (hv : (Fintype.card V:ℝ) ≤ 2 * n q h) :
    edgeMass E ≤ Fintype.card V * (q+1) ∧
    (edgeMass E = Fintype.card V * (q+1) ↔ ∀ x, deg E x = q+1) := by
  obtain ⟨A,_,hm⟩ := exists_max_image univ (score E q) univ_nonempty
  have hm' : ∀ B, score E q B ≤ score E q A := fun B => hm B (mem_univ B)
  have hpos : 0 ≤ score E q A := by
    have hh' := hm' ∅
    simpa [score,induced_total] using hh'
  have hmax := maximal_core (E:=E) (A:=A) (side:=side) sy cross hg hq ho hh hv hm' hpos
  have hall : ∀ B, score E q B ≤ 0 := fun B => (hm' B).trans hmax.1.le
  have he : score E q univ = edgeMass E - Fintype.card V * (q+1) := by
    rw [score,induced_univ,card_univ]
  refine ⟨sub_nonpos.mp (he ▸ hall univ),?_,?_⟩
  · intro heq
    have he0 : score E q univ = 0 := he.trans (sub_eq_zero.mpr heq)
    have hu := maximal_core (E:=E) (A:=univ) (side:=side) sy cross hg hq ho hh hv
      (fun B => (hall B).trans he0.ge) he0.ge
    rw [induced_univ] at hu
    exact fun x => hu.2 x (mem_univ _)
  · intro hr
    unfold edgeMass
    simp only [hr,sum_const,card_univ,nsmul_eq_mul]

/-- An unconditional sharp edge bound at the orders of interest. -/
theorem moore (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2 * n q h)
    (g : GirthAtLeast E (2*h+2)) :
    edgeMass E ≤ Fintype.card V * (q+1) ∧
    (edgeMass E = Fintype.card V * (q+1) ↔ ∀ x, deg E x = q+1) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (h:=h) (side:=side) cross g
  exact moore_high (E:=E) (side:=side) sy cross hg hq ho hh hv

theorem cycle_at_capacity (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2))
    (he : edgeMass E = 2*n q h*(q+1)) :
    (∀ x, deg E x = q+1) ∧ tourMass E h = target q h := by
  rw [← hv] at he
  have hr := (moore (E:=E) (side:=side) sy cross ho hh hq hv.le g).2.mp he
  exact ⟨hr,regular_count (E:=E) (side:=side) sy cross ho hh (by linarith) hv g hr⟩

end GirthCycles.Bounded
end

/- Polygon -/
/-! The geometric interpretation of equality. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} {E : V → V → Prop} {h i j k : ℕ} {x y r s : V}
  {q : ℝ} {side : V → Bool}

def Within (E : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  ∃ j ≤ k, ∃ f : ℕ → V, f 0 = x ∧ f j = y ∧ ∀ i < j, E (f i) (f (i+1))

def Diameter (E : V → V → Prop) (k : ℕ) : Prop :=
  (∀ x y, Within E k x y) ∧ ∃ x y, ¬ Within E (k-1) x y

def ExactGirth (E : V → V → Prop) (g : ℕ) : Prop :=
  GirthAtLeast E g ∧ ∃ hg : 0 < g, ∃ f : Fin g → V, IsTour E hg f

theorem within_run (p : Run E i x r s y) (hi : i ≤ k) : Within E k x y := by
  obtain ⟨a,ha,h0,_,_,he⟩ := realization p
  exact ⟨i,hi,a,h0,he,ha.edge⟩

variable (sy : ∀ {u v}, E u v → E v u)
  (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h)

include sy in
theorem reduce_walk (p : Within E k x y) :
    x = y ∨ ∃ j ≤ k, ∃ r s, Run E j x r s y := by
  obtain ⟨j,hj,f,rfl,rfl,hf⟩ := p
  induction j generalizing k with
  | zero => exact .inl rfl
  | succ j ih =>
    have he := hf j (by omega)
    rcases ih (k:=j) le_rfl (fun i hi => hf i (by omega)) with h0|⟨i,hi,r,s,t⟩
    · rw [← h0] at he
      exact .inr ⟨1,by omega,_,_,.one he⟩
    by_cases hs : s = f (j+1)
    · cases i with
      | zero => have := t.positive;omega
      | succ i =>
        by_cases hi0 : i = 0
        · subst i
          exact .inl (t.length_one.2.symm.trans hs)
        obtain ⟨a,w,_⟩ := (t.reverse sy).tail (by omega)
        rw [hs] at w
        exact .inr ⟨_,by omega,_,_,w.reverse sy⟩
    exact .inr ⟨i+1,by omega,_,_,t.append he hs⟩

include sy cross hg in
theorem far_end (ho : Odd h) (hh : 3 ≤ h) (p : Run E (h+1) x r s y) :
    ¬Within E h x y := by
  intro hw
  rcases reduce_walk sy hw with hxy|⟨j,hj,u,v,w⟩
  · subst y
    have := hg p
    omega
  obtain ⟨l,hl⟩ := ho
  have hne : j ≠ h := by
    intro he
    subst j
    have h1 := parity (E:=E) (side:=side) cross p
    have h2 := parity (E:=E) (side:=side) cross w
    obtain ⟨a,ha⟩ := h1.mp (h2.mpr ⟨l,hl⟩)
    omega
  have := hg.length_eq sy p w (by omega)
  omega

include cross in
theorem next_girth (g : GirthAtLeast E (2*h+2)) (hn : ¬ ExactGirth E (2*h+2)) :
    HighGirth E (h+1) := by
  apply high_of_girth (E:=E) (side:=side) cross
  intro m hm hml hm0 f p
  rcases lt_trichotomy m (2*h+2) with hl|he|hl
  · exact g m hm hl hm0 f p
  · subst m
    exact hn ⟨g,hm0,f,p⟩
  have hs := (p.leg hm).run hm0
  rw [point_end] at hs
  have ht := parity (E:=E) (side:=side) cross hs
  exact (ht.mpr ⟨h+1,by omega⟩) rfl

variable [Fintype V]

def Polygon (E : V → V → Prop) (k : ℕ) (q : ℝ) : Prop :=
  (∀ x, deg E x = q+1) ∧ Diameter E k ∧ ExactGirth E (2*k)

include sy hg in
theorem has_path (hq : 1 < q) (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (hr : ∀ x, deg E x = q+1) (hi : 0 < i) (hi' : i ≤ h+2) :
    ∃ x r s y, Run E i x r s y := by
  have hq0 : 0 < q := by linarith
  have hn := n_pos hq0.le h
  have hm : 0 < mass E i := by
    rw [mass_eq sy hg hr hi hi',hv];positivity
  obtain ⟨⟨⟨x,y⟩,r,s⟩,hp⟩ := card_pos.mp (Nat.cast_pos.mp hm)
  exact ⟨_,_,_,_,mem_paths.mp hp⟩

include sy cross in
theorem polygon_of_regular (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2)) (hr : ∀ x, deg E x = q+1) :
    Polygon E (h+1) q := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cross g
  have hc := cover_full (q:=q) (E:=E) (side:=side) sy cross hg
    (fun x => (hr x).le) ho hq hv hr
  have hshort (x y) (hne : side x ≠ side y) : Short E h x y :=
    mem_cover.mp (hc (mem_opp.mpr hne))
  refine ⟨hr,⟨?_,?_⟩,?_⟩
  · intro x y
    by_cases hs : side x = side y
    · have hx : 0 < deg E x := by rw [hr]; linarith
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hx)
      have he := mem_nbr.mp hz
      obtain ⟨j,hj,_,r,s,w⟩ := hshort z y (hs ▸ (cross he).symm)
      obtain ⟨f,p,h0,_,_,he'⟩ := realization w
      let b : ℕ → V := fun | 0 => x | i+1 => f i
      refine ⟨j+1,by omega,b,rfl,he',?_⟩
      rintro (_|i) hi
      · change E x (f 0)
        rwa [h0]
      exact p.edge i (by omega)
    obtain ⟨j,hj,_,r,s,w⟩ := hshort x y hs
    exact within_run w (by omega)
  · obtain ⟨x,r,s,y,p⟩ := has_path (E:=E) (i:=h+1) sy hg hq hv hr (by omega) (by omega)
    exact ⟨x,y,far_end (E:=E) (side:=side) sy cross hg ho hh p⟩
  · rw [show 2*(h+1)=2*h+2 by omega]
    by_contra hn
    have hg' : HighGirth E (h+1) := next_girth (E:=E) (side:=side) cross g hn
    obtain ⟨x,r,s,y,p⟩ := has_path (E:=E) (i:=h+2) sy hg hq hv hr (by omega) le_rfl
    have hpar := parity (E:=E) (side:=side) cross p
    obtain ⟨j,hj,_,u,v,w⟩ := hshort x y (hpar.mpr (by obtain ⟨l,hl⟩ := ho;exact ⟨l+1,by omega⟩))
    have := hg'.length_eq sy p w (by omega)
    omega

/-- Local branching bound, with a full graph-theoretic characterization
of the equality case. -/
theorem local_polygon (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 329 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h)
    (g : GirthAtLeast E (2*h+2)) (cap : EdgeCap E q) :
    tourMass E h ≤ target q h * Real.sqrt (ratio E q h) ∧
    Real.sqrt (ratio E q h) ≤ 1 ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  obtain ⟨hm,ht,he⟩ := sharp_local (E:=E) (side:=side) sy cross ho hh hq hv g cap
  exact ⟨hm,ht,fun hc => polygon_of_regular (E:=E) (side:=side)
    sy cross ho hh (by linarith : 1 < q) hv g (he.mp hc),fun hp => he.mpr hp.1⟩

end GirthCycles.Bounded
end
