import EdgeLoss

/-! First halves as vertex sequences, completions and the path exchange. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {side : V → Bool} {q : ℝ}
  (sy : ∀ {x y}, E x y → E y x)
  (cr : ∀ {x y}, E x y → side x ≠ side y)

/-- Tours agreeing with the entire first half. -/
def completions (E : V → V → Prop) (h : ℕ) (p : ℕ → V) :=
  (tours E (by omega : 0 < 2*(h+2))).filter fun f => ∀ i ≤ h+2, forward f i = p i

def pathCode (h : ℕ) (p : ℕ → V) : Code V := ((p 0,p (h+2)), (p 1,p (h+1)))

lemma first_code {f} {p : ℕ → V} (hf : f ∈ completions E h p) :
    (code f).1 = pathCode h p := by
  have H := (mem_filter.mp hf).2
  unfold code pathCode
  rw [H 0 (by omega), H (h+2) le_rfl,H 1 (by omega), H (h+1) (by omega)]

include sy in
lemma code_first {f : Fin (2*(h+2)) → V} {p : ℕ → V}
    (hg : HighGirth E h) (hp : Leg E (h+2) p)
    (hf : IsTour E (by omega : 0 < 2*(h+2)) f)
    (he : (code f).1 = pathCode h p) :
    f ∈ completions E h p := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := (show (forward f 0 = p 0 ∧ forward f (h+2) = p (h+2)) ∧
       (forward f 1 = p 1 ∧ forward f (h+1) = p (h+1)) from by
      simpa only [code,pathCode,Prod.mk.injEq] using he)
  refine mem_filter.mpr ⟨mem_tours.mpr hf,?_⟩
  exact leg_eq sy hg (hf.split sy).pa hp h1 h3 h4 h2

include sy in
lemma completion_count (hg : HighGirth E h) (hh : 2 ≤ h)
    {p : ℕ → V} (hp : Leg E (h+2) p) :
    (completions E h p).card = (options E h (pathCode h p)).card := by
  have ha : pathCode h p ∈ paths E (h+2) := mem_paths.mpr (hp.run (by omega))
  refine card_bij (fun f _ => (code f).2) ?_ ?_ ?_
  · intro f hf
    have ht := (mem_sigma.mp (code_mem sy (mem_tours.mp (mem_filter.mp hf).1))).2
    rwa [first_code hf] at ht
  · intro f hf g' hg' he
    exact code_inj sy hg (mem_tours.mp (mem_filter.mp hf).1)
      (mem_tours.mp (mem_filter.mp hg').1) (Sigma.ext ((first_code hf).trans (first_code hg').symm)
        (heq_of_eq he))
  · intro b hb
    obtain ⟨f,hf,e⟩ := code_surj sy hg hh ⟨pathCode h p,b⟩ (mem_sigma.mpr ⟨ha,hb⟩)
    have H : (code f).1 = pathCode h p := congrArg Sigma.fst e
    exact ⟨f,code_first sy hg hp hf H,congrArg (fun z => z.2) e⟩

include sy cr in
theorem regular_completions (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
    (hv : (Fintype.card V : ℝ) = 2*n q h)
    (g : GirthAtLeast E (2*h+2)) (hr : ∀ x, deg E x = q+1)
    {p : ℕ → V} (hp : Leg E (h+2) p) :
    ((completions E h p).card : ℝ) = (q-1)^2 := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  have hc := cover_full (E:=E) (side:=side) sy cr hg (fun x => (hr x).le) ho hq hv hr
  have ha : pathCode h p ∈ paths E (h+2) := mem_paths.mpr (hp.run (by omega))
  rw [completion_count sy hg (by omega) hp]
  exact options_regular (E:=E) (side:=side) sy cr hg ho hr hc ha

/-- All non-returning walks of length h+2, with every vertex recorded. -/
def firstHalves (E : V → V → Prop) (h : ℕ) : Finset (Fin (h+3) → V) :=
  univ.filter (fun p => Leg E (h+2) (point (by omega : 0 < h+3) p))

lemma restrict_leg {p : ℕ → V} (hp : Leg E (h+2) p) :
    (fun i : Fin (h+3) => p i.val) ∈ firstHalves E h := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i hi
    rw [point_lt _ _ (by omega : i < h+3),point_lt _ _ (by omega : i+1 < h+3)]
    exact hp.edge i hi
  · intro i hi
    rw [point_lt _ _ (by omega : i < h+3),point_lt _ _ (by omega : i+2 < h+3)]
    exact hp.nr i hi

include cr in
theorem firstHalves_iff (hh : 2 ≤ h) (g : GirthAtLeast E (2*h+2))
    (p : Fin (h+3) → V) :
    p ∈ firstHalves E h ↔ Function.Injective p ∧
      ∀ i : Fin (h+2), E (p i.castSucc) (p i.succ) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  constructor
  · intro hp
    have H := (mem_filter.mp hp).2
    constructor
    · intro i j he
      apply Fin.ext
      apply Leg.distinct hg H (by omega) (by omega : i.val ≤ h+2) (by omega : j.val ≤ h+2)
      rwa [point_lt _ _ i.isLt,point_lt _ _ j.isLt]
    · intro i
      have he := H.edge i.val i.isLt
      rw [point_lt _ _ (by omega : i.val < h+3),
        point_lt _ _ (by omega : i.val+1 < h+3)] at he
      exact he
  · rintro ⟨hinj,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro i hi
      rw [point_lt _ _ (by omega : i < h+3),point_lt _ _ (by omega : i+1 < h+3)]
      exact he ⟨i,hi⟩
    · intro i hi
      rw [point_lt _ _ (by omega : i < h+3),point_lt _ _ (by omega : i+2 < h+3)]
      intro eq
      have : i = i+2 := congrArg Fin.val (hinj eq)
      omega

include sy cr in
theorem regular_completions_fin (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
    (hv : (Fintype.card V : ℝ) = 2*n q h)
    (g : GirthAtLeast E (2*h+2)) (hr : ∀ x, deg E x = q+1)
    (p : Fin (h+3) → V) (hinj : Function.Injective p)
    (he : ∀ i : Fin (h+2), E (p i.castSucc) (p i.succ)) :
    (((tours E (by omega : 0 < 2*(h+2))).filter
      fun f => ∀ i : Fin (h+3), forward f i.val = p i).card : ℝ) = (q-1)^2 := by
  have hp := (firstHalves_iff (E:=E) (side:=side) cr (by omega : 2 ≤ h) g p).mpr ⟨hinj,he⟩
  have ht := regular_completions (E:=E) (side:=side) sy cr ho hh hq hv g hr (mem_filter.mp hp).2
  rw [←ht]
  suffices eq : (tours E (by omega : 0 < 2*(h+2))).filter
      (fun f => ∀ i : Fin (h+3), forward f i.val = p i) =
      completions E h (point (by omega : 0 < h+3) p) by rw [eq]
  unfold completions
  refine filter_congr fun f _ => ?_
  constructor
  · intro H i hi
    rw [point_lt _ _ (by omega : i < h+3)]
    exact H ⟨i,by omega⟩
  · intro H i
    rw [H _ (by omega),point_lt _ _ i.isLt]

include sy in
theorem firstHalves_card (hg : HighGirth E h) :
    (firstHalves E h).card = (paths E (h+2)).card := by
  refine card_bij (fun p _ => pathCode h (point (by omega : 0 < h+3) p)) ?_ ?_ ?_
  · intro p hp
    exact mem_paths.mpr ((mem_filter.mp hp).2.run (by omega))
  · intro p hp q' hq eq
    have he := leg_eq sy hg (mem_filter.mp hp).2 (mem_filter.mp hq).2
      (congrArg (·.1.1) eq) (congrArg (·.2.1) eq)
      (congrArg (·.2.2) eq) (congrArg (·.1.2) eq)
    funext i
    have hi := he i.val (by omega)
    rwa [point_lt _ _ i.isLt,point_lt _ _ i.isLt] at hi
  · rintro ⟨⟨x,y⟩,r,t⟩ ha
    obtain ⟨p,hp,hs,hr,ht,he⟩ := realization (mem_paths.mp ha)
    refine ⟨_,restrict_leg hp,?_⟩
    change p (h+1) = t at ht
    unfold pathCode
    rw [point_lt _ _ (by omega : 0 < h+3),point_lt _ _ (by omega : h+2 < h+3),
      point_lt _ _ (by omega : 1 < h+3),point_lt _ _ (by omega : h+1 < h+3)]
    exact Prod.ext (Prod.ext hs he) (Prod.ext hr ht)

include sy cr in
theorem path_identity_sequences {A : Finset V} (ho : Odd h)
    (g : GirthAtLeast E (2*h+2)) (hs : ∀ ⦃u v⦄, E u v → u ∈ A) :
    ((firstHalves E h).card : ℝ) + (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) =
      2 * edgeCount E side * ((edgeCount E side:ℝ) - A.card + 1) := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  have he := path_identity (E:=E) (side:=side) sy cr hg hs ho
  rw [edge_count (E:=E) (side:=side) sy cr] at he
  rw [firstHalves_card sy hg]
  unfold mass at he
  rw [he]
  ring

def nonisolated (E : V → V → Prop) := univ.filter (fun x => ∃ y, E x y)

include sy cr in
theorem path_identity_nonisolated (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) (g : GirthAtLeast E (2*h+2)) :
    let A := nonisolated E
    let e := (edgeCount E side : ℝ)
    ((firstHalves E h).card : ℝ) + (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) =
      2*e*(e-A.card+1) ∧ 2*e*(e-A.card+1) ≤ 2*e*q^(h+1) := by
  have hs : ∀ ⦃u v⦄, E u v → u ∈ nonisolated E :=
    fun {_ v} hu => mem_filter.mpr ⟨mem_univ _,v,hu⟩
  refine ⟨path_identity_sequences (E:=E) (side:=side) sy cr ho g hs,?_⟩
  have he := (path_defect (E:=E) (side:=side) sy cr ho hh hq hv g hs).2
  rw [edge_count (E:=E) (side:=side) sy cr] at he
  linarith only [he]

open Real Process

include sy cr in
theorem exchange_budget {A : Finset V} {s : Sample (Root V h)} (m : Model s E)
    (hs : ∀ ⦃u v⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ deg E x)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : vol V ≤ 2*n q h)
    (g : GirthAtLeast E (2*h+2)) :
    let p := s.law (arc (h+2))
    (∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2) +
      2 * (∑ a ∈ paths E (h+2) with heavy E h a, p a) ≤ 14 * D s q := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  have hm := (moore (E:=E) (side:=side) sy cr ho hh hq hv g).1
  have hp := vol_pos s
  have hq' : 0 < q := by linarith
  have hc : 0 < 1/(vol V*(q+1)*q^(h+1)) := by positivity
  have hb : edgeMass E*q^(h+1)*(1/(vol V*(q+1)*q^(h+1))) ≤ 1 := by
    rw [one_div,← div_eq_mul_inv,div_le_one (by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  have he := swap_budget (E:=E) (side:=side) sy cr hg hs hd ho hh hq hv
    (s.law (arc (h+2))) (fun x _ => s.nn _ _) (s.mass _ (fun _ hf => m.long_path hf)) hc hb
  rw [m.long_deficit] at he
  exact he

/-- Record the entire initial segment, including both endpoints. -/
def firstHalf (f : Root V h) : Fin (h+3) → V := fun i => forward f i.val

include sy in
/-- The four labels and the full initial segment determine each other on tours. -/
theorem firstHalf_info {s : Sample (Root V h)} (m : Model s E) (hg : HighGirth E h) :
    s.info (arc (h+2)) = s.info firstHalf := by
  refine s.info_eq ?_ ?_
  · intro f g hf hg' he
    rw [arc_code,arc_code] at he
    have e := leg_eq sy hg ((m.valid hf).split sy).pa ((m.valid hg').split sy).pa
      (congrArg (·.1.1) he) (congrArg (·.2.1) he) (congrArg (·.2.2) he) (congrArg (·.1.2) he)
    exact funext fun i => e i.val (by omega)
  · intro f g _ _ he
    rw [arc_code,arc_code]
    have e (i : ℕ) (hi : i < h+3) : forward f i = forward g i := congrFun he ⟨i,hi⟩
    exact Prod.ext (Prod.ext (e 0 (by omega)) (e (h+2) (by omega)))
      (Prod.ext (e 1 (by omega)) (e (h+1) (by omega)))

open scoped Fin.CommRing in
/-- Shift invariance identifies the gain for the incoming step with the usual second step. -/
theorem delta_eq {s : Sample (Root V h)} (m : Model s E) (q : ℝ) :
    delta s q = s.info (fun f => ((f 0,f 1),f 2)) - s.info edge - log q := by
  have he : (fun f : Root V h => duo edge u (tr 1 f)) =
      (fun f => ((f 1,f 2),f 0)) := by
    funext f
    simp [duo,edge,u,tr,one_add_one_eq_two]
  unfold delta
  rw [← m.shiftInfo 1 (duo edge u),he]
  congr 2
  refine s.info_eq ?_ ?_ <;> intro f g _ _ eq <;>
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (by simpa only [Prod.mk.injEq] using eq :
      (_ ∧ _) ∧ _) <;> simp only [h₁,h₂,h₃]

include sy cr in
theorem entropy_gaps (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : vol V = 2*n q h) (g : GirthAtLeast E (2*h+2))
    (hne : (tours E (by omega : 0 < 2*(h+2))).Nonempty) :
    let s : Sample (Root V h) := ⟨_,hne⟩
    delta s q ≤ 0 ∧ 2*a s - 2*delta s q ≤ D s q ∧ 2*b s q ≤ D s q := by
  let s : Sample (Root V h) := ⟨_,hne⟩
  have m : Model s E := rfl
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  have hm := (moore (E:=E) (side:=side) sy cr ho hh hq hv.le g).1
  have hp : 0 < q := by linarith
  have hmarkov := m.markov_bound sy hg cr ho hp hv
  rw [Nat.cast_sub (by omega : 1 ≤ h),Nat.cast_one] at hmarkov
  obtain ⟨hu,ha,hD⟩ := markov_consequences hp (m.b_nn hp hm)
    (m.delta_bound sy hp) hmarkov (m.first_half_deficit hp)
  exact ⟨hu,sub_le_iff_le_add.mpr ha,hD⟩

include sy cr in
theorem exclusion_lower_bound (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
    (hv : vol V ≤ 2*n q h) (g : GirthAtLeast E (2*h+2))
    (hd : ∀ x ∈ nonisolated E, 2 ≤ deg E x)
    (hne : (tours E (by omega : 0 < 2*(h+2))).Nonempty) :
    let s : Sample (Root V h) := ⟨_,hne⟩
    1 - 35/2*D s q - 5*b s q - 7*a s ≤ q * (∑ t, nu s E t * Q s E t.1 t.2) := by
  let s : Sample (Root V h) := ⟨_,hne⟩
  have m : Model s E := rfl
  have hs : ∀ ⦃u v⦄, E u v → u ∈ nonisolated E :=
    fun {_ v} hu => mem_filter.mpr ⟨mem_univ _,v,hu⟩
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cr g
  have hm := (moore (E:=E) (side:=side) sy cr ho hh (by linarith : 8 ≤ q) hv g).1
  change 1 - 35/2*D s q - 5*b s q - 7*a s ≤ q * (∑ t, nu s E t * Q s E t.1 t.2)
  rw [spent]
  exact m.cost_sharp sy cr hg hs hd ho hh hq hv hm

/-- The mass correction is exact even when the reference measure has mass above one. -/
theorem hell_unnormalized {α : Type} [Fintype α] {p r : α → ℝ}
    (hp : Prob p) (hr : ∀ i, 0 ≤ r i) (hc : Covers p r) :
    H2 p r + 1 - ∑ i, r i ≤ ∑ i ∈ univ.filter (fun i => 0 < p i), p i * log (p i / r i) := by
  have aux (i : α) : (√(p i) - √(r i))^2 ≤
      (if 0 < p i then p i * log (p i / r i) else 0) + (r i - p i) := by
    by_cases hi : 0 < p i
    · rw [if_pos hi,log_div hi.ne' (hc i hi).ne']
      exact hell_remainder hi.le (hc i hi)
    · have e := le_antisymm (not_lt.mp hi) (hp.nn i)
      rw [if_neg hi,e,Real.sqrt_zero,zero_sub,neg_sq,Real.sq_sqrt (hr i),sub_zero,zero_add]
  have H := sum_le_sum (s:=univ) fun i _ => aux i
  rw [sum_add_distrib,sum_sub_distrib,hp.total] at H
  rw [sum_filter]
  unfold H2
  linarith only [H]

end GirthCycles.Bounded
