import BoundedCycles

/-! A weighted inequality for all bipartite graphs at the given orders,
two consequences for ordinary cycles, and components of a shorter entropy argument.

See FullGirth, AllGirth, CycleComparison and PolygonOrder for the general
unweighted results, the orbit count and the comparison with a polygon. -/

/- Middle -/
/-! A path identity involving all missing pairs of opposite vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ} {x y r s : V}
  {side : V → Bool}

def both (E : V → V → Prop) (a : Code V) : Finset (V × V) :=
  (nbr E a.1.1).erase a.2.1 ×ˢ (nbr E a.1.2).erase a.2.2

variable (sy : ∀ {u v}, E u v → E v u) (hg : HighGirth E h)

include sy hg in
theorem mass_middle (hi : 0 < i) (hi' : i ≤ h) :
    mass E (i+2) = ∑ a ∈ ends E i, prodDeg E a := by
  have hm : ((paths E i).sigma (both E)).card = (paths E (i+2)).card := by
    refine card_bij (fun w _ => (w.2,w.1.1)) ?_ ?_ ?_
    · rintro ⟨⟨⟨r,s⟩,u,v⟩,x,y⟩ hw
      obtain ⟨ha,hb⟩ := mem_sigma.mp hw
      have t := mem_paths.mp ha
      obtain ⟨hx,hy⟩ := mem_product.mp hb
      obtain ⟨hn,ex⟩ := mem_erase.mp hx
      obtain ⟨hm,ey⟩ := mem_erase.mp hy
      exact mem_paths.mpr ((Run.step (sy (mem_nbr.mp ex)) t hn).append (mem_nbr.mp ey) hm.symm)
    · rintro ⟨⟨⟨r,s⟩,u,v⟩,x,y⟩ hw ⟨⟨⟨r',s'⟩,u',v'⟩,x',y'⟩ hw' he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := (Prod.mk.inj he).imp Prod.mk.inj Prod.mk.inj
      have p := mem_paths.mp (mem_sigma.mp hw).1
      have t := mem_paths.mp (mem_sigma.mp hw').1
      rw [hg.first_eq sy p t (by omega),hg.last_eq sy p t (by omega)]
    · rintro ⟨⟨x,y⟩,r,s⟩ hp
      have p := mem_paths.mp hp
      obtain ⟨u,t,hx⟩ := p.tail (by omega)
      obtain ⟨v,u',hy⟩ := (t.reverse sy).tail hi
      exact ⟨⟨((r,s),(u,v)),(x,y)⟩,mem_sigma.mpr ⟨mem_paths.mpr (u'.reverse sy),
        mem_product.mpr ⟨mem_erase.mpr ⟨hx,mem_nbr.mpr (sy p.start)⟩,
          mem_erase.mpr ⟨hy,mem_nbr.mpr p.finish⟩⟩⟩,rfl⟩
  unfold mass
  rw [← hm,card_sigma,Nat.cast_sum]
  refine sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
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
  · rintro ⟨⟨x,y⟩,r,s⟩ ha
    have p := mem_paths.mp ha
    unfold both
    simp only [card_product,Nat.cast_mul]
    rw [erase_one (mem_nbr.mpr p.start),erase_one (mem_nbr.mpr (sy p.finish))]
    rfl

include sy hg in
theorem cover_telescope (ho : Odd i) (hi : i ≤ h) :
    ∑ a ∈ cover E i, (prodDeg E a - 1) = mass E (i+2) - edgeMass E := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero =>
    change 1 ≤ h at hi
    change (∑ a ∈ cover E 1, (prodDeg E a - 1)) = mass E (1+2) - edgeMass E
    rw [cover_one,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      ← mass_middle sy hg (by omega) hi,ends_card sy hg hi,mass_one]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+2 by omega] at hi ⊢
    let j := 2*k+1
    have hu : cover E (j+2) = cover E j ∪ ends E (j+2) := by
      ext ⟨x,y⟩
      rw [mem_union,mem_ends,mem_cover,mem_cover]
      unfold j
      constructor
      · rintro ⟨i,hi,⟨l,hl⟩,u⟩
        by_cases he : i = 2*k+1+2
        · exact .inr (he ▸ u)
        exact .inl ⟨i,by omega,⟨l,hl⟩,u⟩
      · rintro (⟨i,hi,ho,p⟩|u)
        · exact ⟨i,by omega,ho,p⟩
        exact ⟨_,le_rfl,⟨k+1,by omega⟩,u⟩
    have hd : Disjoint (cover E j) (ends E (j+2)) := by
      rw [disjoint_left]
      rintro ⟨x,y⟩ ha hb
      obtain ⟨i,hi',_,r,s,p⟩ := mem_cover.mp ha
      obtain ⟨a,b,t⟩ := mem_ends.mp hb
      have := hg.length_eq sy p t (by unfold j at *;omega)
      omega
    have ht := ih (by omega)
    rw [hu,sum_union hd,ht,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      ← mass_middle sy hg (by omega) hi,ends_card sy hg hi]

    ring
end GirthCycles.Bounded
end

/- Complement -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ}

def opposite (side : V → Bool) (A : Finset V) : Finset (V × V) :=
  (A ×ˢ A).filter (fun p => side p.1 ≠ side p.2)

variable (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy cross hs in
theorem half (x : V) :
    (∑ y ∈ A, if side x ≠ side y then deg E y else 0) = edgeMass E / 2 := by
  let F : V → ℝ := fun y => if side x ≠ side y then 1 else 0
  let D : V → ℝ := fun y => deg E y * F y
  have hu (y : V) : D y = if side x ≠ side y then deg E y else 0 := by
    unfold D F
    split <;> simp
  have h₁ (y : V) : ∑ _z ∈ nbr E y, F y = D y := by simp [D,deg]
  have h₂ (y : V) : ∑ z ∈ nbr E y, F z = deg E y - D y := by
    have hh (z) (hz : z ∈ nbr E y) : F z = 1-F y := by
      have he := cross (mem_nbr.mp hz)
      unfold F
      cases h1 : side x <;> cases h2 : side y <;> cases h3 : side z <;>
        simp [h2,h3] at he ⊢
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_sub,mul_one]
    rfl
  have hm := exchange (E:=E) sy F
  simp only [h₁,h₂,sum_sub_distrib] at hm
  have he : ∑ y ∈ A, D y = ∑ y, D y := support_sum hs F
  rw [← sum_congr rfl (fun y _ => hu y),he]
  unfold edgeMass
  linarith only [hm]

include sy cross hs in
theorem opposite_sum :
    ∑ a ∈ opposite side A, (prodDeg E a - 1) =
    edgeMass E * (edgeMass E / 2 - A.card) := by
  have hm (F : V → ℝ) :
      ∑ a ∈ opposite side A, F a.1 * deg E a.2 = (∑ x ∈ A, F x) * (edgeMass E / 2) := by
    unfold opposite
    rw [sum_filter,sum_product,sum_mul]
    refine sum_congr rfl (fun x _ => ?_)
    rw [← half (E:=E) (side:=side) sy cross hs x,mul_sum]
    exact sum_congr rfl fun y _ => by dsimp;split <;> simp only [mul_zero]
  have hv : ∑ a ∈ opposite side A, deg E a.1 = ∑ a ∈ opposite side A, 1 * deg E a.2 := by
    unfold opposite
    rw [sum_filter,sum_filter,sum_product,sum_product,sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [one_mul]
    exact if_congr ne_comm rfl rfl
  have ht : ∑ x ∈ A, deg E x = edgeMass E := by
    simpa [edgeMass] using support_sum (E:=E) (A:=A) hs (fun _ => 1)
  have he (a : V × V) : prodDeg E a - 1 = (deg E a.1 - 1) * deg E a.2 - deg E a.1 := by
    unfold prodDeg;ring
  simp_rw [he]
  rw [sum_sub_distrib,hv,hm (fun x => deg E x-1),hm (fun _ => 1),
    sum_sub_distrib,ht,sum_const,nsmul_eq_mul,mul_one]
  ring

include sy cross hs in
theorem opposite_subset : cover E h ⊆ opposite side A := by
  rintro ⟨x,y⟩ ha
  have hxy := mem_opp.mp (cover_subset (E:=E) (side:=side) (j:=h) cross ha)
  obtain ⟨_,_,_,_,_,p⟩ := mem_cover.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hs p.start,hs (sy p.finish)⟩,hxy⟩

include sy cross hg hs in
theorem path_identity (ho : Odd h) :
    mass E (h+2) + (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) =
    edgeMass E * (edgeMass E/2 - A.card + 1) := by
  rw [sum_sdiff_eq_sub (opposite_subset (E:=E) (h:=h) (side:=side) sy cross hs),
    opposite_sum (E:=E) (side:=side) sy cross hs,cover_telescope sy hg ho le_rfl]
  ring

include sy cross hg hs hd in
theorem path_cap (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) :
    mass E (h+2) + (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) ≤
      edgeMass E * q^(h+1) := by
  have hm : edgeMass E ≤ A.card * (q+1) := by
    by_contra! he
    exact he.ne' (core_saturation (E:=E) (A:=A) (side:=side) sy cross hg hs hd hq ho hh hv he.le).1
  have ha : (A.card:ℝ) ≤ 2*n q h := le_trans (Nat.cast_le.mpr (card_le_univ A)) hv
  have hn : n q h * (q-1) = q^(h+1) - 1 := by
    unfold n
    exact geom_sum_mul q (h+1)
  rw [path_identity (E:=E) (side:=side) sy cross hg hs ho]
  apply mul_le_mul_of_nonneg_left _ (by unfold edgeMass deg;exact sum_nonneg fun _ _ => by positivity)
  linarith only [hn,hm,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ q-1)]

include sy cross hg hs hd in
theorem path_mass_le (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) :
    mass E (h+2) ≤ edgeMass E * q^(h+1) := by
  apply le_trans _ (path_cap (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv)
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro a ha
  have ht := (mem_filter.mp (mem_sdiff.mp ha).1).1
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  apply sub_nonneg.mpr
  unfold prodDeg
  exact one_le_mul_of_one_le_of_one_le (by linarith [hd _ hx]) (by linarith [hd _ hy])

end GirthCycles.Bounded
end

/- Safety -/
/-! A bounded weight, equal to one at the reference degree. -/
noncomputable section
open Real
namespace GirthCycles.Bounded
variable {q a b u v t z : ℝ}

def tax (q a : ℝ) :=
  if 2*a ≤ q+1 then 4 else ((q-1)/(a-1))^2

theorem tax_nn (q a : ℝ) : 0 ≤ tax q a := by
  unfold tax; split <;> positivity

theorem tax_le (hq : 11 ≤ q) (ha : 1 ≤ a) :
    tax q a ≤ 4 ∧ tax q a * (a-1)^2 ≤ (q-1)^2 ∧ tax q a * a^2 ≤ (q+1)^2 := by
  unfold tax
  split
  · rename_i hi
    have h1 := mul_nonneg (by linarith : 0 ≤ q+1-2*a) (by linarith : 0 ≤ q-1+2*(a-1))
    have h2 := mul_nonneg (by linarith : 0 ≤ q+1-2*a) (by linarith : 0 ≤ q+1+2*a)
    exact ⟨le_rfl,by linarith only [h1],by linarith only [h2]⟩
  rename_i hi
  have hp : 0 < a-1 := by linarith
  have hq0 : 0 < q-1 := by linarith
  have hd : (q-1)/(a-1) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨by nlinarith [div_pos hq0 hp],?_,?_⟩
  · rw [← mul_pow,div_mul_cancel₀ _ hp.ne']
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

theorem tax_tangent (hq : 11 ≤ q) (ha : 1 ≤ a) :
    (q-1)+2*(q-a) ≤ (q-1)*tax q a := by
  unfold tax
  split
  · linarith
  rename_i hi
  have hp : 0 < a-1 := by linarith
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh := mul_nonneg (sq_nonneg (q-a)) (by linarith : 0 ≤ q+2*a-3)
  linarith only [hh]

theorem tax_reciprocal (hq : 11 ≤ q) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hp : a*b ≤ q^2) :
    2 ≤ tax q a + tax q b := by
  by_cases h1 : 2*a ≤ q+1
  · have he : tax q a = 4 := if_pos h1
    linarith [tax_nn q b]
  by_cases h2 : 2*b ≤ q+1
  · have he : tax q b = 4 := if_pos h2
    linarith [tax_nn q a]
  have ha1 : 0 < a-1 := by linarith
  have hb1 : 0 < b-1 := by linarith
  have he : (a-1)*(b-1) ≤ (q-1)^2 := by
    by_cases hh : 2*q ≤ a+b
    · linarith
    have hw := mul_nonneg (by linarith : 0 ≤ 2*q-a-b) (by linarith : 0 ≤ 2*q+a+b-4)
    nlinarith [sq_nonneg (a-b)]
  have ht : 1 ≤ ((q-1)/(a-1))*((q-1)/(b-1)) := by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos ha1 hb1),one_mul,← sq]
    exact he
  unfold tax
  rw [if_neg h1,if_neg h2]
  linarith only [ht,sq_nonneg ((q-1)/(a-1)-(q-1)/(b-1))]

theorem tax_good (hq : 11 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    tax q (√(u*v)) * ((u-1)*(v-1)) ≤ (q-1)^2 := by
  have ht : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu hv
  have hs : 1 ≤ √(u*v) := Real.one_le_sqrt.mpr ht
  have he := Real.sq_sqrt (show 0 ≤ u*v by linarith)
  have ham : 2*√(u*v) ≤ u+v := by nlinarith [sq_nonneg (u-v),Real.sqrt_nonneg (u*v)]
  have hle : (u-1)*(v-1) ≤ (√(u*v)-1)^2 := by linarith
  exact (mul_le_mul_of_nonneg_left hle (tax_nn q _)).trans (tax_le hq hs).2.1

theorem tax_easy (hq : 11 ≤ q) (ht : 1 ≤ t) (hs : t ≤ 25) :
    tax q (√t) * t ≤ (q-1)^2 := by
  have h1 := (tax_le hq (Real.one_le_sqrt.mpr ht)).1
  have hh := mul_le_mul h1 hs (by linarith) (by norm_num)
  nlinarith [sq_nonneg (q-11)]

theorem tax_raw (hq : 11 ≤ q) (ht : 1 ≤ t) : tax q (√t) * t ≤ (q-1)^2 + 4*q := by
  have hh := (tax_le hq (Real.one_le_sqrt.mpr ht)).2.2
  rw [Real.sq_sqrt (by linarith)] at hh
  linarith

theorem tax_surplus (hq : 11 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 25 < u*v) :
    (u+1)*(v+1)*(4*q) ≤ (u*v-1)*(q-1)^2 := by
  have h0 : (u+1)*(v+1) ≤ (13/6)*(u*v-1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have h1 : 13/6*(4*q) ≤ (q-1)^2 := by nlinarith [sq_nonneg (q-11)]
  apply (mul_le_mul_of_nonneg_right h0 (by linarith : 0 ≤ 4*q)).trans
  rw [mul_comm (13/6:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

end GirthCycles.Bounded
end

/- SharpWeight -/
/-! A sharp inequality for weighted rooted cycles. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ}

def risky (E : V → V → Prop) (h : ℕ) (a : Code V) :=
  a.1 ∉ cover E h ∧ 25 < prodDeg E a.1

def cycleRate (E : V → V → Prop) (q : ℝ) (f : Fin (2*(h+2)) → V) :=
  tax q (√(prodDeg E (code f).1.1))

def weightedCount (E : V → V → Prop) (q : ℝ) (h : ℕ) :=
  ∑ f ∈ tours E (by omega : 0 < 2*(h+2)), cycleRate E q f

variable (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy hg in
theorem tax_path (hq : 11 ≤ q) (ho : Odd h) {a : Code V} (ha : a ∈ paths E (h+2)) :
    tax q (√(prodDeg E a.1)) * (options E h a).card ≤
      (q-1)^2 + if risky E h a then 4*q else 0 := by
  rcases (options E h a).eq_empty_or_nonempty with h0|hp
  · rw [h0,card_empty,Nat.cast_zero,mul_zero];split <;> nlinarith
  obtain ⟨hu,hv⟩ := degree_end sy ha hp
  have ht : 1 ≤ prodDeg E a.1 :=
    one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ deg E a.1.1-1)
      (by linarith : 1 ≤ deg E a.1.2-1)
  have hm := mul_le_mul_of_nonneg_left (option_product sy ha) (tax_nn q (√(prodDeg E a.1)))
  split
  · exact hm.trans (tax_raw hq ht)
  rename_i hn
  rw [add_zero]
  by_cases hc : a.1 ∈ cover E h
  · apply (mul_le_mul_of_nonneg_left (option_short sy hg ho ha hc) (tax_nn q _)).trans
    rw [show deg E a.1.1-2=deg E a.1.1-1-1 by ring,show deg E a.1.2-2=deg E a.1.2-1-1 by ring]
    exact tax_good hq (by linarith) (by linarith)
  exact hm.trans (tax_easy hq ht (le_of_not_gt (fun he => hn ⟨hc,he⟩)))

include sy cross hs hd in
theorem risky_cost (hq : 11 ≤ q) (ho : Odd h) :
    (((paths E (h+2)).filter (risky E h)).card:ℝ) * (4*q) ≤
      (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) * (q-1)^2 := by
  let B := opposite side A \ cover E h
  let F : (V × V) → Finset (V × V) := fun p =>
    if 25 < prodDeg E p then (nbr E p.1) ×ˢ (nbr E p.2) else ∅
  have hm : ((paths E (h+2)).filter (risky E h)).card ≤ (B.sigma F).card := by
    apply card_le_card_of_injOn (fun a => ⟨a.1,a.2⟩)
    · rintro ⟨⟨x,y⟩,r,s⟩ ha
      obtain ⟨hp,hc,he⟩ := mem_filter.mp ha
      have p := mem_paths.mp hp
      have hpar := parity (side := side) (E := E) cross p
      have hop := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
      refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hs p.start,hs (sy p.finish)⟩,hop⟩,hc⟩,?_⟩
      change (r,s) ∈ F (x,y)
      unfold F
      rw [if_pos (show 25 < prodDeg E (x,y) from he)]
      exact mem_product.mpr ⟨mem_nbr.mpr p.start,mem_nbr.mpr (sy p.finish)⟩
    · intro a _ b _ he
      exact congrArg (fun p : ((_ : V × V) × (V × V)) => (p.1,p.2)) he
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by linarith : 0 ≤ 4*q)).trans
  rw [card_sigma,Nat.cast_sum,sum_mul,sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp ha).1).1
  have hu : 1 ≤ deg E a.1-1 := by linarith only [hd _ hx]
  have hv : 1 ≤ deg E a.2-1 := by linarith only [hd _ hy]
  unfold F
  split
  · rename_i ht
    have hh := tax_surplus hq hu hv ht
    rw [sub_add_cancel,sub_add_cancel] at hh
    rw [card_product,Nat.cast_mul]
    exact hh
  rw [card_empty,Nat.cast_zero,zero_mul]
  exact mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu hv)) (sq_nonneg _)

include sy hg in
theorem weighted_paths (hh : 2 ≤ h) :
    weightedCount E q h =
      ∑ a ∈ paths E (h+2), tax q (√(prodDeg E a.1)) * (options E h a).card := by
  let F : ((_ : Code V) × (V × V)) → ℝ := fun w => tax q (√(prodDeg E w.1.1))
  have he : (∑ w ∈ pairs E h, F w) =
      ∑ a ∈ paths E (h+2), tax q (√(prodDeg E a.1)) * (options E h a).card := by
    unfold pairs
    rw [sum_sigma]
    exact sum_congr rfl fun a _ => by simp [F,mul_comm]
  rw [← he]
  unfold weightedCount
  refine sum_bij (fun f _ => code f) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun f hf => code_mem sy (mem_tours.mp hf)
  · exact fun f hf g hg' he => code_inj sy hg (mem_tours.mp hf) (mem_tours.mp hg') he
  intro w hw
  obtain ⟨f,hf,he⟩ := code_surj sy hg hh w hw
  exact ⟨f,mem_tours.mpr hf,he⟩

include sy cross hg hs hd in
theorem weighted_core (ho : Odd h) (hh : 3 ≤ h) (hq : 11 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) :
    weightedCount E q h ≤ edgeMass E * (edgeMass E/2 - A.card + 1) * (q-1)^2 ∧
    weightedCount E q h ≤ edgeMass E * q^(h+1) * (q-1)^2 := by
  have hcost := risky_cost (E:=E) (side:=side) sy cross hs hd hq ho
  have hu := sum_le_sum (s:=paths E (h+2)) (fun _ ha => tax_path sy hg hq ho ha)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hu
  have hb := hu.trans (add_le_add le_rfl hcost)
  change weightedCount E q h ≤ _ ∧ weightedCount E q h ≤ _
  rw [weighted_paths sy hg (by omega)]
  rw [← add_mul] at hb
  exact ⟨hb.trans_eq (congrArg (fun z => z*(q-1)^2)
    (path_identity (E:=E) (side:=side) sy cross hg hs ho)),
    hb.trans (mul_le_mul_of_nonneg_right (path_cap (E:=E) (side:=side)
      sy cross hg hs hd ho hh (by linarith : 8 ≤ q) hv) (sq_nonneg _))⟩

end GirthCycles.Bounded
end

/- Active -/
/-! Removing vertices outside all target cycles. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E G : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ}

def active (E : V → V → Prop) (h : ℕ) : Finset V :=
  univ.filter fun x => ∃ f ∈ tours E (by omega : 0 < 2*(h+2)), ∃ i, f i = x

theorem active_mem {f : Fin (2*(h+2)) → V} (p : IsTour E (by omega : 0 < 2*(h+2)) f) (i) :
    f i ∈ active E h := mem_filter.mpr ⟨mem_univ _,f,mem_tours.mpr p,i,rfl⟩

theorem active_tours (E : V → V → Prop) (h : ℕ) :
    tours (induced E (active E h)) (by omega : 0 < 2*(h+2)) =
    tours E (by omega : 0 < 2*(h+2)) := by
  ext f
  rw [mem_tours,mem_tours]
  constructor
  · exact fun p => ⟨p.injective,fun i hi => (p.adjacent i hi).1⟩
  intro p
  have hu (i) : forward f i ∈ active E h := by
    unfold forward point
    split <;> exact active_mem p _
  exact ⟨p.injective,fun i hi => ⟨p.adjacent i hi,hu _,hu _⟩⟩

theorem tour_vertex {f : Fin (2*(h+2)) → V} (sy : ∀ {u v}, E u v → E v u)
    (p : IsTour E (by omega : 0 < 2*(h+2)) f) (i : Fin (2*(h+2))) :
    2 ≤ deg E (f i) := by
  let hm : 0 < 2*(h+2) := by omega
  obtain ⟨j,hj⟩ := (successor_bij hm).2 i
  have ha : E (f j) (f i) := by
    rw [← hj]
    exact p.next j
  have hb := p.next i
  apply deg_two hb (sy ha)
  intro he
  have ht : successor hm i = j := p.injective he
  have h1 := congrArg Fin.val ht
  have h2 := congrArg Fin.val hj
  unfold successor at h1 h2
  split at h1 <;> split at h2 <;> simp only at h1 h2 <;> omega

theorem active_min (sy : ∀ {u v}, E u v → E v u) :
    ∀ x ∈ active E h, 2 ≤ deg (induced E (active E h)) x := by
  intro x hx
  obtain ⟨f,hf,i,rfl⟩ := (mem_filter.mp hx).2
  rw [← active_tours E h] at hf
  exact tour_vertex (fun he => ⟨sy he.1,he.2.2,he.2.1⟩) (mem_tours.mp hf) i

theorem deg_le (sub : ∀ ⦃x y⦄, G x y → E x y) (x) : deg G x ≤ deg E x := by
  apply Nat.cast_le.mpr
  apply card_le_card
  exact fun _ hy => mem_nbr.mpr (sub (mem_nbr.mp hy))

theorem tax_decreasing {a b : ℝ} (hq : 11 ≤ q) (ha : 1 ≤ a) (hab : a ≤ b) :
    tax q b ≤ tax q a := by
  by_cases h : 2*a ≤ q+1
  · rw [show tax q a = 4 from if_pos h]
    exact (tax_le hq (ha.trans hab)).1
  have hb : ¬2*b ≤ q+1 := by linarith
  have ha' : 0 < a-1 := by linarith
  have hb' : 0 < b-1 := by linarith
  have hq' : 0 < q-1 := by linarith
  unfold tax
  rw [if_neg hb,if_neg h]
  exact pow_le_pow_left₀ (div_pos hq' hb').le
    (div_le_div_of_nonneg_left hq'.le ha' (by linarith)) _

theorem rate_le (hq : 11 ≤ q) (sy : ∀ {u v}, G u v → G v u)
    (sub : ∀ ⦃x y⦄, G x y → E x y)
    {f : Fin (2*(h+2)) → V} (p : IsTour G (by omega : 0 < 2*(h+2)) f) :
    cycleRate E q f ≤ cycleRate G q f := by
  have hp := pos_end (E:=G) sy p
  apply tax_decreasing hq (one_le_sqrt.mpr hp)
  apply sqrt_le_sqrt
  obtain ⟨ha,hb⟩ := mem_sigma.mp (code_mem sy p)
  obtain ⟨hu,hv⟩ := degree_end sy ha ⟨_,hb⟩
  unfold prodDeg
  exact mul_le_mul (sub_le_sub (deg_le sub _) le_rfl) (sub_le_sub (deg_le sub _) le_rfl)
    (by linarith only [hv]) (by linarith only [hu,deg_le sub (code f).1.1.1])

theorem weighted_linear (sy : ∀ {u v}, E u v → E v u)
    (cross : ∀ {u v}, E u v → side u ≠ side v)
    (ho : Odd h) (hh : 3 ≤ h) (hq : 11 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) (g : GirthAtLeast E (2*h+2)) :
    weightedCount E q h ≤ edgeMass E * q^(h+1) * (q-1)^2 := by
  have hg : HighGirth E h := high_of_girth (E:=E) (side:=side) cross g
  let G := induced E (active E h)
  have sub : ∀ ⦃x y⦄, G x y → E x y := fun _ _ he => he.1
  have sy' : ∀ {u v}, G u v → G v u := fun he => ⟨sy he.1,he.2.2,he.2.1⟩
  have cr' : ∀ {u v}, G u v → side u ≠ side v := fun he => cross he.1
  have hs : ∀ ⦃u v⦄, G u v → u ∈ active E h := fun _ _ he => he.2.1
  have hg' : HighGirth G h := hg.subgraph (fun he => he.1)
  have hm := (weighted_core (E:=G) (side:=side) (A:=active E h)
    sy' cr' hg' hs (active_min (E:=E) (h:=h) sy) ho hh hq hv).2
  have hc : weightedCount E q h ≤ weightedCount G q h := by
    unfold weightedCount G
    rw [← active_tours E h]
    exact sum_le_sum fun f hf => rate_le (G:=G) (E:=E) hq sy' sub (mem_tours.mp hf)
  apply (hc.trans hm).trans
  have he : edgeMass G ≤ edgeMass E := sum_le_sum (fun x _ => deg_le sub x)
  have hq0 : 0 ≤ q := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (pow_nonneg hq0 _)) (sq_nonneg _)

end GirthCycles.Bounded
end

/- WeightsEnd -/
/-! Consequences for the unweighted count. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {q : ℝ} {side : V → Bool}

def oppositeBranch (E : V → V → Prop) (f : Fin (2*(h+2)) → V) :=
  √(prodDeg E (code f).1.1)

/-- Only the two opposed edges of each rooted oriented cycle enter the test. -/
def OppositeCap (E : V → V → Prop) (q : ℝ) (h : ℕ) :=
  ∀ f ∈ tours E (by omega : 0 < 2*(h+2)),
    oppositeBranch E f * oppositeBranch E (turn (by omega : 0 < 2*(h+2)) f) ≤ q^2

/-- A test on the aggregate of the geometric means on opposite pairs. -/
def MeanCap (E : V → V → Prop) (q : ℝ) (h : ℕ) :=
  (∑ f ∈ tours E (by omega : 0 < 2*(h+2)),
    min (oppositeBranch E f) ((3*q-1)/2)) ≤ tourMass E h * q

variable (sy : ∀ {u v}, E u v → E v u)
  (cross : ∀ {u v}, E u v → side u ≠ side v)

include sy in
theorem edges_opposite (cap : EdgeCap E q) : OppositeCap E q h := by
  intro f hf
  have p := mem_tours.mp hf
  let hm : 0 < 2*(h+2) := by omega
  have hn (i : ℕ) (hi : i < 2*(h+2)) : E (forward f i) (forward (turn hm f) i) := by
    unfold forward
    rw [point_lt _ _ hi,point_lt _ _ hi]
    exact p.next ⟨i,hi⟩
  unfold oppositeBranch
  rw [← Real.sqrt_mul (le_trans zero_le_one (pos_end sy p))]
  apply le_trans (Real.sqrt_le_sqrt (y:=q^2*q^2) ?_) (Real.sqrt_mul_self (sq_nonneg q)).le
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

include sy in
theorem opposite_weight (hq : 11 ≤ q) (cap : OppositeCap E q h) :
    tourMass E h ≤ weightedCount E q h := by
  let hm : 0 < 2*(h+2) := by omega
  have hu (f) (hf : f ∈ tours E hm) : 2 ≤ cycleRate E q f + cycleRate E q (turn hm f) := by
    have p := mem_tours.mp hf
    exact tax_reciprocal hq (one_le_sqrt.mpr (pos_end sy p))
      (one_le_sqrt.mpr (pos_end sy p.turn)) (cap f hf)
  have ht := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,turn_sum] at ht
  unfold tourMass weightedCount
  linarith only [ht]

include sy in
theorem mean_weight (hq : 11 ≤ q) (cap : MeanCap E q h) :
    tourMass E h ≤ weightedCount E q h := by
  let hm : 0 < 2*(h+2) := by omega
  have hu (f) (hf : f ∈ tours E hm) :
      (q-1)+2*(q-min (oppositeBranch E f) ((3*q-1)/2)) ≤ (q-1)*cycleRate E q f := by
    rcases le_total (oppositeBranch E f) ((3*q-1)/2) with hl|hr
    · rw [min_eq_left hl]
      exact tax_tangent hq (one_le_sqrt.mpr (pos_end sy (mem_tours.mp hf)))
    rw [min_eq_right hr]
    have hp : 0 ≤ cycleRate E q f := tax_nn _ _
    nlinarith
  have ht := sum_le_sum hu
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,sum_sub_distrib,sum_const,
    nsmul_eq_mul] at ht
  unfold MeanCap tourMass at cap
  apply (mul_le_mul_iff_right₀ (by linarith only [hq] : 0 < q-1)).mp
  unfold tourMass weightedCount
  linarith only [ht,cap]

include sy cross in
theorem linear_cycle (ho : Odd h) (hh : 3 ≤ h) (hq : 11 ≤ q)
    (hv : (Fintype.card V:ℝ) = 2 * n q h) (g : GirthAtLeast E (2*h+2))
    (cap : OppositeCap E q h ∨ MeanCap E q h) :
    tourMass E h ≤ edgeMass E * q^(h+1) * (q-1)^2 ∧
    edgeMass E * q^(h+1) * (q-1)^2 ≤ target q h ∧
    (tourMass E h = target q h ↔ Polygon E (h+1) q) := by
  have hw : tourMass E h ≤ weightedCount E q h :=
    cap.elim (opposite_weight sy hq) (mean_weight sy hq)
  have hu := hw.trans (weighted_linear (E:=E) (side:=side) sy cross ho hh hq hv.le g)
  obtain ⟨he,hreg⟩ := moore (E:=E) (side:=side) sy cross ho hh (by linarith : 8 ≤ q) hv.le g
  rw [hv] at he hreg
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hp : 0 < q-1 := by linarith
  refine ⟨hu,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (pow_nonneg hq0.le _)) (sq_nonneg _),?_,?_⟩
  · intro htop
    rw [htop] at hu
    unfold target at hu
    have hh' := (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp hu
    have hsat := (mul_le_mul_iff_left₀ (pow_pos hq0 (h+1))).mp hh'
    exact polygon_of_regular (E:=E) (side:=side) sy cross ho hh hq1 hv g
      (hreg.mp (le_antisymm he hsat))
  · intro hpoly
    exact regular_count (E:=E) (side:=side) sy cross ho hh hq1 hv g hpoly.1

end GirthCycles.Bounded
end

/- Involution -/
/-! A direct swap of the two endpoint pairs. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {x r s y : V}
  (sy : ∀ {u v}, E u v → E v u)
  (hg : HighGirth E h)

def matched (E : V → V → Prop) (h : ℕ) : Finset (Code V) :=
  (paths E (h+2)).filter fun a => a.1 ∈ cover E h

omit [Fintype V] in
include sy hg in
theorem swap_run (ho : Odd h) (p : Run E (h+2) x r s y) (hc : Short E h x y) :
    Run E (h+2) r x y s ∧ Short E h r s := by
  obtain ⟨j,hj,ho',z,w,t⟩ := hc
  have he := hg.outer_length sy ho p t hj ho'
  subst j
  obtain ⟨hx,hy,hr,hs,hshort⟩ := (hg.bridge sy ho t).mp p
  exact ⟨(Run.step (sy hx) t hr).append (sy hy) hs.symm,hshort⟩

include sy hg in
theorem swap_member (ho : Odd h) (a : Code V) (ha : a ∈ matched E h) :
    a.swap ∈ matched E h := by
  rcases a with ⟨⟨x,y⟩,r,s⟩
  obtain ⟨p,hc⟩ := mem_filter.mp ha
  obtain ⟨u,v⟩ := swap_run sy hg ho (mem_paths.mp p) (mem_cover.mp hc)
  exact mem_filter.mpr ⟨mem_paths.mpr u,mem_cover.mpr v⟩

include sy hg in
theorem swap_distribution (ho : Odd h) (F : Code V → ℝ) :
    ∑ a ∈ matched E h, F a.swap = ∑ a ∈ matched E h, F a := by
  exact sum_bij' (fun a _ => a.swap) (fun a _ => a.swap) (swap_member sy hg ho)
    (swap_member sy hg ho) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

include sy hg in
theorem swap_hellinger (ho : Odd h) (p : Code V → ℝ) (c : ℝ) :
    ∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2 ≤
      4 * ∑ a ∈ paths E (h+2), (√(p a) - √c)^2 := by
  let F : Code V → ℝ := fun a => (√(p a)-√c)^2
  have hu (a) (_ : a ∈ matched E h) :
      (√(p a)-√(p a.swap))^2 ≤ 2*(F a + F a.swap) := by
    unfold F
    nlinarith only [sq_nonneg (√(p a)+√(p a.swap)-2*√c)]
  have ht := sum_le_sum hu
  rw [← mul_sum,sum_add_distrib,swap_distribution sy hg ho F] at ht
  have hs : ∑ a ∈ matched E h, F a ≤ ∑ a ∈ paths E (h+2), F a :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  change _ ≤ 4 * ∑ a ∈ paths E (h+2), F a
  linarith only [ht,hs]

end GirthCycles.Bounded
end

/- Heavy -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ}

def heavy (E : V → V → Prop) (h : ℕ) (a : Code V) :=
  a.1 ∉ cover E h ∧ 2 ≤ prodDeg E a.1

variable (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy cross hs hd in
theorem heavy_cost (ho : Odd h) :
    (((paths E (h+2)).filter (heavy E h)).card:ℝ) ≤
      (∑ a ∈ opposite side A \ cover E h, (prodDeg E a - 1)) * 8 := by
  let B := opposite side A \ cover E h
  let F : (V × V) → Finset (V × V) := fun p =>
    if 2 ≤ prodDeg E p then (nbr E p.1) ×ˢ (nbr E p.2) else ∅
  have hm : ((paths E (h+2)).filter (heavy E h)).card ≤ (B.sigma F).card := by
    apply card_le_card_of_injOn (fun a => ⟨a.1,a.2⟩)
    · rintro ⟨⟨x,y⟩,r,s⟩ ha
      obtain ⟨hp,hc,he⟩ := mem_filter.mp ha
      have p := mem_paths.mp hp
      have hpar := parity (side := side) (E := E) cross p
      have hop := hpar.mpr (by obtain ⟨k,hk⟩ := ho;exact ⟨k+1,by omega⟩)
      refine mem_sigma.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hs p.start,hs (sy p.finish)⟩,hop⟩,hc⟩,?_⟩
      change (r,s) ∈ F (x,y)
      unfold F
      rw [if_pos (show 2 ≤ prodDeg E (x,y) from he)]
      exact mem_product.mpr ⟨mem_nbr.mpr p.start,mem_nbr.mpr (sy p.finish)⟩
    · intro a _ b _ he
      exact congrArg (fun p : ((_ : V × V) × (V × V)) => (p.1,p.2)) he
  apply (Nat.cast_le.mpr hm).trans
  rw [card_sigma,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp ha).1).1
  have hu : 1 ≤ deg E a.1-1 := by linarith only [hd _ hx]
  have hv : 1 ≤ deg E a.2-1 := by linarith only [hd _ hy]
  unfold F
  split
  · rename_i ht
    rw [card_product,Nat.cast_mul]
    change deg E a.1 * deg E a.2 ≤ _
    unfold prodDeg at ht ⊢
    have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
    linarith only [hh,ht]
  rw [card_empty,Nat.cast_zero]
  exact mul_nonneg (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu hv)) (by norm_num)

include sy cross hg hs hd in
theorem heavy_bound (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h) :
    (((paths E (h+2)).filter (heavy E h)).card:ℝ) ≤
      (edgeMass E * q^(h+1) - mass E (h+2)) * 8 := by
  have hu := heavy_cost (E:=E) (side:=side) sy cross hs hd ho
  have ht := path_cap (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
  linarith only [hu,ht]

theorem hell_remainder {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) :
    (√u - √c)^2 ≤ u * (log u - log c) + (c-u) := by
  rcases hu.eq_or_lt with h0 | hpos
  · simp [← h0,sq_sqrt hc.le]
  have H := log_tangent (Real.sqrt_pos.2 hc) (Real.sqrt_pos.2 hpos)
  rw [log_sqrt hc.le, log_sqrt hu] at H
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.sqrt_pos.2 hpos)).mp H)
    (sqrt_nonneg u)
  rw [mul_assoc, mul_self_sqrt hu] at hm
  nlinarith [sq_sqrt hu, sq_sqrt hc.le]

include sy cross hg hs hd in
theorem swap_defect (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h)
    (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a)
    (ht : ∑ a ∈ paths E (h+2), p a = 1)
    {c : ℝ} (hc : 0 < c) (hm : edgeMass E * q^(h+1)*c ≤ 1) :
    (∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2) +
      (∑ a ∈ paths E (h+2) with heavy E h a, p a) ≤
    16 * (∑ a ∈ paths E (h+2), p a * (log (p a)-log c)) := by
  have hu := heavy_bound (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv
  have hx := mul_le_mul_of_nonneg_right hu hc.le
  have hz := sum_le_sum (s:=paths E (h+2)) (fun a ha => hell_remainder (hn a ha) hc)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ht] at hz
  have hb (a) (ha : a ∈ (paths E (h+2)).filter (heavy E h)) :
      p a ≤ 2*(√(p a)-√c)^2 + 2*c := by
    nlinarith [Real.sq_sqrt (hn a (mem_filter.mp ha).1),Real.sq_sqrt hc.le,
      sq_nonneg (√(p a)-2*√c)]
  have hb' := sum_le_sum hb
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hb'
  have hu' : (∑ a ∈ paths E (h+2) with heavy E h a, (√(p a)-√c)^2) ≤
      ∑ a ∈ paths E (h+2), (√(p a)-√c)^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h0 : 0 ≤ ∑ a ∈ paths E (h+2), (√(p a)-√c)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hi := swap_hellinger sy hg ho p c
  unfold mass at hx
  linarith only [hx,hz,hb',hu',h0,hi,hm]

end GirthCycles.Bounded
end

/- Overlap -/
/-! A global estimate for the cost of excluding one additional letter. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded

theorem overlap_unit {k v p q : ℝ} (hk : 0 ≤ k) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 < q) :
    v+k*p ≤ q*(v*p)+k/q+(√v-√(k*p))^2 := by
  have h := sq_nonneg (√q*√(v*p) - √k/√q)
  rw [sub_sq,mul_pow,div_pow,Real.sq_sqrt hq.le,Real.sq_sqrt hk,
    Real.sq_sqrt (mul_nonneg hv hp)] at h
  have he : 2*(√q*√(v*p))*(√k/√q) = 2*√v*√(k*p) := by
    rw [Real.sqrt_mul hv,Real.sqrt_mul hk]
    have := Real.sqrt_pos.mpr hq
    field_simp
  rw [he] at h
  rw [sub_sq,Real.sq_sqrt hv,Real.sq_sqrt (mul_nonneg hk hp)]
  linarith only [h]

theorem overlap_global {W : Type} [Fintype W] (k v p : W → ℝ) {q : ℝ}
    (hk : ∀ w, 0 ≤ k w) (hv : Prob v) (hp : ∀ w, 0 ≤ p w) (hq : 0 < q)
    (hbudget : ∑ w, k w ≤ q) :
    (∑ w, k w * p w) - H2 v (fun w => k w * p w) ≤ q * (∑ w, v w * p w) := by
  have hu := sum_le_sum (s:=univ)
    (fun w _ => overlap_unit (hk w) (hv.nn w) (hp w) hq)
  simp only [sum_add_distrib,← mul_sum,hv.total] at hu
  have ht : ∑ w, k w/q ≤ 1 := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_one hq).mpr hbudget
  unfold H2
  linarith only [hu,ht]

theorem small_degree {α u v : ℝ} (ha : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 4*v ≤ u) : α ≤ 8*(√α-√v)^2 + 2*(√α-√u)^2 := by
  have hh : 2*√v ≤ √u := by nlinarith [Real.sq_sqrt hv,Real.sq_sqrt hu,Real.sqrt_nonneg u]
  have hl : (√α)^2 ≤ (2*(√α-√v) - (√α-√u))^2 := by
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ _
    linarith only [hh]
  rw [Real.sq_sqrt ha] at hl
  nlinarith only [hl,sq_nonneg (2*(√α-√v)+(√α-√u))]

theorem swap_final {a b D T X B J K S q : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hT : 3/4*(a+b) ≤ T) (hD : D ≤ 4*T)
    (hbad : X+B ≤ 16*D) (hpair : J ≤ X+2*(B+8*b+2*a))
    (hchange : K ≤ 2*(J+6*b+4*a))
    (hglobal : 1-a-K ≤ q*S) :
    1 - 315*T ≤ q*S := by
  linarith only [ha,hb,hX,hT,hD,hbad,hpair,hchange,hglobal]

/-- Final conversion from the entropy estimates in the two conjectural cases. -/
theorem entropy_close {a b T S q logNumber logTarget : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 3/4*(a+b) ≤ T)
    (hS : 1 - 315*T ≤ q*S) (hstrict : S < 1)
    (hnum : logNumber ≤ logTarget - T + 2*(log (1-S)-log (1-1/q)))
    (hq : 2000 ≤ q) :
    logNumber ≤ logTarget - b/2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hn : 0 < 1-1/q := sub_pos.mpr ((div_lt_one hq0).mpr (by linarith))
  have ht := log_tangent (sub_pos.mpr hstrict) hn
  have he : (1-S - (1-1/q))/(1-1/q) = (1-q*S)/(q-1) := by
    field_simp
    ring
  rw [he] at ht
  have hbound : (1-q*S)/(q-1) ≤ T/6 := by
    rw [div_le_iff₀ hq1]
    have hp : 0 ≤ T := by linarith
    linarith only [hS,mul_nonneg hp (by linarith : 0 ≤ q-1891)]
  linarith only [ha,hT,hnum,ht,hbound]

end GirthCycles.Bounded
end

/- Projected -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded

theorem hell_mass_set {α : Type} {S : Finset α} {p r : α → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hr : ∀ i ∈ S, 0 ≤ r i) :
    (√(∑ i ∈ S, p i) - √(∑ i ∈ S, r i))^2 ≤ ∑ i ∈ S, (√(p i) - √(r i))^2 := by
  have he : ∑ i ∈ S, (√(p i) - √(r i))^2 =
      (∑ i ∈ S, p i) + (∑ i ∈ S, r i) - 2 * ∑ i ∈ S, √(p i)*√(r i) := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by nlinarith only [sq_sqrt (hp i hi),sq_sqrt (hr i hi)]
  have hs := sum_mul_sq_le_sq_mul_sq S (fun i => √(p i)) (fun i => √(r i))
  have hp' := sum_congr (s₁ := S) rfl fun i hi => sq_sqrt (hp i hi)
  have hr' := sum_congr (s₁ := S) rfl fun i hi => sq_sqrt (hr i hi)
  rw [hp',hr'] at hs
  have ha := sum_nonneg hp
  have hb := sum_nonneg hr
  have hle : (∑ i ∈ S, √(p i)*√(r i)) ≤ √(∑ i ∈ S, p i)*√(∑ i ∈ S, r i) := by
    rw [← sqrt_mul ha]
    exact le_trans (le_abs_self _) ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt hs))
  rw [he]
  nlinarith only [sq_sqrt ha,sq_sqrt hb,hle]

variable {V Y : Type} [Fintype V] [Fintype Y] {E : V → V → Prop} {h : ℕ}
  {side : V → Bool} {A : Finset V} {q : ℝ}

def distribution (E : V → V → Prop) (h : ℕ) (p : Code V → ℝ) (F : Code V → Y) (y : Y) :=
  ∑ a ∈ paths E (h+2), if F a = y then p a else 0

def swapper (E : V → V → Prop) (h : ℕ) (a : Code V) :=
  if a ∈ matched E h then a.swap else a

variable (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy hg in
theorem swapper_closed (ho : Odd h) (a) (ha : a ∈ paths E (h+2)) :
    swapper E h a ∈ paths E (h+2) ∧ swapper E h (swapper E h a) = a := by
  unfold swapper
  by_cases hm : a ∈ matched E h
  · have ht := swap_member sy hg ho a hm
    rw [if_pos hm,if_pos ht]
    exact ⟨(mem_filter.mp ht).1,rfl⟩
  rw [if_neg hm,if_neg hm]
  exact ⟨ha,rfl⟩

include sy hg in
theorem swap_projection (ho : Odd h)
    (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a)
    (F G : Code V → Y) (agree : ∀ a ∈ matched E h, G a = F a.swap) :
    H2 (distribution E h p G) (distribution E h p F) ≤
    (∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2) +
    2 * (∑ a ∈ paths E (h+2) with a.1 ∉ cover E h, p a) := by
  let S := paths E (h+2)
  let φ := swapper E h
  let g := fun y a => if G a = y then p a else 0
  let f := fun y a => if F (φ a) = y then p (φ a) else 0
  have hc (a) (ha : a ∈ S) := (swapper_closed sy hg ho a ha).1
  have hi (a) (ha : a ∈ S) := (swapper_closed sy hg ho a ha).2
  have h1 (y) : distribution E h p F y = ∑ a ∈ S, f y a := by
    symm
    exact sum_bij' (fun a _ => φ a) (fun a _ => φ a) hc hc hi hi (fun _ _ => rfl)
  have h2 (y) (_ : y ∈ univ) :
      (√(distribution E h p G y)-√(distribution E h p F y))^2 ≤
       ∑ a ∈ S, (√(g y a) - √(f y a))^2 := by
    rw [h1]
    apply hell_mass_set (p:=g y) (r:=f y)
    · intro a ha;unfold g;split;exact hn a ha;exact le_rfl
    · intro a ha;unfold f;split;exact hn _ (hc a ha);exact le_rfl
  apply (sum_le_sum h2).trans
  rw [sum_comm]
  unfold matched
  have hh (a) (ha : a ∈ S) :
      (∑ y, (√(g y a) - √(f y a))^2) ≤
       (if a.1 ∈ cover E h then (√(p a) - √(p a.swap))^2 else 0) +
       2 * (if a.1 ∉ cover E h then p a else 0) := by
    by_cases hh' : a.1 ∈ cover E h
    · have hm : a ∈ matched E h := mem_filter.mpr ⟨ha,hh'⟩
      have hs' : φ a = a.swap := if_pos hm
      rw [if_pos hh',if_neg (not_not.mpr hh'),mul_zero,add_zero]
      rw [sum_eq_single (G a)]
      · simp [f,g,hs',← agree a hm]
      · intro y _ hy
        have hy' := (Ne.symm hy)
        simp [f,g,hs',← agree a hm,hy']
      · simp
    have hs' : φ a = a := if_neg (fun hm : a ∈ matched E h => hh' (mem_filter.mp hm).2)
    rw [if_neg hh',if_pos hh',zero_add]
    have hu (y) (_ : y ∈ univ) :
        (√(g y a)-√(f y a))^2 ≤ g y a + f y a := by
      have hg' : 0 ≤ g y a := by unfold g;split;exact hn a ha;exact le_rfl
      have hf' : 0 ≤ f y a := by unfold f;split;exact hn _ (hc a ha);exact le_rfl
      nlinarith only [Real.sq_sqrt hg',Real.sq_sqrt hf',
        mul_nonneg (sqrt_nonneg (g y a)) (sqrt_nonneg (f y a))]
    apply (sum_le_sum hu).trans
    rw [sum_add_distrib]
    simp [g,f,hs',two_mul]
  have hj := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← sum_filter,← sum_filter] at hj
  exact hj
end GirthCycles.Bounded
end

/- ProjectionEnd -/
noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded
variable {V Y : Type} [Fintype V] [Fintype Y] {E : V → V → Prop} {h : ℕ}
  {side : V → Bool} {A : Finset V} {q : ℝ}
  (sy : ∀ {u v}, E u v → E v u) (cross : ∀ {u v}, E u v → side u ≠ side v)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)

include sy hs hd in
theorem bad_split (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a) :
    (∑ a ∈ paths E (h+2) with a.1 ∉ cover E h, p a) ≤
    (∑ a ∈ paths E (h+2) with heavy E h a, p a) +
    (∑ a ∈ paths E (h+2) with deg E a.1.1 = 2, p a) := by
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨⟨x,y⟩,r,s⟩ ha
  have hp := hn _ ha
  have t := mem_paths.mp ha
  have hx := hd x (hs t.start)
  have hy : 1 ≤ deg E y-1 := by linarith only [hd y (hs (sy t.finish))]
  by_cases hc : (x,y) ∈ cover E h
  · rw [if_neg (not_not.mpr hc)]
    split <;> split <;> linarith
  rw [if_pos hc]
  by_cases hx2 : deg E x = 2
  · rw [if_pos hx2]
    split <;> linarith
  have hx3 : 3 ≤ deg E x := by
    unfold deg at *
    have h2 : 2 ≤ (nbr E x).card := by exact_mod_cast hx
    have hn2 : (nbr E x).card ≠ 2 := by exact_mod_cast hx2
    exact_mod_cast (show 3 ≤ (nbr E x).card by omega)
  have hu : 2 ≤ prodDeg E (x,y) :=
    le_trans (by linarith : 2 ≤ deg E x-1) (le_mul_of_one_le_right (by linarith) hy)
  rw [if_pos (show heavy E h ((x,y),(r,s)) from ⟨hc,hu⟩),if_neg hx2,add_zero]

include sy hg cross hs hd in
theorem law_exchange (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
    (hv : (Fintype.card V:ℝ) ≤ 2*n q h)
    (p : Code V → ℝ) (hn : ∀ a ∈ paths E (h+2), 0 ≤ p a)
    (ht : ∑ a ∈ paths E (h+2), p a = 1)
    {c : ℝ} (hc : 0 < c) (hm : edgeMass E * q^(h+1)*c ≤ 1)
    (F G : Code V → Y) (agree : ∀ a ∈ matched E h, G a = F a.swap) :
    H2 (distribution E h p G) (distribution E h p F) ≤
     32 * (∑ a ∈ paths E (h+2), p a * (log (p a)-log c)) +
     2 * (∑ a ∈ paths E (h+2) with deg E a.1.1 = 2, p a) := by
  have hs' := swap_defect (E:=E) (side:=side) sy cross hg hs hd ho hh hq hv p hn ht hc hm
  have hu := swap_projection sy hg ho p hn F G agree
  have hb := bad_split (E:=E) sy hs hd p hn
  have h0 : 0 ≤ ∑ a ∈ matched E h, (√(p a) - √(p a.swap))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hs',hu,hb,h0]

end GirthCycles.Bounded
end
