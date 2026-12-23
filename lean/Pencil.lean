import PlaneDefs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases

/-!
An incidence structure with no rectangle and minimum degree three
on either side has at least seven points and seven lines.
At equality its incidences contain the seven Fano triples.
-/
noncomputable section
open Finset
open scoped Classical

namespace Six
namespace SmallCore
variable {α β : Type}

def Thin (R : α → β → Prop) :=
  ∀ (x y : α) (l m : β), x ≠ y → R x l → R y l → R x m → R y m → l = m

variable {R : α → β → Prop} {P : Finset α} {L : Finset β}

lemma Thin.dual (hu : Thin R) : Thin (fun l p => R p l) := by
  intro l m x y h hlx hmx hly hmy
  by_contra hxy
  exact h (hu x y l m hxy hlx hly hmx hmy)

/-- The points other than the root on a line. -/
def ray (R : α → β → Prop) (P : Finset α) (o : α) (l : β) : Finset α :=
  (P.filter (fun p => R p l)).erase o

lemma mem_ray {o x : α} {l : β} :
    x ∈ ray R P o l ↔ x ≠ o ∧ x ∈ P ∧ R x l := by
  rw [ray, mem_erase, mem_filter]

/-- The rays at a point are disjoint and each contains at least two
points. If there are at most seven points, the rays cover all the
others and there are exactly three lines at the root. -/
theorem pencil (hu : Thin R)
    (hp : ∀ p ∈ P, 3 ≤ (L.filter (R p)).card)
    (hl : ∀ l ∈ L, 3 ≤ (P.filter (fun p => R p l)).card)
    {o : α} (ho : o ∈ P) :
    7 ≤ P.card ∧ (P.card ≤ 7 →
      (L.filter (R o)).card = 3 ∧ ∀ x ∈ P, x ≠ o → ∃ l ∈ L, R o l ∧ R x l) := by
  let lines := L.filter (R o)
  let T := lines.biUnion (ray R P o)
  have hs : T ⊆ P.erase o := by
    intro x hx
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
    have he := mem_ray.mp hl
    exact mem_erase.mpr ⟨he.1,he.2.1⟩
  have hd : (lines : Set β).PairwiseDisjoint (ray R P o) := by
    intro l h₁ m h₂ hne
    rw [Function.onFun, disjoint_left]
    intro x hx hxm
    have hxl' := mem_ray.mp hx
    have hxm' := mem_ray.mp hxm
    exact hne (hu o x l m hxl'.1.symm (mem_filter.mp h₁).2 hxl'.2.2
      (mem_filter.mp h₂).2 hxm'.2.2)
  have hn : 2 * lines.card ≤ T.card := by
    calc
      _ = ∑ _ ∈ lines, (2:ℕ) := by rw [sum_const,Nat.nsmul_eq_mul,mul_comm]
      _ ≤ ∑ l ∈ lines, (ray R P o l).card := by
        apply sum_le_sum
        intro l h
        obtain ⟨hl',hr⟩ := mem_filter.mp h
        have ht := hl l hl'
        rw [ray, card_erase_of_mem (mem_filter.mpr ⟨ho,hr⟩)]
        omega
      _ = _ := (card_biUnion hd).symm
  have h₁ : 3 ≤ lines.card := hp o ho
  have h₂ := card_le_card hs
  have h₃ := card_erase_add_one ho
  refine ⟨by omega, fun h => ⟨show lines.card = 3 by omega, ?_⟩⟩
  intro x hx hxo
  have he : T = P.erase o := eq_of_subset_of_card_le hs (by omega)
  have hx' : x ∈ T := he.symm ▸ mem_erase.mpr ⟨hxo,hx⟩
  obtain ⟨l,h₄,h₅⟩ := mem_biUnion.mp hx'
  exact ⟨l,(mem_filter.mp h₄).1,(mem_filter.mp h₄).2,(mem_ray.mp h₅).2.2⟩

/-- At equality we can use joins of points and intersections of lines
inside the small configuration. -/
structure Configuration (R : α → β → Prop) (P : Finset α) (L : Finset β) : Prop where
  thin : Thin R
  lines : ∀ x ∈ P, (L.filter (R x)).card = 3
  points : ∀ l ∈ L, (P.filter (fun p => R p l)).card = 3
  join : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → ∃ l ∈ L, R x l ∧ R y l
  meet : ∀ l ∈ L, ∀ m ∈ L, m ≠ l → ∃ x ∈ P, R x l ∧ R x m

theorem size (hu : Thin R) (hsize : P.card + L.card ≤ 14) (hne : P.Nonempty)
    (hp : ∀ p ∈ P, 3 ≤ (L.filter (R p)).card)
    (hl : ∀ l ∈ L, 3 ≤ (P.filter (fun p => R p l)).card) :
    14 ≤ P.card + L.card ∧ Configuration R P L := by
  obtain ⟨o,ho⟩ := hne
  obtain ⟨l,hl'⟩ := card_pos.mp (show 0 < (L.filter (R o)).card by have := hp o ho;omega)
  have hp' := (pencil hu hp hl ho).1
  have hl'' := (pencil hu.dual hl hp (mem_filter.mp hl').1).1
  have pp := fun x hx => (pencil hu hp hl (o:=x) hx).2 (by omega)
  have ll := fun l h => (pencil hu.dual hl hp (o:=l) h).2 (by omega)
  exact ⟨by omega, hu,fun x hx => (pp x hx).1,fun l h => (ll l h).1,
    fun x hx => (pp x hx).2,fun l h => (ll l h).2⟩

lemma Configuration.ray_card (d : Configuration R P L) {o : α} {l : β}
    (ho : o ∈ P) (hl : l ∈ L) (h : R o l) : (ray R P o l).card = 2 := by
  rw [ray,card_erase_of_mem (mem_filter.mpr ⟨ho,h⟩),d.points l hl]

lemma distinct_rays (hu : Thin R) {o x y : α} {a b : β} (hab : a ≠ b)
    (ha : R o a) (hb : R o b) (hx : x ∈ ray R P o a) (hy : y ∈ ray R P o b) : x ≠ y := by
  rintro rfl
  have h := mem_ray.mp hx
  exact hab (hu o x a b h.1.symm ha h.2.2 hb (mem_ray.mp hy).2.2)


lemma off_ne {o : α} {l m : β} (hl : R o l) (hm : ¬ R o m) : l ≠ m := by
  rintro rfl
  exact hm hl

/-- For points on two distinct rays, their join avoids the root.
It cuts a third line through the root in a point on its ray. -/
lemma transversal (d : Configuration R P L) {o x y : α} {a b c : β}
    (hab : a ≠ b) (ha : R o a) (hb : R o b) (hc : R o c) (hL : c ∈ L)
    (hx : x ∈ ray R P o a) (hy : y ∈ ray R P o b) :
    ∃ m z, ¬ R o m ∧ R x m ∧ R y m ∧ z ∈ ray R P o c ∧ R z m := by
  have h₁ := mem_ray.mp hx
  have h₂ := mem_ray.mp hy
  obtain ⟨m,hm,hxm,hym⟩ := d.join x h₁.2.1 y h₂.2.1
    (distinct_rays d.thin hab ha hb hx hy).symm
  have homo : ¬ R o m := by
    intro hom
    have he := d.thin o x a m h₁.1.symm ha h₁.2.2 hom hxm
    have hf := d.thin o y b m h₂.1.symm hb h₂.2.2 hom hym
    exact hab (he.trans hf.symm)
  obtain ⟨z,hz,hzm,hzc⟩ := d.meet m hm c hL (off_ne hc homo)
  refine ⟨m,z,homo,hxm,hym,mem_ray.mpr ⟨?_,hz,hzc⟩,hzm⟩
  rintro rfl
  exact homo hzm

lemma off_distinct (hu : Thin R) {o x y : α} {l m n : β}
    (hl : R o l) (hm : ¬ R o m) (hxy : x ≠ y) (hx : x ∈ ray R P o l)
    (hy : y ∈ ray R P o l) (hxm : R x m) (hyn : R y n) : m ≠ n := by
  rintro rfl
  exact off_ne hl hm (hu x y l m hxy (mem_ray.mp hx).2.2 (mem_ray.mp hy).2.2 hxm hyn)

lemma cuts_differ (hu : Thin R) {o x y z : α} {a b m n : β}
    (hab : a ≠ b) (ha : R o a) (hb : R o b)
    (hx : x ∈ ray R P o a) (hy : y ∈ ray R P o b) (hmn : m ≠ n)
    (hxm : R x m) (hxn : R x n) (hym : R y m) (hzn : R z n) : y ≠ z := by
  rintro rfl
  exact hmn (hu x y m n (distinct_rays hu hab ha hb hx hy) hxm hym hxn hzn)

lemma other_of_two {S : Finset α} (hS : S.card = 2) {x y z : α}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x ≠ y) (hzy : z ≠ y) :
    x = z := by
  have hc : (S.erase y).card ≤ 1 := by rw [card_erase_of_mem hy, hS]
  exact card_le_one_iff.mp hc (mem_erase.mpr ⟨hxy,hx⟩) (mem_erase.mpr ⟨hzy,hz⟩)

def seven (a b c d e f g : α) : Fin 7 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g

lemma inj_seven {a b c d e f g : α}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (ag : a ≠ g)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (bg : b ≠ g)
    (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (cg : c ≠ g)
    (de : d ≠ e) (df : d ≠ f) (dg : d ≠ g)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) :
    Function.Injective (seven a b c d e f g) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact absurd hij (by assumption)
  | exact absurd hij.symm (by assumption)

lemma seven_blocks {a b c d e f g : α} {k l m n p q r : β}
    (ak : R a k) (bk : R b k) (ck : R c k)
    (al : R a l) (dl : R d l) (el : R e l)
    (am : R a m) (fm : R f m) (gm : R g m)
    (bn : R b n) (dn : R d n) (fn' : R f n)
    (bp : R b p) (ep : R e p) (gp : R g p)
    (cq : R c q) (dq : R d q) (gq : R g q)
    (cr : R c r) (er : R e r) (fr : R f r) :
    ∀ i j, block j i → R (seven a b c d e f g i) (seven k l m n p q r j) := by
  intro i j h
  fin_cases j <;> simp [block] at h <;> rcases h with rfl|rfl|rfl <;> assumption


lemma two_on_ray (d : Configuration R P L) {o : α} {l : β}
    (ho : o ∈ P) (hl : l ∈ L) (h : R o l) :
    ∃ x y, x ∈ ray R P o l ∧ y ∈ ray R P o l ∧ x ≠ y :=
  one_lt_card_iff.mp (by rw [d.ray_card ho hl h]; decide)

/-- Fix the three lines through a point. Label the pairs of points on
the first two rays. Their four joins meet the third ray in alternating
order, which determines its two labels. -/
theorem Configuration.pattern (d : Configuration R P L) (hne : P.Nonempty) :
    ∃ (p : Fin 7 → α) (l : Fin 7 → β), Function.Injective p ∧ Function.Injective l ∧
      ∀ i j, block j i → R (p i) (l j) := by
  obtain ⟨o,ho⟩ := hne
  obtain ⟨a,b,c,ha',hb',hc',hab,hac,hbc⟩ := two_lt_card_iff.mp
    (show 2 < (L.filter (R o)).card by rw [d.lines o ho]; decide)
  obtain ⟨la,ha⟩ := mem_filter.mp ha'
  obtain ⟨lb,hb⟩ := mem_filter.mp hb'
  obtain ⟨lc,hc⟩ := mem_filter.mp hc'
  obtain ⟨x,x',hx,hx',hxx⟩ := two_on_ray d ho la ha
  obtain ⟨y,y',hy,hy',hyy⟩ := two_on_ray d ho lb hb
  obtain ⟨m,z,om,xm,ym,hz,zm⟩ := transversal d hab ha hb hc lc hx hy
  obtain ⟨n,z',on',xn,yn,hz',zn⟩ := transversal d hab ha hb hc lc hx hy'
  obtain ⟨u,t,ou,xu,yu,ht,tu⟩ := transversal d hab ha hb hc lc hx' hy
  obtain ⟨v,t',ov,xv,yv,ht',tv⟩ := transversal d hab ha hb hc lc hx' hy'
  have mn := off_distinct d.thin hb om hyy hy hy' ym yn
  have mu := off_distinct d.thin ha om hxx hx hx' xm xu
  have mv := off_distinct d.thin ha om hxx hx hx' xm xv
  have nu := off_distinct d.thin ha on' hxx hx hx' xn xu
  have nv := off_distinct d.thin ha on' hxx hx hx' xn xv
  have uv := off_distinct d.thin hb ou hyy hy hy' yu yv
  have zz := cuts_differ d.thin hac ha hc hx hz mn xm xn zm zn
  have zt := cuts_differ d.thin hbc hb hc hy hz mu ym yu zm tu
  have zt' := cuts_differ d.thin hbc hb hc hy' hz' nv yn yv zn tv
  have hz'₁ := other_of_two (d.ray_card ho lc hc) ht hz hz' zt.symm zz.symm
  have hz₂ := other_of_two (d.ray_card ho lc hc) ht' hz' hz zt'.symm zz
  subst t
  subst t'
  refine ⟨seven o x x' y y' z z', seven a b c m n u v, ?_, ?_, ?_⟩
  · have s₁ {i j : α} (hi : i ∈ ray R P o a) (hj : j ∈ ray R P o b) :=
      distinct_rays d.thin hab ha hb hi hj
    have s₂ {i j : α} (hi : i ∈ ray R P o a) (hj : j ∈ ray R P o c) :=
      distinct_rays d.thin hac ha hc hi hj
    have s₃ {i j : α} (hi : i ∈ ray R P o b) (hj : j ∈ ray R P o c) :=
      distinct_rays d.thin hbc hb hc hi hj
    exact inj_seven
      (mem_ray.mp hx).1.symm (mem_ray.mp hx').1.symm
      (mem_ray.mp hy).1.symm (mem_ray.mp hy').1.symm
      (mem_ray.mp hz).1.symm (mem_ray.mp hz').1.symm
      hxx (s₁ hx hy) (s₁ hx hy') (s₂ hx hz) (s₂ hx hz')
      (s₁ hx' hy) (s₁ hx' hy') (s₂ hx' hz) (s₂ hx' hz')
      hyy (s₃ hy hz) (s₃ hy hz') (s₃ hy' hz) (s₃ hy' hz') zz
  · exact inj_seven hab hac (off_ne ha om) (off_ne ha on') (off_ne ha ou) (off_ne ha ov)
      hbc (off_ne hb om) (off_ne hb on') (off_ne hb ou) (off_ne hb ov)
      (off_ne hc om) (off_ne hc on') (off_ne hc ou) (off_ne hc ov)
      mn mu mv nu nv uv
  · exact seven_blocks ha (mem_ray.mp hx).2.2 (mem_ray.mp hx').2.2
      hb (mem_ray.mp hy).2.2 (mem_ray.mp hy').2.2
      hc (mem_ray.mp hz).2.2 (mem_ray.mp hz').2.2
      xm ym zm xn yn zn xu yu tu xv yv tv

end SmallCore
end Six
