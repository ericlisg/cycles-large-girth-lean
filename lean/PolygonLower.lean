import LongCycles

/-! A lower bound for cycles of any even length in a polygon graph. -/
noncomputable section
open Finset
open scoped Classical

namespace GirthCycles.Bounded.PolygonLower

variable {V : Type} {E : V → V → Prop} {side : V → Bool}
  {q m k i j d : ℕ} {x y z t r : V}

/-- The first step towards a vertex at positive distance less than k.
The default value y is immaterial. -/
def toward (E : V → V → Prop) (k : ℕ) (y x : V) : V :=
  if h : ∃ z, ∃ d < k, ∃ r, Run E d y z r x then h.choose else y

variable (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
  (hg : HighGirth E (k-1))

include sy hg in
theorem toward_eq (hd : d < k) (p : Run E d y z r x) : toward E k y x = z := by
  have hh : ∃ z, ∃ d < k, ∃ r, Run E d y z r x := ⟨z,d,hd,_,p⟩
  rw [toward,dif_pos hh]
  obtain ⟨n,hn,_,w⟩ := hh.choose_spec
  exact hg.first_eq sy w p (by omega)

/- At distance k every initial edge gives a path of length k back to x. -/
include sy cross hg in
theorem from_far (hk : 3 ≤ k) (diam : Diameter E k)
    (p : Run E k y t r x) (he : E y z) :
    ∃ a b, Run E (k-1) z a b x ∧ y ≠ a := by
  rcases reduce_walk sy (diam.1 z x) with e|⟨n,hn,a,b,w⟩
  · subst z
    have := hg.length_eq sy p (.one he) (by omega)
    omega
  have hp := parity (E:=E) (side:=side) cross p
  have hw := parity (E:=E) (side:=side) cross w
  have hc := cross he
  rw [Nat.odd_iff] at hp hw
  have hd : k % 2 ≠ n % 2 := by
    cases h1 : side y <;> cases h2 : side z <;> cases h3 : side x <;>
      simp [h1,h2,h3] at hp hw hc <;> omega
  have hya : y ≠ a := by
    intro e
    subst a
    cases n with
    | zero => have := w.positive;omega
    | succ n =>
      by_cases h0 : n = 0
      · subst n
        have hyx := w.length_one.1
        subst y
        have := hg p
        omega
      obtain ⟨_,w',_⟩ := w.tail (by omega)
      have := hg.length_eq sy p w' (by omega)
      omega
  have hnk : n = k-1 := by
    by_contra h
    have := hg.length_eq sy p (.step he w hya) (by omega)
    omega
  subst n
  exact ⟨a,b,w,hya⟩

/-- The chosen distance rises to k, then alternates between k and k-1. -/
def depth (k j : ℕ) := if j ≤ k then j else k - ((j-k)%2)

theorem depth_step (hk : 3 ≤ k) (j : ℕ) :
    (depth k j < k ∧ depth k (j+1) = depth k j + 1) ∨
    (depth k j = k ∧ depth k (j+1) = k-1) := by
  unfold depth
  split <;> split <;> omega

theorem depth_end (hm : 2*k ≤ m) (he : Even m) : depth k (m-k) = k := by
  obtain ⟨u,hu⟩ := he
  unfold depth
  split <;> omega

def AtDepth (E : V → V → Prop) (k j : ℕ) (y x : V) : Prop :=
  (j = 0 ∧ y = x) ∨ ∃ a b, Run E (depth k j) y a b x

include sy cross hg in
theorem advance (hk : 3 ≤ k) (diam : Diameter E k)
    (p : AtDepth E k j y x) (he : E y z) (hn : z ≠ toward E k y x) :
    AtDepth E k (j+1) z x := by
  right
  rcases p with ⟨rfl,rfl⟩|⟨a,b,hp⟩
  · rw [show depth k (0+1) = 1 by unfold depth;split <;> omega]
    exact ⟨_,_,.one (sy he)⟩
  rcases depth_step hk j with ⟨hd,hd'⟩|⟨hd,hd'⟩
  · rw [hd']
    rw [toward_eq sy hg hd hp] at hn
    exact ⟨_,_,.step (sy he) hp hn⟩
  · rw [hd] at hp
    rw [hd']
    obtain ⟨a,b,w,_⟩ := from_far (side:=side) (E:=E) (k:=k) (z:=z) sy cross hg hk diam hp he
    exact ⟨a,b,w⟩


/-- A simple prefix of length j, with the required distance to its root. -/
structure Track (E : V → V → Prop) (k j : ℕ) (a : ℕ → V) : Prop where
  edge : ∀ i < j, E (a i) (a (i+1))
  inj : ∀ i ≤ j, ∀ l ≤ j, a i = a l → i = l
  far : AtDepth E k j (a j) (a 0)

variable {a b : ℕ → V}

theorem start (E : V → V → Prop) (k : ℕ) (x : V) : Track E k 0 (fun _ => x) := by
  refine ⟨?_,?_,.inl ⟨rfl,rfl⟩⟩
  · intro i h;omega
  · intro i hi l hl e;omega

def push (a : ℕ → V) (j : ℕ) (z : V) (i : ℕ) := if i ≤ j then a i else z

include sy cross hg in
theorem grow (hk : 3 ≤ k) (diam : Diameter E k) (ha : Track E k j a)
    (hez : E (a j) z) (hn : z ≠ toward E k (a j) (a 0))
    (hnew : ∀ i ≤ j, a i ≠ z) : Track E k (j+1) (push a j z) := by
  constructor
  · intro i hi
    unfold push
    rw [if_pos (by omega : i ≤ j)]
    split
    · exact ha.edge i (by omega)
    · rwa [show i=j by omega]
  · intro i hi l hl he
    unfold push at he
    split at he <;> split at he
    · exact ha.inj i (by omega) l (by omega) he
    · exact (hnew i (by omega) he).elim
    · exact (hnew l (by omega) he.symm).elim
    · omega
  · unfold push
    rw [if_neg (by omega : ¬j+1 ≤ j),if_pos (Nat.zero_le _)]
    exact advance (E:=E) (side:=side) sy cross hg hk diam ha.far hez hn

/-- Follow the given prefix, then the length-k return path. -/
def splice (a b : ℕ → V) (j i : ℕ) : V := if i ≤ j then a i else b (i-j)

theorem splice_right (h0 : b 0 = a j) (hi : j ≤ i) :
    splice a b j i = b (i-j) := by
  rcases hi.eq_or_lt with e|h
  · subst i; simp [splice,h0]
  · exact if_neg (by omega)

include sy hg in
theorem no_hit (hb : Leg E k b) (h0 : b 0 = a j)
    (hn : ∀ i ≤ j, b 1 ≠ toward E k (a j) (a i)) (hi : i ≤ j)
    {l : ℕ} (hl : 0 < l) (hl' : l < k) : a i ≠ b l := by
  intro e
  have p := hb.segment (i:=0) hl hl'.le
  rw [Nat.sub_zero,h0,←e] at p
  exact hn i hi (toward_eq sy hg hl' p).symm

include sy hg in
theorem splice_inj (hk : 3 ≤ k) (ha : Track E k j a) (hb : Leg E k b) (h0 : b 0 = a j)
    (hn : ∀ i ≤ j, b 1 ≠ toward E k (a j) (a i))
    (i : ℕ) (hi : i < j+k) (l : ℕ) (hl : l < j+k)
    (e : splice a b j i = splice a b j l) : i = l := by
  unfold splice at e
  split at e <;> split at e
  · exact ha.inj _ (by omega) _ (by omega) e
  · exact (no_hit sy hg hb h0 hn (by omega) (by omega) (by omega) e).elim
  · exact (no_hit sy hg hb h0 hn (by omega) (by omega) (by omega) e.symm).elim
  · have := Leg.distinct hg hb (by omega) (by omega) (by omega) e
    omega

theorem splice_edge (ha : Track E k j a) (hb : Leg E k b) (h0 : b 0 = a j)
    (i : ℕ) (hi : i < j+k) :
    E (splice a b j i) (splice a b j (i+1)) := by
  by_cases h : i < j
  · rw [splice,splice,if_pos h.le,if_pos (by omega : i+1 ≤ j)]
    exact ha.edge _ h
  · rw [splice_right h0 (by omega),splice_right h0 (by omega),
        show i+1-j=i-j+1 by omega]
    exact hb.edge _ (by omega)

theorem restrict_tour (hm : 0 < m) (c : ℕ → V) (hc : c m = c 0)
    (hinj : ∀ i < m, ∀ l < m, c i = c l → i = l) (hedge : ∀ i < m, E (c i) (c (i+1))) :
    IsTour E hm (fun i => c i.val) := by
  refine ⟨fun i l he => Fin.ext (hinj _ i.isLt _ l.isLt he),?_⟩
  intro i hi
  rw [point_lt _ _ hi]
  by_cases h : i+1 < m
  · rw [point_lt _ _ h]
    exact hedge _ hi
  · have he := hedge i hi
    rw [show i+1=m by omega,hc] at he
    rw [show i+1=m by omega,point_end,point_lt _ _ hm]
    exact he

include sy cross hg in
theorem finish (hk : 3 ≤ k) (diam : Diameter E k) (he : Even m) (hm : 2*k ≤ m)
    (hj : j = m-k) (ha : Track E k j a)
    (hez : E (a j) z) (hn : ∀ i ≤ j, z ≠ toward E k (a j) (a i)) :
    ∃ f, IsTour E (by omega : 0 < m) f ∧
      (∀ i ≤ j, point (by omega : 0 < m) f i = a i) ∧
      point (by omega : 0 < m) f (j+1) = z := by
  obtain ⟨t,r,p⟩ : ∃ t r, Run E k (a j) t r (a 0) := by
    rcases ha.far with ⟨h,_⟩|h
    · omega
    rwa [show depth k j = k by rw [hj,depth_end hm he]] at h
  obtain ⟨u,v,w,hu⟩ := from_far (E:=E) (side:=side) (z:=z) sy cross hg hk diam p hez
  have pz := Run.step hez w hu
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at pz
  obtain ⟨b,hb,h0,h1,_,hend⟩ := realization pz
  have havoid : ∀ i ≤ j, b 1 ≠ toward E k (a j) (a i) := h1.symm ▸ hn
  let c := splice a b j
  have hc : c m = c 0 := by
    unfold c
    rw [splice_right h0 (by omega : j ≤ m),show m-j=k by omega,hend]
    exact (if_pos (by omega : 0 ≤ j)).symm
  refine ⟨fun i => c i.val,restrict_tour _ _ hc ?_ ?_,?_,?_⟩
  · intro i hi l hl h
    exact splice_inj sy hg hk ha hb h0 havoid i (by omega) l (by omega) h
  · intro i hi; exact splice_edge ha hb h0 i (by omega)
  · intro i hi
    rw [point_lt _ _ (by omega : i < m)]
    exact if_pos hi
  · rw [point_lt _ _ (by omega : j+1 < m)]
    change splice a b j (j+1) = z
    rw [splice_right h0 (by omega),show j+1-j=1 by omega,h1]

variable [Fintype V]

def extensions (E : V → V → Prop) (hm : 0 < m) (a : ℕ → V) (j : ℕ) :=
  (tours E hm).filter (fun f => ∀ i ≤ j, point hm f i = a i)

theorem fibers {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (g : α → β) (n : ℕ)
    (h : ∀ b ∈ T, n ≤ (S.filter (fun w => g w = b)).card) :
    T.card * n ≤ S.card := by
  have hh := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at hh
  exact hh.trans (card_filter_le _ _)

theorem available (y : V) (reg : ∀ x, deg E x = (q:ℝ)+1) {B : Finset V}
    (hB : B.card ≤ m) : q-m ≤ (nbr E y \ B).card := by
  have h1 := reg y
  unfold deg at h1
  have h2 : (nbr E y).card = q+1 := by exact_mod_cast h1
  have h3 := card_le_card (inter_subset_left (s₁:=B) (s₂:=nbr E y))
  rw [card_sdiff]
  omega

include sy cross hg in
theorem last_count (hk : 3 ≤ k) (diam : Diameter E k) (he : Even m) (hm : 2*k ≤ m)
    (reg : ∀ x, deg E x = (q:ℝ)+1)
    (hj : j = m-k) (ha : Track E k j a) :
    q-m ≤ (extensions E (by omega : 0 < m) a j).card := by
  let B := (range (j+1)).image (fun i => toward E k (a j) (a i))
  have hB : B.card ≤ m := card_image_le.trans (by rw [card_range];omega)
  have hT := available (a j) reg hB
  let g := fun f : Fin m → V => point (by omega : 0 < m) f (j+1)
  suffices h : (nbr E (a j) \ B).card * 1 ≤ (extensions E (by omega : 0 < m) a j).card by
    rw [mul_one] at h;exact hT.trans h
  apply fibers _ _ g
  intro z hz
  obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
  have hn (i) (hi : i ≤ j) : z ≠ toward E k (a j) (a i) := by
    intro heq
    exact hz2 (mem_image.mpr ⟨i,mem_range.mpr (by omega),heq.symm⟩)
  obtain ⟨f,hf,hp,hz⟩ := finish (side:=side) (E:=E) (z:=z) sy cross hg hk diam he hm hj ha
    (mem_nbr.mp hz1) hn
  exact card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_tours.mpr hf,hp⟩,hz⟩⟩

theorem filter_next (hm : 0 < m) (E : V → V → Prop) (a : ℕ → V) (j : ℕ) (z : V) :
    ((extensions E hm a j).filter (fun f => point hm f (j+1) = z)) =
      extensions E hm (push a j z) (j+1) := by
  ext f
  simp only [extensions,mem_filter]
  constructor
  · rintro ⟨⟨hf,hp⟩,he⟩
    refine ⟨hf,?_⟩
    intro i hi
    unfold push
    split
    · exact hp _ (by omega)
    · rwa [show i=j+1 by omega]
  · rintro ⟨hf,hp⟩
    refine ⟨⟨hf,?_⟩,?_⟩
    · intro i hi
      rw [hp _ (by omega),push,if_pos hi]
    · rw [hp _ le_rfl,push,if_neg (by omega : ¬j+1 ≤ j)]

include sy cross hg in
theorem extend_count (hk : 3 ≤ k) (diam : Diameter E k) (he : Even m) (hm : 2*k ≤ m)
    (reg : ∀ x, deg E x = (q:ℝ)+1)
    (n : ℕ) (hj : j+n = m-k) (ha : Track E k j a) :
    (q-m)^(n+1) ≤ (extensions E (by omega : 0 < m) a j).card := by
  induction n generalizing j a with
  | zero =>
    rw [pow_one]
    exact last_count (E:=E) (side:=side) sy cross hg hk diam he hm reg (by omega) ha
  | succ n ih =>
    let B := insert (toward E k (a j) (a 0)) ((range (j+1)).image a)
    have hB : B.card ≤ m := by
      refine (card_insert_le _ _).trans ?_
      have h : ((range (j+1)).image a).card ≤ j+1 := card_image_le.trans_eq (card_range _)
      omega
    have hT := available (a j) reg hB
    rw [pow_succ,mul_comm]
    refine (Nat.mul_le_mul_right _ hT).trans ?_
    apply fibers _ _ (fun f => point (by omega : 0 < m) f (j+1))
    intro z hz
    rw [filter_next]
    obtain ⟨hz1,hz2⟩ := mem_sdiff.mp hz
    have hn : z ≠ toward E k (a j) (a 0) := by
      intro e
      exact hz2 (mem_insert.mpr (.inl e))
    have hnew (i) (hi : i ≤ j) : a i ≠ z := by
      intro e
      exact hz2 (mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩)))
    have hp := grow (E:=E) (side:=side) (z:=z) sy cross hg hk diam ha (mem_nbr.mp hz1) hn hnew
    exact ih (by omega : j+1+n = m-k) hp

include sy cross hg in
theorem total_count (hk : 3 ≤ k) (diam : Diameter E k) (he : Even m) (hm : 2*k ≤ m)
    (reg : ∀ x, deg E x = (q:ℝ)+1) :
    Fintype.card V * (q-m)^(m-k+1) ≤ (tours E (by omega : 0 < m)).card := by
  rw [← card_univ]
  apply fibers _ _ (fun f => point (by omega : 0 < m) f 0)
  intro x _
  have h := extend_count (E:=E) (side:=side) sy cross hg hk diam he hm reg (m-k)
    (by omega : 0+(m-k) = m-k) (start E k x)
  simpa [extensions] using h

end GirthCycles.Bounded.PolygonLower

namespace GirthCycles.Bounded
variable {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m q : ℕ}

/-- A uniform lower bound for rooted oriented cycles in a polygon graph. -/
theorem polygon_lower_bound (sy : ∀ {x y}, E x y → E y x)
    (cross : ∀ {x y}, E x y → side x ≠ side y)
    (hk : 3 ≤ k) (he : Even m) (hm : 2*k ≤ m) (_hq : m ≤ q)
    (hp : Polygon E k q) (hv : Fintype.card V = 2*(∑ i ∈ range k, q^i)) :
    2*(q-m)^m ≤ (tours E (show 0 < m by omega)).card := by
  have hg : HighGirth E (k-1) := by
    apply high_of_girth (E:=E) (side:=side) cross
    rw [show 2*(k-1)+2=2*k by omega]
    exact hp.2.2.1
  have h := PolygonLower.total_count (E:=E) (side:=side) sy cross hg hk hp.2.1 he hm hp.1
  have hn : (q-m)^(k-1) ≤ ∑ i ∈ range k, q^i := by
    refine (Nat.pow_le_pow_left (Nat.sub_le q m) (k-1)).trans ?_
    exact single_le_sum (fun i _ => Nat.zero_le (q^i)) (mem_range.mpr (by omega : k-1 < k))
  have hv' : 2*(q-m)^(k-1) ≤ Fintype.card V := by rw [hv];exact Nat.mul_le_mul_left _ hn
  have h' := (Nat.mul_le_mul_right ((q-m)^(m-k+1)) hv').trans h
  rw [mul_assoc,← pow_add,show k-1+(m-k+1)=m by omega] at h'
  exact h'

end GirthCycles.Bounded
end
