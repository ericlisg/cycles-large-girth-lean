# Lean declarations

The following 205 theorem types and 104 definitions come from the Lean printer. Each named theorem uses a subset of the dependencies `propext`, `Classical.choice` and `Quot.sound`. The sources give full proof terms and the defining equations of recursive functions.

## Theorem types

### `GirthCycles.Bounded.cycles_power`

~~~text
GirthCycles.Bounded.cycles_power {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cr : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1))) :
  ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) ≤
      2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2 *
        (↑(GirthCycles.Bounded.edgeCount E side) / (GirthCycles.Bounded.n q h * (q + 1))) ^ (2 - 94 / (q - 1)) ∧
    (↑(GirthCycles.Bounded.edgeCount E side) / (GirthCycles.Bounded.n q h * (q + 1))) ^ (2 - 94 / (q - 1)) ≤ 1 ∧
      (↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) =
          2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2 ↔
        GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.comparison_uniform`

~~~text
GirthCycles.Bounded.comparison_uniform {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {h : ℕ} {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u)
  (cr : ∀ {u v : V}, E u v → side u ≠ side v) (sy' : ∀ {u v : W}, F u v → F v u)
  (cr' : ∀ {u v : W}, F u v → part u ≠ part v) (hh : h = 3 ∨ h = 5) (hq : 49 ≤ q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1)))
  (hf : GirthCycles.Bounded.Polygon F (h + 1) q) :
  (GirthCycles.Bounded.cycles E h).card ≤ (GirthCycles.Bounded.cycles F h).card ∧
    ((GirthCycles.Bounded.cycles E h).card = (GirthCycles.Bounded.cycles F h).card ↔
      GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.balanced_uniform`

~~~text
GirthCycles.Bounded.balanced_uniform {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {k q : ℕ} (sy : ∀ {x y : V}, E x y → E y x)
  (cr : ∀ {x y : V}, E x y → side x ≠ side y) (sy' : ∀ {x y : W}, F x y → F y x)
  (cr' : ∀ {x y : W}, F x y → part x ≠ part y) (hk : k = 4 ∨ k = 6) (hq : 49 ≤ q)
  (size : ∀ (b : Bool), {x | side x = b}.card = ∑ i ∈ Finset.range k, q ^ i)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k)) (hf : GirthCycles.Bounded.Polygon F k ↑q) :
  (GirthCycles.Bounded.cycles E (k - 1)).card ≤ (GirthCycles.Bounded.cycles F (k - 1)).card ∧
    ((GirthCycles.Bounded.cycles E (k - 1)).card = (GirthCycles.Bounded.cycles F (k - 1)).card ↔
      GirthCycles.Bounded.PartialPlane E side ∧ GirthCycles.Bounded.Polygon E k ↑q)
~~~

### `GirthCycles.Bounded.linear_large`

~~~text
GirthCycles.Bounded.linear_large {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cr : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h) (hq : 95 ≤ q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1))) :
  ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) ≤
    2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2 *
      (↑(GirthCycles.Bounded.edgeCount E side) / (GirthCycles.Bounded.n q h * (q + 1)))
~~~

### `GirthCycles.Bounded.long_cycle_bound`

~~~text
GirthCycles.Bounded.long_cycle_bound {V : Type} [Fintype V] {E : V → V → Prop} {k m : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (irr : ∀ (x : V), ¬E x x) (hk : 0 < k) (hL : 2 * k < m)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k + 1)) : (GirthCycles.Bounded.tours E ⋯).card ^ k ≤ Fintype.card V ^ m
~~~

### `GirthCycles.Bounded.bipartite_product_bound`

~~~text
GirthCycles.Bounded.bipartite_product_bound {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 0 < k) (hL : 2 * k < m)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k + 1)) :
  (GirthCycles.Bounded.tours E ⋯).card ^ (2 * k) ≤
    2 ^ (2 * k) * ({x | side x = false}.card * {x | side x = true}.card) ^ m
~~~

### `GirthCycles.Bounded.bipartite_long_cycle_bound`

~~~text
GirthCycles.Bounded.bipartite_long_cycle_bound {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 0 < k) (hL : 2 * k < m)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k + 1)) :
  2 ^ (m - k) * (GirthCycles.Bounded.tours E ⋯).card ^ k ≤ Fintype.card V ^ m
~~~

### `GirthCycles.Bounded.compare_all_lengths`

~~~text
GirthCycles.Bounded.compare_all_lengths {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {k m q : ℕ} (sy : ∀ {x y : V}, E x y → E y x)
  (cr : ∀ {x y : V}, E x y → side x ≠ side y) (sy' : ∀ {x y : W}, F x y → F y x)
  (cr' : ∀ {x y : W}, F x y → part x ≠ part y) (hk : 3 ≤ k) (he : Even m) (hm : 2 * k ≤ m)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k)) (hp : GirthCycles.Bounded.Polygon F k ↑q)
  (hv : Fintype.card V = 2 * ∑ i ∈ Finset.range k, q ^ i) :
  have h := ⋯;
  (q - m) ^ m * (GirthCycles.Bounded.tours E h).card ≤ (q + 1) ^ m * (GirthCycles.Bounded.tours F h).card
~~~

### `GirthCycles.Bounded.comparison_factor`

~~~text
GirthCycles.Bounded.comparison_factor {V W : Type} [Fintype V] [Fintype W] {E : V → V → Prop} {F : W → W → Prop}
  {side : V → Bool} {part : W → Bool} {k m q : ℕ} (sy : ∀ {x y : V}, E x y → E y x)
  (cr : ∀ {x y : V}, E x y → side x ≠ side y) (sy' : ∀ {x y : W}, F x y → F y x)
  (cr' : ∀ {x y : W}, F x y → part x ≠ part y) (hk : 3 ≤ k) (he : Even m) (hm : 2 * k ≤ m) (hq : m < q)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k)) (hp : GirthCycles.Bounded.Polygon F k ↑q)
  (hv : Fintype.card V = 2 * ∑ i ∈ Finset.range k, q ^ i) :
  have h := ⋯;
  ↑(GirthCycles.Bounded.tours E h).card ≤ ((↑q + 1) / (↑q - ↑m)) ^ m * ↑(GirthCycles.Bounded.tours F h).card
~~~

### `GirthCycles.Bounded.comparison_limit`

~~~text
GirthCycles.Bounded.comparison_limit (m : ℕ) :
  Filter.Tendsto (fun q => ((↑q + 1) / (↑q - ↑m)) ^ m) Filter.atTop (nhds 1)
~~~

### `GirthCycles.Bounded.polygon_scale`

~~~text
GirthCycles.Bounded.polygon_scale {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {m q k : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 3 ≤ k) (hm : 2 * k ≤ m)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * k)) (hv : Fintype.card V = 2 * ∑ i ∈ Finset.range k, q ^ i) :
  (GirthCycles.Bounded.tours E ⋯).card ≤ 2 * (q + 1) ^ m
~~~

### `GirthCycles.Bounded.order_upper`

~~~text
GirthCycles.Bounded.order_upper (q r : ℕ) : ∑ i ∈ Finset.range (r + 1), q ^ i ≤ (q + 1) ^ r
~~~

### `GirthCycles.Bounded.polygon_lower_unrestricted`

~~~text
GirthCycles.Bounded.polygon_lower_unrestricted {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m q : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 3 ≤ k) (he : Even m)
  (hm : 2 * k ≤ m) (hp : GirthCycles.Bounded.Polygon E k ↑q) : 2 * (q - m) ^ m ≤ (GirthCycles.Bounded.tours E ⋯).card
~~~

### `GirthCycles.Bounded.polygon_lower_order`

~~~text
GirthCycles.Bounded.polygon_lower_order {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k q : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 3 ≤ k)
  (hp : GirthCycles.Bounded.Polygon E k ↑q) : 2 * q ^ (k - 1) ≤ Fintype.card V
~~~

### `GirthCycles.Bounded.polygon_lower_bound`

~~~text
GirthCycles.Bounded.polygon_lower_bound {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k m q : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 3 ≤ k) (he : Even m)
  (hm : 2 * k ≤ m) (_hq : m ≤ q) (hp : GirthCycles.Bounded.Polygon E k ↑q)
  (hv : Fintype.card V = 2 * ∑ i ∈ Finset.range k, q ^ i) : 2 * (q - m) ^ m ≤ (GirthCycles.Bounded.tours E ⋯).card
~~~

### `GirthCycles.Bounded.exchange_budget`

~~~text
GirthCycles.Bounded.exchange_budget {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) {A : Finset V}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 8 ≤ q) (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  have p := s.law (GirthCycles.Bounded.Process.arc (h + 2));
  ∑ a ∈ GirthCycles.Bounded.matched E h, (√(p a) - √(p (Prod.swap a))) ^ 2 +
      2 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2) with GirthCycles.Bounded.heavy E h a, p a ≤
    14 * GirthCycles.Bounded.Process.D s q
~~~

### `GirthCycles.Bounded.exclusion_lower_bound`

~~~text
GirthCycles.Bounded.exclusion_lower_bound {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2))
  (hd : ∀ x ∈ GirthCycles.Bounded.nonisolated E, 2 ≤ GirthCycles.Bounded.deg E x)
  (hne : (GirthCycles.Bounded.tours E ⋯).Nonempty) :
  have s := { S := GirthCycles.Bounded.tours E ⋯, ne := hne };
  1 - 35 / 2 * GirthCycles.Bounded.Process.D s q - 5 * GirthCycles.Bounded.Process.b s q -
      7 * GirthCycles.Bounded.Process.a s ≤
    q * ∑ t, GirthCycles.Bounded.Process.nu s E t * GirthCycles.Bounded.Process.Q s E t.1 t.2
~~~

### `GirthCycles.Bounded.entropy_gaps`

~~~text
GirthCycles.Bounded.entropy_gaps {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) (hne : (GirthCycles.Bounded.tours E ⋯).Nonempty) :
  have s := { S := GirthCycles.Bounded.tours E ⋯, ne := hne };
  GirthCycles.Bounded.Process.delta s q ≤ 0 ∧
    2 * GirthCycles.Bounded.Process.a s - 2 * GirthCycles.Bounded.Process.delta s q ≤
        GirthCycles.Bounded.Process.D s q ∧
      2 * GirthCycles.Bounded.Process.b s q ≤ GirthCycles.Bounded.Process.D s q
~~~

### `GirthCycles.Bounded.firstHalf_info`

~~~text
GirthCycles.Bounded.firstHalf_info {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} (sy : ∀ {x y : V}, E x y → E y x)
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (hg : GirthCycles.HighGirth E h) :
  s.info (GirthCycles.Bounded.Process.arc (h + 2)) = s.info GirthCycles.Bounded.firstHalf
~~~

### `GirthCycles.Bounded.delta_eq`

~~~text
GirthCycles.Bounded.delta_eq {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (q : ℝ) :
  GirthCycles.Bounded.Process.delta s q =
    (s.info fun f => ((f 0, f 1), f 2)) - s.info GirthCycles.Bounded.Process.edge - Real.log q
~~~

### `GirthCycles.Bounded.Process.Model.cost_sharp`

~~~text
GirthCycles.Bounded.Process.Model.cost_sharp {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ} {A : Finset V} {side : V → Bool}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  1 - 35 / 2 * GirthCycles.Bounded.Process.D s q - 5 * GirthCycles.Bounded.Process.b s q -
      7 * GirthCycles.Bounded.Process.a s ≤
    q * GirthCycles.Bounded.Process.S s E
~~~

### `GirthCycles.Bounded.Process.Model.H_K_joint`

~~~text
GirthCycles.Bounded.Process.Model.H_K_joint {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 0 < q)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.H2 (s.law GirthCycles.Bounded.Process.edge) (GirthCycles.Bounded.Process.K E) +
      GirthCycles.H2 (s.law GirthCycles.Bounded.Process.vertex) (GirthCycles.Bounded.Process.base E q) ≤
    GirthCycles.Bounded.Process.a s + GirthCycles.Bounded.Process.b s q
~~~

### `GirthCycles.Bounded.Process.Model.low_sharp`

~~~text
GirthCycles.Bounded.Process.Model.low_sharp {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (hq : 49 ≤ q) :
  GirthCycles.Bounded.Process.low s E ≤
    2 * GirthCycles.H2 (s.law GirthCycles.Bounded.Process.vertex) (GirthCycles.Bounded.Process.base E q) +
      2 / 5 * GirthCycles.Bounded.Process.a s
~~~

### `GirthCycles.Bounded.Process.Model.exchange_sharp`

~~~text
GirthCycles.Bounded.Process.Model.exchange_sharp {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.H2 (GirthCycles.Bounded.Process.nu s E) (GirthCycles.Bounded.Process.mu s) ≤
    14 * GirthCycles.Bounded.Process.D s q + 2 * GirthCycles.Bounded.Process.low s E
~~~

### `GirthCycles.Bounded.joint_price`

~~~text
GirthCycles.Bounded.joint_price {a b K L J B P D T S : ℝ} (hk : K + L ≤ a + b) (hj : J ≤ K) (he : B ≤ 14 * D + 2 * P)
  (hl : P ≤ 2 * L + 2 / 5 * a) (ht : T ≤ 5 / 4 * B + 5 * J) (hu : 1 - a - T ≤ S) : 1 - 35 / 2 * D - 5 * b - 7 * a ≤ S
~~~

### `GirthCycles.Bounded.degree_two`

~~~text
GirthCycles.Bounded.degree_two {α u v : ℝ} (ha : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 25 * v ≤ u) :
  α ≤ 2 * (√α - √v) ^ 2 + 2 / 5 * (√α - √u) ^ 2
~~~

### `GirthCycles.Bounded.law_exchange_sharp`

~~~text
GirthCycles.Bounded.law_exchange_sharp {V Y : Type} [Fintype V] [Fintype Y] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (p : GirthCycles.Bounded.Code V → ℝ) (hn : ∀ a ∈ GirthCycles.Bounded.paths E (h + 2), 0 ≤ p a)
  (ht : ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a = 1) {c : ℝ} (hc : 0 < c)
  (hm : GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * c ≤ 1) (F G : GirthCycles.Bounded.Code V → Y)
  (agree : ∀ a ∈ GirthCycles.Bounded.matched E h, G a = F (Prod.swap a)) :
  GirthCycles.H2 (GirthCycles.Bounded.distribution E h p G) (GirthCycles.Bounded.distribution E h p F) ≤
    14 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a * (Real.log (p a) - Real.log c) +
      2 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2) with GirthCycles.Bounded.deg E a.1.1 = 2, p a
~~~

### `GirthCycles.Bounded.swap_budget`

~~~text
GirthCycles.Bounded.swap_budget {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (p : GirthCycles.Bounded.Code V → ℝ) (hn : ∀ a ∈ GirthCycles.Bounded.paths E (h + 2), 0 ≤ p a)
  (ht : ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a = 1) {c : ℝ} (hc : 0 < c)
  (hm : GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * c ≤ 1) :
  ∑ a ∈ GirthCycles.Bounded.matched E h, (√(p a) - √(p (Prod.swap a))) ^ 2 +
      2 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2) with GirthCycles.Bounded.heavy E h a, p a ≤
    14 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a * (Real.log (p a) - Real.log c)
~~~

### `GirthCycles.Bounded.heavy_bound_six`

~~~text
GirthCycles.Bounded.heavy_bound_six {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h) :
  ↑(Finset.filter (GirthCycles.Bounded.heavy E h) (GirthCycles.Bounded.paths E (h + 2))).card ≤
    (GirthCycles.Bounded.edgeMass E * q ^ (h + 1) - GirthCycles.Bounded.mass E (h + 2)) * 6
~~~

### `GirthCycles.Bounded.heavy_cost_six`

~~~text
GirthCycles.Bounded.heavy_cost_six {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) :
  ↑(Finset.filter (GirthCycles.Bounded.heavy E h) (GirthCycles.Bounded.paths E (h + 2))).card ≤
    (∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h, (GirthCycles.Bounded.prodDeg E a - 1)) *
      6
~~~

### `GirthCycles.Bounded.swap_restricted`

~~~text
GirthCycles.Bounded.swap_restricted {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} (sy : ∀ {u v : V}, E u v → E v u)
  (hg : GirthCycles.HighGirth E h) (ho : Odd h) (p : GirthCycles.Bounded.Code V → ℝ) (c : ℝ) :
  ∑ a ∈ GirthCycles.Bounded.matched E h, (√(p a) - √(p (Prod.swap a))) ^ 2 ≤
    4 * ∑ a ∈ GirthCycles.Bounded.matched E h, (√(p a) - √c) ^ 2
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.shore_root`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.shore_root {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {m : ℕ}
  {hm : 0 < m} {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) :
  GirthCycles.Bounded.LongCycles.H s hm 0 ≤
    Real.log 2 +
      (Real.log (GirthCycles.Bounded.LongCycles.shore side false) +
          Real.log (GirthCycles.Bounded.LongCycles.shore side true)) /
        2
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.shore_short`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.shore_short {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {m k : ℕ}
  {hm : 0 < m} {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E k)
  (hm3 : 3 ≤ m) (hk : k < m) :
  GirthCycles.Bounded.LongCycles.H s hm k - GirthCycles.Bounded.LongCycles.H s hm 0 ≤
    (Real.log (GirthCycles.Bounded.LongCycles.shore side false) +
        Real.log (GirthCycles.Bounded.LongCycles.shore side true)) /
      2
~~~

### `GirthCycles.Bounded.PolygonLower.from_far`

~~~text
GirthCycles.Bounded.PolygonLower.from_far {V : Type} {E : V → V → Prop} {side : V → Bool} {k : ℕ} {x y z t r : V}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y)
  (hg : GirthCycles.HighGirth E (k - 1)) (hk : 3 ≤ k) (diam : GirthCycles.Bounded.Diameter E k)
  (p : GirthCycles.Run E k y t r x) (he : E y z) : ∃ a b, GirthCycles.Run E (k - 1) z a b x ∧ y ≠ a
~~~

### `GirthCycles.Bounded.PolygonLower.advance`

~~~text
GirthCycles.Bounded.PolygonLower.advance {V : Type} {E : V → V → Prop} {side : V → Bool} {k j : ℕ} {x y z : V}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y)
  (hg : GirthCycles.HighGirth E (k - 1)) (hk : 3 ≤ k) (diam : GirthCycles.Bounded.Diameter E k)
  (p : GirthCycles.Bounded.PolygonLower.AtDepth E k j y x) (he : E y z)
  (hn : z ≠ GirthCycles.Bounded.PolygonLower.toward E k y x) : GirthCycles.Bounded.PolygonLower.AtDepth E k (j + 1) z x
~~~

### `GirthCycles.Bounded.PolygonLower.depth_end`

~~~text
GirthCycles.Bounded.PolygonLower.depth_end {m k : ℕ} (hm : 2 * k ≤ m) (he : Even m) :
  GirthCycles.Bounded.PolygonLower.depth k (m - k) = k
~~~

### `GirthCycles.Bounded.PolygonLower.extend_count`

~~~text
GirthCycles.Bounded.PolygonLower.extend_count {V : Type} {E : V → V → Prop} {side : V → Bool} {q m k j : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y)
  (hg : GirthCycles.HighGirth E (k - 1)) {a : ℕ → V} [Fintype V] (hk : 3 ≤ k) (diam : GirthCycles.Bounded.Diameter E k)
  (he : Even m) (hm : 2 * k ≤ m) (reg : ∀ (x : V), GirthCycles.Bounded.deg E x = ↑q + 1) (n : ℕ) (hj : j + n = m - k)
  (ha : GirthCycles.Bounded.PolygonLower.Track E k j a) :
  (q - m) ^ (n + 1) ≤ (GirthCycles.Bounded.PolygonLower.extensions E ⋯ a j).card
~~~

### `GirthCycles.Bounded.PolygonLower.total_count`

~~~text
GirthCycles.Bounded.PolygonLower.total_count {V : Type} {E : V → V → Prop} {side : V → Bool} {q m k : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cross : ∀ {x y : V}, E x y → side x ≠ side y)
  (hg : GirthCycles.HighGirth E (k - 1)) [Fintype V] (hk : 3 ≤ k) (diam : GirthCycles.Bounded.Diameter E k)
  (he : Even m) (hm : 2 * k ≤ m) (reg : ∀ (x : V), GirthCycles.Bounded.deg E x = ↑q + 1) :
  Fintype.card V * (q - m) ^ (m - k + 1) ≤ (GirthCycles.Bounded.tours E ⋯).card
~~~

### `GirthCycles.H2_weighted`

~~~text
GirthCycles.H2_weighted {α : Type} [Fintype α] (f g h : α → ℝ) :
  GirthCycles.H2 f h ≤ 5 / 4 * GirthCycles.H2 f g + 5 * GirthCycles.H2 g h
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.concave`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.concave {V : Type} {E : V → V → Prop} {m j : ℕ} {hm : 0 < m} [Fintype V]
  {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm) (hj : j + 2 ≤ m) :
  GirthCycles.Bounded.LongCycles.H s hm (j + 2) + GirthCycles.Bounded.LongCycles.H s hm j ≤
    2 * GirthCycles.Bounded.LongCycles.H s hm (j + 1)
~~~

### `GirthCycles.Bounded.LongCycles.close`

~~~text
GirthCycles.Bounded.LongCycles.close {V : Type} {E : V → V → Prop} {m k : ℕ} {hm : 0 < m} {f g : Fin m → V}
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E k) (hm3 : 3 ≤ m)
  (hf : GirthCycles.Bounded.IsTour E hm f) (hg' : GirthCycles.Bounded.IsTour E hm g)
  (e : GirthCycles.Bounded.LongCycles.block hm (m - k) f = GirthCycles.Bounded.LongCycles.block hm (m - k) g) : f = g
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.average`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.average {V : Type} {E : V → V → Prop} {m k j : ℕ} {hm : 0 < m} [Fintype V]
  {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm) (hk : 0 < k)
  (hkj : k ≤ j) (hj : j ≤ m) :
  ↑k * (GirthCycles.Bounded.LongCycles.H s hm j - GirthCycles.Bounded.LongCycles.H s hm 0) ≤
    ↑j * (GirthCycles.Bounded.LongCycles.H s hm k - GirthCycles.Bounded.LongCycles.H s hm 0)
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.short_bound`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.short_bound {V : Type} {E : V → V → Prop} {m k : ℕ} {hm : 0 < m} [Fintype V]
  {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm)
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E k) (hm3 : 3 ≤ m) (hk : k ≤ m) (r : V → V → ℝ)
  (hn : ∀ (x y : V), 0 ≤ r x y)
  (hp : ∀ f ∈ s.S, 0 < r (GirthCycles.Bounded.LongCycles.X hm 0 f) (GirthCycles.Bounded.LongCycles.X hm k f)) {t : ℝ}
  (ht : (s.av fun f => ∑ y, r (GirthCycles.Bounded.LongCycles.X hm 0 f) y) = t)
  (he : ∀ f ∈ s.S, r (GirthCycles.Bounded.LongCycles.X hm 0 f) (GirthCycles.Bounded.LongCycles.X hm k f) = 1) :
  GirthCycles.Bounded.LongCycles.H s hm k - GirthCycles.Bounded.LongCycles.H s hm 0 ≤ Real.log t
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.entropy_bound`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.entropy_bound {V : Type} {E : V → V → Prop} {m k : ℕ} {hm : 0 < m} [Fintype V]
  {s : GirthCycles.Bounded.Sample (Fin m → V)} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm)
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E k) (hk : 0 < k) (hL : 2 * k < m) {t : ℝ}
  (hb : GirthCycles.Bounded.LongCycles.H s hm k - GirthCycles.Bounded.LongCycles.H s hm 0 ≤ Real.log t) :
  ↑k * Real.log s.N ≤ ↑k * Real.log ↑(Fintype.card V) + ↑(m - k) * Real.log t
~~~

### `GirthCycles.Bounded.LongCycles.Uniform.mean_side`

~~~text
GirthCycles.Bounded.LongCycles.Uniform.mean_side {V : Type} {E : V → V → Prop} {m : ℕ} {hm : 0 < m} [Fintype V]
  {s : GirthCycles.Bounded.Sample (Fin m → V)} {side : V → Bool} (u : GirthCycles.Bounded.LongCycles.Uniform s E hm)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (k : ℕ) :
  (s.av fun f => ∑ y, GirthCycles.Bounded.LongCycles.permitted side k (GirthCycles.Bounded.LongCycles.X hm 0 f) y) =
    ↑(Fintype.card V) / 2
~~~

### `GirthCycles.Bounded.tour_power`

~~~text
GirthCycles.Bounded.tour_power {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 49 ≤ q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.Bounded.tourMass E h ≤
      GirthCycles.Bounded.target q h * GirthCycles.Bounded.ratio E q h ^ GirthCycles.Bounded.edgePower q ∧
    GirthCycles.Bounded.ratio E q h ^ GirthCycles.Bounded.edgePower q ≤ 1 ∧
      (GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.target q h ↔ GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.firstHalves_iff`

~~~text
GirthCycles.Bounded.firstHalves_iff {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  (cr : ∀ {x y : V}, E x y → side x ≠ side y) (hh : 2 ≤ h) (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2))
  (p : Fin (h + 3) → V) :
  p ∈ GirthCycles.Bounded.firstHalves E h ↔ Function.Injective p ∧ ∀ (i : Fin (h + 2)), E (p i.castSucc) (p i.succ)
~~~

### `GirthCycles.Bounded.regular_completions_fin`

~~~text
GirthCycles.Bounded.regular_completions_fin {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2))
  (hr : ∀ (x : V), GirthCycles.Bounded.deg E x = q + 1) (p : Fin (h + 3) → V) (hinj : Function.Injective p)
  (he : ∀ (i : Fin (h + 2)), E (p i.castSucc) (p i.succ)) :
  ↑{f ∈ GirthCycles.Bounded.tours E ⋯ | ∀ (i : Fin (h + 3)), GirthCycles.Bounded.forward f ↑i = p i}.card = (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.firstHalves_card`

~~~text
GirthCycles.Bounded.firstHalves_card {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} (sy : ∀ {x y : V}, E x y → E y x)
  (hg : GirthCycles.HighGirth E h) :
  (GirthCycles.Bounded.firstHalves E h).card = (GirthCycles.Bounded.paths E (h + 2)).card
~~~

### `GirthCycles.Bounded.path_identity_sequences`

~~~text
GirthCycles.Bounded.path_identity_sequences {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) {A : Finset V} (ho : Odd h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) :
  ↑(GirthCycles.Bounded.firstHalves E h).card +
      ∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h, (GirthCycles.Bounded.prodDeg E a - 1) =
    2 * ↑(GirthCycles.Bounded.edgeCount E side) * (↑(GirthCycles.Bounded.edgeCount E side) - ↑A.card + 1)
~~~

### `GirthCycles.Bounded.path_identity_nonisolated`

~~~text
GirthCycles.Bounded.path_identity_nonisolated {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {q : ℝ} (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  have A := GirthCycles.Bounded.nonisolated E;
  have e := ↑(GirthCycles.Bounded.edgeCount E side);
  ↑(GirthCycles.Bounded.firstHalves E h).card +
        ∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h,
          (GirthCycles.Bounded.prodDeg E a - 1) =
      2 * e * (e - ↑A.card + 1) ∧
    2 * e * (e - ↑A.card + 1) ≤ 2 * e * q ^ (h + 1)
~~~

### `GirthCycles.Bounded.hell_unnormalized`

~~~text
GirthCycles.Bounded.hell_unnormalized {α : Type} [Fintype α] {p r : α → ℝ} (hp : GirthCycles.Prob p)
  (hr : ∀ (i : α), 0 ≤ r i) (hc : GirthCycles.Covers p r) :
  GirthCycles.H2 p r + 1 - ∑ i, r i ≤ ∑ i with 0 < p i, p i * Real.log (p i / r i)
~~~

### `GirthCycles.Bounded.Process.Model.prepend`

~~~text
GirthCycles.Bounded.Process.Model.prepend {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (j : ℕ) :
  s.info (GirthCycles.Bounded.Process.arc (j + 2)) ≤
    s.info (GirthCycles.Bounded.Process.arc (j + 1)) +
        s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
      s.info GirthCycles.Bounded.Process.edge
~~~

### `GirthCycles.Bounded.Process.Model.chain_bound`

~~~text
GirthCycles.Bounded.Process.Model.chain_bound {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (j : ℕ) :
  s.info (GirthCycles.Bounded.Process.arc (j + 1)) ≤
    s.info GirthCycles.Bounded.Process.edge +
      ↑j *
        (s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
          s.info GirthCycles.Bounded.Process.edge)
~~~

### `GirthCycles.Bounded.Process.Model.first_half_deficit`

~~~text
GirthCycles.Bounded.Process.Model.first_half_deficit {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 0 < q) :
  GirthCycles.Bounded.Process.b s q - (↑h + 1) * GirthCycles.Bounded.Process.delta s q ≤
    GirthCycles.Bounded.Process.D s q
~~~

### `GirthCycles.Bounded.Process.markov_consequences`

~~~text
GirthCycles.Bounded.Process.markov_consequences {a b D u h q : ℝ} (hp : 0 < q) (hb : 0 ≤ b)
  (hu : u ≤ (q + 1) / q * (a - b)) (hm : 2 * a ≤ b + (h - 1) * max (-u) 0) (hd : b - (h + 1) * u ≤ D) :
  u ≤ 0 ∧ 2 * a ≤ D + 2 * u ∧ 2 * b ≤ D
~~~

### `GirthCycles.Bounded.power_close`

~~~text
GirthCycles.Bounded.power_close {q a b D u S x y : ℝ} (hq : 49 ≤ q) (hu : u ≤ 0) (ha : 2 * a ≤ D + 2 * u)
  (hD : 2 * b ≤ D) (hS : 1 - 35 / 2 * D - 5 * b - 7 * a ≤ q * S) (hstrict : S < 1)
  (hnum : x ≤ y - (D - 2 * u) + 2 * (Real.log (1 - S) - Real.log (1 - 1 / q))) :
  x ≤ y - GirthCycles.Bounded.edgePower q * b
~~~

### `GirthCycles.Bounded.edgePower_pos`

~~~text
GirthCycles.Bounded.edgePower_pos {q : ℝ} (hq : 49 ≤ q) : 0 < GirthCycles.Bounded.edgePower q
~~~

### `GirthCycles.Bounded.Process.Model.power_entropy`

~~~text
GirthCycles.Bounded.Process.Model.power_entropy {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ} {side : V → Bool} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h) :
  Real.log s.N ≤
    Real.log (GirthCycles.Bounded.target q h) - GirthCycles.Bounded.edgePower q * GirthCycles.Bounded.Process.b s q
~~~

### `GirthCycles.Bounded.Process.Model.count_power`

~~~text
GirthCycles.Bounded.Process.Model.count_power {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 49 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h)
  (hn :
    Real.log s.N ≤
      Real.log (GirthCycles.Bounded.target q h) - GirthCycles.Bounded.edgePower q * GirthCycles.Bounded.Process.b s q) :
  s.N ≤ GirthCycles.Bounded.target q h * GirthCycles.Bounded.ratio E q h ^ GirthCycles.Bounded.edgePower q
~~~

### `GirthCycles.Bounded.Process.potential_sum`

~~~text
GirthCycles.Bounded.Process.potential_sum {V : Type} [Fintype V] {h i k : ℕ} {E : V → V → Prop}
  (s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)) (sy : ∀ {x y : V}, E x y → E y x)
  (hg : GirthCycles.HighGirth E h) (hi : 0 < i) (hk : i + k ≤ h) :
  ∑ a ∈ GirthCycles.Bounded.paths E i,
      2 * s.law GirthCycles.Bounded.Process.vertex a.1.1 * GirthCycles.Bounded.Process.potential s E k a.2.2 a.1.2 =
    GirthCycles.Bounded.Process.R s E (i + k)
~~~

### `GirthCycles.Bounded.Process.potential_edges`

~~~text
GirthCycles.Bounded.Process.potential_edges {V : Type} [Fintype V] {h k : ℕ} {E : V → V → Prop}
  (s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)) (sy : ∀ {x y : V}, E x y → E y x)
  (hg : GirthCycles.HighGirth E h) (hk : k + 1 ≤ h) :
  ∑ x,
      ∑ y ∈ GirthCycles.Bounded.nbr E x,
        2 * s.law GirthCycles.Bounded.Process.vertex x * GirthCycles.Bounded.Process.potential s E k x y =
    GirthCycles.Bounded.Process.R s E (k + 1)
~~~

### `GirthCycles.Bounded.Process.Model.potential_pos`

~~~text
GirthCycles.Bounded.Process.Model.potential_pos {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (k : ℕ) {f : GirthCycles.Bounded.Process.Root V h} (hf : f ∈ s.S) :
  0 < GirthCycles.Bounded.Process.potential s E k (f 1) (f 0)
~~~

### `GirthCycles.Bounded.Process.Model.potential_growth`

~~~text
GirthCycles.Bounded.Process.Model.potential_growth {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (k : ℕ) :
  (s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
        s.info GirthCycles.Bounded.Process.edge +
      s.av fun f => Real.log (GirthCycles.Bounded.Process.potential s E k (f 1) (f 0))) ≤
    s.av fun f => Real.log (GirthCycles.Bounded.Process.potential s E (k + 1) (f 1) (f 0))
~~~

### `GirthCycles.Bounded.Process.Model.potential_entropy`

~~~text
GirthCycles.Bounded.Process.Model.potential_entropy {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (k : ℕ) :
  ↑k *
        (s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
          s.info GirthCycles.Bounded.Process.edge) -
      s.info GirthCycles.Bounded.Process.vertex ≤
    s.av fun f => Real.log (GirthCycles.Bounded.Process.potential s E k (f 1) (f 0))
~~~

### `GirthCycles.Bounded.Process.Model.markov_log`

~~~text
GirthCycles.Bounded.Process.Model.markov_log {V : Type} [Fintype V] {h k : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h) (hk : k + 1 ≤ h) :
  0 < GirthCycles.Bounded.Process.R s E (k + 1) ∧
    s.info GirthCycles.Bounded.Process.edge +
        ↑k *
          (s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
            s.info GirthCycles.Bounded.Process.edge) ≤
      Real.log (GirthCycles.Bounded.Process.R s E (k + 1)) - Real.log 2 + 2 * s.info GirthCycles.Bounded.Process.vertex
~~~

### `GirthCycles.Bounded.Process.Model.markov_linear`

~~~text
GirthCycles.Bounded.Process.Model.markov_linear {V : Type} [Fintype V] {h k : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (hk : k + 1 ≤ h) (hq : 0 < q) :
  (q + 1) * q ^ k *
      (1 + 2 * GirthCycles.Bounded.Process.a s - GirthCycles.Bounded.Process.b s q -
        ↑(h - 1) * max (-GirthCycles.Bounded.Process.delta s q) 0) ≤
    GirthCycles.Bounded.Process.vol V / 2 * GirthCycles.Bounded.Process.R s E (k + 1)
~~~

### `GirthCycles.Bounded.Process.Model.markov_accumulate`

~~~text
GirthCycles.Bounded.Process.Model.markov_accumulate {V : Type} [Fintype V] {h i : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (ho : Odd i) (hi : i ≤ h) (hq : 0 < q) :
  GirthCycles.Bounded.n q i *
      (1 + 2 * GirthCycles.Bounded.Process.a s - GirthCycles.Bounded.Process.b s q -
        ↑(h - 1) * max (-GirthCycles.Bounded.Process.delta s q) 0) ≤
    GirthCycles.Bounded.Process.vol V / 2 * GirthCycles.Bounded.Process.Rall s E i
~~~

### `GirthCycles.Bounded.Process.Model.markov_bound`

~~~text
GirthCycles.Bounded.Process.Model.markov_bound {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hq : 0 < q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h) :
  2 * GirthCycles.Bounded.Process.a s ≤
    GirthCycles.Bounded.Process.b s q + ↑(h - 1) * max (-GirthCycles.Bounded.Process.delta s q) 0
~~~

### `GirthCycles.Bounded.polygon_plane`

~~~text
GirthCycles.Bounded.polygon_plane {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {k q : ℕ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (hk : 3 ≤ k) (hq : 1 < q)
  (hp : GirthCycles.Bounded.Polygon E k ↑q) : GirthCycles.Bounded.PartialPlane E side
~~~

### `GirthCycles.Bounded.incidence_axioms`

~~~text
GirthCycles.Bounded.incidence_axioms {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (hh : 2 ≤ h) (hq : 1 < q)
  (hf : GirthCycles.Bounded.Polygon E (h + 1) q) :
  (∀ (x : V), ∃ y, side x ≠ side y ∧ E x y) ∧ ∀ ⦃x y u v : V⦄, x ≠ y → E x u → E y u → E x v → E y v → u = v
~~~

### `GirthCycles.Bounded.path_defect`

~~~text
GirthCycles.Bounded.path_defect {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  {A : Finset V} (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) :
  GirthCycles.Bounded.mass E (h + 2) +
        ∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h,
          (GirthCycles.Bounded.prodDeg E a - 1) =
      GirthCycles.Bounded.edgeMass E * (GirthCycles.Bounded.edgeMass E / 2 - ↑A.card + 1) ∧
    GirthCycles.Bounded.edgeMass E * (GirthCycles.Bounded.edgeMass E / 2 - ↑A.card + 1) ≤
      GirthCycles.Bounded.edgeMass E * q ^ (h + 1)
~~~

### `GirthCycles.Bounded.cycles_bound`

~~~text
GirthCycles.Bounded.cycles_bound {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 737 + 322 * ↑h ≤ q ∨ (h = 3 ∨ h = 5) ∧ 2000 ≤ q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1))) :
  ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) ≤
      2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2 *
        √(↑(GirthCycles.Bounded.edgeCount E side) / (GirthCycles.Bounded.n q h * (q + 1))) ∧
    ↑(GirthCycles.Bounded.edgeCount E side) ≤ GirthCycles.Bounded.n q h * (q + 1) ∧
      (↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) =
          2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2 ↔
        GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.comparison_from_polygon`

~~~text
GirthCycles.Bounded.comparison_from_polygon {V W : Type} [Fintype V] [Fintype W] {h : ℕ} {q : ℝ} {E : V → V → Prop}
  {F : W → W → Prop} {side : V → Bool} {part : W → Bool} (sy : ∀ {u v : V}, E u v → E v u)
  (cr : ∀ {u v : V}, E u v → side u ≠ side v) (sy' : ∀ {u v : W}, F u v → F v u)
  (cr' : ∀ {u v : W}, F u v → part u ≠ part v) (hh : h = 3 ∨ h = 5) (hq : 2000 ≤ q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1)))
  (hf : GirthCycles.Bounded.Polygon F (h + 1) q) :
  (GirthCycles.Bounded.cycles E h).card ≤ (GirthCycles.Bounded.cycles F h).card ∧
    ((GirthCycles.Bounded.cycles E h).card = (GirthCycles.Bounded.cycles F h).card ↔
      GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.edge_count`

~~~text
GirthCycles.Bounded.edge_count {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) :
  GirthCycles.Bounded.edgeMass E = 2 * ↑(GirthCycles.Bounded.edgeCount E side)
~~~

### `GirthCycles.Bounded.polygon_count`

~~~text
GirthCycles.Bounded.polygon_count {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 1 < q)
  (hf : GirthCycles.Bounded.Polygon E (h + 1) q) :
  (∀ (b : Bool), ↑{x | side x = b}.card = GirthCycles.Bounded.n q h) ∧
    ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) =
      2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.weighted_bound`

~~~text
GirthCycles.Bounded.weighted_bound {V : Type} [Fintype V] {E : V → V → Prop} {side : V → Bool} {h : ℕ} {q : ℝ}
  (sy : ∀ {x y : V}, E x y → E y x) (cr : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 11 ≤ q)
  (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h) (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1))) :
  GirthCycles.Bounded.weightedCount E q h ≤ 2 * ↑(GirthCycles.Bounded.edgeCount E side) * q ^ (h + 1) * (q - 1) ^ 2 ∧
    (GirthCycles.Bounded.OppositeCap E q h ∨ GirthCycles.Bounded.MeanCap E q h ∨ GirthCycles.Bounded.EdgeCap E q →
      ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) ≤
          2 * ↑(GirthCycles.Bounded.edgeCount E side) * q ^ (h + 1) * (q - 1) ^ 2 ∧
        (↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h →
          (↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) = GirthCycles.Bounded.target q h ↔
            GirthCycles.Bounded.Polygon E (h + 1) q)))
~~~

### `GirthCycles.Bounded.count_cycles`

~~~text
GirthCycles.Bounded.count_cycles {V : Type} [Fintype V] {E : V → V → Prop} (sy : ∀ {x y : V}, E x y → E y x) (h : ℕ) :
  GirthCycles.Bounded.tourMass E h = ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2)))
~~~

### `GirthCycles.Bounded.unoriented`

~~~text
GirthCycles.Bounded.unoriented {V : Type} {h : ℕ} [Fintype V] {E : V → V → Prop} {q : ℝ} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cr : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 737 + 322 * ↑h ≤ q ∨ (h = 3 ∨ h = 5) ∧ 2000 ≤ q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (hg : GirthCycles.Bounded.GirthAtLeast E (2 * (h + 1))) :
  ↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) ≤
      GirthCycles.Bounded.target q h * √(GirthCycles.Bounded.ratio E q h) ∧
    √(GirthCycles.Bounded.ratio E q h) ≤ 1 ∧
      (↑(GirthCycles.Bounded.cycles E h).card * (2 * (2 * (↑h + 2))) = GirthCycles.Bounded.target q h ↔
        GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.orbit_card`

~~~text
GirthCycles.Bounded.orbit_card {V : Type} {h : ℕ} {f : GirthCycles.Bounded.Process.Root V h}
  (hf : Function.Injective f) : (GirthCycles.Bounded.orbit f).card = 2 * (2 * (h + 2))
~~~

### `GirthCycles.Bounded.moore`

~~~text
GirthCycles.Bounded.moore {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.Bounded.edgeMass E ≤ ↑(Fintype.card V) * (q + 1) ∧
    (GirthCycles.Bounded.edgeMass E = ↑(Fintype.card V) * (q + 1) ↔ ∀ (x : V), GirthCycles.Bounded.deg E x = q + 1)
~~~

### `GirthCycles.Bounded.regular_count`

~~~text
GirthCycles.Bounded.regular_count {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 1 < q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) (hr : ∀ (a : V), GirthCycles.Bounded.deg E a = q + 1) :
  GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.target q h
~~~

### `GirthCycles.Bounded.polygon_of_regular`

~~~text
GirthCycles.Bounded.polygon_of_regular {V : Type} {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) [Fintype V] (ho : Odd h) (hh : 3 ≤ h)
  (hq : 1 < q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) (hr : ∀ (x : V), GirthCycles.Bounded.deg E x = q + 1) :
  GirthCycles.Bounded.Polygon E (h + 1) q
~~~

### `GirthCycles.Bounded.polygon_part`

~~~text
GirthCycles.Bounded.polygon_part {V : Type} [Fintype V] {h : ℕ} {q : ℝ} {E : V → V → Prop} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cr : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hq : 1 < q)
  (hf : GirthCycles.Bounded.Polygon E (h + 1) q) (b : Bool) : ↑{x | side x = b}.card = GirthCycles.Bounded.n q h
~~~

### `GirthCycles.Bounded.high_of_girth`

~~~text
GirthCycles.Bounded.high_of_girth {V : Type} {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  (cross : ∀ {a b : V}, E a b → side a ≠ side b) (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.HighGirth E h
~~~

### `GirthCycles.Bounded.path_identity`

~~~text
GirthCycles.Bounded.path_identity {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (hg : GirthCycles.HighGirth E h)
  (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (ho : Odd h) :
  GirthCycles.Bounded.mass E (h + 2) +
      ∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h, (GirthCycles.Bounded.prodDeg E a - 1) =
    GirthCycles.Bounded.edgeMass E * (GirthCycles.Bounded.edgeMass E / 2 - ↑A.card + 1)
~~~

### `GirthCycles.Bounded.path_cap`

~~~text
GirthCycles.Bounded.path_cap {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (hg : GirthCycles.HighGirth E h)
  (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h) :
  GirthCycles.Bounded.mass E (h + 2) +
      ∑ a ∈ GirthCycles.Bounded.opposite side A \ GirthCycles.Bounded.cover E h, (GirthCycles.Bounded.prodDeg E a - 1) ≤
    GirthCycles.Bounded.edgeMass E * q ^ (h + 1)
~~~

### `GirthCycles.Bounded.core_saturation`

~~~text
GirthCycles.Bounded.core_saturation {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  {A : Finset V} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (hq : 8 ≤ q) (ho : Odd h) (hh : 3 ≤ h) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (he : ↑A.card * (q + 1) ≤ GirthCycles.Bounded.edgeMass E) :
  GirthCycles.Bounded.edgeMass E = ↑A.card * (q + 1) ∧ ∀ x ∈ A, GirthCycles.Bounded.deg E x = q + 1
~~~

### `GirthCycles.Bounded.drift_tangent`

~~~text
GirthCycles.Bounded.drift_tangent {q d : ℝ} (hq : 8 ≤ q) (hd : 2 ≤ d) :
  (d - (q + 1)) * ((q + 1) / q) ≤ d * (Real.log (d - 1) - Real.log q) ∧
    ((d - (q + 1)) * ((q + 1) / q) = d * (Real.log (d - 1) - Real.log q) → d = q + 1)
~~~

### `GirthCycles.Bounded.walk_lower`

~~~text
GirthCycles.Bounded.walk_lower {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (hg : GirthCycles.HighGirth E h)
  (hd : ∀ ⦃u v : V⦄, E u v → 2 ≤ GirthCycles.Bounded.deg E u) (hq : 0 < q) (hi : i ≤ h) :
  (GirthCycles.Bounded.edgeMass E + ↑i * GirthCycles.Bounded.drift E q) * q ^ i ≤ GirthCycles.Bounded.mass E (i + 1)
~~~

### `GirthCycles.Bounded.cover_lower`

~~~text
GirthCycles.Bounded.cover_lower {V : Type} [Fintype V] {E : V → V → Prop} {h i : ℕ} {q : ℝ} {A : Finset V}
  (sy : ∀ {u v : V}, E u v → E v u) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (hq : 8 ≤ q) (he : ↑A.card * (q + 1) ≤ GirthCycles.Bounded.edgeMass E)
  (ho : Odd i) (hi : i ≤ h) :
  ↑A.card * GirthCycles.Bounded.n q i + (GirthCycles.Bounded.edgeMass E - ↑A.card * (q + 1)) +
      ↑(i - 1) * GirthCycles.Bounded.drift E q * q ^ (i - 1) ≤
    ↑(GirthCycles.Bounded.cover E i).card
~~~

### `GirthCycles.Bounded.cover_upper`

~~~text
GirthCycles.Bounded.cover_upper {V : Type} [Fintype V] {E : V → V → Prop} {i : ℕ} {side : V → Bool} {A : Finset V}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) :
  2 * ↑(GirthCycles.Bounded.cover E i).card ≤ ↑A.card ^ 2
~~~

### `GirthCycles.Bounded.options_good`

~~~text
GirthCycles.Bounded.options_good {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ}
  (sy : ∀ {a b : V}, E a b → E b a) (hg : GirthCycles.HighGirth E h)
  (hd : ∀ (a : V), GirthCycles.Bounded.deg E a ≤ q + 1) (ho : Odd h) {a : GirthCycles.Bounded.Code V}
  (ha : a ∈ GirthCycles.Bounded.paths E (h + 2)) (hc : a.1 ∈ GirthCycles.Bounded.cover E h) :
  ↑(GirthCycles.Bounded.options E h a).card ≤ (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.options_regular`

~~~text
GirthCycles.Bounded.options_regular {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b : V}, E a b → E b a) (cross : ∀ {a b : V}, E a b → side a ≠ side b) (hg : GirthCycles.HighGirth E h)
  (ho : Odd h) (hr : ∀ (a : V), GirthCycles.Bounded.deg E a = q + 1)
  (hc : GirthCycles.Bounded.opp side ⊆ GirthCycles.Bounded.cover E h) {a : GirthCycles.Bounded.Code V}
  (ha : a ∈ GirthCycles.Bounded.paths E (h + 2)) : ↑(GirthCycles.Bounded.options E h a).card = (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.pair_regular`

~~~text
GirthCycles.Bounded.pair_regular {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {a b : V}, E a b → E b a) (cross : ∀ {a b : V}, E a b → side a ≠ side b) (hg : GirthCycles.HighGirth E h)
  (ho : Odd h) (hq : 1 < q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (hr : ∀ (a : V), GirthCycles.Bounded.deg E a = q + 1) :
  GirthCycles.Bounded.pairMass E h = ↑(Fintype.card V) * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.cycle_count`

~~~text
GirthCycles.Bounded.cycle_count {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} (sy : ∀ {u v : V}, E u v → E v u)
  (hg : GirthCycles.HighGirth E h) (hh : 2 ≤ h) : GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.pairMass E h
~~~

### `GirthCycles.Bounded.active_tours`

~~~text
GirthCycles.Bounded.active_tours {V : Type} [Fintype V] (E : V → V → Prop) (h : ℕ) :
  GirthCycles.Bounded.tours (GirthCycles.Bounded.induced E (GirthCycles.Bounded.active E h)) ⋯ =
    GirthCycles.Bounded.tours E ⋯
~~~

### `GirthCycles.Bounded.weighted_linear`

~~~text
GirthCycles.Bounded.weighted_linear {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 11 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.Bounded.weightedCount E q h ≤ GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.linear_cycle`

~~~text
GirthCycles.Bounded.linear_cycle {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} {side : V → Bool}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 11 ≤ q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2))
  (cap : GirthCycles.Bounded.OppositeCap E q h ∨ GirthCycles.Bounded.MeanCap E q h) :
  GirthCycles.Bounded.tourMass E h ≤ GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * (q - 1) ^ 2 ∧
    GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * (q - 1) ^ 2 ≤ GirthCycles.Bounded.target q h ∧
      (GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.target q h ↔ GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.edges_opposite`

~~~text
GirthCycles.Bounded.edges_opposite {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cap : GirthCycles.Bounded.EdgeCap E q) : GirthCycles.Bounded.OppositeCap E q h
~~~

### `GirthCycles.Bounded.tax_surplus`

~~~text
GirthCycles.Bounded.tax_surplus {q u v : ℝ} (hq : 11 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : 25 < u * v) :
  (u + 1) * (v + 1) * (4 * q) ≤ (u * v - 1) * (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.tax_path`

~~~text
GirthCycles.Bounded.tax_path {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u)
  (hg : GirthCycles.HighGirth E h) (hq : 11 ≤ q) (ho : Odd h) {a : GirthCycles.Bounded.Code V}
  (ha : a ∈ GirthCycles.Bounded.paths E (h + 2)) :
  GirthCycles.Bounded.tax q √(GirthCycles.Bounded.prodDeg E a.1) * ↑(GirthCycles.Bounded.options E h a).card ≤
    (q - 1) ^ 2 + if GirthCycles.Bounded.risky E h a then 4 * q else 0
~~~

### `GirthCycles.Bounded.tax_tangent`

~~~text
GirthCycles.Bounded.tax_tangent {q a : ℝ} (hq : 11 ≤ q) (ha : 1 ≤ a) :
  q - 1 + 2 * (q - a) ≤ (q - 1) * GirthCycles.Bounded.tax q a
~~~

### `GirthCycles.Bounded.tax_reciprocal`

~~~text
GirthCycles.Bounded.tax_reciprocal {q a b : ℝ} (hq : 11 ≤ q) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hp : a * b ≤ q ^ 2) :
  2 ≤ GirthCycles.Bounded.tax q a + GirthCycles.Bounded.tax q b
~~~

### `GirthCycles.Bounded.opposite_weight`

~~~text
GirthCycles.Bounded.opposite_weight {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (hq : 11 ≤ q) (cap : GirthCycles.Bounded.OppositeCap E q h) :
  GirthCycles.Bounded.tourMass E h ≤ GirthCycles.Bounded.weightedCount E q h
~~~

### `GirthCycles.Bounded.mean_weight`

~~~text
GirthCycles.Bounded.mean_weight {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (hq : 11 ≤ q) (cap : GirthCycles.Bounded.MeanCap E q h) :
  GirthCycles.Bounded.tourMass E h ≤ GirthCycles.Bounded.weightedCount E q h
~~~

### `GirthCycles.Bounded.heavy_bound`

~~~text
GirthCycles.Bounded.heavy_bound {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h) :
  ↑(Finset.filter (GirthCycles.Bounded.heavy E h) (GirthCycles.Bounded.paths E (h + 2))).card ≤
    (GirthCycles.Bounded.edgeMass E * q ^ (h + 1) - GirthCycles.Bounded.mass E (h + 2)) * 8
~~~

### `GirthCycles.Bounded.swap_member`

~~~text
GirthCycles.Bounded.swap_member {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} (sy : ∀ {u v : V}, E u v → E v u)
  (hg : GirthCycles.HighGirth E h) (ho : Odd h) (a : GirthCycles.Bounded.Code V)
  (ha : a ∈ GirthCycles.Bounded.matched E h) : Prod.swap a ∈ GirthCycles.Bounded.matched E h
~~~

### `GirthCycles.Bounded.swap_defect`

~~~text
GirthCycles.Bounded.swap_defect {V : Type} [Fintype V] {E : V → V → Prop} {h : ℕ} {side : V → Bool} {A : Finset V}
  {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (p : GirthCycles.Bounded.Code V → ℝ) (hn : ∀ a ∈ GirthCycles.Bounded.paths E (h + 2), 0 ≤ p a)
  (ht : ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a = 1) {c : ℝ} (hc : 0 < c)
  (hm : GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * c ≤ 1) :
  ∑ a ∈ GirthCycles.Bounded.matched E h, (√(p a) - √(p (Prod.swap a))) ^ 2 +
      ∑ a ∈ GirthCycles.Bounded.paths E (h + 2) with GirthCycles.Bounded.heavy E h a, p a ≤
    16 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a * (Real.log (p a) - Real.log c)
~~~

### `GirthCycles.Bounded.law_exchange`

~~~text
GirthCycles.Bounded.law_exchange {V Y : Type} [Fintype V] [Fintype Y] {E : V → V → Prop} {h : ℕ} {side : V → Bool}
  {A : Finset V} {q : ℝ} (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v)
  (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x)
  (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q) (hv : ↑(Fintype.card V) ≤ 2 * GirthCycles.Bounded.n q h)
  (p : GirthCycles.Bounded.Code V → ℝ) (hn : ∀ a ∈ GirthCycles.Bounded.paths E (h + 2), 0 ≤ p a)
  (ht : ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a = 1) {c : ℝ} (hc : 0 < c)
  (hm : GirthCycles.Bounded.edgeMass E * q ^ (h + 1) * c ≤ 1) (F G : GirthCycles.Bounded.Code V → Y)
  (agree : ∀ a ∈ GirthCycles.Bounded.matched E h, G a = F (Prod.swap a)) :
  GirthCycles.H2 (GirthCycles.Bounded.distribution E h p G) (GirthCycles.Bounded.distribution E h p F) ≤
    32 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2), p a * (Real.log (p a) - Real.log c) +
      2 * ∑ a ∈ GirthCycles.Bounded.paths E (h + 2) with GirthCycles.Bounded.deg E a.1.1 = 2, p a
~~~

### `GirthCycles.Bounded.overlap_global`

~~~text
GirthCycles.Bounded.overlap_global {W : Type} [Fintype W] (k v p : W → ℝ) {q : ℝ} (hk : ∀ (w : W), 0 ≤ k w)
  (hv : GirthCycles.Prob v) (hp : ∀ (w : W), 0 ≤ p w) (hq : 0 < q) (hbudget : ∑ w, k w ≤ q) :
  (∑ w, k w * p w - GirthCycles.H2 v fun w => k w * p w) ≤ q * ∑ w, v w * p w
~~~

### `GirthCycles.Bounded.small_degree`

~~~text
GirthCycles.Bounded.small_degree {α u v : ℝ} (ha : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 4 * v ≤ u) :
  α ≤ 8 * (√α - √v) ^ 2 + 2 * (√α - √u) ^ 2
~~~

### `GirthCycles.Bounded.Sample.avoid`

~~~text
GirthCycles.Bounded.Sample.avoid {Ω X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (s : GirthCycles.Bounded.Sample Ω)
  (f : Ω → X) (g : Ω → Y) (W : Ω → Z) (bad : Z → Option Y) (π : Z → X) (he : ∀ (i : Ω), π (W i) = f i)
  (havo : ∀ i ∈ s.S, bad (W i) ≠ some (g i)) :
  have B := s.av fun i => GirthCycles.Bounded.ofOption (s.cond f g (f i)) (bad (W i));
  B < 1 ∧
    s.info (GirthCycles.Bounded.duo W g) ≤
      s.info W + (s.info (GirthCycles.Bounded.duo f g) - s.info f) + Real.log (1 - B)
~~~

### `GirthCycles.Bounded.Sample.submod`

~~~text
GirthCycles.Bounded.Sample.submod {Ω X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (s : GirthCycles.Bounded.Sample Ω) {f : Ω → X} {g : Ω → Y} {w : Ω → Z} (h : s.det f w) :
  s.info (GirthCycles.Bounded.duo f g) ≤ s.info f + s.info (GirthCycles.Bounded.duo w g) - s.info w
~~~

### `GirthCycles.Bounded.Sample.overlap`

~~~text
GirthCycles.Bounded.Sample.overlap {Ω X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  (s : GirthCycles.Bounded.Sample Ω) {f : Ω → X} {g : Ω → Y} {w : Ω → Z} (h : s.det f w) (h' : s.det g w) :
  s.info (GirthCycles.Bounded.duo f g) ≤ s.info f + s.info g - s.info w
~~~

### `GirthCycles.Bounded.entropy_close`

~~~text
GirthCycles.Bounded.entropy_close {a b T S q logNumber logTarget : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hT : 3 / 4 * (a + b) ≤ T) (hS : 1 - 315 * T ≤ q * S) (hstrict : S < 1)
  (hnum : logNumber ≤ logTarget - T + 2 * (Real.log (1 - S) - Real.log (1 - 1 / q))) (hq : 2000 ≤ q) :
  logNumber ≤ logTarget - b / 2
~~~

### `GirthCycles.Bounded.conjecture_five`

~~~text
GirthCycles.Bounded.conjecture_five {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop} {side : V → Bool} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (hh : h = 3 ∨ h = 5) (hq : 2000 ≤ q)
  (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h) (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.Bounded.tourMass E h ≤ GirthCycles.Bounded.target q h * √(GirthCycles.Bounded.ratio E q h) ∧
    √(GirthCycles.Bounded.ratio E q h) ≤ 1 ∧
      (GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.target q h ↔ GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.unrestricted`

~~~text
GirthCycles.Bounded.unrestricted {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop} {side : V → Bool} {q : ℝ}
  (sy : ∀ {u v : V}, E u v → E v u) (cross : ∀ {u v : V}, E u v → side u ≠ side v) (ho : Odd h) (hh : 3 ≤ h)
  (hq : 737 + 322 * ↑h ≤ q) (hv : ↑(Fintype.card V) = 2 * GirthCycles.Bounded.n q h)
  (g : GirthCycles.Bounded.GirthAtLeast E (2 * h + 2)) :
  GirthCycles.Bounded.tourMass E h ≤ GirthCycles.Bounded.target q h * √(GirthCycles.Bounded.ratio E q h) ∧
    √(GirthCycles.Bounded.ratio E q h) ≤ 1 ∧
      (GirthCycles.Bounded.tourMass E h = GirthCycles.Bounded.target q h ↔ GirthCycles.Bounded.Polygon E (h + 1) q)
~~~

### `GirthCycles.Bounded.Process.coefficients`

~~~text
GirthCycles.Bounded.Process.coefficients {q k a b D u T : ℝ} (hk : 3 ≤ k) (hq : 737 + 322 * k ≤ q) (ha : 0 ≤ a)
  (hb : 0 ≤ b) (hT : T = D - 2 * u) (hD : (2 + 4 / (k - 1)) * a - 5 / 4 * b ≤ D) (hu : u ≤ (q + 1) / q * (a - b)) :
  3 / k * a + 3 / 4 * b ≤ T ∧ D ≤ T + 9 / 4 * a
~~~

### `GirthCycles.Bounded.Process.general_close`

~~~text
GirthCycles.Bounded.Process.general_close {a b D T S q k logNumber logTarget : ℝ} (hk : 3 ≤ k) (hq : 737 + 322 * k ≤ q)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 3 / k * a + 3 / 4 * b ≤ T) (hD : D ≤ T + 9 / 4 * a)
  (hS : 1 - 64 * D - 44 * b - 17 * a ≤ q * S) (hstrict : S < 1)
  (hnum : logNumber ≤ logTarget - T + 2 * (Real.log (1 - S) - Real.log (1 - 1 / q))) : logNumber ≤ logTarget - b / 2
~~~

### `GirthCycles.Bounded.Process.ref_total`

~~~text
GirthCycles.Bounded.Process.ref_total {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop} {A : Finset V}
  (s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) :
  ∑ t, GirthCycles.Bounded.Process.refTriple s E t = ↑A.card / GirthCycles.Bounded.Process.vol V
~~~

### `GirthCycles.Bounded.Process.wt_sum`

~~~text
GirthCycles.Bounded.Process.wt_sum {V : Type} [Fintype V] {E : V → V → Prop} {A : Finset V}
  (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A) (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) :
  ∑ t, GirthCycles.Bounded.Process.wt E t =
    (GirthCycles.Bounded.edgeMass E - ↑A.card) / GirthCycles.Bounded.Process.vol V
~~~

### `GirthCycles.Bounded.Process.Model.short_budget`

~~~text
GirthCycles.Bounded.Process.Model.short_budget {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool}
  (m : GirthCycles.Bounded.Process.Model s E) (cross : ∀ {x y : V}, E x y → side x ≠ side y) (j : ℕ) :
  GirthCycles.Bounded.Process.Rall s E j ≤ 1
~~~

### `GirthCycles.Bounded.Process.Model.short_log`

~~~text
GirthCycles.Bounded.Process.Model.short_log {V : Type} [Fintype V] {h j : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h) (hj : 0 < j) (hjh : j ≤ h) :
  0 < GirthCycles.Bounded.Process.R s E j ∧
    s.info (GirthCycles.Bounded.Process.arc j) ≤
      Real.log (GirthCycles.Bounded.Process.R s E j) - Real.log 2 + 2 * s.info GirthCycles.Bounded.Process.vertex
~~~

### `GirthCycles.Bounded.Process.Model.short_linear`

~~~text
GirthCycles.Bounded.Process.Model.short_linear {V : Type} [Fintype V] {h j : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (hj : 0 < j) (hjh : j ≤ h) (hq : 0 < q) :
  (q + 1) * q ^ (j - 1) *
      (1 + 2 * GirthCycles.Bounded.Process.a s + s.info (GirthCycles.Bounded.Process.arc j) -
        Real.log (GirthCycles.Bounded.Process.vol V * (q + 1) * q ^ (j - 1))) ≤
    GirthCycles.Bounded.Process.vol V / 2 * GirthCycles.Bounded.Process.R s E j
~~~

### `GirthCycles.Bounded.Process.Model.gap_slope`

~~~text
GirthCycles.Bounded.Process.Model.gap_slope {V : Type} [Fintype V] {h i : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (ho : Odd i) (hi : i ≤ h) (hq : 0 < q) :
  (↑i + 1) * GirthCycles.Bounded.Process.gap s q i ≤
    2 * GirthCycles.Bounded.Process.b s q + (↑i - 1) * GirthCycles.Bounded.Process.gap s q (i + 2)
~~~

### `GirthCycles.Bounded.Process.Model.penultimate`

~~~text
GirthCycles.Bounded.Process.Model.penultimate {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h)
  (hb : 0 ≤ GirthCycles.Bounded.Process.b s q) :
  2 * GirthCycles.Bounded.Process.a s ≤ GirthCycles.Bounded.Process.gap s q h + GirthCycles.Bounded.Process.b s q / 8
~~~

### `GirthCycles.Bounded.Process.Model.arbitrary_gap`

~~~text
GirthCycles.Bounded.Process.Model.arbitrary_gap {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h)
  (hb : 0 ≤ GirthCycles.Bounded.Process.b s q) :
  (2 + 4 / (↑h - 1)) * GirthCycles.Bounded.Process.a s - 5 / 4 * GirthCycles.Bounded.Process.b s q ≤
    GirthCycles.Bounded.Process.D s q
~~~

### `GirthCycles.Bounded.Process.Model.delta_bound`

~~~text
GirthCycles.Bounded.Process.Model.delta_bound {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hq : 0 < q) :
  GirthCycles.Bounded.Process.delta s q ≤
    (q + 1) / q * (GirthCycles.Bounded.Process.a s - GirthCycles.Bounded.Process.b s q)
~~~

### `GirthCycles.Bounded.Process.Model.key_bounds`

~~~text
GirthCycles.Bounded.Process.Model.key_bounds {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hh : h = 3 ∨ h = 5) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h)
  (hb : 0 ≤ GirthCycles.Bounded.Process.b s q) :
  3 / 4 * (GirthCycles.Bounded.Process.a s + GirthCycles.Bounded.Process.b s q) ≤ GirthCycles.Bounded.Process.T s q ∧
    GirthCycles.Bounded.Process.D s q ≤ 4 * GirthCycles.Bounded.Process.T s q
~~~

### `GirthCycles.Bounded.Process.Model.H_edge`

~~~text
GirthCycles.Bounded.Process.Model.H_edge {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 0 < q)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.H2 (s.law GirthCycles.Bounded.Process.edge) (GirthCycles.Bounded.Process.uniformEdge E q) ≤
    GirthCycles.Bounded.Process.b s q
~~~

### `GirthCycles.Bounded.Process.Model.H_K`

~~~text
GirthCycles.Bounded.Process.Model.H_K {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 0 < q)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.H2 (s.law GirthCycles.Bounded.Process.edge) (GirthCycles.Bounded.Process.K E) ≤
    6 * GirthCycles.Bounded.Process.b s q + 4 * GirthCycles.Bounded.Process.a s
~~~

### `GirthCycles.Bounded.Process.Model.low_bound`

~~~text
GirthCycles.Bounded.Process.Model.low_bound {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ}
  (m : GirthCycles.Bounded.Process.Model s E) (hq : 8 ≤ q)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.Bounded.Process.low s E ≤ 8 * GirthCycles.Bounded.Process.b s q + 2 * GirthCycles.Bounded.Process.a s
~~~

### `GirthCycles.Bounded.Process.Model.exchange`

~~~text
GirthCycles.Bounded.Process.Model.exchange {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  GirthCycles.H2 (GirthCycles.Bounded.Process.nu s E) (GirthCycles.Bounded.Process.mu s) ≤
    32 * GirthCycles.Bounded.Process.D s q + 2 * GirthCycles.Bounded.Process.low s E
~~~

### `GirthCycles.Bounded.Process.Model.completion`

~~~text
GirthCycles.Bounded.Process.Model.completion {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} (m : GirthCycles.Bounded.Process.Model s E)
  (sy : ∀ {x y : V}, E x y → E y x) (hg : GirthCycles.HighGirth E h) (q : ℝ) :
  GirthCycles.Bounded.Process.S s E < 1 ∧
    Real.log s.N ≤
      s.info (GirthCycles.Bounded.Process.arc (h + 2)) + 2 * (GirthCycles.Bounded.Process.delta s q + Real.log q) +
        2 * Real.log (1 - GirthCycles.Bounded.Process.S s E)
~~~

### `GirthCycles.Bounded.Process.Model.global_overlap`

~~~text
GirthCycles.Bounded.Process.Model.global_overlap {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {q : ℝ} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (hq : 0 < q)
  (hm : GirthCycles.Bounded.edgeMass E ≤ ↑A.card * (q + 1)) :
  1 - GirthCycles.Bounded.Process.a s -
      GirthCycles.H2 (GirthCycles.Bounded.Process.nu s E) (GirthCycles.Bounded.Process.refTriple s E) ≤
    q * GirthCycles.Bounded.Process.S s E
~~~

### `GirthCycles.Bounded.Process.Model.cost`

~~~text
GirthCycles.Bounded.Process.Model.cost {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h) (hq : 8 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V ≤ 2 * GirthCycles.Bounded.n q h)
  (hm : GirthCycles.Bounded.edgeMass E ≤ GirthCycles.Bounded.Process.vol V * (q + 1)) :
  1 - 64 * GirthCycles.Bounded.Process.D s q - 44 * GirthCycles.Bounded.Process.b s q -
      17 * GirthCycles.Bounded.Process.a s ≤
    q * GirthCycles.Bounded.Process.S s E
~~~

### `GirthCycles.Bounded.Process.Model.entropy`

~~~text
GirthCycles.Bounded.Process.Model.entropy {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : h = 3 ∨ h = 5) (hq : 2000 ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h) :
  Real.log s.N ≤ Real.log (GirthCycles.Bounded.target q h) - GirthCycles.Bounded.Process.b s q / 2
~~~

### `GirthCycles.Bounded.Process.Model.all_entropy`

~~~text
GirthCycles.Bounded.Process.Model.all_entropy {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h)} {side : V → Bool} {q : ℝ} {A : Finset V}
  (m : GirthCycles.Bounded.Process.Model s E) (sy : ∀ {x y : V}, E x y → E y x)
  (cross : ∀ {x y : V}, E x y → side x ≠ side y) (hg : GirthCycles.HighGirth E h) (hs : ∀ ⦃u v : V⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ GirthCycles.Bounded.deg E x) (ho : Odd h) (hh : 3 ≤ h) (hq : 737 + 322 * ↑h ≤ q)
  (hv : GirthCycles.Bounded.Process.vol V = 2 * GirthCycles.Bounded.n q h) :
  Real.log s.N ≤ Real.log (GirthCycles.Bounded.target q h) - GirthCycles.Bounded.Process.b s q / 2
~~~

### `GirthCycles.H2_triangle`

~~~text
GirthCycles.H2_triangle {α : Type} [Fintype α] (p r s : α → ℝ) :
  GirthCycles.H2 p s ≤ 2 * (GirthCycles.H2 p r + GirthCycles.H2 r s)
~~~

### `GirthCycles.H2_le_KL`

~~~text
GirthCycles.H2_le_KL {α : Type} [Fintype α] {p r : α → ℝ} (hp : GirthCycles.Prob p) (hr : ∀ (i : α), 0 ≤ r i)
  (hm : ∑ i, r i ≤ 1) (hc : GirthCycles.Covers p r) : GirthCycles.H2 p r ≤ GirthCycles.KL p r
~~~

### `GirthCycles.H2_joint_le`

~~~text
GirthCycles.H2_joint_le {α β : Type} [Fintype α] [Fintype β] (p r : α → ℝ) {K : α → β → ℝ}
  (hk : ∀ (i : α) (j : β), 0 ≤ K i j) {d : ℝ} (hd : ∀ (i : α), ∑ j, K i j ≤ d) :
  GirthCycles.H2 (GirthCycles.joint p K) (GirthCycles.joint r K) ≤ GirthCycles.H2 p r * d
~~~

### `GirthCycles.H2_push`

~~~text
GirthCycles.H2_push {α β : Type} [Fintype α] [Fintype β] (f : α → β) {p r : α → ℝ} (hp : ∀ (i : α), 0 ≤ p i)
  (hr : ∀ (i : α), 0 ≤ r i) : GirthCycles.H2 (GirthCycles.push f p) (GirthCycles.push f r) ≤ GirthCycles.H2 p r
~~~

### `GirthCycles.HighGirth.bridge`

~~~text
GirthCycles.HighGirth.bridge {V : Type} {E : V → V → Prop} {x y z w r s : V} {h : ℕ} (hg : GirthCycles.HighGirth E h)
  (sym : ∀ {u v : V}, E u v → E v u) (ho : Odd h) (p : GirthCycles.Run E h x z w y) :
  GirthCycles.Run E (h + 2) x r s y ↔ E x r ∧ E s y ∧ r ≠ z ∧ s ≠ w ∧ GirthCycles.Short E h r s
~~~

### `Six.not_conjecture_six`

~~~text
Six.not_conjecture_six : ¬Six.ConjectureSix
~~~

### `Six.not_arbitrary_reference_bound`

~~~text
Six.not_arbitrary_reference_bound : ¬Six.ArbitraryReferenceBound
~~~

### `Six.no_common_extremal_value`

~~~text
Six.no_common_extremal_value (j M : ℕ) : ¬Six.ExactMaximum 3 14 (9 ^ 3 ^ j) M
~~~

### `Six.unbounded_separation`

~~~text
Six.unbounded_separation : Six.UnboundedSeparation
~~~

### `Six.explicit_counterexample`

~~~text
Six.explicit_counterexample (j : ℕ) :
  ∃ K x x_1,
    CharP K 3 ∧
      Fintype.card K = 9 ^ 3 ^ j ∧
        Six.Plane (Six.edge fun m x_2 => m * x_2) Six.side (9 ^ 3 ^ j) ∧
          Six.Plane (Six.edge Six.twist) Six.side (9 ^ 3 ^ j) ∧
            Six.cycleCount (Six.edge fun m x_2 => m * x_2) 14 < Six.cycleCount (Six.edge Six.twist) 14
~~~

### `Six.separation_at_order`

~~~text
Six.separation_at_order (j : ℕ) : Six.Separated (9 ^ 3 ^ j)
~~~

### `Six.no_order_formula`

~~~text
Six.no_order_formula :
  ¬∃ f B,
      ∀ (X : Type) [inst : Fintype X] (E : X → X → Prop) (c : X → Bool) (q : ℕ),
        B ≤ q → Six.Plane E c q → Six.cycleCount E 14 = f q
~~~

### `Six.more_cycles_iff`

~~~text
Six.more_cycles_iff {X Y : Type} [Fintype X] [Fintype Y] {E : X → X → Prop} {F : Y → Y → Prop} {c : X → Bool}
  {z : Y → Bool} {q : ℕ} (p : Six.Plane E c q) (r : Six.Plane F z q) :
  Six.cycleCount E 14 < Six.cycleCount F 14 ↔ Six.fanoCount E c < Six.fanoCount F z
~~~

### `Six.equal_cycles_iff`

~~~text
Six.equal_cycles_iff {X Y : Type} [Fintype X] [Fintype Y] {E : X → X → Prop} {F : Y → Y → Prop} {c : X → Bool}
  {z : Y → Bool} {q : ℕ} (p : Six.Plane E c q) (r : Six.Plane F z q) :
  Six.cycleCount E 14 = Six.cycleCount F 14 ↔ Six.fanoCount E c = Six.fanoCount F z
~~~

### `Six.length28_formula`

~~~text
Six.length28_formula :
  ∃ A k,
    0 < k ∧
      ∀ {X : Type} [inst : Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
        Six.Plane E c q → ↑(Six.cycleCount E 14) * 56 = Polynomial.eval (↑q) A + ↑k * ↑(Six.fanoCount E c)
~~~

### `Six.short_polynomial`

~~~text
Six.short_polynomial {t : ℕ} (lo : 3 ≤ t) (hi : t ≤ 13) :
  ∃ A,
    ∀ {X : Type} [inst : Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
      Six.Plane E c q → ↑(Six.cycleCount E t) * (4 * ↑t) = Polynomial.eval (↑q) A
~~~

### `Six.cycle_formula`

~~~text
Six.cycle_formula {t : ℕ} (lo : 3 ≤ t) (hi : t ≤ 14) :
  ∃ A k,
    (t < 14 → k = 0) ∧
      (t = 14 → 0 < k) ∧
        ∀ {X : Type} [inst : Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
          Six.Plane E c q → ↑(Six.cycleCount E t) * (4 * ↑t) = Polynomial.eval (↑q) A + ↑k * ↑(Six.fanoCount E c)
~~~

### `Six.compare_twist`

~~~text
Six.compare_twist {K : Type} [Field K] [Fintype K] [CharP K 3] {a : K → K → K} (g : Six.Good a)
  (h : Six.Fano (Six.inc a)) :
  Six.Plane (Six.edge fun m x => m * x) Six.side (Fintype.card K) ∧
    Six.cycleCount (Six.edge fun m x => m * x) 14 < Six.cycleCount (Six.edge a) 14
~~~

### `Six.tour_conversion`

~~~text
Six.tour_conversion {X : Type} [Fintype X] {E : X → X → Prop} {t : ℕ} (sy : ∀ {x y : X}, E x y → E y x) (ht : 3 ≤ t) :
  (GirthCycles.Bounded.tours E ⋯).card = Six.cycleCount E t * (4 * t)
~~~

### `Six.Plane.isPolygon`

~~~text
Six.Plane.isPolygon {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q)
  (hq : 2 ≤ q) : Six.IsPolygon 3 q E c
~~~

### `Six.Plane.eligible`

~~~text
Six.Plane.eligible {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q) :
  Six.Eligible 3 q E c
~~~

### `Six.Plane.girthSix`

~~~text
Six.Plane.girthSix {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q) :
  GirthCycles.Bounded.GirthAtLeast E 6
~~~

### `Six.Plane.exactSix`

~~~text
Six.Plane.exactSix {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q) (hq : 2 ≤ q) :
  GirthCycles.Bounded.ExactGirth E 6
~~~

### `Six.Plane.diameterThree`

~~~text
Six.Plane.diameterThree {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q)
  (hq : 2 ≤ q) : GirthCycles.Bounded.Diameter E 3
~~~

### `Six.Plane.polygon`

~~~text
Six.Plane.polygon {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q) (hq : 2 ≤ q) :
  GirthCycles.Bounded.Polygon E 3 ↑q
~~~

### `Six.Plane.partialPlane`

~~~text
Six.Plane.partialPlane {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (p : Six.Plane E c q)
  (hq : 2 ≤ q) : GirthCycles.Bounded.PartialPlane E c
~~~

### `Six.Separated.no_common`

~~~text
Six.Separated.no_common {q : ℕ} (s : Six.Separated q) :
  ¬∃ M,
      ∀ (X : Type) [inst : Fintype X] (E : X → X → Prop) (c : X → Bool),
        Six.Eligible 3 q E c → Six.IsPolygon 3 q E c → Six.cycleCount E 14 = M
~~~

### `Six.Separated.no_reference`

~~~text
Six.Separated.no_reference {q : ℕ} (s : Six.Separated q) : ¬Six.HasReference 3 14 q
~~~

### `Six.UnboundedSeparation.refute`

~~~text
Six.UnboundedSeparation.refute (h : Six.UnboundedSeparation) : ¬Six.ConjectureSix
~~~

### `Six.UnboundedSeparation.refute_any`

~~~text
Six.UnboundedSeparation.refute_any (h : Six.UnboundedSeparation) : ¬Six.ArbitraryReferenceBound
~~~

### `Six.ring_copies`

~~~text
Six.ring_copies {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q n : ℕ} (p : Six.Plane E c q) (o : X)
  (hn : 0 < n) :
  (GirthCycles.Bounded.tours E hn).card =
    (Six.copies Finset.univ Six.ringRel (Six.ringSide false) E c o).card +
      (Six.copies Finset.univ Six.ringRel (Six.ringSide true) E c o).card
~~~

### `Six.ring_pattern`

~~~text
Six.ring_pattern {n : ℕ} (h : Even n) (b : Bool) : Six.Pattern Finset.univ Six.ringRel (Six.ringSide b)
~~~

### `Six.ring_degree`

~~~text
Six.ring_degree {n : ℕ} (i : Fin n) : (Six.adj Finset.univ Six.ringRel i).card ≤ 2
~~~

### `Six.ring_coefficient`

~~~text
Six.ring_coefficient {n : ℕ} (he : Even n) (hn : n ≤ 28) (b : Bool) :
  ∃ k, Six.Coefficient Finset.univ Six.ringRel (Six.ringSide b) (fun x => 1) k
~~~

### `Six.pattern_coefficient`

~~~text
Six.pattern_coefficient {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {R : I → I → Prop} {d : I → Bool}
  {w : I → ℕ} (pat : Six.Pattern s R d) (hw : Six.Budget s R w) (hs : ∑ i ∈ s, w i ≤ 28) :
  ∃ k, Six.Coefficient s R d w k
~~~

### `Six.Formula.step`

~~~text
Six.Formula.step {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool}
  (pat : Six.Pattern (insert a s) R d) (ha : a ∉ s) (small : (Six.adj s R a).card ≤ 2) (del : Six.Formula s R d 0)
  (u : I → ℕ) (children : ∀ b ∈ Six.mates s d a, Six.Formula s (Six.merge R a b) d (u b)) :
  Six.Formula (insert a s) R d (∑ b ∈ Six.mates s d a, u b)
~~~

### `Six.core_coefficient`

~~~text
Six.core_coefficient {I : Type} [Fintype I] [DecidableEq I] {s : Finset I} {R : I → I → Prop} {d : I → Bool} {w : I → ℕ}
  (pat : Six.Pattern s R d) (hw : Six.Budget s R w) (h : Six.Core R s) (hs : ∑ i ∈ s, w i ≤ 28) :
  ∃ k, Six.Coefficient s R d w k
~~~

### `Six.empty_count`

~~~text
Six.empty_count {I X : Type} [Fintype I] [DecidableEq I] {R : I → I → Prop} {d : I → Bool} [Fintype X]
  (E : X → X → Prop) (c : X → Bool) (o : X) : (Six.copies ∅ R d E c o).card = 1
~~~

### `Six.Rich.child`

~~~text
Six.Rich.child {I X : Type} [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool} {E : X → X → Prop}
  {c : X → Bool} (r : Six.Pattern (insert a s) R d) (small : (Six.adj s R a).card ≤ 2)
  (h : Six.Rich (insert a s) R d E c) : ∃ b ∈ Six.mates s d a, Six.Rich s (Six.merge R a b) d E c
~~~

### `Six.Budget.fold`

~~~text
Six.Budget.fold {I : Type} [DecidableEq I] {s : Finset I} {a b : I} {R : I → I → Prop} {d : I → Bool} {w : I → ℕ}
  (h : Six.Budget (insert a s) R w) (ha : a ∉ s) (pat : Six.Pattern (insert a s) R d) (hd : d b = d a) :
  Six.Budget s (Six.merge R a b) (Six.addAt w a b)
~~~

### `Six.Budget.core`

~~~text
Six.Budget.core {I : Type} {s : Finset I} {R : I → I → Prop} {w : I → ℕ} (hw : Six.Budget s R w)
  (hl : ∀ i ∈ s, 3 ≤ (Six.adj s R i).card) : 2 * s.card ≤ ∑ i ∈ s, w i
~~~

### `Six.sum_addAt`

~~~text
Six.sum_addAt {I : Type} [DecidableEq I] {s : Finset I} {a b : I} (w : I → ℕ) (ha : a ∉ s) (hb : b ∈ s) :
  ∑ i ∈ s, Six.addAt w a b i = ∑ i ∈ insert a s, w i
~~~

### `Six.extension_identity`

~~~text
Six.extension_identity {I X : Type} [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool}
  {E : X → X → Prop} {c : X → Bool} {q : ℕ} [Fintype X] [Fintype I] (p : Six.Plane E c q)
  (r : Six.Pattern (insert a s) R d) (ha : a ∉ s) (small : (Six.adj s R a).card ≤ 2) (o : X) :
  (Six.copies (insert a s) R d E c o).card + ∑ b ∈ Six.mates s d a, (Six.copies s (Six.merge R a b) d E c o).card =
    (Six.copies s R d E c o).card * Six.supply q (Six.adj s R a).card
~~~

### `Six.supply_card`

~~~text
Six.supply_card {I X : Type} [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool} {f : I → X}
  {E : X → X → Prop} {c : X → Bool} {o : X} {q : ℕ} [Fintype X] (p : Six.Plane E c q) (r : Six.Pattern (insert a s) R d)
  (h : Six.Copy s R d E c o f) (small : (Six.adj s R a).card ≤ 2) :
  (Finset.filter (Six.ready s R d E c a f) Finset.univ).card = Six.supply q (Six.adj s R a).card
~~~

### `Six.split_choices`

~~~text
Six.split_choices {I X : Type} [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool} {f : I → X}
  {E : X → X → Prop} {c : X → Bool} {o : X} {q : ℕ} [Fintype X] (p : Six.Plane E c q) (r : Six.Pattern (insert a s) R d)
  (small : (Six.adj s R a).card ≤ 2) (h : Six.Copy s R d E c o f) :
  ((Six.free s R d E c a f).card + ∑ b ∈ Six.mates s d a, if Six.ready s R d E c a f (f b) then 1 else 0) =
    Six.supply q (Six.adj s R a).card
~~~

### `Six.extend_count`

~~~text
Six.extend_count {I X : Type} [DecidableEq I] {s : Finset I} {a : I} {R : I → I → Prop} {d : I → Bool}
  {E : X → X → Prop} {c : X → Bool} {q : ℕ} [Fintype X] [Fintype I] (p : Six.Plane E c q)
  (r : Six.Pattern (insert a s) R d) (ha : a ∉ s) (o : X) :
  (Six.copies (insert a s) R d E c o).card = ∑ f ∈ Six.copies s R d E c o, (Six.free s R d E c a f).card
~~~

### `Six.copy_merge_iff`

~~~text
Six.copy_merge_iff {I X : Type} [DecidableEq I] {s : Finset I} {a b : I} {R : I → I → Prop} {d : I → Bool} {f : I → X}
  {E : X → X → Prop} {c : X → Bool} {o : X} {q : ℕ} [Fintype X] (p : Six.Plane E c q) (r : Six.Pattern (insert a s) R d)
  (hb : b ∈ s) (hd : d b = d a) :
  Six.Copy s (Six.merge R a b) d E c o f ↔ Six.Copy s R d E c o f ∧ Six.ready s R d E c a f (f b)
~~~

### `Six.model_of_core`

~~~text
Six.model_of_core {I : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool} (pat : Six.Pattern s R d)
  (h : Six.Core R s) (hs : s.card ≤ 14) (ht : Six.SmallCore.Thin (Six.incidence s R d)) :
  s.card = 14 ∧ ∃ g, Six.Model s R d g
~~~

### `Six.Model.count`

~~~text
Six.Model.count {I X : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool} [Fintype I] [DecidableEq I] [Fintype X]
  {g : Six.Label → I} (m : Six.Model s R d g) (E : X → X → Prop) (c : X → Bool) (o : X) :
  (Six.copies s R d E c o).card = Six.fanoCount E c
~~~

### `Six.Plane.core_min`

~~~text
Six.Plane.core_min {X : Type} {E : X → X → Prop} {c : X → Bool} {q : ℕ} [Fintype X] (p : Six.Plane E c q) {T : Finset X}
  (h : Six.Core E T) : 14 ≤ T.card
~~~

### `Six.SmallCore.pencil`

~~~text
Six.SmallCore.pencil {α β : Type} {R : α → β → Prop} {P : Finset α} {L : Finset β} (hu : Six.SmallCore.Thin R)
  (hp : ∀ p ∈ P, 3 ≤ (Finset.filter (R p) L).card) (hl : ∀ l ∈ L, 3 ≤ {p ∈ P | R p l}.card) {o : α} (ho : o ∈ P) :
  7 ≤ P.card ∧ (P.card ≤ 7 → (Finset.filter (R o) L).card = 3 ∧ ∀ x ∈ P, x ≠ o → ∃ l ∈ L, R o l ∧ R x l)
~~~

### `Six.SmallCore.size`

~~~text
Six.SmallCore.size {α β : Type} {R : α → β → Prop} {P : Finset α} {L : Finset β} (hu : Six.SmallCore.Thin R)
  (hsize : P.card + L.card ≤ 14) (hne : P.Nonempty) (hp : ∀ p ∈ P, 3 ≤ (Finset.filter (R p) L).card)
  (hl : ∀ l ∈ L, 3 ≤ {p ∈ P | R p l}.card) : 14 ≤ P.card + L.card ∧ Six.SmallCore.Configuration R P L
~~~

### `Six.SmallCore.Configuration.pattern`

~~~text
Six.SmallCore.Configuration.pattern {α β : Type} {R : α → β → Prop} {P : Finset α} {L : Finset β}
  (d : Six.SmallCore.Configuration R P L) (hne : P.Nonempty) :
  ∃ p l, Function.Injective p ∧ Function.Injective l ∧ ∀ (i j : Fin 7), Six.block j i → R (p i) (l j)
~~~

### `Six.fanoCount_pos_iff`

~~~text
Six.fanoCount_pos_iff {F : Type} [Field F] [Fintype F] {a : F → F → F} :
  0 < Six.fanoCount (Six.edge a) Six.side ↔ Six.Fano (Six.inc a)
~~~

### `Six.fano_rich`

~~~text
Six.fano_rich {F : Type} [Field F] {a : F → F → F} (h : Six.Fano (Six.inc a)) :
  Six.Rich Finset.univ Six.ringRel (Six.ringSide false) (Six.edge a) Six.side
~~~

### `Six.Good.plane`

~~~text
Six.Good.plane {F : Type} [Field F] [Fintype F] {a : F → F → F} (ha : Six.Good a) :
  Six.Plane (Six.edge a) Six.side (Fintype.card F)
~~~

### `Six.no_fano_of_plane`

~~~text
Six.no_fano_of_plane {F : Type} [Field F] [Fintype F] {q : ℕ} (h₂ : 2 ≠ 0)
  (hp : Six.Plane (Six.edge fun m x => m * x) Six.side q) : ¬Six.Fano (Six.inc fun m x => m * x)
~~~

### `Six.no_classical_fano`

~~~text
Six.no_classical_fano {F : Type} [Field F] (h₂ : 2 ≠ 0)
  (hu :
    ∀ (x y : Six.Pt F) (l m : Six.Ln F),
      x ≠ y →
        Six.Coordinates.classicalInc x l →
          Six.Coordinates.classicalInc y l →
            Six.Coordinates.classicalInc x m → Six.Coordinates.classicalInc y m → l = m) :
  ¬Six.Fano (Six.inc fun m x => m * x)
~~~

### `Six.field_tower`

~~~text
Six.field_tower (t : ℕ) : ∃ F x x_1, CharP F 3 ∧ Fintype.card F = 9 ^ 3 ^ t ∧ ∃ i, i ^ 2 = -1
~~~

### `Six.tower_large`

~~~text
Six.tower_large (t : ℕ) : t < 9 ^ 3 ^ t
~~~

### `Six.tower_mod`

~~~text
Six.tower_mod (t : ℕ) : 9 ^ 3 ^ t % 16 = 9
~~~

### `Six.twist_good`

~~~text
Six.twist_good {F : Type} [Field F] [CharP F 3] : Six.Good Six.twist
~~~

### `Six.twist_nonsquare`

~~~text
Six.twist_nonsquare {F : Type} [Field F] [CharP F 3] [Fintype F] (hc : Fintype.card F % 16 = 9) (i : F)
  (hi : i ^ 2 = -1) : ¬IsSquare (1 + i)
~~~

### `Six.twist_fano`

~~~text
Six.twist_fano {F : Type} [Field F] [CharP F 3] [Fintype F] (hc : Fintype.card F % 16 = 9) (i : F) (hi : i ^ 2 = -1) :
  Six.Fano (Six.inc Six.twist)
~~~

### `Six.hall_order`

~~~text
Six.hall_order (t : ℕ) : ∃ F x x_1, CharP F 3 ∧ Fintype.card F = 9 ^ 3 ^ t ∧ ∃ a, Six.Good a ∧ Six.Fano (Six.inc a)
~~~

### `Six.hall_family`

~~~text
Six.hall_family (N : ℕ) : ∃ F x x_1, CharP F 3 ∧ N < Fintype.card F ∧ ∃ a, Six.Good a ∧ Six.Fano (Six.inc a)
~~~

## Definitions and structures

### `GirthCycles.Bounded.n`

~~~text
def GirthCycles.Bounded.n : ℝ → ℕ → ℝ :=
fun q j => ∑ i ∈ Finset.range (j + 1), q ^ i
~~~

### `GirthCycles.Bounded.target`

~~~text
def GirthCycles.Bounded.target : ℝ → ℕ → ℝ :=
fun q h => 2 * GirthCycles.Bounded.n q h * (q + 1) * q ^ (h + 1) * (q - 1) ^ 2
~~~

### `GirthCycles.Bounded.ratio`

~~~text
def GirthCycles.Bounded.ratio : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ → ℕ → ℝ :=
fun {V} [Fintype V] E q h => GirthCycles.Bounded.edgeMass E / (2 * GirthCycles.Bounded.n q h * (q + 1))
~~~

### `GirthCycles.Bounded.edgeCount`

~~~text
def GirthCycles.Bounded.edgeCount : {V : Type} → [Fintype V] → (V → V → Prop) → (V → Bool) → ℕ :=
fun {V} [Fintype V] E side => ∑ x, if side x = false then (GirthCycles.Bounded.nbr E x).card else 0
~~~

### `GirthCycles.Bounded.edgeMass`

~~~text
def GirthCycles.Bounded.edgeMass : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ :=
fun {V} [Fintype V] E => ∑ x, GirthCycles.Bounded.deg E x
~~~

### `GirthCycles.Bounded.deg`

~~~text
def GirthCycles.Bounded.deg : {V : Type} → [Fintype V] → (V → V → Prop) → V → ℝ :=
fun {V} [Fintype V] E x => ↑(GirthCycles.Bounded.nbr E x).card
~~~

### `GirthCycles.Bounded.nbr`

~~~text
def GirthCycles.Bounded.nbr : {V : Type} → [Fintype V] → (V → V → Prop) → V → Finset V :=
fun {V} [Fintype V] E x => Finset.filter (E x) Finset.univ
~~~

### `GirthCycles.Bounded.IsTour`

~~~text
structure GirthCycles.Bounded.IsTour {V : Type} {m : ℕ} (E : V → V → Prop) (hm : 0 < m) (f : Fin m → V) : Prop
number of parameters: 5
fields:
  GirthCycles.Bounded.IsTour.injective : Function.Injective f
  GirthCycles.Bounded.IsTour.adjacent : ∀ i < m,
      E (GirthCycles.Bounded.point hm f i) (GirthCycles.Bounded.point hm f (i + 1))
constructor:
  GirthCycles.Bounded.IsTour.mk {V : Type} {m : ℕ} {E : V → V → Prop} {hm : 0 < m} {f : Fin m → V}
    (injective : Function.Injective f)
    (adjacent : ∀ i < m, E (GirthCycles.Bounded.point hm f i) (GirthCycles.Bounded.point hm f (i + 1))) :
    GirthCycles.Bounded.IsTour E hm f
~~~

### `GirthCycles.Bounded.tours`

~~~text
def GirthCycles.Bounded.tours : {V : Type} → {m : ℕ} → [Fintype V] → (V → V → Prop) → 0 < m → Finset (Fin m → V) :=
fun {V} {m} [Fintype V] E hm => Finset.filter (GirthCycles.Bounded.IsTour E hm) Finset.univ
~~~

### `GirthCycles.Bounded.orbit`

~~~text
def GirthCycles.Bounded.orbit : {V : Type} →
  {h : ℕ} → GirthCycles.Bounded.Process.Root V h → Finset (GirthCycles.Bounded.Process.Root V h) :=
fun {V} {h} f =>
  Finset.image (fun z => GirthCycles.Bounded.Process.tr z f) Finset.univ ∪
    Finset.image (fun z => GirthCycles.Bounded.Process.flip z f) Finset.univ
~~~

### `GirthCycles.Bounded.cycles`

~~~text
def GirthCycles.Bounded.cycles : {V : Type} →
  [Fintype V] → (V → V → Prop) → (h : ℕ) → Finset (Finset (GirthCycles.Bounded.Process.Root V h)) :=
fun {V} [Fintype V] E h => Finset.image (fun f => GirthCycles.Bounded.orbit f) (GirthCycles.Bounded.tours E ⋯)
~~~

### `GirthCycles.Bounded.GirthAtLeast`

~~~text
def GirthCycles.Bounded.GirthAtLeast : {V : Type} → (V → V → Prop) → ℕ → Prop :=
fun {V} E g => ∀ (m : ℕ), 3 ≤ m → m < g → ∀ (hm : 0 < m) (f : Fin m → V), ¬GirthCycles.Bounded.IsTour E hm f
~~~

### `GirthCycles.Bounded.ExactGirth`

~~~text
def GirthCycles.Bounded.ExactGirth : {V : Type} → (V → V → Prop) → ℕ → Prop :=
fun {V} E g => GirthCycles.Bounded.GirthAtLeast E g ∧ ∃ (hg : 0 < g), ∃ f, GirthCycles.Bounded.IsTour E hg f
~~~

### `GirthCycles.Bounded.Within`

~~~text
def GirthCycles.Bounded.Within : {V : Type} → (V → V → Prop) → ℕ → V → V → Prop :=
fun {V} E k x y => ∃ j ≤ k, ∃ f, f 0 = x ∧ f j = y ∧ ∀ i < j, E (f i) (f (i + 1))
~~~

### `GirthCycles.Bounded.Diameter`

~~~text
def GirthCycles.Bounded.Diameter : {V : Type} → (V → V → Prop) → ℕ → Prop :=
fun {V} E k => (∀ (x y : V), GirthCycles.Bounded.Within E k x y) ∧ ∃ x y, ¬GirthCycles.Bounded.Within E (k - 1) x y
~~~

### `GirthCycles.Bounded.Polygon`

~~~text
def GirthCycles.Bounded.Polygon : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → ℝ → Prop :=
fun {V} [Fintype V] E k q =>
  (∀ (x : V), GirthCycles.Bounded.deg E x = q + 1) ∧
    GirthCycles.Bounded.Diameter E k ∧ GirthCycles.Bounded.ExactGirth E (2 * k)
~~~

### `GirthCycles.Bounded.tourMass`

~~~text
def GirthCycles.Bounded.tourMass : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → ℝ :=
fun {V} [Fintype V] E h => ↑(GirthCycles.Bounded.tours E ⋯).card
~~~

### `GirthCycles.Bounded.paths`

~~~text
def GirthCycles.Bounded.paths : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → Finset (GirthCycles.Bounded.Code V) :=
fun {V} [Fintype V] E j => {v | GirthCycles.Run E j v.1.1 v.2.1 v.2.2 v.1.2}
~~~

### `GirthCycles.Bounded.cover`

~~~text
def GirthCycles.Bounded.cover : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → Finset (V × V) :=
fun {V} [Fintype V] E j => {a | GirthCycles.Short E j a.1 a.2}
~~~

### `GirthCycles.Bounded.opposite`

~~~text
def GirthCycles.Bounded.opposite : {V : Type} → (V → Bool) → Finset V → Finset (V × V) :=
fun {V} side A => {p ∈ A ×ˢ A | side p.1 ≠ side p.2}
~~~

### `GirthCycles.Bounded.matched`

~~~text
def GirthCycles.Bounded.matched : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → Finset (GirthCycles.Bounded.Code V) :=
fun {V} [Fintype V] E h => {a ∈ GirthCycles.Bounded.paths E (h + 2) | a.1 ∈ GirthCycles.Bounded.cover E h}
~~~

### `GirthCycles.Bounded.prodDeg`

~~~text
def GirthCycles.Bounded.prodDeg : {V : Type} → [Fintype V] → (V → V → Prop) → V × V → ℝ :=
fun {V} [Fintype V] E p => (GirthCycles.Bounded.deg E p.1 - 1) * (GirthCycles.Bounded.deg E p.2 - 1)
~~~

### `GirthCycles.Bounded.heavy`

~~~text
def GirthCycles.Bounded.heavy : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → GirthCycles.Bounded.Code V → Prop :=
fun {V} [Fintype V] E h a => a.1 ∉ GirthCycles.Bounded.cover E h ∧ 2 ≤ GirthCycles.Bounded.prodDeg E a.1
~~~

### `GirthCycles.Bounded.tax`

~~~text
def GirthCycles.Bounded.tax : ℝ → ℝ → ℝ :=
fun q a => if 2 * a ≤ q + 1 then 4 else ((q - 1) / (a - 1)) ^ 2
~~~

### `GirthCycles.Bounded.cycleRate`

~~~text
def GirthCycles.Bounded.cycleRate : {V : Type} →
  [Fintype V] → {h : ℕ} → (V → V → Prop) → ℝ → (Fin (2 * (h + 2)) → V) → ℝ :=
fun {V} [Fintype V] {h} E q f =>
  GirthCycles.Bounded.tax q √(GirthCycles.Bounded.prodDeg E (GirthCycles.Bounded.code f).fst.1)
~~~

### `GirthCycles.Bounded.weightedCount`

~~~text
def GirthCycles.Bounded.weightedCount : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ → ℕ → ℝ :=
fun {V} [Fintype V] E q h => ∑ f ∈ GirthCycles.Bounded.tours E ⋯, GirthCycles.Bounded.cycleRate E q f
~~~

### `GirthCycles.Bounded.oppositeBranch`

~~~text
def GirthCycles.Bounded.oppositeBranch : {V : Type} →
  [Fintype V] → {h : ℕ} → (V → V → Prop) → (Fin (2 * (h + 2)) → V) → ℝ :=
fun {V} [Fintype V] {h} E f => √(GirthCycles.Bounded.prodDeg E (GirthCycles.Bounded.code f).fst.1)
~~~

### `GirthCycles.Bounded.EdgeCap`

~~~text
def GirthCycles.Bounded.EdgeCap : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ → Prop :=
fun {V} [Fintype V] E q =>
  ∀ ⦃x y : V⦄, E x y → (GirthCycles.Bounded.deg E x - 1) * (GirthCycles.Bounded.deg E y - 1) ≤ q ^ 2
~~~

### `GirthCycles.Bounded.MeanCap`

~~~text
def GirthCycles.Bounded.MeanCap : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ → ℕ → Prop :=
fun {V} [Fintype V] E q h =>
  ∑ f ∈ GirthCycles.Bounded.tours E ⋯, min (GirthCycles.Bounded.oppositeBranch E f) ((3 * q - 1) / 2) ≤
    GirthCycles.Bounded.tourMass E h * q
~~~

### `GirthCycles.Bounded.OppositeCap`

~~~text
def GirthCycles.Bounded.OppositeCap : {V : Type} → [Fintype V] → (V → V → Prop) → ℝ → ℕ → Prop :=
fun {V} [Fintype V] E q h =>
  ∀ f ∈ GirthCycles.Bounded.tours E ⋯,
    GirthCycles.Bounded.oppositeBranch E f * GirthCycles.Bounded.oppositeBranch E (GirthCycles.Bounded.turn ⋯ f) ≤ q ^ 2
~~~

### `GirthCycles.HighGirth`

~~~text
def GirthCycles.HighGirth : {V : Type} → (V → V → Prop) → ℕ → Prop :=
fun {V} E h => ∀ {j : ℕ} {x r s : V}, GirthCycles.Run E j x r s x → 2 * h < j
~~~

### `GirthCycles.H2`

~~~text
def GirthCycles.H2 : {α : Type} → [Fintype α] → (α → ℝ) → (α → ℝ) → ℝ :=
fun {α} [Fintype α] p r => ∑ i, (√(p i) - √(r i)) ^ 2
~~~

### `GirthCycles.Bounded.Process.arc`

~~~text
def GirthCycles.Bounded.Process.arc : {V : Type} →
  {h : ℕ} → ℕ → GirthCycles.Bounded.Process.Root V h → GirthCycles.Bounded.Code V :=
fun {V} {h} j f => ((f 0, f ↑j), f 1, f (↑j - 1))
~~~

### `GirthCycles.Bounded.Process.Model`

~~~text
def GirthCycles.Bounded.Process.Model : {V : Type} →
  {h : ℕ} → [Fintype V] → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → (V → V → Prop) → Prop :=
fun {V} {h} [Fintype V] s E => s.S = GirthCycles.Bounded.tours E ⋯
~~~

### `GirthCycles.Bounded.Process.a`

~~~text
def GirthCycles.Bounded.Process.a : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → ℝ :=
fun {V} [Fintype V] {h} s => Real.log (GirthCycles.Bounded.Process.vol V) - s.info GirthCycles.Bounded.Process.vertex
~~~

### `GirthCycles.Bounded.Process.b`

~~~text
def GirthCycles.Bounded.Process.b : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → ℝ → ℝ :=
fun {V} [Fintype V] {h} s q =>
  Real.log (GirthCycles.Bounded.Process.vol V * (q + 1)) - s.info GirthCycles.Bounded.Process.edge
~~~

### `GirthCycles.Bounded.Process.D`

~~~text
def GirthCycles.Bounded.Process.D : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → ℝ → ℝ :=
fun {V} [Fintype V] {h} s q =>
  Real.log (GirthCycles.Bounded.Process.vol V * (q + 1) * q ^ (h + 1)) -
    s.info (GirthCycles.Bounded.Process.arc (h + 2))
~~~

### `GirthCycles.Bounded.Process.delta`

~~~text
def GirthCycles.Bounded.Process.delta : {V : Type} →
  {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → ℝ → ℝ :=
fun {V} {h} s q =>
  s.info (GirthCycles.Bounded.duo GirthCycles.Bounded.Process.edge GirthCycles.Bounded.Process.u) -
      s.info GirthCycles.Bounded.Process.edge -
    Real.log q
~~~

### `GirthCycles.Bounded.Process.T`

~~~text
def GirthCycles.Bounded.Process.T : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → ℝ → ℝ :=
fun {V} [Fintype V] {h} s q => GirthCycles.Bounded.Process.D s q - 2 * GirthCycles.Bounded.Process.delta s q
~~~

### `GirthCycles.Bounded.Process.geo`

~~~text
def GirthCycles.Bounded.Process.geo : {V : Type} → [Fintype V] → (V → V → Prop) → ℕ → V → V → Option V :=
fun {V} [Fintype V] E h x y => if ht : ∃ z w, GirthCycles.Run E h x z w y then some (Classical.choose ht) else none
~~~

### `GirthCycles.Bounded.Process.S`

~~~text
def GirthCycles.Bounded.Process.S : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → (V → V → Prop) → ℝ :=
fun {V} [Fintype V] {h} s E => ∑ t, GirthCycles.Bounded.Process.nu s E t * GirthCycles.Bounded.Process.scoreQ s t
~~~

### `GirthCycles.Bounded.Process.nu`

~~~text
def GirthCycles.Bounded.Process.nu : {V : Type} →
  [Fintype V] →
    {h : ℕ} →
      GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) →
        (V → V → Prop) → GirthCycles.Bounded.Process.Triple V → ℝ :=
fun {V} [Fintype V] {h} s E =>
  s.law fun f => GirthCycles.Bounded.Process.outer E h (GirthCycles.Bounded.Process.arc (h + 2) f)
~~~

### `GirthCycles.Bounded.Process.mu`

~~~text
def GirthCycles.Bounded.Process.mu : {V : Type} →
  {h : ℕ} →
    GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → GirthCycles.Bounded.Process.Triple V → ℝ :=
fun {V} {h} s => s.law GirthCycles.Bounded.Process.inc
~~~

### `GirthCycles.Bounded.Process.low`

~~~text
def GirthCycles.Bounded.Process.low : {V : Type} →
  [Fintype V] → {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → (V → V → Prop) → ℝ :=
fun {V} [Fintype V] {h} s E =>
  ∑ x, s.law GirthCycles.Bounded.Process.vertex x * if GirthCycles.Bounded.deg E x = 2 then 1 else 0
~~~

### `GirthCycles.Bounded.Process.K`

~~~text
def GirthCycles.Bounded.Process.K : {V : Type} → [Fintype V] → (V → V → Prop) → V × V → ℝ :=
fun {V} [Fintype V] E => GirthCycles.joint (GirthCycles.Bounded.Process.U V) (GirthCycles.Bounded.Process.walk E)
~~~

### `GirthCycles.Bounded.Process.refTriple`

~~~text
def GirthCycles.Bounded.Process.refTriple : {V : Type} →
  [Fintype V] →
    {h : ℕ} →
      GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → (V → V → Prop) → (V × V) × Option V → ℝ :=
fun {V} [Fintype V] {h} s E => GirthCycles.joint (GirthCycles.Bounded.Process.K E) (GirthCycles.Bounded.Process.Q s E)
~~~

### `GirthCycles.Bounded.PartialPlane`

~~~text
def GirthCycles.Bounded.PartialPlane : {V : Type} → (V → V → Prop) → (V → Bool) → Prop :=
fun {V} E side =>
  (∀ (l : V), side l = true → ∃ x, side x = false ∧ E x l) ∧
    ∀ (x y l m : V),
      side x = false → side y = false → side l = true → side m = true → x ≠ y → E x l → E y l → E x m → E y m → l = m
~~~

### `GirthCycles.Bounded.Process.potential`

~~~text
def GirthCycles.Bounded.Process.potential : {V : Type} →
  [Fintype V] →
    {h : ℕ} → GirthCycles.Bounded.Sample (GirthCycles.Bounded.Process.Root V h) → (V → V → Prop) → ℕ → V → V → ℝ :=
fun {V} [Fintype V] {h} s E =>
  Nat.rec (motive := fun x => V → V → ℝ) (fun x y => s.law GirthCycles.Bounded.Process.vertex y) fun x F x_1 y =>
    ∑ z ∈ (GirthCycles.Bounded.nbr E y).erase x_1, F y z
~~~

### `GirthCycles.Bounded.edgePower`

~~~text
def GirthCycles.Bounded.edgePower : ℝ → ℝ :=
fun q => 2 - 94 / (q - 1)
~~~

### `GirthCycles.Bounded.firstHalves`

~~~text
def GirthCycles.Bounded.firstHalves : {V : Type} → [Fintype V] → (V → V → Prop) → (h : ℕ) → Finset (Fin (h + 3) → V) :=
fun {V} [Fintype V] E h => {p | GirthCycles.Bounded.Leg E (h + 2) (GirthCycles.Bounded.point ⋯ p)}
~~~

### `GirthCycles.Bounded.firstHalf`

~~~text
def GirthCycles.Bounded.firstHalf : {V : Type} → {h : ℕ} → GirthCycles.Bounded.Process.Root V h → Fin (h + 3) → V :=
fun {V} {h} f i => GirthCycles.Bounded.forward f ↑i
~~~

### `GirthCycles.Bounded.completions`

~~~text
def GirthCycles.Bounded.completions : {V : Type} →
  [Fintype V] → (V → V → Prop) → (h : ℕ) → (ℕ → V) → Finset (Fin (2 * (h + 2)) → V) :=
fun {V} [Fintype V] E h p => {f ∈ GirthCycles.Bounded.tours E ⋯ | ∀ i ≤ h + 2, GirthCycles.Bounded.forward f i = p i}
~~~

### `GirthCycles.Bounded.nonisolated`

~~~text
def GirthCycles.Bounded.nonisolated : {V : Type} → [Fintype V] → (V → V → Prop) → Finset V :=
fun {V} [Fintype V] E => {x | ∃ y, E x y}
~~~

### `GirthCycles.Bounded.LongCycles.H`

~~~text
def GirthCycles.Bounded.LongCycles.H : {V : Type} → {m : ℕ} → GirthCycles.Bounded.Sample (Fin m → V) → 0 < m → ℕ → ℝ :=
fun {V} {m} s hm j => s.info (GirthCycles.Bounded.LongCycles.block hm j)
~~~

### `GirthCycles.Bounded.LongCycles.block`

~~~text
def GirthCycles.Bounded.LongCycles.block : {V : Type} → {m : ℕ} → 0 < m → (j : ℕ) → (Fin m → V) → Fin (j + 1) → V :=
fun {V} {m} hm j f i => GirthCycles.Bounded.point hm f ↑i
~~~

### `GirthCycles.Bounded.LongCycles.shore`

~~~text
def GirthCycles.Bounded.LongCycles.shore : {V : Type} → [Fintype V] → (V → Bool) → Bool → ℝ :=
fun {V} [Fintype V] side b => ↑{x | side x = b}.card
~~~

### `GirthCycles.Bounded.PolygonLower.depth`

~~~text
def GirthCycles.Bounded.PolygonLower.depth : ℕ → ℕ → ℕ :=
fun k j => if j ≤ k then j else k - (j - k) % 2
~~~

### `Six.ConjectureSix`

~~~text
def Six.ConjectureSix : Prop :=
∀ (k : ℕ),
  k = 3 ∨ k = 4 ∨ k = 6 →
    ∀ (t : ℕ), k ≤ t → ∃ B, ∀ (q : ℕ), B ≤ q → 2 ≤ q → Six.PolygonExists k q → Six.HasReference k t q
~~~

### `Six.ArbitraryReferenceBound`

~~~text
def Six.ArbitraryReferenceBound : Prop :=
∀ (k : ℕ),
  k = 3 ∨ k = 4 ∨ k = 6 →
    ∀ (t : ℕ),
      k ≤ t →
        ∃ B,
          ∀ (q : ℕ),
            B ≤ q →
              2 ≤ q →
                ∀ (Y : Type) [inst : Fintype Y] (F : Y → Y → Prop) (d : Y → Bool),
                  Six.IsPolygon k q F d →
                    ∀ (X : Type) [inst_1 : Fintype X] (E : X → X → Prop) (c : X → Bool),
                      Six.Eligible k q E c → Six.cycleCount E t ≤ Six.cycleCount F t
~~~

### `Six.Separated`

~~~text
def Six.Separated : ℕ → Prop :=
fun q =>
  ∃ X x E F c,
    Six.Eligible 3 q E c ∧
      Six.IsPolygon 3 q E c ∧ Six.Eligible 3 q F c ∧ Six.IsPolygon 3 q F c ∧ Six.cycleCount E 14 < Six.cycleCount F 14
~~~

### `Six.UnboundedSeparation`

~~~text
def Six.UnboundedSeparation : Prop :=
∀ (N : ℕ), ∃ q, N < q ∧ 2 ≤ q ∧ Six.Separated q
~~~

### `Six.HasReference`

~~~text
def Six.HasReference : ℕ → ℕ → ℕ → Prop :=
fun k t q => ∃ Y x F d, Six.IsPolygon k q F d ∧ Six.ExactMaximum k t q (Six.cycleCount F t)
~~~

### `Six.ExactMaximum`

~~~text
def Six.ExactMaximum : ℕ → ℕ → ℕ → ℕ → Prop :=
fun k t q M =>
  ∀ (X : Type) [inst : Fintype X] (E : X → X → Prop) (c : X → Bool),
    Six.Eligible k q E c → Six.cycleCount E t ≤ M ∧ (Six.cycleCount E t = M ↔ Six.IsPolygon k q E c)
~~~

### `Six.PolygonExists`

~~~text
def Six.PolygonExists : ℕ → ℕ → Prop :=
fun k q => ∃ X x E c, Six.IsPolygon k q E c
~~~

### `Six.Eligible`

~~~text
structure Six.Eligible {X : Type} [Fintype X] (k q : ℕ) (E : X → X → Prop) (c : X → Bool) : Prop
number of parameters: 6
fields:
  Six.Eligible.symm : ∀ {x y : X}, E x y → E y x
  Six.Eligible.cross : ∀ {x y : X}, E x y → c x ≠ c y
  Six.Eligible.size : ∀ (b : Bool), {x | c x = b}.card = ∑ i ∈ Finset.range k, q ^ i
  Six.Eligible.girth : GirthCycles.Bounded.GirthAtLeast E (2 * k)
constructor:
  Six.Eligible.mk {X : Type} [Fintype X] {k q : ℕ} {E : X → X → Prop} {c : X → Bool} (symm : ∀ {x y : X}, E x y → E y x)
    (cross : ∀ {x y : X}, E x y → c x ≠ c y) (size : ∀ (b : Bool), {x | c x = b}.card = ∑ i ∈ Finset.range k, q ^ i)
    (girth : GirthCycles.Bounded.GirthAtLeast E (2 * k)) : Six.Eligible k q E c
~~~

### `Six.IsPolygon`

~~~text
structure Six.IsPolygon {X : Type} [Fintype X] (k q : ℕ) (E : X → X → Prop) (c : X → Bool) : Prop
number of parameters: 6
fields:
  Six.IsPolygon.symm : ∀ {x y : X}, E x y → E y x
  Six.IsPolygon.cross : ∀ {x y : X}, E x y → c x ≠ c y
  Six.IsPolygon.incidence : GirthCycles.Bounded.PartialPlane E c
  Six.IsPolygon.geometry : GirthCycles.Bounded.Polygon E k ↑q
constructor:
  Six.IsPolygon.mk {X : Type} [Fintype X] {k q : ℕ} {E : X → X → Prop} {c : X → Bool}
    (symm : ∀ {x y : X}, E x y → E y x) (cross : ∀ {x y : X}, E x y → c x ≠ c y)
    (incidence : GirthCycles.Bounded.PartialPlane E c) (geometry : GirthCycles.Bounded.Polygon E k ↑q) :
    Six.IsPolygon k q E c
~~~

### `Six.cycleCount`

~~~text
def Six.cycleCount : {X : Type} → [Fintype X] → (X → X → Prop) → ℕ → ℕ :=
fun {X} [Fintype X] E t => (GirthCycles.Bounded.cycles E (t - 2)).card
~~~

### `Six.Plane`

~~~text
structure Six.Plane {X : Type} [Fintype X] (E : X → X → Prop) (c : X → Bool) (q : ℕ) : Prop
number of parameters: 5
fields:
  Six.Plane.symm : ∀ {x y : X}, E x y → E y x
  Six.Plane.cross : ∀ {x y : X}, E x y → c x ≠ c y
  Six.Plane.size : ∀ (b : Bool), {x | c x = b}.card = q ^ 2 + q + 1
  Six.Plane.degree : ∀ (x : X), (Finset.filter (E x) Finset.univ).card = q + 1
  Six.Plane.pair : ∀ (x y : X), x ≠ y → c x = c y → ∃! z, E x z ∧ E y z
constructor:
  Six.Plane.mk {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ} (symm : ∀ {x y : X}, E x y → E y x)
    (cross : ∀ {x y : X}, E x y → c x ≠ c y) (size : ∀ (b : Bool), {x | c x = b}.card = q ^ 2 + q + 1)
    (degree : ∀ (x : X), (Finset.filter (E x) Finset.univ).card = q + 1)
    (pair : ∀ (x y : X), x ≠ y → c x = c y → ∃! z, E x z ∧ E y z) : Six.Plane E c q
~~~

### `Six.Pt`

~~~text
@[reducible] def Six.Pt : Type → Type :=
fun F => Option F ⊕ F × F
~~~

### `Six.Ln`

~~~text
@[reducible] def Six.Ln : Type → Type :=
fun F => Option (Option F × F)
~~~

### `Six.V`

~~~text
@[reducible] def Six.V : Type → Type :=
fun F => Six.Pt F ⊕ Six.Ln F
~~~

### `Six.side`

~~~text
def Six.side : {F : Type} → Six.V F → Bool :=
fun {F} x =>
  match x with
  | Sum.inl val => false
  | Sum.inr val => true
~~~

### `Six.Good`

~~~text
def Six.Good : {F : Type} → [Field F] → (F → F → F) → Prop :=
fun {F} [Field F] a =>
  (∀ (m x y : F), a m (x - y) = a m x - a m y) ∧ ∀ (x : F), x ≠ 0 → Function.Injective fun m => a m x
~~~

### `Six.inc`

~~~text
def Six.inc : {F : Type} → [Field F] → (F → F → F) → Six.Pt F → Six.Ln F → Prop :=
fun {F} [Field F] a x x_1 =>
  match x, x_1 with
  | Sum.inl val, none => True
  | Sum.inl d, some (e, snd) => d = e
  | Sum.inr val, none => False
  | Sum.inr (x, snd), some (none, b) => x = b
  | Sum.inr (x, y), some (some m, b) => y = a m x + b
~~~

### `Six.edge`

~~~text
def Six.edge : {F : Type} → [Field F] → (F → F → F) → Six.V F → Six.V F → Prop :=
fun {F} [Field F] a x x_1 =>
  match x, x_1 with
  | Sum.inl p, Sum.inr l => Six.inc a p l
  | Sum.inr l, Sum.inl p => Six.inc a p l
  | x, x_2 => False
~~~

### `Six.twist`

~~~text
def Six.twist : {F : Type} → [Field F] → F → F → F :=
fun {F} [Field F] m x => if IsSquare m then m * x else m * x ^ 3
~~~

### `Six.Fano`

~~~text
def Six.Fano : {F : Type} → (Six.Pt F → Six.Ln F → Prop) → Prop :=
fun {F} R => ∃ p l, Function.Injective p ∧ Function.Injective l ∧ ∀ (i j : Fin 7), Six.block j i → R (p i) (l j)
~~~

### `Six.block`

~~~text
def Six.block : Fin 7 → Fin 7 → Prop :=
fun x x_1 =>
  match x, x_1 with
  | 0, i => i = 0 ∨ i = 1 ∨ i = 2
  | 1, i => i = 0 ∨ i = 3 ∨ i = 4
  | 2, i => i = 0 ∨ i = 5 ∨ i = 6
  | 3, i => i = 1 ∨ i = 3 ∨ i = 5
  | 4, i => i = 1 ∨ i = 4 ∨ i = 6
  | 5, i => i = 2 ∨ i = 3 ∨ i = 6
  | 6, i => i = 2 ∨ i = 4 ∨ i = 5
~~~

### `Six.fanoCount`

~~~text
def Six.fanoCount : {X : Type} → [Fintype X] → (X → X → Prop) → (X → Bool) → ℕ :=
fun {X} [Fintype X] E c =>
  {u |
      Function.Injective u ∧
        ∀ (i : Six.Label), c (u i) = Six.ink i ∧ ∀ (j : Six.Label), Six.link i j → E (u i) (u j)}.card
~~~

### `Six.link`

~~~text
def Six.link : Six.Label → Six.Label → Prop :=
fun x x_1 =>
  match x, x_1 with
  | Sum.inl i, Sum.inr j => Six.block j i
  | Sum.inr j, Sum.inl i => Six.block j i
  | x, x_2 => False
~~~

### `Six.ink`

~~~text
def Six.ink : Six.Label → Bool :=
fun x =>
  match x with
  | Sum.inl val => false
  | Sum.inr val => true
~~~

### `Six.Label`

~~~text
@[reducible] def Six.Label : Type :=
Fin 7 ⊕ Fin 7
~~~

### `Six.Core`

~~~text
def Six.Core : {X : Type} → (X → X → Prop) → Finset X → Prop :=
fun {X} E T => T.Nonempty ∧ ∀ i ∈ T, 3 ≤ (Six.adj T E i).card
~~~

### `Six.Pattern`

~~~text
structure Six.Pattern {I : Type} (s : Finset I) (R : I → I → Prop) (d : I → Bool) : Prop
number of parameters: 4
fields:
  Six.Pattern.symm : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → R j i
  Six.Pattern.cross : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → d i ≠ d j
constructor:
  Six.Pattern.mk {I : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool}
    (symm : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → R j i) (cross : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → d i ≠ d j) :
    Six.Pattern s R d
~~~

### `Six.Fits`

~~~text
structure Six.Fits {I X : Type} (s : Finset I) (R : I → I → Prop) (d : I → Bool) (E : X → X → Prop) (c : X → Bool)
  (f : I → X) : Prop
number of parameters: 8
fields:
  Six.Fits.colour : ∀ i ∈ s, c (f i) = d i
  Six.Fits.maps : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → E (f i) (f j)
constructor:
  Six.Fits.mk {I X : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool} {E : X → X → Prop} {c : X → Bool}
    {f : I → X} (colour : ∀ i ∈ s, c (f i) = d i) (maps : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → E (f i) (f j)) :
    Six.Fits s R d E c f
~~~

### `Six.Copy`

~~~text
structure Six.Copy {I X : Type} (s : Finset I) (R : I → I → Prop) (d : I → Bool) (E : X → X → Prop) (c : X → Bool)
  (o : X) (f : I → X) : Prop
number of parameters: 9
parents:
  Six.Copy.toFits : Six.Fits s R d E c f
fields:
  Six.Fits.colour : ∀ i ∈ s, c (f i) = d i
  Six.Fits.maps : ∀ ⦃i j : I⦄, i ∈ s → j ∈ s → R i j → E (f i) (f j)
  Six.Copy.unique : Set.InjOn f ↑s
  Six.Copy.outside : ∀ i ∉ s, f i = o
constructor:
  Six.Copy.mk {I X : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool} {E : X → X → Prop} {c : X → Bool} {o : X}
    {f : I → X} (toFits : Six.Fits s R d E c f) (unique : Set.InjOn f ↑s) (outside : ∀ i ∉ s, f i = o) :
    Six.Copy s R d E c o f
field notation resolution order:
  Six.Copy, Six.Fits
~~~

### `Six.copies`

~~~text
def Six.copies : {I X : Type} →
  [DecidableEq I] →
    [Fintype X] →
      [Fintype I] → Finset I → (I → I → Prop) → (I → Bool) → (X → X → Prop) → (X → Bool) → X → Finset (I → X) :=
fun {I X} [DecidableEq I] [Fintype X] [Fintype I] s R d E c o => Finset.filter (Six.Copy s R d E c o) Finset.univ
~~~

### `Six.adj`

~~~text
def Six.adj : {I : Type} → Finset I → (I → I → Prop) → I → Finset I :=
fun {I} s R a => Finset.filter (R a) s
~~~

### `Six.merge`

~~~text
def Six.merge : {I : Type} → (I → I → Prop) → I → I → I → I → Prop :=
fun {I} R a b i j => R i j ∨ i = b ∧ R a j ∨ j = b ∧ R i a
~~~

### `Six.mates`

~~~text
def Six.mates : {I : Type} → Finset I → (I → Bool) → I → Finset I :=
fun {I} s d a => {i ∈ s | d i = d a}
~~~

### `Six.supply`

~~~text
def Six.supply : ℕ → ℕ → ℕ :=
fun q n => if n = 0 then q ^ 2 + q + 1 else if n = 1 then q + 1 else 1
~~~

### `Six.Budget`

~~~text
structure Six.Budget {I : Type} (s : Finset I) (R : I → I → Prop) (w : I → ℕ) : Prop
number of parameters: 4
fields:
  Six.Budget.pos : ∀ i ∈ s, 1 ≤ w i
  Six.Budget.cover : ∀ i ∈ s, (Six.adj s R i).card ≤ 2 * w i
constructor:
  Six.Budget.mk {I : Type} {s : Finset I} {R : I → I → Prop} {w : I → ℕ} (pos : ∀ i ∈ s, 1 ≤ w i)
    (cover : ∀ i ∈ s, (Six.adj s R i).card ≤ 2 * w i) : Six.Budget s R w
~~~

### `Six.addAt`

~~~text
def Six.addAt : {I : Type} → [DecidableEq I] → (I → ℕ) → I → I → I → ℕ :=
fun {I} [DecidableEq I] w a b i => w i + if i = b then w a else 0
~~~

### `Six.Model`

~~~text
structure Six.Model {I : Type} (s : Finset I) (R : I → I → Prop) (d : I → Bool) (g : Six.Label → I) : Prop
number of parameters: 5
fields:
  Six.Model.inj : Function.Injective g
  Six.Model.mem : ∀ (i : Six.Label), g i ∈ s
  Six.Model.onto : ∀ x ∈ s, ∃ i, g i = x
  Six.Model.colour : ∀ (i : Six.Label), d (g i) = Six.ink i
  Six.Model.edge : ∀ (i j : Six.Label), R (g i) (g j) ↔ Six.link i j
constructor:
  Six.Model.mk {I : Type} {s : Finset I} {R : I → I → Prop} {d : I → Bool} {g : Six.Label → I}
    (inj : Function.Injective g) (mem : ∀ (i : Six.Label), g i ∈ s) (onto : ∀ x ∈ s, ∃ i, g i = x)
    (colour : ∀ (i : Six.Label), d (g i) = Six.ink i) (edge : ∀ (i j : Six.Label), R (g i) (g j) ↔ Six.link i j) :
    Six.Model s R d g
~~~

### `Six.incidence`

~~~text
def Six.incidence : {I : Type} → Finset I → (I → I → Prop) → (I → Bool) → I → I → Prop :=
fun {I} s R d x y => (x ∈ s ∧ d x = false) ∧ (y ∈ s ∧ d y = true) ∧ R x y
~~~

### `Six.SmallCore.Thin`

~~~text
def Six.SmallCore.Thin : {α β : Type} → (α → β → Prop) → Prop :=
fun {α β} R => ∀ (x y : α) (l m : β), x ≠ y → R x l → R y l → R x m → R y m → l = m
~~~

### `Six.SmallCore.Configuration`

~~~text
structure Six.SmallCore.Configuration {α β : Type} (R : α → β → Prop) (P : Finset α) (L : Finset β) : Prop
number of parameters: 5
fields:
  Six.SmallCore.Configuration.thin : Six.SmallCore.Thin R
  Six.SmallCore.Configuration.lines : ∀ x ∈ P, (Finset.filter (R x) L).card = 3
  Six.SmallCore.Configuration.points : ∀ l ∈ L, {p ∈ P | R p l}.card = 3
  Six.SmallCore.Configuration.join : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → ∃ l ∈ L, R x l ∧ R y l
  Six.SmallCore.Configuration.meet : ∀ l ∈ L, ∀ m ∈ L, m ≠ l → ∃ x ∈ P, R x l ∧ R x m
constructor:
  Six.SmallCore.Configuration.mk {α β : Type} {R : α → β → Prop} {P : Finset α} {L : Finset β}
    (thin : Six.SmallCore.Thin R) (lines : ∀ x ∈ P, (Finset.filter (R x) L).card = 3)
    (points : ∀ l ∈ L, {p ∈ P | R p l}.card = 3) (join : ∀ x ∈ P, ∀ y ∈ P, y ≠ x → ∃ l ∈ L, R x l ∧ R y l)
    (meet : ∀ l ∈ L, ∀ m ∈ L, m ≠ l → ∃ x ∈ P, R x l ∧ R x m) : Six.SmallCore.Configuration R P L
~~~

### `Six.arcImage`

~~~text
def Six.arcImage : {I X : Type} → Finset I → (I → I → Prop) → (I → X) → X → X → Prop :=
fun {I X} s R f x y => ∃ i ∈ s, ∃ j ∈ s, f i = x ∧ f j = y ∧ R i j
~~~

### `Six.Rich`

~~~text
def Six.Rich : {I X : Type} → Finset I → (I → I → Prop) → (I → Bool) → (X → X → Prop) → (X → Bool) → Prop :=
fun {I X} s R d E c => ∃ f, Six.Fits s R d E c f ∧ Six.Core (Six.arcImage s R f) (Finset.image f s)
~~~

### `Six.ringRel`

~~~text
def Six.ringRel : {n : ℕ} → Fin n → Fin n → Prop :=
fun {n} i j => Six.succIdx i = j ∨ Six.succIdx j = i
~~~

### `Six.ringSide`

~~~text
def Six.ringSide : {n : ℕ} → Bool → Fin n → Bool :=
fun {n} b i => if ↑i % 2 = 0 then b else !b
~~~

### `Six.succIdx`

~~~text
def Six.succIdx : {n : ℕ} → Fin n → Fin n :=
fun {n} i => ⟨(↑i + 1) % n, ⋯⟩
~~~

### `Six.Formula`

~~~text
def Six.Formula : {I : Type} → [Fintype I] → [DecidableEq I] → Finset I → (I → I → Prop) → (I → Bool) → ℕ → Prop :=
fun {I} [Fintype I] [DecidableEq I] s R d k =>
  ∃ A,
    ∀ {X : Type} [inst_2 : Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
      Six.Plane E c q →
        ∀ (o : X), ↑(Six.copies s R d E c o).card = Polynomial.eval (↑q) A + (-1) ^ s.card * ↑k * ↑(Six.fanoCount E c)
~~~

### `Six.Coefficient`

~~~text
def Six.Coefficient : {I : Type} →
  [Fintype I] → [DecidableEq I] → Finset I → (I → I → Prop) → (I → Bool) → (I → ℕ) → ℕ → Prop :=
fun {I} [inst : Fintype I] [DecidableEq I] s R d w k =>
  Six.Formula s R d k ∧
    (∑ i ∈ s, w i < 28 → k = 0) ∧
      ∀ {X : Type} [inst : Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ},
        Six.Plane E c q → Six.Rich s R d E c → 0 < k
~~~
