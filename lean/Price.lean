import SharpSwap

noncomputable section
open Real Finset
open scoped Classical
namespace GirthCycles.Bounded.Process.Model
variable {V : Type} [Fintype V] {h : ℕ} {E : V → V → Prop}
  {s : Sample (Root V h)} {q : ℝ} {A : Finset V} {side : V → Bool} (m : Model s E)
  (sy : ∀ {x y}, E x y → E y x) (cross : ∀ {x y}, E x y → side x ≠ side y)
  (hg : HighGirth E h) (hs : ∀ ⦃u v⦄, E u v → u ∈ A)
  (hd : ∀ x ∈ A, 2 ≤ deg E x)
include m sy cross hg hs hd

theorem cost_sharp (ho : Odd h) (hh : 3 ≤ h) (hq : 49 ≤ q) (hv : vol V ≤ 2*n q h)
    (hm : edgeMass E ≤ vol V*(q+1)) :
    1 - 35/2*D s q - 5*b s q - 7*a s ≤ q*S s E := by
  have hq' : 0 < q := by linarith
  have h8 : 8 ≤ q := by linarith
  have hma : edgeMass E ≤ A.card*(q+1) := by
    rcases le_total (edgeMass E) (A.card*(q+1)) with hl|hl
    · exact hl
    exact (core_saturation (E:=E) (side:=side) sy cross hg hs hd h8 ho hh hv hl).1.le
  have hk := m.H_K_joint hq' hm
  have hj := H_mu_le s E
  have he := exchange_sharp (E:=E) (side:=side) (A:=A) (q:=q) sy cross hg hs hd m ho hh h8 hv hm
  have hl := low_sharp (s:=s) (E:=E) hq
  have ht := H2_weighted (nu s E) (mu s) (refTriple s E)
  have hu := m.global_overlap sy hs hd hq' hma
  exact joint_price hk hj he hl ht hu

end GirthCycles.Bounded.Process.Model
