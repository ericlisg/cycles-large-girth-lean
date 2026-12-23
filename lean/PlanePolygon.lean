import PlaneDefs
import IncidenceBridge

/-! The coordinate-free graph characterization of a projective plane. -/
noncomputable section
open Finset
open scoped Classical
open GirthCycles GirthCycles.Bounded
namespace Six.Plane

variable {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ}

private theorem same_of_different (a b d : Bool) (h : a ≠ b) (k : b ≠ d) : a = d := by
  cases a <;> cases b <;> cases d <;> simp_all

/-- Opposite nonincident vertices, and an elementary path construction. -/
theorem farPair (p : Plane E c q) (hq : 2 ≤ q) :
    ∃ x y, c x ≠ c y ∧ ¬ E x y := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ.filter fun x => c x = false).card by
    rw [p.size]; omega)
  have ns : ¬ (univ.filter fun y => c y = true) ⊆ univ.filter (E x) := by
    intro h
    have ht := card_le_card h
    rw [p.size,p.degree] at ht
    have : 0 < q^2 := Nat.pow_pos (by omega)
    omega
  obtain ⟨y,hy,hn⟩ := not_subset.mp ns
  refine ⟨x,y,?_,fun he => hn (mem_filter.mpr ⟨mem_univ y,he⟩)⟩
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  decide

theorem via (p : Plane E c q) {x y r : X}
    (hc : c x ≠ c y) (hn : ¬ E x y) (he : E x r) :
    ∃ s, Run E 3 x r s y := by
  have hr : r ≠ y := fun e => hn (e ▸ he)
  have hs := same_of_different _ _ _ (p.cross he).symm hc
  obtain ⟨s,⟨hrs,hys⟩,_⟩ := p.pair r y hr hs
  have hx : x ≠ s := fun h => hn (p.symm (h.symm ▸ hys))
  exact ⟨s,.step he (.step hrs (.one (p.symm hys)) hr) hx⟩

theorem diameterThree (p : Plane E c q) (hq : 2 ≤ q) : Diameter E 3 := by
  constructor
  · intro x y
    by_cases hxy : x = y
    · subst y
      exact ⟨0,by decide,fun _ => x,rfl,rfl,by intros; omega⟩
    by_cases he : E x y
    · exact within_run (.one he) (by decide)
    by_cases hc : c x = c y
    · obtain ⟨r,⟨h₁,h₂⟩,_⟩ := p.pair x y hxy hc
      exact within_run (.step h₁ (.one (p.symm h₂)) hxy) (by decide)
    obtain ⟨r,hr⟩ := card_pos.mp
      (show 0 < (univ.filter (E x)).card by rw [p.degree];omega)
    obtain ⟨s,h⟩ := p.via hc he (mem_filter.mp hr).2
    exact within_run h le_rfl
  · obtain ⟨x,y,hc,hn⟩ := p.farPair hq
    refine ⟨x,y,?_⟩
    intro hw
    rcases reduce_walk p.symm hw with e|⟨i,hi,r,s,w⟩
    · exact hc (congrArg c e)
    obtain ⟨j,hj⟩ := (parity (side:=c) p.cross w).mp hc
    have : i = 1 := by omega
    rw [this] at w
    exact hn (w.length_one.1 ▸ w.start)

theorem girthSix (p : Plane E c q) : GirthAtLeast E 6 := by
  intro m hm lo hm0 f t
  have h := (t.leg hm).run hm0
  rw [point_end] at h
  have he : ¬ Odd m := fun h' => ((parity (side:=c) p.cross h).mpr h') rfl
  have hm4 : m = 4 := by
    rcases (show m=3 ∨ m=4 ∨ m=5 by omega) with h3|h4|h5
    · exact (he ⟨1,by omega⟩).elim
    · exact h4
    · exact (he ⟨2,by omega⟩).elim
  subst m
  have e0 := t.adjacent 0 (by decide)
  have e1 := t.adjacent 1 (by decide)
  have e2 := t.adjacent 2 (by decide)
  have e3 := t.adjacent 3 (by decide)
  rw [show 3+1=4 by rfl,point_end] at e3
  have hd : point hm0 f 0 ≠ point hm0 f 2 := by
    intro e
    have := t.eq_index hm0 (by decide : 2 < 4) e
    omega
  have hs := same_of_different _ _ _ (p.cross e0) (p.cross e1)
  have heq := (p.pair _ _ hd hs).unique ⟨e0,p.symm e1⟩ ⟨p.symm e3,e2⟩
  have := t.eq_index (by decide : 1 < 4) (by decide : 3 < 4) heq
  omega

theorem exactSix (p : Plane E c q) (hq : 2 ≤ q) : ExactGirth E 6 := by
  by_contra h
  have hg : HighGirth E 3 :=
    next_girth (side:=c) (h:=2) p.cross p.girthSix h
  obtain ⟨x,y,hc,hn⟩ := p.farPair hq
  have hd : 1 < (univ.filter (E x)).card := by rw [p.degree];omega
  obtain ⟨r,hr⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) hd)
  obtain ⟨t,ht,ht'⟩ := exists_mem_ne hd r
  obtain ⟨s,hs⟩ := p.via hc hn (mem_filter.mp hr).2
  obtain ⟨u,hu⟩ := p.via hc hn (mem_filter.mp ht).2
  exact ht' (hg.first_eq p.symm hu hs (by decide))

theorem polygon (p : Plane E c q) (hq : 2 ≤ q) : Polygon E 3 (q:ℝ) := by
  refine ⟨?_,p.diameterThree hq,p.exactSix hq⟩
  intro x
  unfold deg nbr
  rw [p.degree]
  push_cast
  rfl

theorem partialPlane (p : Plane E c q) (hq : 2 ≤ q) : PartialPlane E c :=
  polygon_plane (E:=E) (k:=3) p.symm p.cross (by decide) (by omega) (p.polygon hq)

end Six.Plane
