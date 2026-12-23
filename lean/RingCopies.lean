import PatternDefs
import BoundedCycles

/-! The rooted, oriented tours are partitioned by the colour of vertex zero.
For either colour, they are precisely the injective copies of a cyclic pattern. -/

noncomputable section
open Finset GirthCycles.Bounded
open scoped Classical
namespace Six

variable {n : ℕ}

private theorem succ_val (i : Fin n) :
    (succIdx i).val = if i.val+1 < n then i.val+1 else 0 := by
  change (i.val+1)%n = _
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show i.val+1 = n by omega, Nat.mod_self]

theorem ring_degree (i : Fin n) : (adj univ ringRel i).card ≤ 2 := by
  let prev : Fin n := ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩
  have sub : adj univ ringRel i ⊆ {succIdx i, prev} := by
    intro j hj
    rw [mem_insert,mem_singleton]
    rcases (mem_filter.mp hj).2 with e | e
    · exact Or.inl e.symm
    · right
      apply Fin.ext
      have hv := congrArg Fin.val e
      rw [succ_val] at hv
      dsimp [prev]
      split at hv <;> split <;> omega
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

private theorem ring_change (h : Even n) (b : Bool) (i : Fin n) :
    ringSide b i ≠ ringSide b (succIdx i) := by
  obtain ⟨k,hk⟩ := h
  unfold ringSide
  rw [succ_val]
  split_ifs <;> first | omega | cases b <;> decide

theorem ring_pattern (h : Even n) (b : Bool) :
    Pattern (univ : Finset (Fin n)) ringRel (ringSide b) := by
  refine ⟨fun _ _ _ _ e => Or.symm e, ?_⟩
  rintro i j _ _ (rfl|rfl)
  · exact ring_change h b _
  · exact (ring_change h b _).symm

variable {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool} {q : ℕ}

omit [Fintype X] in
private theorem to_successor (hn : 0 < n) (f : Fin n → X) (i : Fin n) :
    point hn f (i.val+1) = f (succIdx i) := by
  by_cases hi : i.val+1 < n
  · rw [point_lt _ _ hi]
    exact congrArg f (Fin.ext (by rw [succ_val, if_pos hi]))
  · rw [point, dif_neg hi]
    exact congrArg f (Fin.ext (by rw [succ_val, if_neg hi]))

private theorem cycle_colour (p : Plane E c q) {hn : 0 < n} {f : Fin n → X}
    (t : IsTour E hn f) (i : Fin n) :
    c (f i) = ringSide (c (f ⟨0,hn⟩)) i := by
  rcases i with ⟨i,hi⟩
  induction i with
  | zero => simp [ringSide]
  | succ i ih =>
    have hi' : i < n := by omega
    have e := p.cross (t.adjacent i hi')
    rw [point_lt _ _ hi',point_lt _ _ hi,ih hi'] at e
    simp only [ringSide] at e ⊢
    split_ifs at * <;> first | omega |
      revert e; cases c (f ⟨0,hn⟩) <;> cases c (f ⟨i+1,hi⟩) <;> decide

private theorem ring_copy_iff (p : Plane E c q) (o : X) (hn : 0 < n)
    (f : Fin n → X) (b : Bool) :
    Copy univ ringRel (ringSide b) E c o f ↔
      IsTour E hn f ∧ c (f ⟨0,hn⟩) = b := by
  constructor
  · intro h
    refine ⟨⟨fun _ _ e => h.unique (mem_univ _) (mem_univ _) e, ?_⟩, ?_⟩
    · intro i hi
      rw [point_lt _ _ hi, to_successor hn f ⟨i,hi⟩]
      exact h.maps (mem_univ _) (mem_univ _) (Or.inl rfl)
    · simpa [ringSide] using h.colour ⟨0,hn⟩ (mem_univ _)
  · rintro ⟨t,rfl⟩
    refine ⟨⟨fun i _ => cycle_colour p t i, ?_⟩,t.injective.injOn,
      fun i hi => (hi (mem_univ i)).elim⟩
    have step (i : Fin n) : E (f i) (f (succIdx i)) := by
      have h := t.adjacent i.val i.isLt
      rwa [point_lt _ _ i.isLt, to_successor] at h
    rintro i j _ _ (rfl|rfl)
    · exact step _
    · exact p.symm (step _)

theorem ring_copies {X : Type} [Fintype X] {E : X → X → Prop} {c : X → Bool}
    {q n : ℕ} (p : Plane E c q) (o : X) (hn : 0 < n) :
    (tours E hn).card =
      (copies (univ : Finset (Fin n)) ringRel (ringSide false) E c o).card +
      (copies (univ : Finset (Fin n)) ringRel (ringSide true) E c o).card := by
  have union_eq : tours E hn =
      copies (univ : Finset (Fin n)) ringRel (ringSide false) E c o ∪
      copies (univ : Finset (Fin n)) ringRel (ringSide true) E c o := by
    ext f
    rw [mem_tours,mem_union,mem_copies,mem_copies,
      ring_copy_iff p o hn,ring_copy_iff p o hn]
    cases c (f ⟨0,hn⟩) <;> simp
  rw [union_eq,card_union_of_disjoint]
  rw [disjoint_left]
  intro f hf ht
  have hf' := ((ring_copy_iff p o hn _ _).mp (mem_copies.mp hf)).2
  have ht' := ((ring_copy_iff p o hn _ _).mp (mem_copies.mp ht)).2
  exact Bool.false_ne_true (hf'.symm.trans ht')

end Six
