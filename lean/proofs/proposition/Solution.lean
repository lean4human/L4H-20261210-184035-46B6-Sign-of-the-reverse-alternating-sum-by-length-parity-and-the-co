import Target
import PartitionColumns
import PartitionDoubling

private theorem counts_by_sign (m : ℕ) :
    (countC m : ℤ) = (countO m : ℤ) +
      (if Even m then (numPart (m / 2) : ℤ) else 0) ∧
    (countN m : ℤ) = (countE m : ℤ) -
      (if Even m then (numPart (m / 2) : ℤ) else 0) := by
  classical
  let universeSet : Finset (Nat.Partition m) := Finset.univ
  let O := universeSet.filter (fun p => Odd p.parts.card)
  let E := universeSet.filter (fun p => Even p.parts.card)
  let Z := universeSet.filter (fun p => R p = 0)
  let C := universeSet.filter (fun p => 0 ≤ R p)
  let N := universeSet.filter (fun p => R p < 0)
  have length_eq (p : Nat.Partition m) : (sortedParts p).length = p.parts.card := by
    change (↑(sortedParts p) : Multiset ℕ).card = p.parts.card
    exact congrArg Multiset.card (Multiset.sort_eq p.parts (· ≥ ·))
  have sign (p : Nat.Partition m) :
      (Odd p.parts.card → 0 < R p) ∧ (Even p.parts.card → R p ≤ 0) := by
    obtain ⟨ho, he⟩ := PartitionSigns.partition_parity p
    rw [length_eq p] at ho he
    exact ⟨ho, fun h => (he h).1⟩
  have hc : C = O ∪ Z := by
    ext p
    simp only [C, O, Z, universeSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h : Odd p.parts.card
    · exact ⟨fun _ => Or.inl h, fun _ => (sign p).1 h |>.le⟩
    · have he : Even p.parts.card := Nat.not_odd_iff_even.mp h
      simp only [h, false_or]
      exact ⟨fun hp => le_antisymm ((sign p).2 he) hp, fun hp => hp.ge⟩
  have hdisjC : Disjoint O Z := by
    apply Finset.disjoint_left.mpr
    intro p ho hz
    have hpos := (sign p).1 (Finset.mem_filter.mp ho).2
    have heq := (Finset.mem_filter.mp hz).2
    omega
  have hE : E = N ∪ Z := by
    ext p
    simp only [E, N, Z, universeSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact lt_or_eq_of_le ((sign p).2 h)
    · rintro (h | h)
      all_goals
        rw [← Nat.not_odd_iff_even]
        intro ho
        have hpos := (sign p).1 ho
        omega
  have hdisjE : Disjoint N Z := by
    apply Finset.disjoint_left.mpr
    intro p hn hz
    have hneg := (Finset.mem_filter.mp hn).2
    have heq := (Finset.mem_filter.mp hz).2
    omega
  have hZ : (Z.card : ℤ) = if Even m then (numPart (m / 2) : ℤ) else 0 := by
    by_cases hm : Even m
    · rw [ite_eq_left hm]
      exact_mod_cast PartitionDoubling.card_zero_even m hm
    · have hempty : Z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨_, he, _⟩ := PartitionDoubling.zero_is_double (Finset.mem_filter.mp hp).2
        exact hm he
      simp [hempty, hm]
  have hcardC : C.card = O.card + Z.card := by
    rw [hc, Finset.card_union_of_disjoint hdisjC]
  have hcardE : E.card = N.card + Z.card := by
    rw [hE, Finset.card_union_of_disjoint hdisjE]
  change (C.card : ℤ) = (O.card : ℤ) + _ ∧ (N.card : ℤ) = (E.card : ℤ) - _
  rw [← hZ]
  constructor
  · exact_mod_cast hcardC
  · exact eq_sub_of_add_eq (by exact_mod_cast hcardE.symm)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun m p => ?_, counts_by_sign⟩
  exact ⟨(PartitionSigns.partition_parity p).1, (PartitionSigns.partition_parity p).2,
    fun _ => PartitionColumns.partition_columns p⟩
