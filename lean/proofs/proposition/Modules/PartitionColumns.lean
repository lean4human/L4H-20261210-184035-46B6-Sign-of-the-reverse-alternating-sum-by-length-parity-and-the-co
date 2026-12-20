import PartitionSigns

namespace PartitionColumns

private def oddColumns (bound : ℕ) (xs : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 bound).filter fun col => Odd (xs.filter (fun x => col ≤ x)).length

private theorem columns_pair (bound a b : ℕ) (xs : List ℕ)
    (ha : a ≤ bound) (hab : b ≤ a) (ht : ∀ x ∈ xs, x ≤ b) :
    (oddColumns bound (a :: b :: xs)).card = (oddColumns bound xs).card + (a - b) := by
  have above (col : ℕ) (hc : b < col) :
      xs.filter (fun x => col ≤ x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    exact not_le_of_gt ((ht x hx).trans_lt hc)
  have he : oddColumns bound (a :: b :: xs) = oddColumns bound xs ∪ Finset.Ioc b a := by
    ext col
    simp only [oddColumns, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    by_cases hcb : col ≤ b
    · have hca := hcb.trans hab
      simp [hcb, hca, not_lt_of_ge hcb, Nat.odd_iff]
      omega
    · have hbc := lt_of_not_ge hcb
      have hf := above col hbc
      by_cases hca : col ≤ a
      · simp [hca, hcb, hf, hbc]
        omega
      · simp [hca, hcb, hf, hbc]
  rw [he, Finset.card_union_of_disjoint]
  · simp
  · apply Finset.disjoint_left.mpr
    intro col hc hinterval
    have hbc := (Finset.mem_Ioc.mp hinterval).1
    simp [oddColumns, above col hbc] at hc

private theorem columns_formula (bound : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≥ ·))
    (hb : ∀ x ∈ xs, x ≤ bound) :
    revAltSum xs = (-1 : ℤ) ^ (xs.length - 1) * ((oddColumns bound xs).card : ℤ) := by
  induction xs using List.twoStepInduction with
  | nil => simp [revAltSum, oddColumns]
  | singleton a =>
    have ha := hb a (by simp)
    have he : oddColumns bound [a] = Finset.Icc 1 a := by
      ext col
      by_cases hcol : col ≤ a
      · simp [oddColumns, hcol, hcol.trans ha]
      · simp [oddColumns, hcol]
    simp [revAltSum, he]
  | cons_cons a b xs ih =>
    have hab : b ≤ a := (List.pairwise_cons.mp hs).1 b (by simp)
    have hbxs := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
    have hsorted := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
    have ha := hb a (by simp)
    have hrest := ih hsorted (fun x hx => hb x (by simp [hx]))
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [PartitionSigns.revAltSum_pair, columns_pair bound a b xs ha hab hbxs, hrest]
    push_cast [Nat.cast_sub hab]
    cases xs with
    | nil => simp [oddColumns]
    | cons x ys =>
      simp only [List.length_cons, Nat.add_sub_cancel, pow_succ]
      ring

theorem partition_columns {m : ℕ} (p : Nat.Partition m) :
    R p = (-1 : ℤ) ^ ((sortedParts p).length - 1) * (conjOddParts p : ℤ) := by
  have hparts : (↑(sortedParts p) : Multiset ℕ) = p.parts :=
    Multiset.sort_eq _ _
  have hcols : oddColumns p.parts.sup (sortedParts p) =
      (Finset.Icc 1 p.parts.sup).filter
        (fun j => Odd (p.parts.filter (fun x => j ≤ x)).card) := by
    apply Finset.filter_congr
    intro col _
    simp only [← hparts, Multiset.filter_coe, Multiset.coe_card]
  have hbound : ∀ x ∈ sortedParts p, x ≤ p.parts.sup := by
    intro x hx
    apply Multiset.le_sup
    rw [← hparts]
    exact hx
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  simpa only [R, conjOddParts, hcols] using columns_formula p.parts.sup (sortedParts p) hs hbound

end PartitionColumns
