import PartitionSigns

namespace PartitionDoubling

open PartitionSigns

private def duplicate : List ℕ → List ℕ
  | [] => []
  | x :: xs => x :: x :: duplicate xs

private theorem duplicate_multiset (xs : List ℕ) :
    (↑(duplicate xs) : Multiset ℕ) = (↑xs : Multiset ℕ) + (↑xs : Multiset ℕ) := by
  induction xs with
  | nil => simp [duplicate]
  | cons x xs ih =>
    change x ::ₘ x ::ₘ (↑(duplicate xs) : Multiset ℕ) =
      (x ::ₘ (↑xs : Multiset ℕ)) + (x ::ₘ (↑xs : Multiset ℕ))
    rw [ih, Multiset.cons_add, Multiset.add_cons]

private theorem mem_duplicate {x : ℕ} {xs : List ℕ} :
    x ∈ duplicate xs ↔ x ∈ xs := by
  change x ∈ (↑(duplicate xs) : Multiset ℕ) ↔ x ∈ (↑xs : Multiset ℕ)
  simp [duplicate_multiset]

private theorem duplicate_sorted {xs : List ℕ} (h : xs.Pairwise (· ≥ ·)) :
    (duplicate xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => simp [duplicate]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h
    simpa [duplicate, List.pairwise_cons, mem_duplicate] using
      And.intro hx (ih ht)

private theorem duplicate_paired (xs : List ℕ) :
    Even (duplicate xs).length ∧ PairEqual (duplicate xs) := by
  induction xs with
  | nil => simp [duplicate, PairEqual]
  | cons x xs ih =>
    constructor
    · simp only [duplicate, List.length_cons]
      rw [Nat.even_iff] at *
      omega
    · exact (pairEqual_cons_cons _ _ _).2 ⟨rfl, ih.2⟩

private theorem paired_has_half (xs : List ℕ) (heven : Even xs.length) (hp : PairEqual xs) :
    ∃ ys, duplicate ys = xs := by
  induction xs using List.twoStepInduction with
  | nil => exact ⟨[], rfl⟩
  | singleton x => simp at heven
  | cons_cons a b xs ih =>
    obtain ⟨hab, htail⟩ := (pairEqual_cons_cons _ _ _).1 hp
    subst b
    have he : Even xs.length := by
      simp only [List.length_cons] at heven
      rw [Nat.even_iff] at *
      omega
    obtain ⟨ys, rfl⟩ := ih he htail
    exact ⟨a :: ys, rfl⟩

private theorem sortedParts_multiset {m : ℕ} (p : Nat.Partition m) :
    (↑(sortedParts p) : Multiset ℕ) = p.parts := Multiset.sort_eq _ _

theorem zero_is_double {m : ℕ} {p : Nat.Partition m} (hz : R p = 0) :
    ∃ q : Nat.Partition (m / 2), Even m ∧ q.parts + q.parts = p.parts := by
  have he : Even (sortedParts p).length := by
    rw [← Nat.not_odd_iff_even]
    intro ho
    have hpos := (partition_parity p).1 ho
    omega
  have hp := ((partition_parity p).2 he).2.mp hz
  obtain ⟨ys, hys⟩ := paired_has_half (sortedParts p) he hp
  have hparts : (↑ys : Multiset ℕ) + ↑ys = p.parts := by
    rw [← duplicate_multiset, hys, sortedParts_multiset]
  have hsum := congrArg Multiset.sum hparts
  rw [Multiset.sum_add, p.parts_sum] at hsum
  refine ⟨⟨↑ys, ?_, by omega⟩, ?_, hparts⟩
  · intro x hx
    apply p.parts_pos
    rw [← hparts, Multiset.mem_add]
    exact Or.inl hx
  · exact ⟨(↑ys : Multiset ℕ).sum, hsum.symm⟩

private def doublePartition (m : ℕ) (he : Even m) (q : Nat.Partition (m / 2)) :
    Nat.Partition m where
  parts := q.parts + q.parts
  parts_pos := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h <;> exact q.parts_pos h
  parts_sum := by
    rw [Multiset.sum_add, q.parts_sum]
    rw [Nat.even_iff] at he
    omega

private theorem double_has_zero {m : ℕ} (he : Even m) (q : Nat.Partition (m / 2)) :
    R (doublePartition m he q) = 0 := by
  let p := doublePartition m he q
  have hp : (↑(duplicate (sortedParts q)) : Multiset ℕ) = (↑(sortedParts p) : Multiset ℕ) := by
    rw [duplicate_multiset, sortedParts_multiset, sortedParts_multiset]
    rfl
  have hs : duplicate (sortedParts q) = sortedParts p :=
    List.Perm.eq_of_pairwise' (duplicate_sorted (Multiset.pairwise_sort q.parts (· ≥ ·)))
      (Multiset.pairwise_sort p.parts (· ≥ ·)) (Multiset.coe_eq_coe.mp hp)
  have hpair := duplicate_paired (sortedParts q)
  rw [hs] at hpair
  exact ((partition_parity p).2 hpair.1).2.mpr hpair.2

theorem card_zero_even (m : ℕ) (he : Even m) :
    (Finset.univ.filter (fun p : Nat.Partition m => R p = 0)).card = numPart (m / 2) := by
  classical
  let embed : Nat.Partition (m / 2) ↪ {p : Nat.Partition m // R p = 0} :=
    ⟨fun q => ⟨doublePartition m he q, double_has_zero he q⟩, by
      intro x y h
      have hp := congrArg (fun q : {p : Nat.Partition m // R p = 0} => q.val.parts) h
      change x.parts + x.parts = y.parts + y.parts at hp
      apply Nat.Partition.ext
      apply Multiset.ext.mpr
      intro a
      have hc := congrArg (Multiset.count a) hp
      rw [Multiset.count_add, Multiset.count_add] at hc
      omega⟩
  have hs : Function.Surjective embed := by
    intro p
    obtain ⟨q, _, hq⟩ := zero_is_double p.property
    exact ⟨q, Subtype.ext (Nat.Partition.ext hq)⟩
  rw [← Fintype.card_subtype (fun p : Nat.Partition m => R p = 0), numPart]
  exact (Fintype.card_congr (Equiv.ofBijective embed ⟨embed.injective, hs⟩)).symm

end PartitionDoubling
