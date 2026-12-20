import Target

namespace PartitionSigns

private theorem revAltSum_cons (a : ℕ) (xs : List ℕ) :
    revAltSum (a :: xs) = (-1 : ℤ) ^ xs.length * (a : ℤ) + revAltSum xs := by
  let f (i : Fin (xs.length + 1)) : ℤ :=
    (-1 : ℤ) ^ (xs.length - (i : ℕ)) * ((a :: xs).get i : ℤ)
  change (∑ i, f i) = _
  rw [Fin.sum_univ_succ f]
  unfold f revAltSum
  simp only [List.length_cons, Fin.val_zero, Nat.sub_zero,
    List.get_eq_getElem, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  omega

theorem revAltSum_pair (a b : ℕ) (xs : List ℕ) :
    revAltSum (a :: b :: xs) =
      (-1 : ℤ) ^ xs.length * ((b : ℤ) - a) + revAltSum xs := by
  rw [revAltSum_cons, revAltSum_cons]
  simp only [List.length_cons, pow_succ]
  ring

def PairEqual (xs : List ℕ) : Prop :=
  ∀ i : ℕ, 2 * i + 1 < xs.length → xs.getD (2 * i) 0 = xs.getD (2 * i + 1) 0

theorem pairEqual_cons_cons (a b : ℕ) (xs : List ℕ) :
    PairEqual (a :: b :: xs) ↔ a = b ∧ PairEqual xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have he := h (i + 1) (by simp only [List.length_cons]; omega)
    simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
      show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega] using he
  · rintro ⟨rfl, h⟩ i hi
    cases i with
    | zero => simp
    | succ i =>
      simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
        using h i (by simp only [List.length_cons] at hi; omega)

private theorem parity (xs : List ℕ) (hs : xs.Pairwise (· ≥ ·))
    (hp : ∀ x ∈ xs, 0 < x) :
    (Odd xs.length → 0 < revAltSum xs) ∧
    (Even xs.length → revAltSum xs ≤ 0 ∧ (revAltSum xs = 0 ↔ PairEqual xs)) := by
  induction xs using List.twoStepInduction with
  | nil => simp [revAltSum, PairEqual]
  | singleton a =>
    have ha := hp a (by simp)
    simpa [revAltSum_cons, revAltSum] using ha
  | cons_cons a b xs ih =>
    have hab : b ≤ a := (List.pairwise_cons.mp hs).1 b (by simp)
    have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
    obtain ⟨ho, he⟩ := ih htail (fun x hx => hp x (by simp [hx]))
    rw [revAltSum_pair, pairEqual_cons_cons]
    simp only [List.length_cons]
    constructor
    · intro h
      have hodd : Odd xs.length := by rw [Nat.odd_iff] at h ⊢; omega
      rw [hodd.neg_one_pow]
      have hpos := ho hodd
      linarith
    · intro h
      have heven : Even xs.length := by rw [Nat.even_iff] at h ⊢; omega
      rw [heven.neg_one_pow]
      obtain ⟨hn, hz⟩ := he heven
      have hnonpos : (b : ℤ) - a ≤ 0 := by exact sub_nonpos.mpr (by exact_mod_cast hab)
      simp only [one_mul]
      refine ⟨by linarith, ?_⟩
      constructor
      · intro hzero
        refine ⟨by omega, hz.mp (by linarith)⟩
      · rintro ⟨rfl, hall⟩
        rw [sub_self, zero_add, hz.mpr hall]

theorem partition_parity {m : ℕ} (p : Nat.Partition m) :
    (Odd (sortedParts p).length → 0 < R p) ∧
    (Even (sortedParts p).length → R p ≤ 0 ∧
      (R p = 0 ↔ ∀ i : ℕ, 2 * i + 1 < (sortedParts p).length →
        (sortedParts p).getD (2 * i) 0 = (sortedParts p).getD (2 * i + 1) 0)) := by
  have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hpos : ∀ x ∈ sortedParts p, 0 < x := by
    intro x hx
    exact p.parts_pos (by simpa [sortedParts, ← Multiset.mem_coe, Multiset.sort_eq] using hx)
  exact parity (sortedParts p) hs hpos

end PartitionSigns
