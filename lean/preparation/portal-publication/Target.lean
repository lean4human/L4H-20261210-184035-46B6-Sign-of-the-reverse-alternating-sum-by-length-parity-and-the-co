import Mathlib

-- Section 1: the parts lambda_1 >= lambda_2 >= ... >= lambda_k of a partition,
-- listed in nonincreasing order.
def sortedParts {m : ℕ} (p : Nat.Partition m) : List ℕ := p.parts.sort (· ≥ ·)

-- Section 1: reverse-alternating sum R = sum_{i=1}^k (-1)^(k-i) lambda_i of a finite
-- sequence (R(empty) = 0); the 0-based index i corresponds to i+1, so the exponent
-- k-(i+1) is k-1-i.
def revAltSum (l : List ℕ) : ℤ :=
  ∑ i : Fin l.length, (-1 : ℤ) ^ (l.length - 1 - (i : ℕ)) * (l.get i : ℤ)

-- R(lambda) for a partition.
def R {m : ℕ} (p : Nat.Partition m) : ℤ := revAltSum (sortedParts p)

-- Section 1: C(m) = number of lambda |- m with R(lambda) >= 0.
def countC (m : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition m => 0 ≤ R p)).card

-- Section 1: N(m) = number of lambda |- m with R(lambda) < 0.
def countN (m : ℕ) : ℕ := (Finset.univ.filter (fun p : Nat.Partition m => R p < 0)).card

-- Section 1: O(m), partitions of m of odd length.
def countO (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition m => Odd p.parts.card)).card

-- Section 1: E(m), partitions of m of even length (the empty partition counts).
def countE (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition m => Even p.parts.card)).card

-- Section 1: p(m), the number of partitions of m.
def numPart (m : ℕ) : ℕ := Fintype.card (Nat.Partition m)

-- Lemma 1: o(lambda'), the number of odd parts of the conjugate partition. The parts
-- of lambda' are the column heights (number of i with lambda_i >= j) for 1 <= j <= lambda_1.
def conjOddParts {m : ℕ} (p : Nat.Partition m) : ℕ :=
  ((Finset.Icc 1 p.parts.sup).filter
    (fun j => Odd (p.parts.filter (fun x => j ≤ x)).card)).card

def wishpool_target_prop : Prop :=
  (∀ (m : ℕ) (p : Nat.Partition m),
    (Odd (sortedParts p).length → 0 < R p) ∧
    (Even (sortedParts p).length →
      R p ≤ 0 ∧
      (R p = 0 ↔ ∀ i : ℕ, 2 * i + 1 < (sortedParts p).length →
        (sortedParts p).getD (2 * i) 0 = (sortedParts p).getD (2 * i + 1) 0)) ∧
    (0 < (sortedParts p).length →
      R p = (-1 : ℤ) ^ ((sortedParts p).length - 1) * (conjOddParts p : ℤ))) ∧
  (∀ m : ℕ,
    (countC m : ℤ) = (countO m : ℤ) + (if Even m then (numPart (m / 2) : ℤ) else 0) ∧
    (countN m : ℤ) = (countE m : ℤ) - (if Even m then (numPart (m / 2) : ℤ) else 0))
