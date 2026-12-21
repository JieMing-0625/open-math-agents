import OMAReductions.R_oeis_a084562_R1

-- Step oeis-a084562.R1.H1: hypothesis H1 of reduction oeis-a084562.R1
-- Credit: @JieMing-0625
-- H1 := ∀ n : ℕ, Even n → n ≤ 2000 →
--   (OMA.S_oeis_a084562.numPartitions n ≤ 2 ↔
--     n ∈ ({2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68} : Finset ℕ))

namespace OMA.A084562H1

open OMA.S_oeis_a084562

/-- Fast bounded-trial primality test for numbers up to 2000. -/
def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range 45).all (fun d => decide (d < 2) || decide (n < d * d) || decide (n % d ≠ 0))

/-- Fast version of `numPartitions`, using only the half range and `isPrimeFast`. -/
def fastNumPartitions (n : ℕ) : ℕ :=
  ((Finset.range (n / 2 + 1)).filter
    (fun p => isPrimeFast p = true ∧ p % 2 = 1 ∧
      isPrimeFast (n - p) = true ∧ (n - p) % 2 = 1 ∧ p ≤ n - p)).card

private lemma isPrimeFast_all :
    (List.range 2001).all (fun n => decide (isPrimeFast n = true ↔ n.Prime)) = true := by
  decide +kernel

private lemma isPrimeFast_iff (n : ℕ) (hn : n ≤ 2000) :
    isPrimeFast n = true ↔ n.Prime := by
  have h := (List.all_eq_true.mp isPrimeFast_all) n
    (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact of_decide_eq_true h

private lemma fastNumPartitions_eq (n : ℕ) (hn : n ≤ 2000) :
    fastNumPartitions n = numPartitions n := by
  unfold fastNumPartitions numPartitions
  let P : ℕ → Prop := fun p =>
    p.Prime ∧ Odd p ∧ (n - p).Prime ∧ Odd (n - p) ∧ p ≤ n - p
  let Q : ℕ → Prop := fun p =>
    isPrimeFast p = true ∧ p % 2 = 1 ∧
      isPrimeFast (n - p) = true ∧ (n - p) % 2 = 1 ∧ p ≤ n - p
  have hdom : (Finset.range (n + 1)).filter P = (Finset.range (n / 2 + 1)).filter P := by
    apply Finset.ext
    intro p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hpr, ho, hpr2, ho2, hle⟩
      exact ⟨by omega, hpr, ho, hpr2, ho2, hle⟩
    · rintro ⟨hp, hpr, ho, hpr2, ho2, hle⟩
      exact ⟨by omega, hpr, ho, hpr2, ho2, hle⟩
  rw [hdom]
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hp_le : p ≤ 2000 := by
    have := (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    omega
  have hnp_le : n - p ≤ 2000 := le_trans (Nat.sub_le n p) hn
  constructor
  · rintro ⟨hpr, ho, hpr2, ho2, hle⟩
    exact ⟨(isPrimeFast_iff p hp_le).mpr hpr, (Nat.odd_iff.mp ho),
      (isPrimeFast_iff (n - p) hnp_le).mpr hpr2, (Nat.odd_iff.mp ho2), hle⟩
  · rintro ⟨hpr, ho, hpr2, ho2, hle⟩
    exact ⟨(isPrimeFast_iff p hp_le).mp hpr, (Nat.odd_iff.mpr ho),
      (isPrimeFast_iff (n - p) hnp_le).mp hpr2, (Nat.odd_iff.mpr ho2), hle⟩

private def goodSet : Finset ℕ := {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 28, 32, 38, 68}

private lemma check_all :
    (List.range 2001).all (fun n =>
      (! decide (Even n)) ||
        (decide (fastNumPartitions n ≤ 2) == decide (n ∈ goodSet))) = true := by
  decide +kernel

end OMA.A084562H1

theorem OMA.solution : OMA.R_oeis_a084562_R1.H1 := by
  intro n hn hle
  rw [← OMA.A084562H1.fastNumPartitions_eq n hle]
  have hall := (List.all_eq_true.mp OMA.A084562H1.check_all) n
    (List.mem_range.mpr (Nat.lt_succ_of_le hle))
  have hEven : decide (Even n) = true := decide_eq_true hn
  simp only [hEven, Bool.not_true, Bool.false_or, Bool.beq_eq_decide_eq,
    decide_eq_decide] at hall
  exact hall
