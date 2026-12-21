import OMAReductions.R_oeis_a284024_R1_H2_R1_H1_R1

-- Step oeis-a284024.R1.H2.R1.H1.R1.H1: finite base window for the Rule 782 clock
-- Credit: @JieMing-0625

open OMA.S_oeis_a284024
open OMA.R_oeis_a284024_R1.Rule782 (cell_eq_gridVal)

private lemma evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j =
      (782 : ℕ).testBit ((cell 782 t i j).toNat +
        2 * ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
          (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

private lemma evolve_at (t u : ℕ) (hu : u = t + 1) (i j : ℤ) :
    cell 782 u i j =
      (782 : ℕ).testBit ((cell 782 t i j).toNat +
        2 * ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
          (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := by
  subst u
  exact evolve t i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a284024_R1_H2_R1_H1_R1.H1 := by
  intro t ht₁ ht₂ ht₃
  have ht : t = 25 := by omega
  subst t
  simp only [evolve_at 24 25 rfl, evolve_at 23 24 rfl, evolve_at 22 23 rfl,
    cell_eq_gridVal 22 le_rfl]
  decide
