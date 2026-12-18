import OMAReductions.R_oeis_a341658_R1

-- Step oeis-a341658.R1.H1: hypothesis H1 of reduction oeis-a341658.R1
-- Credit: @JieMing-0625
-- H1 := (13 : ℕ).Prime ∧ (13 ^ 2 - 1).divisors.card = 32 ∧
--   (17 : ℕ).Prime ∧ (17 ^ 2 - 1).divisors.card = 32

theorem OMA.solution : OMA.R_oeis_a341658_R1.H1 := by
  decide