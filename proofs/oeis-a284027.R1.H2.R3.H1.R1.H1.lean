import OMAReductions.R_oeis_a284027_R1_H2_R3_H1_R1

-- Step oeis-a284027.R1.H2.R3.H1.R1.H1: finite base window
-- Credit: @JieMing-0625

open OMA.S_oeis_a284027
open OMA.R_oeis_a284027_R1 (cell_succ cell_eq_gridVal)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a284027_R1_H2_R3_H1_R1.H1 := by
  intro t h22 h28 hmod
  have ht : t = 25 := by omega
  subst t
  simp only [cell_succ, cell_eq_gridVal 22 le_rfl]
  decide
