import OMAReductions.R_arxiv_2305_17864_R1
import Mathlib

-- Step arxiv-2305.17864.R1.H1: hypothesis H1 of reduction arxiv-2305.17864.R1
-- Credit: @JieMing-0625
-- H1 := ¬ Conjecture62

open OMA.S_arxiv_2305_17864

set_option maxRecDepth 200000 in
private theorem laguerre_value :
    twiceLaguerre 2 4 109 = -27611267240214101330 := by
  decide

theorem OMA.solution : OMA.R_arxiv_2305_17864_R1.H1 := by
  intro h
  have hth : laguerreThreshold 2 4 ≤ 109 := by
    decide
  have hnonneg := h 2 4 109 (Or.inr rfl) (by norm_num) (by norm_num) hth
  have hneg : twiceLaguerre 2 4 109 < 0 := by
    rw [laguerre_value]
    norm_num
  exact (not_lt_of_ge hnonneg) hneg
