import OMAReductions.R_oeis_a279141_R1_H1_R2_H1_R1

open OMA.S_oeis_a279141
open OMA.R_oeis_a279141_R1 (mirrorX mirrorY outside)

private def table (t : ℕ) : ℕ := match t with
    | 0 => 0x1
    | 1 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffc
    | 2 => 0x40000000000005
    | 3 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff3fffffd7fffff0
    | 4 => 0x1000000000000040000000000015
    | 5 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffcffffffdffffff3fffff57ffffc0
    | 6 => 0x40000000000005000000400000440000040000055
    | 7 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff3fffffd7fffff0fffffd1fffff13ffffd17ffff00
    | 8 => 0x100000000000004000000000000500000060000044000004000015d
    | 9 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffcffffffdffffff3fffffd7fffff1fffffd5fffff17ffff557fffc14
    | 10 => 0x40000000000005000000400000040000000000004000000000004400000400000541
    | 11 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff3fffffd7fffff0ffffff1ffffff3fffffd7fffff1ffffdd7ffff11ffffd177fff01c
    | 12 => 0x10000000000000400000000000150000006000001400000000001050000000000054400004000015d5
    | 13 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffcffffffdffffff3fffff57ffffc1fffffd5fffffc7ffff7d7fffc70ffffd55ffff013fff5557ffc140
    | 14 => 0x40000000000005000000400000440000040000054000000000004100000040000505000044000045440004000005415
    | 15 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff3fffffd7fffff0fffffd1fffff13ffffd17ffff01ffffd57ffff1c7fffd717fff050fffd115fff1013ffd1557ff01c0
    | 16 => 0x1000000000000040000000000005000000600000440000040000055000004400004540000440000545000044000045440004400015d55
    | 17 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffcffffffdffffff3fffffd7fffff1fffffd5fffff17ffffd17ffff00ffffd11ffff103fffd117fff010fffd115fff1013ff55157fc1400
    | 18 => 0x400000000000050000004000000400000000000040000000000004000000400000550000046000045400004400005450000440004454400404000541d5
    | 19 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffdffffff3fffffd7fffff0ffffff1ffffff3fffffd7fffff1fffffd7fffff1fffffd17ffff01ffffd15ffff107fffd117fff010ffdd115ff11013fd17557f01d40
    | 20 => 0x100000000000004000000000001500000060000014000000000000500000000000054000005000005400000400000450000044001054500004400055544004100015d415
    | 21 => 0x1ffffffffffffffffffffffffffffffffffffffff7fffffcffffffdffffff3fffff57ffffc1fffffd5fffffc7fffffd7fffff0fffffd5fffff03ffffd07ffff01ffffd17ffff107ff7d117fc7010ffd5115ff00013f554557c141c0
    | 22 => 0x4000000000000500000040000044000004000005400000000000010000004000000500000000000054000007000005500000440040454000044005054500444400455d440401400541555
    | 23 => 0x1ffffffffffffffffffffffffffdffffff3fffffd7fffff0fffffd1fffff13ffffd17ffff01fffff57fffffc7fffff17fffff0fffffd5fffff13ffffd57ffff04ffdfd11ff1f103fd7d117f05010fd11515f101413d15515701c000
    | 24 => 0x10000000000000400000000000050000006000004400000400001550000044000015400001400000150000000000004400000000100510000046005045400504400555450044040045414404404015d55d5
    | 25 => 0x1fffffffffffff7fffffcffffffdffffff3fffffd7fffff1fffffd5fffff17ffff517fffc00ffffd11ffffc03ffffc17ffffc0fffffd5fffff13ff7fd77fc7f05ffd7d15ff07107fd05117f00010fd11515f101c135515554140140
    | 26 => 0x40000000000005000000400000040000000000004000000000004400000440000555000004600001d400001c000001500000400040054000005005005400400400050450007444005754500444404455544404100541d415
    | _ => 0

private def preview (t : ℕ) (x y : ℤ) : Bool :=
  if t = 0 then decide (x = 0 ∧ y = 0)
  else if (t : ℤ) < |x| + |y| then decide (t % 2 = 1)
  else (table t).testBit (27 * x.natAbs + y.natAbs)

private def step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  (137 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat +
    (f (x - 1) y).toNat + (f x (y + 1)).toNat + (f x (y - 1)).toNat))

private theorem preview_abs (t : ℕ) (x y : ℤ) : preview t |x| |y| = preview t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp [preview, abs_of_nonneg, abs_of_nonpos, hx, hy]

private theorem seed_abs (t : ℕ) (x y : ℤ) : cell 137 t |x| |y| = cell 137 t x y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy, mirrorX, mirrorY]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem checked : ∀ (t : Fin 26) (i j : Fin 27)
    (h : i.val + j.val ≤ t.val + 1),
    step (preview t.val) i j = preview (t.val + 1) i j := by
  decide +kernel

private theorem cell_preview (t : ℕ) (ht : t ≤ 26) : cell 137 t = preview t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x y
    rw [← seed_abs (t + 1) x y, ← preview_abs (t + 1) x y]
    by_cases h : ((t + 1 : ℕ) : ℤ) < |x| + |y|
    · rw [outside (t + 1) _ _ (by simpa only [abs_abs] using h)]
      simp only [preview, Nat.succ_ne_zero, if_false, abs_abs, h, if_true]
    · have hx : x.natAbs < 27 := by
        have he := Int.natCast_natAbs x
        have hp := abs_nonneg y
        omega
      have hy : y.natAbs < 27 := by
        have he := Int.natCast_natAbs y
        have hp := abs_nonneg x
        omega
      rw [show cell 137 (t + 1) |x| |y| = step (cell 137 t) |x| |y| from rfl,
        ih (by omega)]
      have hcond : x.natAbs + y.natAbs ≤ t + 1 := by
        have hx' := Int.natCast_natAbs x
        have hy' := Int.natCast_natAbs y
        omega
      simpa only [Int.natCast_natAbs] using
        checked ⟨t, by omega⟩ ⟨x.natAbs, hx⟩ ⟨y.natAbs, hy⟩ hcond

theorem OMA.solution : OMA.R_oeis_a279141_R1_H1_R2_H1_R1.H1 := by
  intro t x hx hxt ht
  have hx9 : x ≤ 9 := by omega
  rw [cell_preview (t + 2) (by omega), cell_preview t (by omega)]
  interval_cases x <;> try omega
  all_goals (interval_cases t <;> decide +kernel)
