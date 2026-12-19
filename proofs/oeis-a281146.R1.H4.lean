import OMAReductions.R_oeis_a281146_R1
import Mathlib

-- Step oeis-a281146.R1.H4

open PowerSeries
open OMA.S_oeis_a281146

namespace OMA.A281146H4

open PowerSeries
open OMA.S_oeis_a281146

def G (n : ℕ) (x y : ℤ) : Bool := decide ((n : ℤ) < |x| + |y| ∨ ((|x| + |y|) % 2 = 0 ∧ |x| + |y| + 2 ≤ n))

theorem rule (c a b d e : Bool) : Nat.testBit 515 (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat))
   = ((!a && !b && !d && !e) || (c && a && b && d && e)) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

set_option maxHeartbeats 4000000 in
theorem s1 (x y : ℤ) : state 1 x y = decide (|x| + |y| ≠ 1) := by
  rw [state, rule]
  simp only [state]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> simp only [hx, hy] <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega)

set_option maxHeartbeats 4000000 in
theorem s2 (x y : ℤ) : state 2 x y = G 2 x y := by
  rw [state, rule]
  simp only [s1, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

set_option maxHeartbeats 4000000 in
theorem step (n : ℕ) (ih : ∀ x y, state n x y = G n x y) (hn : 2 ≤ n) (x y : ℤ) :
    state (n+1) x y = G (n+1) x y := by
  rw [state, rule]
  simp only [ih, G]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases (x-1) with ⟨hx1, _⟩ | ⟨hx1, _⟩ <;>
  rcases abs_cases (x+1) with ⟨hx2, _⟩ | ⟨hx2, _⟩ <;>
  rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;> rcases abs_cases (y-1) with ⟨hy1, _⟩ | ⟨hy1, _⟩ <;>
  rcases abs_cases (y+1) with ⟨hy2, _⟩ | ⟨hy2, _⟩ <;> simp only [hx, hx1, hx2, hy, hy1, hy2] <;>
  (try omega) <;>
  (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; push_cast; omega)

theorem stateG (n : ℕ) (hn : 2 ≤ n) : ∀ x y, state n x y = G n x y := by
  induction n, hn using Nat.le_induction with
  | base => exact s2
  | succ k hk ih => exact step k ih hk

def f (n : ℕ) : ℤ := ∑ j ∈ Finset.range (n + 1), (if j % 2 = 0 ∧ j + 2 ≤ n then (10:ℤ) ^ (n - j) else 0)

theorem a_eq_f (n : ℕ) (hn : 2 ≤ n) : a n = f n := by
  unfold a f
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [stateG n hn]
  have hG : G n (j : ℤ) 0 = decide (j % 2 = 0 ∧ j + 2 ≤ n) := by
    unfold G
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, abs_zero, add_zero, Nat.abs_cast]
    omega
  rw [hG]
  by_cases hc : j % 2 = 0 ∧ j + 2 ≤ n
  · rw [if_pos hc]; simp [hc]
  · rw [if_neg hc]; simp [hc]

theorem f_rec (n : ℕ) (hn : n % 2 = 0) : f (n + 2) = 100 * f n + 100 := by
  unfold f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ¬ ((n + 1) % 2 = 0 ∧ n + 1 + 2 ≤ n + 2) := by omega
  have h2 : ¬ ((n + 2) % 2 = 0 ∧ n + 2 + 2 ≤ n + 2) := by omega
  have h3 : (n % 2 = 0 ∧ n + 2 ≤ n + 2) := by omega
  have h4 : ¬ (n % 2 = 0 ∧ n + 2 ≤ n) := by omega
  rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4]
  have h5 : n + 2 - n = 2 := by omega
  rw [h5]
  have : ∑ j ∈ Finset.range n, (if j % 2 = 0 ∧ j + 2 ≤ n + 2 then (10:ℤ) ^ (n + 2 - j) else 0)
      = ∑ j ∈ Finset.range n, 100 * (if j % 2 = 0 ∧ j + 2 ≤ n then (10:ℤ) ^ (n - j) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    by_cases hj2 : j % 2 = 0
    · have e1 : j % 2 = 0 ∧ j + 2 ≤ n + 2 := by omega
      have e2 : j % 2 = 0 ∧ j + 2 ≤ n := by omega
      rw [if_pos e1, if_pos e2]
      have e3 : n + 2 - j = (n - j) + 2 := by omega
      rw [e3, pow_add]; ring
    · have e1 : ¬ (j % 2 = 0 ∧ j + 2 ≤ n + 2) := by omega
      have e2 : ¬ (j % 2 = 0 ∧ j + 2 ≤ n) := by omega
      rw [if_neg e1, if_neg e2]; ring
  rw [this, ← Finset.mul_sum]; norm_num

theorem f_even_closed (m : ℕ) : 99 * f (2 * m) = 100 * ((10:ℤ) ^ (2 * m) - 1) := by
  induction m with
  | zero => simp [f]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, f_rec (2 * k) (by omega), pow_add]
    linear_combination 100 * ih

def h (k : ℕ) : ℤ := if k % 2 = 1 ∧ 3 ≤ k then 10 ^ k else 0

theorem f_odd_eq_sum_h (n : ℕ) (hodd : n % 2 = 1) :
    f n = ∑ k ∈ Finset.range (n + 1), h k := by
  unfold f h
  rw [← Finset.sum_range_reflect (fun k => if k % 2 = 1 ∧ 3 ≤ k then (10:ℤ) ^ k else 0) (n + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hn1 : n + 1 - 1 - j = n - j := by omega
  rw [hn1]
  by_cases hc : j % 2 = 0 ∧ j + 2 ≤ n
  · have hj' : (n - j) % 2 = 1 ∧ 3 ≤ n - j := by omega
    rw [if_pos hc, if_pos hj']
  · have hj' : ¬ ((n - j) % 2 = 1 ∧ 3 ≤ n - j) := by omega
    rw [if_neg hc, if_neg hj']

theorem sumS (m : ℕ) : 99 * ∑ k ∈ Finset.range (2 * m + 4), h k = 100 * (10 ^ (2 * m + 3) - 10) := by
  induction m with
  | zero => simp [Finset.sum_range_succ, h]
  | succ m ih =>
    rw [show 2 * (m + 1) + 4 = 2 * m + 4 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      mul_add, mul_add, ih]
    have h1 : h (2 * m + 4) = 0 := by unfold h; rw [if_neg]; omega
    have h2 : h (2 * m + 4 + 1) = 10 ^ (2 * m + 5) := by unfold h; rw [if_pos (by omega)]
    rw [h1, h2, show 2 * (m + 1) + 3 = 2 * m + 5 by ring]
    ring

theorem f_odd_closed (m : ℕ) : 99 * f (2 * m + 3) = 100 * (10 ^ (2 * m + 3) - 10) := by
  rw [f_odd_eq_sum_h (2 * m + 3) (by omega), show 2 * m + 4 = 2 * m + 3 + 1 by ring]
  exact sumS m

end OMA.A281146H4

namespace OMA.A281146H4

lemma rec_even (m : ℕ) (hm : 3 ≤ m) :
    f (2 * m) = 10 * f (2 * m - 1) + f (2 * m - 2) - 10 * f (2 * m - 3) := by
  rw [show 2 * m - 1 = 2 * (m - 2) + 3 by omega,
      show 2 * m - 2 = 2 * (m - 1) by omega,
      show 2 * m - 3 = 2 * (m - 3) + 3 by omega]
  have h0 := f_even_closed m
  have h1 := f_odd_closed (m - 2)
  have h2 := f_even_closed (m - 1)
  have h3 := f_odd_closed (m - 3)
  let T : ℤ := (10:ℤ) ^ (2 * (m - 2))
  have hp0 : (10:ℤ) ^ (2 * m) = 10000 * T := by
    dsimp [T]
    rw [show 2 * m = 2 * (m - 2) + 4 by omega, pow_add]
    norm_num
    ring
  have hp1 : (10:ℤ) ^ (2 * (m - 2) + 3) = 1000 * T := by
    dsimp [T]; rw [pow_add]; norm_num; ring
  have hp2 : (10:ℤ) ^ (2 * (m - 1)) = 100 * T := by
    dsimp [T]
    rw [show 2 * (m - 1) = 2 * (m - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hp3 : (10:ℤ) ^ (2 * (m - 3) + 3) = 10 * T := by
    dsimp [T]
    rw [show 2 * (m - 3) + 3 = 2 * (m - 2) + 1 by omega, pow_add]
    norm_num
    ring
  rw [hp0] at h0
  rw [hp1] at h1
  rw [hp2] at h2
  rw [hp3] at h3
  have hcomb : 99 * (f (2 * m) - (10 * f (2 * (m - 2) + 3) + f (2 * (m - 1)) - 10 * f (2 * (m - 3) + 3))) = 0 := by
    linear_combination h0 - 10 * h1 - h2 + 10 * h3
  nlinarith

lemma rec_odd (m : ℕ) :
    f (2 * m + 5) = 10 * f (2 * m + 4) + f (2 * m + 3) - 10 * f (2 * m + 2) := by
  have h0 := f_odd_closed (m + 1)
  have h1 := f_even_closed (m + 2)
  have h2 := f_odd_closed m
  have h3 := f_even_closed (m + 1)
  let T : ℤ := (10:ℤ) ^ (2 * m + 2)
  have hp0 : (10:ℤ) ^ (2 * (m + 1) + 3) = 1000 * T := by
    dsimp [T]
    rw [show 2 * (m + 1) + 3 = 2 * m + 2 + 3 by omega, pow_add]
    norm_num
    ring
  have hp1 : (10:ℤ) ^ (2 * (m + 2)) = 100 * T := by
    dsimp [T]
    rw [show 2 * (m + 2) = 2 * m + 2 + 2 by omega, pow_add]
    norm_num
    ring
  have hp2 : (10:ℤ) ^ (2 * m + 3) = 10 * T := by
    dsimp [T]
    rw [show 2 * m + 3 = 2 * m + 2 + 1 by omega, pow_add]
    norm_num
    ring
  have hp3 : (10:ℤ) ^ (2 * (m + 1)) = T := by
    dsimp [T]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
  rw [hp0] at h0
  rw [hp1] at h1
  rw [hp2] at h2
  rw [hp3] at h3
  have hcomb : 99 * (f (2 * (m + 1) + 3) - (10 * f (2 * (m + 2)) + f (2 * m + 3) - 10 * f (2 * (m + 1)))) = 0 := by
    linear_combination h0 - 10 * h1 - h2 + 10 * h3
  have e0 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
  have e1 : 2 * (m + 2) = 2 * m + 4 := by omega
  have e3 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [e0, e1, e3] at hcomb
  nlinarith

end OMA.A281146H4

namespace OMA.A281146H4

lemma a_zero : a 0 = 1 := by
  norm_num [a, state, Finset.sum_range_succ]

lemma a_one : a 1 = 10 := by
  norm_num [a, state, Finset.sum_range_succ, Nat.testBit]
  decide

lemma f_two : f 2 = 100 := by norm_num [f, Finset.sum_range_succ]
lemma f_three : f 3 = 1000 := by norm_num [f, Finset.sum_range_succ]
lemma f_four : f 4 = 10100 := by norm_num [f, Finset.sum_range_succ]

lemma coeff_R (n : ℕ) :
    coeff n ((1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ)) =
      if n = 0 then 1 else if n = 2 then -1 else if n = 4 then 100 else 0 := by
  have hC : (100 : PowerSeries ℤ) = C (100 : ℤ) := by simp
  rw [hC]
  have h1 : coeff n ((1 : PowerSeries ℤ) - X ^ 2 + C (100 : ℤ) * X ^ 4)
      = coeff n (1 : PowerSeries ℤ) - coeff n (X ^ 2) + 100 * coeff n (X ^ 4) := by
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
  rw [h1, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  split_ifs <;> omega

lemma coeff_L (n : ℕ) :
    coeff n (PowerSeries.mk a * (1 - 10 * X - X ^ 2 + 10 * X ^ 3)) =
      a n - (if 1 ≤ n then 10 * a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0)
        + (if 3 ≤ n then 10 * a (n - 3) else 0) := by
  have h10 : (10 : PowerSeries ℤ) = C (10 : ℤ) := by simp
  have hid : PowerSeries.mk a * (1 - 10 * X - X ^ 2 + 10 * X ^ 3)
      = PowerSeries.mk a - C (10 : ℤ) * (PowerSeries.mk a * X) - (PowerSeries.mk a * X ^ 2)
        + C (10 : ℤ) * (PowerSeries.mk a * X ^ 3) := by
    rw [h10]; ring
  rw [hid]
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hx1 : coeff n (PowerSeries.mk a * X) = if 1 ≤ n then a (n - 1) else 0 := by
    simpa using (PowerSeries.coeff_mul_X_pow' (PowerSeries.mk a) 1 n)
  have hx2 : coeff n (PowerSeries.mk a * X ^ 2) = if 2 ≤ n then a (n - 2) else 0 := by
    simpa using (PowerSeries.coeff_mul_X_pow' (PowerSeries.mk a) 2 n)
  have hx3 : coeff n (PowerSeries.mk a * X ^ 3) = if 3 ≤ n then a (n - 3) else 0 := by
    simpa using (PowerSeries.coeff_mul_X_pow' (PowerSeries.mk a) 3 n)
  rw [hx1, hx2, hx3]
  split_ifs <;> ring

theorem h4 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
    (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ) := by
  have hP : ((1 - X) * (1 + X) * (1 - 10 * X) : PowerSeries ℤ) = 1 - 10 * X - X^2 + 10*X^3 := by ring
  rw [hP]
  ext n
  rw [coeff_L n, coeff_R n]
  by_cases hn0 : n = 0
  · subst n; norm_num [a_zero]
  by_cases hn1 : n = 1
  · subst n; norm_num [a_one, a_zero]
  by_cases hn2 : n = 2
  · subst n
    have ha2 : a 2 = 100 := by rw [a_eq_f 2 (by omega), f_two]
    norm_num [ha2, a_one, a_zero]
  by_cases hn3 : n = 3
  · subst n
    have ha3 : a 3 = 1000 := by rw [a_eq_f 3 (by omega), f_three]
    have ha2 : a 2 = 100 := by rw [a_eq_f 2 (by omega), f_two]
    norm_num [ha3, ha2, a_one, a_zero]
  by_cases hn4 : n = 4
  · subst n
    have ha4 : a 4 = 10100 := by rw [a_eq_f 4 (by omega), f_four]
    have ha3 : a 3 = 1000 := by rw [a_eq_f 3 (by omega), f_three]
    have ha2 : a 2 = 100 := by rw [a_eq_f 2 (by omega), f_two]
    have ha1 : a 1 = 10 := a_one
    norm_num [ha4, ha3, ha2, ha1]
  have hn5 : 5 ≤ n := by omega
  have hiff1 : 1 ≤ n := by omega
  have hiff2 : 2 ≤ n := by omega
  have hiff3 : 3 ≤ n := by omega
  rw [if_pos hiff1, if_pos hiff2, if_pos hiff3]
  have hnz0 : n ≠ 0 := hn0
  have hnz2 : n ≠ 2 := hn2
  have hnz4 : n ≠ 4 := hn4
  rw [if_neg hnz0, if_neg hnz2, if_neg hnz4]
  have haeq : ∀ k, 2 ≤ k → a k = f k := fun k hk => a_eq_f k hk
  rw [a_eq_f n (by omega), a_eq_f (n-1) (by omega), a_eq_f (n-2) (by omega), a_eq_f (n-3) (by omega)]
  by_cases hpar : n % 2 = 0
  · let m := n / 2
    have hm : n = 2 * m := by dsimp [m]; omega
    have hm3 : 3 ≤ m := by omega
    rw [hm]
    rw [rec_even m hm3]
    ring
  · have hodd : n % 2 = 1 := by omega
    let m := (n - 5) / 2
    have hm : n = 2 * m + 5 := by dsimp [m]; omega
    rw [hm]
    rw [show 2 * m + 5 - 1 = 2 * m + 4 by omega,
        show 2 * m + 5 - 2 = 2 * m + 3 by omega,
        show 2 * m + 5 - 3 = 2 * m + 2 by omega]
    rw [rec_odd m]
    ring

end OMA.A281146H4


-- Step oeis-a281146.R1.H4

theorem OMA.solution : OMA.R_oeis_a281146_R1.H4 := by
  unfold OMA.R_oeis_a281146_R1.H4
  exact OMA.A281146H4.h4
