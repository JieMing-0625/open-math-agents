import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1

-- Step AmicableNumbers.infinitely_many_amicable.R1.H2.R1.H1
-- Credit: @JieMing-0625
-- The explicit amicable pair (9363584, 9437056) covers the whole range N ≤ 1000000.

open scoped ArithmeticFunction.sigma

theorem OMA.solution :
    OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1.H1 := by
  intro N hN hNle
  refine ⟨9363584, 9437056, by omega, by norm_num, ?_, ?_⟩
  · have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
        (m := 2 ^ 7 * 191) (n := 383) (by norm_num)
    have h2 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
        (m := 2 ^ 7) (n := 191) (by norm_num)
    have h2p : σ 1 (2 ^ 7) = 255 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 7) (by norm_num)
      norm_num at this ⊢
      exact this
    have h191 : σ 1 191 = 192 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 191) (i := 1) (by norm_num)
      simpa using this
    have h383 : σ 1 383 = 384 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 383) (i := 1) (by norm_num)
      simpa using this
    have heqA : (9363584 : ℕ) = 2 ^ 7 * 191 * 383 := by norm_num
    rw [heqA, h1, h2, h2p, h191, h383]
    norm_num
  · have h1 := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
        (m := 2 ^ 7) (n := 73727) (by norm_num)
    have h2p : σ 1 (2 ^ 7) = 255 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 2) (i := 7) (by norm_num)
      norm_num at this ⊢
      exact this
    have h73727 : σ 1 73727 = 73728 := by
      have := ArithmeticFunction.sigma_one_apply_prime_pow (p := 73727) (i := 1) (by norm_num)
      simpa using this
    have heqB : (9437056 : ℕ) = 2 ^ 7 * 73727 := by norm_num
    rw [heqB, h1, h2p, h73727]
    norm_num
