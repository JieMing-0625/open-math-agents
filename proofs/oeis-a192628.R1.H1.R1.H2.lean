import OMAReductions.R_oeis_a192628_R1_H1_R1

-- Step oeis-a192628.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a192628.R1.H1.R1
-- Credit: @JieMing-0625

open PowerSeries
open OMA.S_oeis_a192628


private noncomputable abbrev Sig : PowerSeries (ZMod 2) := OMA.S_oeis_a192628.Sigma

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) =
      if 2 ∣ n then PowerSeries.coeff (n / 2) f else 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hsq : f ^ 2 = (f.expand 2 (by norm_num)).map (frobenius (ZMod 2) 2) := by
    exact (MvPowerSeries.map_frobenius_expand (p := 2) (hp := by norm_num) (f := f)).symm
  rw [hsq]
  have hfrob : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := ZMod.frobenius_zmod 2
  rw [hfrob]
  change PowerSeries.coeff n ((f.expand 2 (by norm_num) : PowerSeries (ZMod 2))) = _
  rw [PowerSeries.coeff_expand]


private lemma cast_zmod2_eq_ite_odd (d : ℕ) :
    (d : ZMod 2) = if Odd d then 1 else 0 := by
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | h
  · have hno : ¬ Odd (k + k) := Nat.not_odd_iff_even.mpr ⟨k, rfl⟩
    rw [if_neg hno, Nat.cast_add]
    exact CharTwo.add_self_eq_zero (k : ZMod 2)
  · obtain ⟨k, rfl⟩ := h
    have hyes : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [if_pos hyes, Nat.cast_add, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
    norm_num

private lemma sigma_cast_eq_filter_card (n : ℕ) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ZMod 2) =
      (((n.divisors.filter Odd).card : ℕ) : ZMod 2) := by
  rw [ArithmeticFunction.sigma_one_apply]
  push_cast
  calc
    (∑ d ∈ n.divisors, (d : ZMod 2))
        = ∑ d ∈ n.divisors, (if Odd d then (1 : ZMod 2) else 0) := by
          apply Finset.sum_congr rfl
          intro d _
          exact cast_zmod2_eq_ite_odd d
    _ = ∑ d ∈ n.divisors.filter Odd, (1 : ZMod 2) := by
          rw [Finset.sum_filter]
    _ = (((n.divisors.filter Odd).card : ℕ) : ZMod 2) := by
          simp

private lemma odd_divisors_two_mul (m : ℕ) :
    (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdvd, hne⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    exact (hodd.coprime_two_right.dvd_mul_left).mp hdvd
  · rintro ⟨⟨hdvd, hne⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    exact dvd_mul_of_dvd_right hdvd 2

private lemma sigma_cast_two_mul (m : ℕ) :
    ((ArithmeticFunction.sigma 1 (2 * m) : ℕ) : ZMod 2) =
      ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 2) := by
  rw [sigma_cast_eq_filter_card, sigma_cast_eq_filter_card, odd_divisors_two_mul]

private lemma div_div_eq_of_dvd {n d : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    n / (n / d) = d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  set q := n / d
  have hq : 0 < q := by nlinarith
  calc n / q = (d * q) / q := by rw [hmul]
    _ = d := Nat.mul_div_cancel d hq

private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := Odd.pos hu
  rw [ArithmeticFunction.sigma_one_apply]
  by_cases hsq : IsSquare u
  · obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_div : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    have hsplit := (Finset.add_sum_erase (r * r).divisors id hr_div).symm
    dsimp only [id] at hsplit
    simp only [show IsSquare (r * r) from ⟨r, rfl⟩, iff_true]
    rw [hsplit]
    have heven_rest : 2 ∣ ∑ d ∈ (r * r).divisors.erase r, d := by
      have hinv : ∀ d ∈ (r * r).divisors.erase r,
          (r * r / d) ∈ (r * r).divisors.erase r ∧ r * r / (r * r / d) = d ∧ r * r / d ≠ d := by
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ r := Finset.ne_of_mem_erase hd
        obtain ⟨hddvd, hne0⟩ := Nat.mem_divisors.mp hd_mem
        have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hddvd
        have hq_mem : r * r / d ∈ (r * r).divisors :=
          Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, hne0⟩
        have hq_ne_r : r * r / d ≠ r := by
          intro hqr
          rw [hqr] at hmul
          have hr0 : 0 < r := Odd.pos hr_odd
          have : d = r := Nat.eq_of_mul_eq_mul_right hr0 hmul
          exact hd_ne this
        have hq_ne_d : r * r / d ≠ d := by
          intro hqd
          rw [hqd] at hmul
          have : d = r := by nlinarith
          exact hd_ne this
        exact ⟨Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩,
          div_div_eq_of_dvd hddvd hu_pos, hq_ne_d⟩
      have hpart : (r * r).divisors.erase r =
          ((r * r).divisors.filter (· < r)) ∪ ((r * r).divisors.filter (r < ·)) := by
        ext d
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨hd, h1⟩
          · exact Or.inr ⟨hd, h2⟩
        · rintro (⟨hd, h1⟩ | ⟨hd, h2⟩) <;> exact ⟨by omega, hd⟩
      have hdisj : Disjoint ((r * r).divisors.filter (· < r)) ((r * r).divisors.filter (r < ·)) := by
        rw [Finset.disjoint_filter]
        intro d _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hbij : ∑ d ∈ (r * r).divisors.filter (r < ·), d =
          ∑ d ∈ (r * r).divisors.filter (· < r), (r * r / d) := by
        symm
        refine Finset.sum_bij (fun d _ => r * r / d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          have hmem := (hinv d (Finset.mem_erase.mpr ⟨by omega, hd.1⟩)).1
          have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
          exact ⟨Finset.mem_of_mem_erase hmem, by nlinarith⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          have h1 := (hinv d₁ (Finset.mem_erase.mpr ⟨by omega, hd₁.1⟩)).2.1
          have h2 := (hinv d₂ (Finset.mem_erase.mpr ⟨by omega, hd₂.1⟩)).2.1
          rw [← h1, ← h2, heq]
        · intro b hb
          simp only [Finset.mem_filter] at hb
          have hb_er : b ∈ (r * r).divisors.erase r := Finset.mem_erase.mpr ⟨by omega, hb.1⟩
          have hmul : b * (r * r / b) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb.1)
          have hq_lt : r * r / b < r := by
            by_contra hge
            have hle : (r + 1) * r ≤ b * (r * r / b) := Nat.mul_le_mul hb.2 (by omega)
            nlinarith
          refine ⟨r * r / b, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hinv b hb_er).1, hq_lt⟩,
            (hinv b hb_er).2.1⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun d hd => ?_
      simp only [Finset.mem_filter] at hd
      have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
      have hq_odd : Odd (r * r / d) :=
        hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
      exact (hd_odd.add_odd hq_odd).two_dvd
    obtain ⟨m, hm⟩ := heven_rest
    obtain ⟨k, hk⟩ := hr_odd
    exact ⟨k + m, by omega⟩
  · simp only [hsq, iff_false, Nat.not_odd_iff_even, even_iff_two_dvd]
    have hpart : u.divisors =
        (u.divisors.filter (fun d => d * d < u)) ∪ (u.divisors.filter (fun d => u < d * d)) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne : d * d ≠ u := fun heq => hsq ⟨d, heq.symm⟩
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h2⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (u.divisors.filter (fun d => d * d < u))
        (u.divisors.filter (fun d => u < d * d)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2; omega
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hbij : ∑ d ∈ u.divisors.filter (fun d => u < d * d), d =
        ∑ d ∈ u.divisors.filter (fun d => d * d < u), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hddvd := Nat.dvd_of_mem_divisors hd.1
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hddvd
        exact ⟨Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, by omega⟩, by nlinarith⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have hm1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁.1)
        have hm2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂.1)
        rw [heq] at hm1
        have hpos : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hbdvd := Nat.dvd_of_mem_divisors hb.1
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' hbdvd
        have hinv_b : u / (u / b) = b := div_div_eq_of_dvd hbdvd hu_pos
        exact ⟨u / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, by linarith⟩, by omega⟩,
          by
            by_contra hge
            have hle : b * b ≤ b * (u / b) := by nlinarith
            omega⟩, hinv_b⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
    have hq_odd : Odd (u / d) :=
      hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
    exact (hd_odd.add_odd hq_odd).two_dvd


private lemma coeff_O_eq_zero_of_even {n : ℕ} (hn : Even n) :
    PowerSeries.coeff n (Sig + Sig ^ 2) = 0 := by
  rcases hn with ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst m
    rw [map_add]
    have hsq := coeff_sq_zmod2 Sig 0
    have hdiv : 2 ∣ 0 := dvd_zero 2
    rw [if_pos hdiv] at hsq
    simp only [Nat.zero_div] at hsq
    rw [hsq]
    have h0 : PowerSeries.coeff 0 Sig = 1 := by
      simp [Sig, OMA.S_oeis_a192628.Sigma, PowerSeries.coeff_mk]
    rw [h0]
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  · have hdiv : 2 ∣ m + m := ⟨m, by omega⟩
    rw [map_add, coeff_sq_zmod2, if_pos hdiv]
    have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf]
    have hsig_n : PowerSeries.coeff (m + m) Sig =
        ((ArithmeticFunction.sigma 1 (m + m) : ℕ) : ZMod 2) := by
      have hn0 : m + m ≠ 0 := by omega
      simp [Sig, OMA.S_oeis_a192628.Sigma, PowerSeries.coeff_mk, hm]
    have hsig_m : PowerSeries.coeff m Sig =
        ((ArithmeticFunction.sigma 1 m : ℕ) : ZMod 2) := by
      simp [Sig, OMA.S_oeis_a192628.Sigma, PowerSeries.coeff_mk, hm]
    rw [hsig_n, hsig_m]
    have hmul : m + m = 2 * m := by omega
    rw [hmul, sigma_cast_two_mul]
    exact CharTwo.add_self_eq_zero _

private lemma coeff_O_ne_zero_imp_odd_square {n : ℕ}
    (h : PowerSeries.coeff n (Sig + Sig ^ 2) ≠ 0) :
    ∃ r : ℕ, n = r * r ∧ Odd r := by
  by_cases heven : Even n
  · exact absurd (coeff_O_eq_zero_of_even heven) h
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have hsq0 : PowerSeries.coeff n (Sig ^ 2) = 0 := by
      rw [coeff_sq_zmod2]
      have hnd : ¬ 2 ∣ n := by
        rwa [← even_iff_two_dvd]
      rw [if_neg hnd]
    rw [map_add, hsq0, add_zero] at h
    have hn0 : n ≠ 0 := by
      intro hzero; subst n; exact heven ⟨0, rfl⟩
    have hsig : PowerSeries.coeff n Sig =
        ((ArithmeticFunction.sigma 1 n : ℕ) : ZMod 2) := by
      simp [Sig, OMA.S_oeis_a192628.Sigma, PowerSeries.coeff_mk, hn0]
    rw [hsig] at h
    have hodd_sigma : Odd (ArithmeticFunction.sigma 1 n) := by
      by_contra hno
      apply h
      exact (Nat.not_odd_iff_even.mp hno).natCast_zmod_two
    obtain ⟨r, hr⟩ := (odd_sigma_odd_iff_isSquare hodd).mp hodd_sigma
    refine ⟨r, hr, ?_⟩
    rw [hr] at hodd
    exact hodd.of_dvd_nat (dvd_mul_right r r)

private lemma coeff_inv_eq (F : PowerSeries (ZMod 2))
    (hmul : Sig * F = 1) :
    F = 1 + (Sig + Sig ^ 2) * F ^ 2 := by
  have hOF : (Sig + Sig ^ 2) * F ^ 2 = F + 1 := by
    rw [add_mul]
    have h1 : Sig * F ^ 2 = F := by
      calc Sig * F ^ 2 = (Sig * F) * F := by ring
        _ = 1 * F := by rw [hmul]
        _ = F := one_mul F
    have h2 : Sig ^ 2 * F ^ 2 = 1 := by
      calc Sig ^ 2 * F ^ 2 = (Sig * F) ^ 2 := by ring
        _ = 1 := by rw [hmul, one_pow]
    rw [h1, h2]
  have htwo : (1 : PowerSeries (ZMod 2)) + 1 = 0 := by
    ext n
    rw [map_add]
    simp only [PowerSeries.coeff_one]
    split_ifs
    · exact (by decide : (1 : ZMod 2) + 1 = 0)
    · simp
  calc F = (1 + 1) + F := by rw [htwo, zero_add]
    _ = 1 + (F + 1) := by abel
    _ = 1 + (Sig + Sig ^ 2) * F ^ 2 := by rw [hOF]

private lemma exists_factor_of_coeff_mul_ne_zero {A B : PowerSeries (ZMod 2)} {n : ℕ}
    (h : PowerSeries.coeff n (A * B) ≠ 0) :
    ∃ a b : ℕ, a + b = n ∧ PowerSeries.coeff a A ≠ 0 ∧ PowerSeries.coeff b B ≠ 0 := by
  by_contra hno
  apply h
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p.1 + p.2 = n := by simpa using hp
  have hprod : PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B = 0 := by
    by_contra hprodne
    have hA : PowerSeries.coeff p.1 A ≠ 0 := left_ne_zero_of_mul hprodne
    have hB : PowerSeries.coeff p.2 B ≠ 0 := right_ne_zero_of_mul hprodne
    exact hno ⟨p.1, p.2, hp', hA, hB⟩
  exact hprod

private lemma coeff_inv_ne_zero_imp_decomp {k : ℕ}
    (hk : PowerSeries.coeff k Sig⁻¹ ≠ 0) :
    k = 0 ∨ ∃ a m r : ℕ, k = a + 2 * m ∧ a = r * r ∧ Odd r ∧
      PowerSeries.coeff m Sig⁻¹ ≠ 0 := by
  let F := Sig⁻¹
  have hc : Sig.constantCoeff ≠ 0 := by
    have h0 : Sig.constantCoeff = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [Sig, OMA.S_oeis_a192628.Sigma, PowerSeries.coeff_mk]
    rw [h0]
    norm_num
  have hmul : Sig * F = 1 := by
    simpa [F] using PowerSeries.mul_inv_cancel Sig hc
  have hF : F = 1 + (Sig + Sig ^ 2) * F ^ 2 := coeff_inv_eq F hmul
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · right
    have hk' : PowerSeries.coeff k F ≠ 0 := by simpa [F] using hk
    rw [hF] at hk'
    have hone : PowerSeries.coeff k (1 : PowerSeries (ZMod 2)) = 0 := by
      simp [PowerSeries.coeff_one, hk0]
    rw [map_add, hone, zero_add] at hk'
    obtain ⟨a, b, hab, hA, hB⟩ := exists_factor_of_coeff_mul_ne_zero hk'
    have hb_even : 2 ∣ b := by
      by_contra hnd
      apply hB
      rw [coeff_sq_zmod2, if_neg hnd]
    obtain ⟨m, rfl⟩ := hb_even
    have hhalf : (2 * m) / 2 = m := by omega
    have hmF : PowerSeries.coeff m F ≠ 0 := by
      rw [coeff_sq_zmod2, if_pos (dvd_mul_right 2 m), hhalf] at hB
      exact hB
    obtain ⟨r, hr, hrodd⟩ := coeff_O_ne_zero_imp_odd_square hA
    refine ⟨a, m, r, ?_, hr, hrodd, ?_⟩
    · omega
    · simpa [F] using hmF


private lemma h1_struct : OMA.R_oeis_a192628_R1_H1_R1.H1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hkF : PowerSeries.coeff k Sig⁻¹ ≠ 0 := hk
    rcases coeff_inv_ne_zero_imp_decomp hkF with rfl | ⟨a, m, r, hk_eq, hr, hrodd, hm⟩
    · exact Or.inl rfl
    · have hrpos : 0 < r := hrodd.pos
      have ha_pos : 0 < a := by rw [hr]; exact Nat.mul_pos hrpos hrpos
      have hm_lt : m < k := by omega
      have hSP := ih m hm_lt hm
      have hmod8 : a % 8 = 1 := by
        obtain ⟨s, hs⟩ := hrodd
        rw [hr, hs]
        have hsq : (2 * s + 1) * (2 * s + 1) = 4 * s * (s + 1) + 1 := by ring
        have h2 : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
        obtain ⟨t, ht⟩ := h2
        rw [hsq, show 4 * s * (s + 1) = 4 * (s * (s + 1)) by ring, ht]
        omega
      rcases hSP with h0 | hsquare | h3mod4
      · subst m
        have hk_eq' : k = a := by omega
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [hk_eq', hmod8]
        · rw [hk_eq']
          exact ⟨r, hr⟩
      · right; right
        omega
      · right; right
        omega



theorem OMA.solution : OMA.R_oeis_a192628_R1_H1_R1.H2 := by
  intro k hk hkmod
  have hkF : PowerSeries.coeff k Sig⁻¹ ≠ 0 := hk
  rcases coeff_inv_ne_zero_imp_decomp hkF with rfl | ⟨a, m, r, hk_eq, hr, hrodd, hm⟩
  · omega
  · have hrpos : 0 < r := hrodd.pos
    have ha_pos : 0 < a := by rw [hr]; exact Nat.mul_pos hrpos hrpos
    have hm_lt : m < k := by omega
    have hmS : m ∈ OMA.S_oeis_a192628.S := hm
    have h1m := h1_struct m hmS
    have ha_mod : a % 8 = 1 := by
      obtain ⟨s, hs⟩ := hrodd
      rw [hr, hs]
      have hsq : (2 * s + 1) * (2 * s + 1) = 4 * s * (s + 1) + 1 := by ring
      have h2 : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
      obtain ⟨t, ht⟩ := h2
      rw [hsq, show 4 * s * (s + 1) = 4 * (s * (s + 1)) by ring, ht]
      omega
    rcases h1m with hm0 | ⟨hm8, hmsq⟩ | hm4
    · subst m
      exfalso
      omega
    · obtain ⟨b, hb⟩ := hmsq
      refine ⟨b, r, ?_⟩
      have : k = r * r + 2 * (b * b) := by rw [hk_eq, hr, hb]
      rw [this]
      ring
    · exfalso
      omega
