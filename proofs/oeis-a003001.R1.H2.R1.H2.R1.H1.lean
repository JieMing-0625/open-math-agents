import OMAReductions.R_oeis_a003001_R1_H2_R1_H2_R1

-- Step oeis-a003001.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a003001.R1.H2.R1.H2.R1
-- Credit: @JieMing-0625
-- H1 := ∀ b c d : ℕ, b ≤ 30 → c ≤ 20 → d ≤ 20 → p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10
-- Certificate: a structural digit product equal to Nat.digits, working in base 10^9 to keep
-- the kernel evaluation of the 31 * 21 * 21 exponent box small.

section O3PBOX

/-- Product of `k` decimal digits, including leading zeros. -/
def o3_d9 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, x => (x % 10) * o3_d9 k (x / 10)

lemma o3_d9_eq (k x : ℕ) (hx : x < 10 ^ k) :
    o3_d9 k x =
      if (Nat.digits 10 x).length < k then 0 else (Nat.digits 10 x).prod := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    simp [o3_d9, Nat.digits_zero]
  | succ k ih =>
    rcases x with _ | x
    · simp [o3_d9, Nat.digits_zero]
    · have hx10 : x + 1 < 10 * 10 ^ k := by
        simpa [pow_succ'] using hx
      have htail : (x + 1) / 10 < 10 ^ k := Nat.div_lt_of_lt_mul hx10
      have hd : Nat.digits 10 (x + 1) =
          (x + 1) % 10 :: Nat.digits 10 ((x + 1) / 10) :=
        Nat.digits_def' (by norm_num) (Nat.succ_pos x)
      rw [o3_d9, hd, List.prod_cons]
      change (x + 1) % 10 * o3_d9 k ((x + 1) / 10) =
        (if ((Nat.digits 10 ((x + 1) / 10)).length + 1 < k + 1) then 0
         else (x + 1) % 10 * (Nat.digits 10 ((x + 1) / 10)).prod)
      rw [ih ((x + 1) / 10) htail]
      by_cases hlen : (Nat.digits 10 ((x + 1) / 10)).length < k
      · have hlen' : (Nat.digits 10 ((x + 1) / 10)).length + 1 < k + 1 := by omega
        simp [hlen, hlen']
      · have hlen' : ¬ (Nat.digits 10 ((x + 1) / 10)).length + 1 < k + 1 := by omega
        simp [hlen, hlen']

/-- Ordinary decimal digit product ignoring leading zeros; `dtop 0 = 1` only as a recursion base. -/
def o3_dtop : ℕ → ℕ
  | 0 => 1
  | x + 1 => (x + 1) % 10 * o3_dtop ((x + 1) / 10)

lemma o3_dtop_eq (x : ℕ) : o3_dtop x = (Nat.digits 10 x).prod := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases x with _ | x
    · simp [o3_dtop, Nat.digits_zero]
    · rw [o3_dtop, Nat.digits_def' (by norm_num) (Nat.succ_pos x), List.prod_cons]
      rw [ih ((x + 1) / 10) (Nat.div_lt_self (Nat.succ_pos x) (by norm_num))]

/-- Digit-product recursion on nine-digit blocks. -/
def o3_pAux : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let n' := n + 1
    if n' < 1000000000 then o3_dtop n'
    else o3_d9 9 (n' % 1000000000) * o3_pAux (n' / 1000000000)

def o3_p (n : ℕ) : ℕ := o3_pAux n

lemma o3_pAux_eq (n : ℕ) : o3_pAux n = OMA.S_oeis_a003001.p10 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [o3_pAux, OMA.S_oeis_a003001.p10]
    · by_cases hlt : n + 1 < 1000000000
      · have htop := o3_dtop_eq (n + 1)
        simp [o3_pAux, OMA.S_oeis_a003001.p10, hlt, htop]
      · have hge : 1000000000 ≤ n + 1 := Nat.le_of_not_lt hlt
        have hmpos : 0 < (n + 1) / 1000000000 :=
          Nat.div_pos hge (by norm_num)
        have hmne : (n + 1) / 1000000000 ≠ 0 := Nat.pos_iff_ne_zero.mp hmpos
        have hmlt : (n + 1) / 1000000000 < n + 1 :=
          Nat.div_lt_self (by omega) (by norm_num)
        set low := (n + 1) % 1000000000 with hlowdef
        set m := (n + 1) / 1000000000 with hmdef
        have hlow9 : low < 10 ^ 9 := by
          rw [hlowdef]
          simpa using Nat.mod_lt (n + 1) (show 0 < 1000000000 by norm_num)
        have hlenle : (Nat.digits 10 low).length ≤ 9 := by
          by_cases hzero : low = 0
          · simp [hzero]
          · by_contra h
            have hpow : 10 ^ 10 ≤ 10 ^ (Nat.digits 10 low).length :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have hbase := Nat.base_pow_length_digits_le 10 low (by norm_num) hzero
            have hlt10 : 10 * low < 10 * 10 ^ 9 :=
              Nat.mul_lt_mul_of_pos_left hlow9 (by norm_num)
            have h10 : 10 * 10 ^ 9 = 10 ^ 10 := by norm_num
            omega
        have hmod : low + 1000000000 * m = n + 1 := by
          rw [hlowdef, hmdef]
          exact Nat.mod_add_div (n + 1) 1000000000
        have hlenk : (Nat.digits 10 low).length +
            (9 - (Nat.digits 10 low).length) = 9 := by omega
        have hdigits : Nat.digits 10 (n + 1) =
            Nat.digits 10 low ++
              List.replicate (9 - (Nat.digits 10 low).length) 0 ++
              Nat.digits 10 m := by
          have hb := Nat.digits_append_zeroes_append_digits
            (b := 10) (k := 9 - (Nat.digits 10 low).length) (m := m) (n := low)
            (by norm_num) hmpos
          have hexp : (Nat.digits 10 low).length +
              (9 - (Nat.digits 10 low).length) = 9 := by omega
          rw [hexp] at hb
          norm_num at hb
          rw [hmod] at hb
          simpa [List.append_assoc] using hb.symm
        have hprod_eq : (Nat.digits 10 (n + 1)).prod =
            o3_d9 9 low * OMA.S_oeis_a003001.p10 m := by
          have hpm : OMA.S_oeis_a003001.p10 m = (Nat.digits 10 m).prod := by
            simp [OMA.S_oeis_a003001.p10, hmne]
          rw [hdigits, List.prod_append, List.prod_append, hpm,
            o3_d9_eq 9 low hlow9]
          by_cases hl : (Nat.digits 10 low).length < 9
          · have hkpos : 0 < 9 - (Nat.digits 10 low).length := by omega
            have hrep : (List.replicate (9 - (Nat.digits 10 low).length) 0).prod = 0 := by
              rw [List.prod_replicate]
              exact zero_pow hkpos.ne'
            simp [hl, hrep]
          · have hk0 : 9 - (Nat.digits 10 low).length = 0 := by omega
            simp [hl, hk0]
        have hu : o3_pAux (n + 1) =
            o3_d9 9 low * o3_pAux m := by
          simp [o3_pAux, hlt, hlowdef, hmdef]
        have hpn : OMA.S_oeis_a003001.p10 (n + 1) =
            (Nat.digits 10 (n + 1)).prod := by
          simp [OMA.S_oeis_a003001.p10]
        rw [hu, ih m hmlt, ← hprod_eq, ← hpn]

lemma o3_p_eq : o3_p = OMA.S_oeis_a003001.p10 := by
  funext n
  exact o3_pAux_eq n

def o3_chk : Bool :=
  (List.range 31).all fun b => (List.range 21).all fun c => (List.range 21).all fun d =>
    decide (o3_p^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10)

theorem o3_cert : o3_chk = true := by
  decide +kernel

end O3PBOX

theorem OMA.solution : OMA.R_oeis_a003001_R1_H2_R1_H2_R1.H1 := by
  intro b c d hb hc hd
  have h := o3_cert
  simp only [o3_chk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hmain := h b (by omega) c (by omega) d (by omega)
  simpa [o3_p_eq] using hmain
