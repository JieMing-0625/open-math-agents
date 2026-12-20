import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R2.H2.R3.H2: hypothesis H2
-- Credit: @JieMing-0625

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H2 := by
  intro N S hN hSsub
  set m := N / 4 with hm
  have hm_pos : 0 < m := by omega
  have hN_decomp : N = 4 * m + N % 4 := by
    rw [hm]
    have h := Nat.div_add_mod N 4
    omega
  have hN_rem : N % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt N (by omega))
  constructor
  · intro q hq j hj
    have hq3 : q ≤ 3 := by omega
    have hqm : q * m ≤ 3 * m := Nat.mul_le_mul_right m hq3
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · let B : ℕ → Finset ℕ := fun q => (Finset.Icc 1 m).filter (fun j => q * m + j ∈ S)
    let A : ℕ → Finset ℕ := fun q => (B q).image (fun j => q * m + j)
    have hsub : S ⊆ (Finset.range 4).biUnion A ∪ Finset.Icc (4 * m + 1) N := by
      intro x hx
      have hxI : x ∈ Finset.Icc 1 N := hSsub hx
      simp only [Finset.mem_Icc] at hxI
      rw [Finset.mem_union]
      by_cases hx4 : x ≤ 4 * m
      · left
        rw [Finset.mem_biUnion]
        let q := (x - 1) / m
        let j := (x - 1) % m + 1
        have hdm : q * m + (x - 1) % m = x - 1 := by
          have h := Nat.div_add_mod (x - 1) m
          rw [mul_comm] at h
          exact h
        have hq4 : q < 4 := by
          by_contra! hq
          have : 4 * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
          omega
        have hjmem : j ∈ Finset.Icc 1 m := by
          simp only [Finset.mem_Icc]
          have hlt : (x - 1) % m < m := Nat.mod_lt _ hm_pos
          omega
        have hqx : q * m + j = x := by
          have h' : q * m + ((x - 1) % m + 1) = x := by omega
          simpa [j, add_assoc] using h'
        refine ⟨q, Finset.mem_range.mpr hq4, ?_⟩
        rw [Finset.mem_image]
        refine ⟨j, ?_, hqx⟩
        simp only [B, Finset.mem_filter]
        exact ⟨hjmem, by simpa [hqx] using hx⟩
      · right
        simp only [Finset.mem_Icc]
        omega
    have h1 : S.card ≤ ((Finset.range 4).biUnion A ∪ Finset.Icc (4 * m + 1) N).card :=
      Finset.card_le_card hsub
    have h2 : ((Finset.range 4).biUnion A ∪ Finset.Icc (4 * m + 1) N).card ≤
        ((Finset.range 4).biUnion A).card + (Finset.Icc (4 * m + 1) N).card :=
      Finset.card_union_le _ _
    have h3 : ((Finset.range 4).biUnion A).card ≤ ∑ q ∈ Finset.range 4, (A q).card :=
      Finset.card_biUnion_le
    have h3' : (∑ q ∈ Finset.range 4, (A q).card) ≤ ∑ q ∈ Finset.range 4, (B q).card :=
      Finset.sum_le_sum (fun q _ => Finset.card_image_le)
    have h3'' : ((Finset.range 4).biUnion A).card ≤ ∑ q ∈ Finset.range 4, (B q).card :=
      le_trans h3 h3'
    have htail : (Finset.Icc (4 * m + 1) N).card ≤ 3 := by
      rw [Nat.card_Icc]
      omega
    have h4 : ((Finset.range 4).biUnion A).card + (Finset.Icc (4 * m + 1) N).card ≤
        (∑ q ∈ Finset.range 4, (B q).card) + 3 :=
      add_le_add h3'' htail
    calc
      S.card ≤ ((Finset.range 4).biUnion A ∪ Finset.Icc (4 * m + 1) N).card := h1
      _ ≤ ((Finset.range 4).biUnion A).card + (Finset.Icc (4 * m + 1) N).card := h2
      _ ≤ (∑ q ∈ Finset.range 4, (B q).card) + 3 := h4
      _ = (∑ q ∈ Finset.range 4,
          ((Finset.Icc 1 (N / 4)).filter (fun j => q * (N / 4) + 1 * j ∈ S)).card) + 3 := by
        simp [B, hm, one_mul]
