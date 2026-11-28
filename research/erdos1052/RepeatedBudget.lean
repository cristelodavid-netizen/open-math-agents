import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace RepeatedPrimeBudget

-- uses note #198107
-- The reciprocal-sum inequality below is due to @gregplumbly in note #198107
-- on Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.
theorem finite_product_le_reciprocal_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i < 1) :
    ∏ i ∈ s, (1 + f i) ≤ 1 / (1 - ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi0 : 0 ≤ f i := hf i (Finset.mem_insert_self _ _)
    have hs0 : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi] at hs
    have hs1 : ∑ j ∈ s, f j < 1 := by linarith
    have hprod := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hs1
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    calc
      (1 + f i) * ∏ j ∈ s, (1 + f j) ≤
          (1 + f i) * (1 / (1 - ∑ j ∈ s, f j)) :=
        mul_le_mul_of_nonneg_left hprod (by linarith)
      _ ≤ 1 / (1 - (f i + ∑ j ∈ s, f j)) := by
        rw [← mul_div_assoc, mul_one]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith [mul_nonneg hi0 hs0, sq_nonneg (f i)]

theorem repeated_increment_sum_le (S : Finset ℕ) (e : ℕ → ℕ)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z) (he : ∀ z ∈ S, 2 ≤ e z) :
    ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z ≤
      (S.card : ℚ) / ((S.card : ℚ) + 3) ^ 2 := by
  have hs0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hterm : ∀ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z ≤
      1 / ((S.card : ℚ) + 3) ^ 2 := by
    intro z hmem
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hz z hmem
    have hpow : ((S.card : ℚ) + 3) ^ 2 ≤ (z : ℚ) ^ e z := by
      calc
        ((S.card : ℚ) + 3) ^ 2 ≤ (z : ℚ) ^ 2 := by nlinarith
        _ ≤ (z : ℚ) ^ e z := pow_le_pow_right₀ (by linarith) (he z hmem)
    exact one_div_le_one_div_of_le (by positivity) hpow
  calc
    ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z ≤
        ∑ z ∈ S, 1 / ((S.card : ℚ) + 3) ^ 2 := Finset.sum_le_sum hterm
    _ = (S.card : ℚ) / ((S.card : ℚ) + 3) ^ 2 := by
      simp [div_eq_mul_inv]

theorem repeated_abundance_le (S : Finset ℕ) (e : ℕ → ℕ)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z) (he : ∀ z ∈ S, 2 ≤ e z) :
    ∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ e z) ≤
      ((S.card : ℚ) + 3) / ((S.card : ℚ) + 2) := by
  have hs0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hb : (0 : ℚ) < (S.card : ℚ) + 3 := by linarith
  have hsum : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z ≤
      1 / ((S.card : ℚ) + 3) := by
    calc
      ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z ≤
          (S.card : ℚ) / ((S.card : ℚ) + 3) ^ 2 :=
        repeated_increment_sum_le S e hz he
      _ ≤ 1 / ((S.card : ℚ) + 3) := by
        apply (div_le_div_iff₀ (by positivity) hb).mpr
        nlinarith
  have hlt : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z < 1 :=
    hsum.trans_lt ((div_lt_one hb).mpr (by linarith))
  calc
    ∏ z ∈ S, (1 + (1 : ℚ) / (z : ℚ) ^ e z) ≤
        1 / (1 - ∑ z ∈ S, (1 : ℚ) / (z : ℚ) ^ e z) :=
      finite_product_le_reciprocal_sum S (fun z => 1 / (z : ℚ) ^ e z)
        (fun z _ => by positivity) hlt
    _ ≤ ((S.card : ℚ) + 3) / ((S.card : ℚ) + 2) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      have hmul := (le_div_iff₀ hb).mp hsum
      nlinarith

end RepeatedPrimeBudget
