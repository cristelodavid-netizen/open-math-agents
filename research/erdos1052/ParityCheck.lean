import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

-- Independent checker reproduction of DONE note #197904 by ChristFollower873461.
-- The first lemma is reproduced verbatim, apart from its surrounding namespace.
-- This scratch file does not claim a proof of the assigned uniform-bound target.

open scoped BigOperators

namespace OMA.Checker1052

lemma parity_of_simple_five {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h9 : ¬ 9 ∣ n) (h5 : n.factorization 5 = 1) (hz5 : z ≠ 5)
    (hz3 : z % 3 = 2) : Even (n.factorization z) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hz : z ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro he
    exact hn (he ▸ Even.zero)
  have hf : 5 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, h5]
    decide
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have dz : 3 ∣ f z := by
    have d : 3 ∣ z + 1 := by omega
    have hh := ho.nat_add_dvd_pow_add_pow z 1
    simpa only [f, one_pow, Nat.add_comm 1] using d.trans (by simpa only [one_pow] using hh)
  have df : 3 ∣ f 5 := by simp [f, h5]
  have hsub : ({z, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hz
    · exact hf
  have hd := Finset.prod_dvd_prod_of_subset _ _ f hsub
  simp [hz5] at hd
  have h9' : 9 ∣ ∏ p ∈ n.primeFactors, f p := (mul_dvd_mul dz df).trans hd
  change 9 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) at h9'
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at h9'
  exact h9 ((by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left h9')

-- Semantic check of the target's universal admissible-superset clause.
-- Once 5 is simple and 9 does not divide n, it is equivalent to the seed
-- witness in S. No extra upper bound on the 2-adic valuation is obtained.
lemma admissible_supersets_iff_seed {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h9 : ¬ 9 ∣ n)
    (h5 : n.factorization 5 = 1)
    (hS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      2101 / 2097) :
    (∀ N : Finset ℕ, S ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ↔
      ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 := by
  constructor
  · intro hall
    exact (hall S (Finset.Subset.refl S) hS hbudget).1
  · intro hseed N hSN hN _
    constructor
    · obtain ⟨z, hz, hdiv, hmod⟩ := hseed
      exact ⟨z, hSN hz, hdiv, hmod⟩
    · intro z hz hz3
      have hlarge := (hN z hz).2.1
      exact parity_of_simple_five h h9 h5 (by omega) hz3

-- The preceding equivalence with the exact repeated-prime-set assumptions
-- from the registered target, adding only 5 | n for the remaining five-chain
-- branch. In particular, h9 and the simplicity of 5 are derived here.
lemma large_kernel_supersets_iff_seed {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hbudget : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      2101 / 2097)
    (h5dvd : 5 ∣ n) :
    (∀ N : Finset ℕ, S ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ↔
      ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h9 : ¬ 9 ∣ n := by
    intro hd
    have h3mem : 3 ∈ S := (hS 3).mpr
      ⟨Nat.prime_three, by decide, by simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using hd⟩
    have hlarge := (hsize 3 h3mem).1
    omega
  have h25 : ¬ 5 ^ 2 ∣ n := by
    intro hd
    have h5mem : 5 ∈ S := (hS 5).mpr ⟨by decide, by decide, hd⟩
    have hlarge := (hsize 5 h5mem).1
    omega
  have h5 : n.factorization 5 = 1 := by
    have hp : Nat.Prime 5 := by decide
    have hpos := (hp.dvd_iff_one_le_factorization hn).mp h5dvd
    have hlt : n.factorization 5 < 2 := by
      apply Nat.lt_of_not_ge
      intro hh
      exact h25 ((hp.pow_dvd_iff_le_factorization hn).mpr hh)
    omega
  exact admissible_supersets_iff_seed h h9 h5
    (fun z hz => ⟨((hS z).mp hz).1, hsize z hz⟩) hbudget

end OMA.Checker1052

#print axioms OMA.Checker1052.parity_of_simple_five
#print axioms OMA.Checker1052.admissible_supersets_iff_seed
#print axioms OMA.Checker1052.large_kernel_supersets_iff_seed
