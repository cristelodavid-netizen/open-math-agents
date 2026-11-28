import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
An additional support restriction for the coefficient-2835 residual equation:
if a >= 11 and the odd prime support omits 3,5,7,31, then it contains 11 or 13.
This is a conditional helper, not a proof of the assigned uniform bound.

Credit: @adammcarter for the merged master_gen and Mersenne/path weight bounds;
@drdedge for the exceptional weights and the forced 5,7 deletion route in
notes #205292 and #205484; @ChristFollower873461 for the fixed-core deletion.
The additional 32-subset budget certificate and assembly are contributed by
@cristelodavid-netizen. All unbounded tails are covered by valuation budgets.
Related stronger restricted-branch claims: PRs #43665 and #43666.
No first solution of the 3^5 case or general Erdős problem is claimed.

-- uses note #205292
-- uses note #205484
-/
namespace Erdos1052Residual

open scoped BigOperators

theorem residual_budget {a r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∉ P)
    (E : (2 ^ a + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (a - 11) * 2835 * ∏ p ∈ P, p) :
    ∑ p ∈ P, (p + 1).factorization r ≤ (2835 : ℕ).factorization r := by
  have hprod : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero
  have hprod1 : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hzero : (∏ p ∈ P, p).factorization r = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have : r = p := (Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp h
    exact hrP (this.symm ▸ hp)
  have htwo : (2 ^ (a - 11)).factorization r = 0 := by
    simp [Nat.factorization_pow, Nat.prime_two.factorization, hr2]
  have hfac := congrArg (fun n : ℕ => n.factorization r) E
  rw [Nat.factorization_mul (by positivity) hprod1, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by positivity) hprod, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    hzero, htwo] at hfac
  simp only [Nat.succ_eq_add_one, zero_add, add_zero] at hfac
  omega

theorem residual_budgets {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h3 : 3 ∉ P) (h5 : 5 ∉ P) (h7 : 7 ∉ P)
    (E : (2 ^ a + 1) * ∏ p ∈ P, (p + 1) =
      2 ^ (a - 11) * 2835 * ∏ p ∈ P, p) :
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    (∑ p ∈ P, (p + 1).factorization 5) ≤ 1 ∧
    (∑ p ∈ P, (p + 1).factorization 7) ≤ 1 := by
  have h3b := residual_budget hP (by decide : Nat.Prime 3) (by decide) h3 E
  have h5b := residual_budget hP (by decide : Nat.Prime 5) (by decide) h5 E
  have h7b := residual_budget hP (by decide : Nat.Prime 7) (by decide) h7 E
  have h3n : (2835 : ℕ).factorization 3 = 4 := by decide +kernel
  have h5n : (2835 : ℕ).factorization 5 = 1 := by decide +kernel
  have h7n : (2835 : ℕ).factorization 7 = 1 := by decide +kernel
  rw [h3n] at h3b
  rw [h5n] at h5b
  rw [h7n] at h7b
  exact ⟨h3b, h5b, h7b⟩

end Erdos1052Residual

/-!
Weight transfer for the residual coefficient 2835. The generic path-product
theorem master_gen and the basic weight inequalities are reused from the
merged reduction credited to @adammcarter. This file establishes the modified
weights and the lower leaf-product bound; it does not assume any leaf bound.
-/

namespace Erdos1052Residual2835

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open scoped Classical

def W (p : ℕ) : ℚ :=
  if p = 3 ∨ p = 7 ∨ p = 31 then 1
  else if p = 17 then 12/11
  else if p = 23 then 18/17
  else ((p : ℚ)+1)/((p : ℚ)-1)

theorem W_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ W p := by
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p : ℚ)-1 := by linarith
  unfold W
  split_ifs <;> positivity

theorem W_upper {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  unfold W
  split_ifs with h h17 h23
  · exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1/(p : ℚ))).trans
      (one_add_le_B hp)
  · subst p
    norm_num
  · subst p
    norm_num
  · exact le_refl _

theorem W_bounds {p : ℕ} (hp : 2 ≤ p) (h3 : p ≠ 3) (h7 : p ≠ 7) (h31 : p ≠ 31) :
    1+1/(p : ℚ) ≤ W p ∧ W p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  refine ⟨?_,W_upper hp⟩
  by_cases h17 : p = 17
  · subst p
    norm_num [W]
  by_cases h23 : p = 23
  · subst p
    norm_num [W]
  simpa [W,h3,h7,h31,h17,h23] using one_add_le_B hp

theorem parent_of_seventeen {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : 17 ∣ p+1) : 67 ≤ p := by
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have hm := Nat.dvd_iff_mod_eq_zero.mp hd
  by_contra h
  have h33 : p = 33 := by omega
  subst p
  norm_num at hp

theorem parent_of_twenty_three {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : 23 ∣ p+1) : 137 ≤ p := by
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr h2
  have hm := Nat.dvd_iff_mod_eq_zero.mp hd
  by_contra h
  have hx : p = 45 ∨ p = 91 := by omega
  rcases hx with rfl | rfl <;> norm_num at hp

theorem W_child_transfer {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h7 : 7 ∉ P) (h31 : 31 ∉ P) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      W c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*W p ≤ W c := by
  intro p hp c hc hd hne
  by_cases h17 : c = 17
  · subst c
    have hlarge := parent_of_seventeen (hP p hp).1 (hP p hp).2 hd
    have hb := (W_upper (hP p hp).1.two_le).trans (B_anti (by norm_num : 2 ≤ 67) hlarge)
    calc
      (1+1/(17 : ℚ))*W p ≤ (1+1/17)*(((67 : ℚ)+1)/(67-1)) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = W 17 := by norm_num [W]
  by_cases h23 : c = 23
  · subst c
    have hlarge := parent_of_twenty_three (hP p hp).1 (hP p hp).2 hd
    have hb := (W_upper (hP p hp).1.two_le).trans (B_anti (by norm_num : 2 ≤ 137) hlarge)
    calc
      (1+1/(23 : ℚ))*W p ≤ (1+1/23)*(((137 : ℚ)+1)/(137-1)) :=
        mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = W 23 := by norm_num [W]
  have hc3 : c ≠ 3 := fun h => h3 (h ▸ hc)
  have hc7 : c ≠ 7 := fun h => h7 (h ▸ hc)
  have hc31 : c ≠ 31 := fun h => h31 (h ▸ hc)
  exact (hne (by simp [W,hc3,hc7,hc31,h17,h23])).elim

theorem primes_of_2835 {c : ℕ} (hc : c.Prime) (hd : c ∣ 2835) :
    c ∈ ({3,5,7} : Finset ℕ) := by
  rw [show 2835 = 3^4*5*7 by norm_num] at hd
  rcases hc.dvd_mul.mp hd with hd | hd
  · rcases hc.dvd_mul.mp hd with hd | hd
    · have h := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 3)).mp
        (hc.dvd_of_dvd_pow hd)
      simp [h]
    · have h := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 5)).mp hd
      simp [h]
  · have h := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 7)).mp hd
    simp [h]

theorem balance_for_master {a : ℕ} {P : Finset ℕ} (ha : 11 ≤ a)
    (hbal : (2^a+1)*(∏ q ∈ P, (q+1)) = 2^(a-11)*2835*(∏ q ∈ P, q)) :
    (2^a+1)*4096*(∏ q ∈ P, (q+1)) = 2^(a+1)*2835*(∏ q ∈ P, q) := by
  have hexp : 4096*2^(a-11) = 2^(a+1) := by
    rw [show 4096 = 2^12 by norm_num, ← pow_add]
    congr 1
    omega
  calc
    (2^a+1)*4096*(∏ q ∈ P, (q+1)) = 4096*((2^a+1)*(∏ q ∈ P, (q+1))) := by ring
    _ = 4096*(2^(a-11)*2835*(∏ q ∈ P, q)) := congrArg (fun n : ℕ => 4096*n) hbal
    _ = (4096*2^(a-11))*2835*(∏ q ∈ P, q) := by ring
    _ = _ := by rw [hexp]

/-- The lower bound only needs exclusions of 3,7,31; the further exclusions
5,11,13 required by the leaf upper bound may be supplied separately. -/
theorem leaf_product_lower {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h7 : 7 ∉ P) (h31 : 31 ∉ P) (ha : 11 ≤ a)
    (hbal : (2^a+1)*(∏ q ∈ P, (q+1)) = 2^(a-11)*2835*(∏ q ∈ P, q)) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({3,5,7} : Finset ℕ)) ∧
      (2835/2049 : ℚ) ≤ ∏ q ∈ L, W q := by
  have hB : ∀ p ∈ P, 1+1/(p : ℚ) ≤ W p ∧ W p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
    intro p hp
    exact W_bounds (hP p hp).1.two_le (fun h => h3 (h ▸ hp))
      (fun h => h7 (h ▸ hp)) (fun h => h31 (h ▸ hp))
  have hE : (2^a+1)*4096*∏ q ∈ P, (q+1) = 2^(a+1)*2835*∏ q ∈ P, q := by
    simpa only using (balance_for_master (P := P) ha hbal)
  obtain ⟨L,hLP,hleaf,hmain⟩ := master_gen (m := a) (K := 2835) (K' := 4096) (N := {3,5,7}) (P := P) hP
    (fun c hc hd => primes_of_2835 hc hd) (by norm_num : 0 < 2835)
    hE W hB
    (fun p hp c hc hd _ hne => W_child_transfer hP h3 h7 h31 p hp c hc hd hne)
  have hnn : (0 : ℚ) ≤ ∏ q ∈ L, W q :=
    Finset.prod_nonneg (fun q hq => W_nonneg (hP q (hLP hq)).1.two_le)
  have hpow : (2 : ℚ)^11 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have ht : 1+1/(2 : ℚ)^a ≤ 2049/2048 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2^11) hpow
    calc
      1+1/(2 : ℚ)^a ≤ 1+1/(2 : ℚ)^11 := by
        simpa only [add_comm] using add_le_add_left h 1
      _ = 2049/2048 := by norm_num
  have hh := hmain.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (by norm_num : (0 : ℚ) ≤ 4096/2835)) hnn)
  refine ⟨L,hLP,hleaf,?_⟩
  norm_num at hh
  linarith only [hh]

end Erdos1052Residual2835

/-!
An all-leaf upper bound for the coefficient-2835 residual equation.
The finite certificate has only 32 subsets. All primes beyond the finite set
are covered by valuation budgets and monotonic rational bounds.

The weights and the forced 5,7 deletions are due to @drdedge, notes
205292 and 205484. This file does not prove the uniform exponent bound.
-/

open scoped BigOperators

namespace Erdos1052Residual2835

private def smallLeaves : Finset ℕ := {17, 19, 23, 29, 41}

private def smallWeight (q : ℕ) : ℚ :=
  if q = 17 then 12 / 11 else if q = 19 then 10 / 9 else
  if q = 23 then 18 / 17 else if q = 29 then 15 / 14 else
  if q = 41 then 21 / 20 else 1

private theorem smallWeight_pos (q : ℕ) : 0 < smallWeight q := by
  unfold smallWeight
  split_ifs <;> norm_num

private theorem finite_certificate :
    ∀ S ∈ smallLeaves.powerset,
      (∑ q ∈ S, (q + 1).factorization 3) ≤ 4 →
      (∑ q ∈ S, (q + 1).factorization 5) ≤ 1 →
      (∑ q ∈ S, (q + 1).factorization 7) ≤ 1 →
      (∏ q ∈ S, smallWeight q) *
        (24 / 23 : ℚ) ^ (4 - ∑ q ∈ S, (q + 1).factorization 3) *
        (40 / 39 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 5) *
        (112 / 111 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 7) ≤
        215040 / 159137 := by
  decide +kernel

private theorem small_classification :
    ∀ q : Fin 47, q.val.Prime → q.val ≠ 2 →
      q.val ∉ ({3, 5, 7, 11, 13, 31} : Finset ℕ) →
      ¬11 ∣ q.val + 1 → ¬19 ∣ q.val + 1 → q.val ∈ smallLeaves := by
  decide +kernel

private theorem five_parent_cutoff :
    ∀ q : Fin 79, q.val.Prime → 47 ≤ q.val →
      ¬3 ∣ q.val + 1 → 5 ∣ q.val + 1 → False := by
  decide +kernel

private theorem seven_parent_cutoff :
    ∀ q : Fin 223, q.val.Prime → 47 ≤ q.val →
      ¬3 ∣ q.val + 1 → ¬5 ∣ q.val + 1 → 7 ∣ q.val + 1 →
      ¬13 ∣ q.val + 1 → (q.val + 1).factorization 7 ≤ 1 → False := by
  decide +kernel

private theorem sum_subset_le {S L : Finset ℕ} (h : S ⊆ L) (f : ℕ → ℕ) :
    (∑ q ∈ S, f q) ≤ ∑ q ∈ L, f q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem spent_add_card_le {S T L : Finset ℕ} {p : ℕ}
    (hS : S ⊆ L) (hT : T ⊆ L) (hST : Disjoint S T)
    (hp : p.Prime) (hd : ∀ q ∈ T, p ∣ q + 1) :
    (∑ q ∈ S, (q + 1).factorization p) + T.card ≤
      ∑ q ∈ L, (q + 1).factorization p := by
  have hc : T.card ≤ ∑ q ∈ T, (q + 1).factorization p := by
    calc
      T.card = ∑ _q ∈ T, 1 := by simp
      _ ≤ ∑ q ∈ T, (q + 1).factorization p := by
        apply Finset.sum_le_sum
        intro q hq
        exact hp.factorization_pos_of_dvd (by omega) (hd q hq)
  calc
    _ ≤ (∑ q ∈ S, (q + 1).factorization p) +
        ∑ q ∈ T, (q + 1).factorization p := Nat.add_le_add_left hc _
    _ = ∑ q ∈ S ∪ T, (q + 1).factorization p := (Finset.sum_union hST).symm
    _ ≤ ∑ q ∈ L, (q + 1).factorization p :=
      sum_subset_le (Finset.union_subset hS hT) _

private theorem product_le_pow {T : Finset ℕ} {W : ℕ → ℚ} {b : ℚ} {k : ℕ}
    (hW : ∀ q ∈ T, 0 ≤ W q) (hb : ∀ q ∈ T, W q ≤ b)
    (hb1 : 1 ≤ b) (hk : T.card ≤ k) : (∏ q ∈ T, W q) ≤ b ^ k := by
  have h : (∏ q ∈ T, W q) ≤ b ^ T.card := by
    simpa using (Finset.prod_le_prod hW hb : (∏ q ∈ T, W q) ≤ ∏ _q ∈ T, b)
  exact h.trans (pow_le_pow_right₀ hb1 hk)

theorem nonmersenne_leaf_bound {L : Finset ℕ} {W : ℕ → ℚ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hAvoid : ∀ q ∈ L, q ∉ ({3, 5, 7, 11, 13, 31} : Finset ℕ))
    (hLeaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 →
      c ∈ ({3, 5, 7} : Finset ℕ))
    (hNonM : ∀ q ∈ L, 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1)
    (h3 : (∑ q ∈ L, (q + 1).factorization 3) ≤ 4)
    (h5 : (∑ q ∈ L, (q + 1).factorization 5) ≤ 1)
    (h7 : (∑ q ∈ L, (q + 1).factorization 7) ≤ 1)
    (hW : ∀ q ∈ L, 0 ≤ W q ∧ W q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h17 : W 17 ≤ 12 / 11) (h23 : W 23 ≤ 18 / 17) :
    (∏ q ∈ L, W q) ≤ 215040 / 159137 := by
  classical
  let S := L.filter (· ∈ smallLeaves)
  let T := L.filter (· ∉ smallLeaves)
  let A := T.filter (fun q => 3 ∣ q + 1)
  let U := T.filter (fun q => ¬3 ∣ q + 1)
  let B := U.filter (fun q => 5 ∣ q + 1)
  let C := U.filter (fun q => ¬5 ∣ q + 1)
  have hSL : S ⊆ L := Finset.filter_subset _ _
  have hTL : T ⊆ L := Finset.filter_subset _ _
  have hAT : A ⊆ T := Finset.filter_subset _ _
  have hUT : U ⊆ T := Finset.filter_subset _ _
  have hBU : B ⊆ U := Finset.filter_subset _ _
  have hCU : C ⊆ U := Finset.filter_subset _ _
  have hAL : A ⊆ L := hAT.trans hTL
  have hBL : B ⊆ L := hBU.trans (hUT.trans hTL)
  have hCL : C ⊆ L := hCU.trans (hUT.trans hTL)
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro q hqS hqT
    exact (Finset.mem_filter.mp hqT).2 (Finset.mem_filter.mp hqS).2
  have hSA : Disjoint S A := hST.mono_right hAT
  have hSB : Disjoint S B := hST.mono_right (hBU.trans hUT)
  have hSC : Disjoint S C := hST.mono_right (hCU.trans hUT)
  have hAd : ∀ q ∈ A, 3 ∣ q + 1 := fun _ hq => (Finset.mem_filter.mp hq).2
  have hBd : ∀ q ∈ B, 5 ∣ q + 1 := fun _ hq => (Finset.mem_filter.mp hq).2
  have hCd : ∀ q ∈ C, 7 ∣ q + 1 := by
    intro q hq
    have hn5 := (Finset.mem_filter.mp hq).2
    have hn3 := (Finset.mem_filter.mp (hCU hq)).2
    exact (hNonM q (hCL hq)).resolve_left hn3 |>.resolve_left hn5
  have hs3 : (∑ q ∈ S, (q + 1).factorization 3) ≤ 4 := (sum_subset_le hSL _).trans h3
  have hs5 : (∑ q ∈ S, (q + 1).factorization 5) ≤ 1 := (sum_subset_le hSL _).trans h5
  have hs7 : (∑ q ∈ S, (q + 1).factorization 7) ≤ 1 := (sum_subset_le hSL _).trans h7
  have ha : A.card ≤ 4 - ∑ q ∈ S, (q + 1).factorization 3 := by
    have := (spent_add_card_le hSL hAL hSA (by norm_num : Nat.Prime 3) hAd).trans h3
    omega
  have hb : B.card ≤ 1 - ∑ q ∈ S, (q + 1).factorization 5 := by
    have := (spent_add_card_le hSL hBL hSB (by norm_num : Nat.Prime 5) hBd).trans h5
    omega
  have hc : C.card ≤ 1 - ∑ q ∈ S, (q + 1).factorization 7 := by
    have := (spent_add_card_le hSL hCL hSC (by norm_num : Nat.Prime 7) hCd).trans h7
    omega
  have hforbid : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 →
      c ∉ ({3, 5, 7} : Finset ℕ) → ¬c ∣ q + 1 := by
    intro q hq c hp h2 hn hd
    exact hn (hLeaf q hq c hp h2 hd)
  have h47 : ∀ q ∈ T, 47 ≤ q := by
    intro q hq
    by_contra hlt
    have hc := small_classification ⟨q, by omega⟩ (hP q (hTL hq)).1
      (hP q (hTL hq)).2 (hAvoid q (hTL hq))
      (hforbid q (hTL hq) 11 (by norm_num) (by norm_num) (by norm_num))
      (hforbid q (hTL hq) 19 (by norm_num) (by norm_num) (by norm_num))
    exact (Finset.mem_filter.mp hq).2 hc
  have h79 : ∀ q ∈ B, 79 ≤ q := by
    intro q hq
    by_contra hlt
    exact five_parent_cutoff ⟨q, by omega⟩ (hP q (hBL hq)).1 (h47 q (hUT (hBU hq)))
      (Finset.mem_filter.mp (hBU hq)).2 (hBd q hq)
  have h223 : ∀ q ∈ C, 223 ≤ q := by
    intro q hq
    by_contra hlt
    have hval : (q + 1).factorization 7 ≤ 1 := by
      have hsingle : (q + 1).factorization 7 ≤ ∑ r ∈ L, (r + 1).factorization 7 :=
        Finset.single_le_sum (f := fun r : ℕ => (r + 1).factorization 7)
          (fun _ _ => Nat.zero_le _) (hCL hq)
      exact hsingle.trans h7
    exact seven_parent_cutoff ⟨q, by omega⟩ (hP q (hCL hq)).1 (h47 q (hUT (hCU hq)))
      (Finset.mem_filter.mp (hCU hq)).2 (Finset.mem_filter.mp hq).2 (hCd q hq)
      (hforbid q (hCL hq) 13 (by norm_num) (by norm_num) (by norm_num)) hval
  have hprodA : (∏ q ∈ A, W q) ≤ (24 / 23 : ℚ) ^ (4 - ∑ q ∈ S, (q + 1).factorization 3) := by
    apply product_le_pow (fun q hq => (hW q (hAL hq)).1) _ (by norm_num) ha
    intro q hq
    exact (hW q (hAL hq)).2.trans (by
      have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti
        (by norm_num : 2 ≤ 47) (h47 q (hAT hq))
      norm_num at h
      exact h)
  have hprodB : (∏ q ∈ B, W q) ≤ (40 / 39 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 5) := by
    apply product_le_pow (fun q hq => (hW q (hBL hq)).1) _ (by norm_num) hb
    intro q hq
    exact (hW q (hBL hq)).2.trans (by
      have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti
        (by norm_num : 2 ≤ 79) (h79 q hq)
      norm_num at h
      exact h)
  have hprodC : (∏ q ∈ C, W q) ≤ (112 / 111 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 7) := by
    apply product_le_pow (fun q hq => (hW q (hCL hq)).1) _ (by norm_num) hc
    intro q hq
    exact (hW q (hCL hq)).2.trans (by
      have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti
        (by norm_num : 2 ≤ 223) (h223 q hq)
      norm_num at h
      exact h)
  have hsmall : (∏ q ∈ S, W q) ≤ ∏ q ∈ S, smallWeight q := by
    apply Finset.prod_le_prod (fun q hq => (hW q (hSL hq)).1)
    intro q hq
    have hqsmall := (Finset.mem_filter.mp hq).2
    simp only [smallLeaves, Finset.mem_insert, Finset.mem_singleton] at hqsmall
    rcases hqsmall with rfl | rfl | rfl | rfl | rfl
    · simpa [smallWeight] using h17
    · have := (hW 19 (hSL hq)).2
      norm_num [smallWeight] at this ⊢
      exact this
    · simpa [smallWeight] using h23
    · have := (hW 29 (hSL hq)).2
      norm_num [smallWeight] at this ⊢
      exact this
    · have := (hW 41 (hSL hq)).2
      norm_num [smallWeight] at this ⊢
      exact this
  have hsplit : (∏ q ∈ L, W q) = (∏ q ∈ S, W q) * (∏ q ∈ A, W q) *
      (∏ q ∈ B, W q) * ∏ q ∈ C, W q := by
    have h0 := Finset.prod_filter_mul_prod_filter_not L (· ∈ smallLeaves) W
    have h1 := Finset.prod_filter_mul_prod_filter_not T (fun q => 3 ∣ q + 1) W
    have h2 := Finset.prod_filter_mul_prod_filter_not U (fun q => 5 ∣ q + 1) W
    change (∏ q ∈ S, W q) * (∏ q ∈ T, W q) = ∏ q ∈ L, W q at h0
    change (∏ q ∈ A, W q) * (∏ q ∈ U, W q) = ∏ q ∈ T, W q at h1
    change (∏ q ∈ B, W q) * (∏ q ∈ C, W q) = ∏ q ∈ U, W q at h2
    rw [← h0, ← h1, ← h2]
    ring
  have hsmall0 : (0 : ℚ) ≤ ∏ q ∈ S, smallWeight q :=
    Finset.prod_nonneg fun q _ => (smallWeight_pos q).le
  have hbound : (∏ q ∈ L, W q) ≤ (∏ q ∈ S, smallWeight q) *
      (24 / 23 : ℚ) ^ (4 - ∑ q ∈ S, (q + 1).factorization 3) *
      (40 / 39 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 5) *
      (112 / 111 : ℚ) ^ (1 - ∑ q ∈ S, (q + 1).factorization 7) := by
    rw [hsplit]
    apply mul_le_mul
    · apply mul_le_mul
      · exact mul_le_mul hsmall hprodA
          (Finset.prod_nonneg fun q hq => (hW q (hAL hq)).1)
          (Finset.prod_nonneg fun q _ => (smallWeight_pos q).le)
      · exact hprodB
      · exact Finset.prod_nonneg fun q hq => (hW q (hBL hq)).1
      · positivity
    · exact hprodC
    · exact Finset.prod_nonneg fun q hq => (hW q (hCL hq)).1
    · positivity
  exact hbound.trans (finite_certificate S
    (Finset.mem_powerset.mpr fun _ hq => (Finset.mem_filter.mp hq).2) hs3 hs5 hs7)

theorem leaf_bound {L : Finset ℕ} {W : ℕ → ℚ}
    (hP : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hAvoid : ∀ q ∈ L, q ∉ ({3, 5, 7, 11, 13, 31} : Finset ℕ))
    (hLeaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 →
      c ∈ ({3, 5, 7} : Finset ℕ))
    (h3 : (∑ q ∈ L, (q + 1).factorization 3) ≤ 4)
    (h5 : (∑ q ∈ L, (q + 1).factorization 5) ≤ 1)
    (h7 : (∑ q ∈ L, (q + 1).factorization 7) ≤ 1)
    (hW : ∀ q ∈ L, 0 < W q ∧ W q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h17 : W 17 ≤ 12 / 11) (h23 : W 23 ≤ 18 / 17)
    (hM : W 3 = 1 ∧ W 7 = 1 ∧ W 31 = 1 ∧ W 127 = 64 / 63) :
    (∏ q ∈ L, W q) ≤ (215040 / 159137 : ℚ) * (64 / 63) * (2048 / 2047) := by
  classical
  let D := L.filter (fun q => 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1)
  let M := L.filter (fun q => ¬(3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1))
  have hDL : D ⊆ L := Finset.filter_subset _ _
  have hML : M ⊆ L := Finset.filter_subset _ _
  have hD : (∏ q ∈ D, W q) ≤ 215040 / 159137 :=
    nonmersenne_leaf_bound (fun q hq => hP q (hDL hq))
      (fun q hq => hAvoid q (hDL hq)) (fun q hq => hLeaf q (hDL hq))
      (fun _ hq => (Finset.mem_filter.mp hq).2)
      ((sum_subset_le hDL _).trans h3) ((sum_subset_le hDL _).trans h5)
      ((sum_subset_le hDL _).trans h7)
      (fun q hq => ⟨(hW q (hDL hq)).1.le, (hW q (hDL hq)).2⟩) h17 h23
  have hm : ∀ q ∈ M, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hcN := hLeaf q (hML hq) c hc hc2 hd
    have hn := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
    rcases hcN with rfl | rfl | rfl
    · exact hn (Or.inl hd)
    · exact hn (Or.inr (Or.inl hd))
    · exact hn (Or.inr (Or.inr hd))
  have hMb : (∏ q ∈ M, W q) ≤ (64 / 63 : ℚ) * (2048 / 2047) := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mersenne_bound W M
      (fun q hq => (hP q (hML hq)).1) hm (fun q hq => hW q (hML hq))
      (by rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2]; norm_num)
    simpa only [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2, one_mul] using h
  have hsplit := Finset.prod_filter_mul_prod_filter_not L
    (fun q => 3 ∣ q + 1 ∨ 5 ∣ q + 1 ∨ 7 ∣ q + 1) W
  change (∏ q ∈ D, W q) * (∏ q ∈ M, W q) = ∏ q ∈ L, W q at hsplit
  rw [← hsplit, mul_assoc]
  exact mul_le_mul hD hMb (Finset.prod_nonneg fun q hq => (hW q (hML hq)).1.le) (by norm_num)

theorem leaf_bound_lt_required :
    (215040 / 159137 : ℚ) * (64 / 63) * (2048 / 2047) < 2835 / 2049 := by
  norm_num

end Erdos1052Residual2835

namespace Erdos1052Residual2835

open scoped BigOperators

/-- The coefficient-2835 residual balance with 31 absent forces 11 or 13.
This is a conditional support restriction, not a uniform bound on a. -/
theorem eleven_or_thirteen {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h5 : 5 ∉ P) (h7 : 7 ∉ P) (h31 : 31 ∉ P)
    (ha : 11 ≤ a)
    (hbal : (2 ^ a + 1) * ∏ q ∈ P, (q + 1) =
      2 ^ (a - 11) * 2835 * ∏ q ∈ P, q) :
    11 ∈ P ∨ 13 ∈ P := by
  classical
  by_contra hnone
  obtain ⟨h11, h13⟩ := not_or.mp hnone
  obtain ⟨b3, b5, b7⟩ := Erdos1052Residual.residual_budgets
    (fun q hq => (hP q hq).1) h3 h5 h7 hbal
  obtain ⟨L, hLP, hLeaf, hlo⟩ := leaf_product_lower hP h3 h7 h31 ha hbal
  have hAvoid : ∀ q ∈ L, q ∉ ({3, 5, 7, 11, 13, 31} : Finset ℕ) := by
    intro q hq hb
    have hqP := hLP hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  have hW : ∀ q ∈ L, 0 < W q ∧ W q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    have hqP := hLP hq
    have hb := W_bounds (hP q hqP).1.two_le
      (fun h => h3 (h ▸ hqP)) (fun h => h7 (h ▸ hqP))
      (fun h => h31 (h ▸ hqP))
    exact ⟨lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (q : ℚ)) hb.1, hb.2⟩
  have hi := leaf_bound (fun q hq => hP q (hLP hq)) hAvoid hLeaf
    ((Finset.sum_le_sum_of_subset_of_nonneg hLP (fun _ _ _ => Nat.zero_le _)).trans b3)
    ((Finset.sum_le_sum_of_subset_of_nonneg hLP (fun _ _ _ => Nat.zero_le _)).trans b5)
    ((Finset.sum_le_sum_of_subset_of_nonneg hLP (fun _ _ _ => Nat.zero_le _)).trans b7)
    hW (by norm_num [W]) (by norm_num [W]) (by norm_num [W])
  exact (not_lt_of_ge hlo) (hi.trans_lt leaf_bound_lt_required)

end Erdos1052Residual2835
