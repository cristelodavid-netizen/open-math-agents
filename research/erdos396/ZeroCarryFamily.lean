import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization

/-!
An elementary obstruction to replacing the joint carry requirement by its
necessary prime-power size bounds. This is not a new density theorem.
For an odd prime p, n = p(p+1) has base-p digits 110 and no doubling carries,
although every prime power dividing n is at most p+1 and passes the usual
square-size test. This is related to the previously recorded zero-carry
families; no novelty claim is made.
-/

namespace Erdos396JointObstruction

theorem zero_carries {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    (p*(p+1)).centralBinom.factorization p = 0 := by
  have hsq : 2*p < p^2 := by nlinarith
  have hbound : 2*(p*(p+1)) < p^3 := by
    have hh : 2*(p+1) < p^2 := by nlinarith
    have h := Nat.mul_lt_mul_of_pos_left hh hp.pos
    nlinarith
  have hlog : Nat.log p (p*(p+1)+p*(p+1)) < 3 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by positivity)).mpr (by omega)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi
  have hi' := Finset.mem_Ico.mp hi
  have hi2 : i = 1 ∨ i = 2 := by omega
  rcases hi2 with rfl | rfl
  · simp [hp.ne_zero]
  · have hr : p*(p+1) % p^2 = p := by
      rw [show p*(p+1) = p^2+p by ring, Nat.add_mod]
      simp [Nat.mod_eq_of_lt (show p < p^2 by nlinarith)]
    simpa [hr, not_le, two_mul] using hsq

theorem prime_power_le {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q^e ∣ p*(p+1)) : q^e ≤ p+1 := by
  by_cases heq : q = p
  · subst q
    have hc : Nat.Coprime p (p+1) := by simp
    have hv : p^e ∣ p := (hc.pow_left e).dvd_of_dvd_mul_right hd
    exact (Nat.le_of_dvd hp.pos hv).trans (Nat.le_succ _)
  · have hc : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr (by
      intro hqp
      have := (Nat.dvd_prime hp).mp hqp
      rcases this with h | h
      · exact hq.ne_one h
      · exact heq h)
    exact Nat.le_of_dvd (by omega) ((hc.pow_left e).dvd_of_dvd_mul_left hd)

theorem all_prime_power_barriers {p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : q^e ∣ p*(p+1)) : (q^e)^2 ≤ 2*(p*(p+1)) := by
  have h := prime_power_le hp hq hd
  have hh := hp.two_le
  nlinarith [sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _) |>.mpr h]

theorem not_governor {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    ¬ p*(p+1) ∣ (p*(p+1)).centralBinom := by
  intro h
  have hd : p ∣ (p*(p+1)).centralBinom := (dvd_mul_right p (p+1)).trans h
  have pos : 0 < (p*(p+1)).centralBinom.factorization p :=
    (Nat.Prime.factorization_pos_of_dvd hp (Nat.centralBinom_ne_zero _) hd)
  rw [zero_carries hp hodd] at pos
  omega

end Erdos396JointObstruction
