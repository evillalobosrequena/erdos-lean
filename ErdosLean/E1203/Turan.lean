import Mathlib

/-!
# A Turán-type variance bound for prime divisors in a finite set of primes
-/

open Real Finset

namespace Erdos1203Work

/-- Number of primes of `S` dividing `m`. -/
noncomputable def cnt (S : Finset ℕ) (m : ℕ) : ℝ := ∑ p ∈ S, if p ∣ m then (1 : ℝ) else 0

/-- `∑_{p ∈ S} 1/p`. -/
noncomputable def recip (S : Finset ℕ) : ℝ := ∑ p ∈ S, (1 : ℝ) / p

lemma card_dvd_le (N d : ℕ) (hd : 0 < d) :
    (#{m ∈ Ioc 0 N | d ∣ m} : ℝ) ≤ N / d := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self N d

lemma card_dvd_ge (N d : ℕ) (hd : 0 < d) :
    (N : ℝ) / d - 1 ≤ (#{m ∈ Ioc 0 N | d ∣ m} : ℝ) := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (N : ℝ) < (N / d + 1 : ℕ) * d := by
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd
  rw [sub_le_iff_le_add, div_le_iff₀ hdR]
  push_cast at h1
  linarith

lemma sum_ite_dvd (N d : ℕ) :
    ∑ m ∈ Ioc 0 N, (if d ∣ m then (1 : ℝ) else 0) = (#{m ∈ Ioc 0 N | d ∣ m} : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

variable {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
include hS

lemma sum_cnt_ge (N : ℕ) : N * recip S - S.card ≤ ∑ m ∈ Ioc 0 N, cnt S m := by
  unfold cnt recip
  rw [Finset.sum_comm, Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_sub_distrib]
  gcongr with p hp
  rw [sum_ite_dvd]
  have := card_dvd_ge N p (hS p hp).pos
  rw [mul_one_div]; exact this

lemma card_dvd_dvd_le (N : ℕ) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) :
    (#{m ∈ Ioc 0 N | p ∣ m ∧ q ∣ m} : ℝ) ≤
      (N : ℝ) / (p * q) + if p = q then (N : ℝ) / p else 0 := by
  have hp0 := (hS p hp).pos
  have hq0 := (hS q hq).pos
  by_cases hpq : p = q
  · subst hpq
    simp only [and_self, ite_true]
    have := card_dvd_le N p hp0
    have : (0 : ℝ) ≤ N / (p * p) := by positivity
    linarith
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq
    have hfil : ({m ∈ Ioc 0 N | p ∣ m ∧ q ∣ m} : Finset ℕ) = {m ∈ Ioc 0 N | p * q ∣ m} := by
      refine Finset.filter_congr fun m _ => ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
    rw [hfil]; simp only [hpq, ite_false, add_zero]
    have := card_dvd_le N (p * q) (Nat.mul_pos hp0 hq0)
    push_cast at this; exact this

lemma sum_cnt_sq_le (N : ℕ) :
    ∑ m ∈ Ioc 0 N, cnt S m ^ 2 ≤ N * recip S ^ 2 + N * recip S := by
  unfold cnt recip
  have expand : ∀ m, (∑ p ∈ S, if p ∣ m then (1 : ℝ) else 0) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, if p ∣ m ∧ q ∣ m then (1 : ℝ) else 0 := by
    intro m
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : p ∣ m <;> by_cases h2 : q ∣ m <;> simp [h1, h2]
  simp_rw [expand]
  rw [Finset.sum_comm]
  have hrhs : (N : ℝ) * (∑ p ∈ S, (1 : ℝ) / p) ^ 2 + N * ∑ p ∈ S, (1 : ℝ) / p =
      ∑ p ∈ S, ∑ q ∈ S, ((N : ℝ) / (p * q) + if p = q then (N : ℝ) / p else 0) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [hp, ite_true]
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      field_simp
    · field_simp
  rw [hrhs]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact card_dvd_dvd_le hS N hp hq

/-- **Turán's inequality** (truncated to the primes in `S`). -/
lemma turan (N : ℕ) :
    ∑ m ∈ Ioc 0 N, (cnt S m - recip S) ^ 2 ≤ N * recip S + 2 * recip S * S.card := by
  have h1 := sum_cnt_ge hS N
  have h2 := sum_cnt_sq_le hS N
  have hs : 0 ≤ recip S := Finset.sum_nonneg fun p _ => by positivity
  have expand : ∑ m ∈ Ioc 0 N, (cnt S m - recip S) ^ 2 =
      ∑ m ∈ Ioc 0 N, cnt S m ^ 2 - 2 * recip S * ∑ m ∈ Ioc 0 N, cnt S m +
        N * recip S ^ 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Nat.card_Ioc, nsmul_eq_mul]
    simp only [Nat.sub_zero]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [expand]
  nlinarith

/-- Few `m ≤ N` have at most `s/2` prime factors from `S`. -/
lemma card_cnt_le (N : ℕ) (hpos : 0 < recip S) :
    (#{m ∈ Ioc 0 N | cnt S m ≤ recip S / 2} : ℝ) ≤
      4 * N / recip S + 8 * S.card / recip S := by
  set s := recip S
  have key : (#{m ∈ Ioc 0 N | cnt S m ≤ s / 2} : ℝ) * (s / 2) ^ 2 ≤
      ∑ m ∈ Ioc 0 N, (cnt S m - s) ^ 2 := by
    calc (#{m ∈ Ioc 0 N | cnt S m ≤ s / 2} : ℝ) * (s / 2) ^ 2
        = ∑ m ∈ Ioc 0 N with cnt S m ≤ s / 2, (s / 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Ioc 0 N with cnt S m ≤ s / 2, (cnt S m - s) ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_filter] at hm
          have h0 : 0 ≤ cnt S m := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          nlinarith [hm.2]
      _ ≤ ∑ m ∈ Ioc 0 N, (cnt S m - s) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
  have ht := turan hS N
  have hsq : 0 < (s / 2) ^ 2 := by positivity
  rw [← le_div_iff₀ hsq] at key
  calc _ ≤ _ := key
    _ ≤ (N * s + 2 * s * S.card) / (s / 2) ^ 2 := by gcongr
    _ = 4 * N / s + 8 * S.card / s := by field_simp; ring

end Erdos1203Work
