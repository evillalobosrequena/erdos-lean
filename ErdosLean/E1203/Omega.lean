import Mathlib

open Real Finset
open scoped ArithmeticFunction.omega

namespace Erdos1203Work

lemma omega_eq_card (m : ℕ) : ω m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- Elementary bound: `ω m ≤ z + log m / log z` for every `z > 1`. -/
lemma omega_le (m : ℕ) {z : ℝ} (hz : 1 < z) : (ω m : ℝ) ≤ z + log m / log z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp; linarith
  have hlz : 0 < log z := log_pos hz
  rw [omega_eq_card, ← Finset.card_filter_add_card_filter_not (fun p : ℕ => (p : ℝ) ≤ z)]
  push_cast
  gcongr
  · -- small primes
    calc ((m.primeFactors.filter fun p : ℕ => (p : ℝ) ≤ z).card : ℝ)
        ≤ ((Finset.Icc 1 ⌊z⌋₊).card : ℝ) := by
          gcongr
          intro p hp
          simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
          simp only [Finset.mem_Icc]
          exact ⟨hp.1.1.one_lt.le, Nat.le_floor hp.2⟩
      _ ≤ z := by
          simp only [Nat.card_Icc, add_tsub_cancel_right]
          exact Nat.floor_le (by linarith)
  · -- large primes
    set T := m.primeFactors.filter fun p : ℕ => ¬ (p : ℝ) ≤ z
    rw [le_div_iff₀ hlz]
    have hprod : (z ^ T.card : ℝ) ≤ (m : ℝ) := by
      calc (z ^ T.card : ℝ) = ∏ _p ∈ T, z := by simp
        _ ≤ ∏ p ∈ T, (p : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by linarith)
          intro p hp
          simp only [T, Finset.mem_filter] at hp
          exact (not_le.mp hp.2).le
        _ ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, ← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (Finset.prod_pos fun p hp =>
              (Nat.prime_of_mem_primeFactors hp).pos)
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
        _ ≤ (m : ℝ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have := log_le_log (by positivity) hprod
    rwa [log_pow] at this

end Erdos1203Work

namespace Erdos1203Work

/-- The term inside the supremum defining `F`. -/
noncomputable def term (n k : ℕ) : ℝ := (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))

lemma term_le_six {n k : ℕ} (hkn : n ≤ k) (hk3 : 3 ≤ k) : term n k ≤ 6 := by
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set L := log (k : ℝ) with hL
  have hL1 : 1 < L := by
    rw [hL, lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  set s := √L with hs
  have hs1 : 1 < s := by rw [hs]; rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsL : s ^ 2 = L := Real.sq_sqrt (by linarith)
  have hlogs : 0 < log s := log_pos hs1
  have hlogL : log L = 2 * log s := by rw [← hsL, log_pow]; push_cast; ring
  have hω := omega_le (n + k) hs1
  have hnk : log ((n + k : ℕ) : ℝ) ≤ 2 * s ^ 2 := by
    have hnk' : (n : ℝ) ≤ k := by exact_mod_cast hkn
    have h2k : ((n + k : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
    calc log ((n + k : ℕ) : ℝ) ≤ log (2 * k) := log_le_log (by positivity) h2k
      _ = log 2 + L := by rw [log_mul (by norm_num) (by linarith)]
      _ ≤ 2 * s ^ 2 := by rw [hsL]; have := Real.log_two_lt_d9; linarith
  have hls : log s < s := (log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
  have hg : 0 ≤ log L / L := div_nonneg (by rw [hlogL]; positivity) (by linarith)
  unfold term
  rw [← hL]
  calc (ω (n + k) : ℝ) * (log L / L)
      ≤ (s + log ((n + k : ℕ) : ℝ) / log s) * (log L / L) := mul_le_mul_of_nonneg_right hω hg
    _ = 2 * (log s / s) + 2 * (log ((n + k : ℕ) : ℝ) / s ^ 2) := by
        rw [hlogL, ← hsL]; field_simp
    _ ≤ 2 * 1 + 2 * 2 := by
        gcongr
        · rw [div_le_one (by linarith)]; exact hls.le
        · rw [div_le_iff₀ (by positivity)]; linarith
    _ = 6 := by norm_num

lemma bddAbove_term (n : ℕ) : BddAbove (Set.range (term n)) := by
  refine ⟨max 6 (∑ k ∈ Finset.range (max n 3), |term n k|), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < max n 3
  · refine le_max_of_le_right ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun k => |term n k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hk)
  · push Not at hk
    exact le_max_of_le_left (term_le_six (le_of_max_le_left hk) (le_of_max_le_right hk))

end Erdos1203Work
