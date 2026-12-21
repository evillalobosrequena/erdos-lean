import ErdosLean.E1203.Omega

open Real Finset Filter
open scoped ArithmeticFunction.omega

namespace Erdos1203Work

/-- `log` of the primorial is at most `(#primes ≤ y) · log y`. -/
lemma log_primorial_le (y : ℕ) :
    log (primorial y : ℝ) ≤ (Nat.primesLE y).card * log y := by
  rw [primorial_eq_prod_primesLE, Nat.cast_prod, log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primesLE hp).pos; positivity)]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  gcongr with p hp
  · exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
  · exact_mod_cast Nat.le_of_mem_primesLE hp

/-- Key construction: a multiple of `y#` at distance `k ∈ [y#, 2·y#)` from `n`. -/
lemma exists_term_ge (n y : ℕ) (hy : 3 ≤ y) :
    ∃ k, ((Nat.primesLE y).card : ℝ) *
      (log (log (primorial y : ℝ)) / (log (primorial y : ℝ) + log 2)) ≤ term n k := by
  set P := primorial y with hP
  have hP6 : 6 ≤ P := by
    have : primorial 3 ≤ P := primorial_mono hy
    have h3 : primorial 3 = 6 := by decide
    omega
  have hPpos : 0 < P := by omega
  set k := P + (P - n % P) % P with hk
  have hkP : P ≤ k := by omega
  have hk2P : k < 2 * P := by have := Nat.mod_lt (P - n % P) hPpos; omega
  have hdvd : P ∣ n + k := by
    have hmod : n % P < P := Nat.mod_lt _ hPpos
    rw [Nat.dvd_iff_mod_eq_zero, hk]
    rw [show n + (P + (P - n % P) % P) = (n + (P - n % P) % P) + P by ring, Nat.add_mod_right]
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases h0 : n % P = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show P - n % P < P by omega)]
      rw [show n % P + (P - n % P) = P by omega, Nat.mod_self]
  refine ⟨k, ?_⟩
  -- ω(n+k) ≥ #primes ≤ y
  have hω : ((Nat.primesLE y).card : ℝ) ≤ ω (n + k) := by
    rw [omega_eq_card, ← primeFactors_primorial]
    exact_mod_cast Finset.card_le_card (Nat.primeFactors_mono hdvd (by omega))
  set L := log (P : ℝ)
  have hPR : (6 : ℝ) ≤ P := by exact_mod_cast hP6
  have hL1 : 1 ≤ L := by
    rw [le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hkR1 : (P : ℝ) ≤ k := by exact_mod_cast hkP
  have hkR2 : (k : ℝ) < 2 * P := by exact_mod_cast hk2P
  have hlogk1 : L ≤ log k := log_le_log (by linarith) hkR1
  have hlogk2 : log k ≤ L + log 2 := by
    rw [← log_mul (by linarith) (by norm_num)]
    exact log_le_log (by linarith) (by linarith)
  have hll : log L ≤ log (log k) := log_le_log (by linarith) hlogk1
  have hlogL : 0 ≤ log L := log_nonneg hL1
  unfold term
  calc ((Nat.primesLE y).card : ℝ) * (log L / (L + log 2))
      ≤ ω (n + k) * (log (log k) / log k) := by
        gcongr
        · exact le_trans hlogL hll
        · linarith
        -- hll and hlogk2 used by gcongr
  -- done

end Erdos1203Work
