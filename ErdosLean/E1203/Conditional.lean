import ErdosLean.E1203.LowerBound

/-!
# Erdős 1203: a conditional reduction

`ShortIntervalOmega A ε`: for every large `n`, the interval `[n + 16, n + (log n)^A]` contains an
integer with at least `ε · log log n` distinct prime factors. (Heuristically a typical integer
near `n` has about `log log n` of them, so this is expected for every `A ≥ 1` and `ε < 1`; it
is a statement about all short intervals, which is beyond current sieve methods.)

We prove that `ShortIntervalOmega A ε` for any single pair `A, ε > 0` implies the full
conjecture `Erdos1203.erdos_1203`, with the quantitative bound
`F n ≥ (ε / A) · log (A · log log n)`.
-/

open Real Filter Topology
open scoped ArithmeticFunction.omega

namespace Erdos1203Work

/-- Short-interval hypothesis on the number of distinct prime factors. -/
def ShortIntervalOmega (A ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 16 ≤ k ∧ (k : ℝ) ≤ (log n) ^ A ∧ ε * log (log n) ≤ ω (n + k)

/-- Quantitative form: under the hypothesis, `F n ≥ (ε / A) · log (A · log log n)`
for all large `n`. -/
theorem F_ge_of_shortInterval {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (H : ShortIntervalOmega A ε) :
    ∀ᶠ n : ℕ in atTop, ε / A * log (A * log (log n)) ≤ Erdos1203.F n := by
  filter_upwards [H, eventually_ge_atTop 3] with n ⟨k, hk16, hkn, hω⟩ hn3
  have hk16R : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  -- `log n > 1`
  have hlogn : 1 < log (n : ℝ) := by
    rw [lt_log_iff_exp_lt (by linarith)]; have := Real.exp_one_lt_d9; linarith
  set L := log (k : ℝ) with hL
  set Λ := A * log (log (n : ℝ)) with hΛ
  have he : exp 1 ≤ L := by
    have h16 : log (16 : ℝ) = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.exp_one_lt_d9
    have : log (16 : ℝ) ≤ L := log_le_log (by norm_num) hk16R
    linarith
  have hLΛ : L ≤ Λ := by
    have := log_le_log (by linarith) hkn
    rwa [Real.log_rpow (by linarith)] at this
  have heΛ : exp 1 ≤ Λ := he.trans hLΛ
  have hg : log Λ / Λ ≤ log L / L := log_div_self_antitoneOn he heΛ hLΛ
  have hΛpos : 0 < Λ := lt_of_lt_of_le (exp_pos 1) heΛ
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos 1) he
  have hlogL : 0 ≤ log L / L := div_nonneg (log_nonneg (by
    have := Real.add_one_le_exp (1 : ℝ); linarith)) hLpos.le
  have hω' : ε / A * Λ ≤ ω (n + k) := by
    rw [hΛ]; field_simp; linarith
  have hF : term n k ≤ Erdos1203.F n := le_ciSup (bddAbove_term n) k
  refine le_trans ?_ hF
  unfold term
  rw [← hL]
  calc ε / A * log Λ = ε / A * Λ * (log Λ / Λ) := by field_simp
    _ ≤ ω (n + k) * (log L / L) := by
        apply mul_le_mul hω' hg (div_nonneg (log_nonneg (by
          have := Real.add_one_le_exp (1 : ℝ); linarith)) hΛpos.le)
        positivity

/-- **Conditional reduction.** If `ShortIntervalOmega A ε` holds for some `A, ε > 0`, then
`F n → ∞`, which is the statement `Erdos1203.erdos_1203`. -/
theorem erdos_1203_of_shortInterval {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε)
    (H : ShortIntervalOmega A ε) : Tendsto Erdos1203.F atTop atTop := by
  have hlim : Tendsto (fun n : ℕ => ε / A * log (A * log (log (n : ℝ)))) atTop atTop := by
    refine Tendsto.const_mul_atTop (by positivity) ?_
    refine tendsto_log_atTop.comp ?_
    refine Tendsto.const_mul_atTop hA ?_
    exact tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono' atTop (F_ge_of_shortInterval hA hε H) hlim

end Erdos1203Work
