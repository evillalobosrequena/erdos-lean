import ErdosLean.E1203.Lower
import FormalConjectures.ErdosProblems.«1203»

/-!
# Erdős 1203: `F n ≥ 1` for every `n`

Taking `k ∈ [y#, 2·y#)` with `y# ∣ n + k` gives `ω(n+k) ≥ π(y)`, and Chebyshev's bound
`log y# ≥ y/2` makes the ratio tend to `1` as `y → ∞`.
-/

open Real Finset Filter Topology
open scoped ArithmeticFunction.omega

namespace Erdos1203Work

lemma eventually_log_le_mul_sqrt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c * √x := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  rw [Real.sqrt_eq_rpow]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
    abs_of_nonneg (rpow_nonneg (by linarith) _)] at hx
  exact hx

/-- Chebyshev-type lower bound: `log (y#) ≥ y / 2` for all large `y`. -/
lemma eventually_half_le_log_primorial :
    ∀ᶠ y : ℕ in atTop, (y : ℝ) / 2 ≤ log (primorial y : ℝ) := by
  have h := tendsto_natCast_atTop_atTop.eventually (eventually_log_le_mul_sqrt (c := 1 / 50)
    (by norm_num))
  filter_upwards [h, eventually_ge_atTop 6] with y hy hy6
  have hθ := Chebyshev.theta_ge y
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hθ
  have hyR : (6 : ℝ) ≤ y := by exact_mod_cast hy6
  have hsq : √(y : ℝ) ≤ y := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsq0 : 0 ≤ √(y : ℝ) := Real.sqrt_nonneg _
  have hlog1 : log ((y : ℝ) + 1) ≤ log 2 + log y := by
    rw [← log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h2 : 2 * √(y : ℝ) * log y ≤ 2 * √(y : ℝ) * (1 / 50 * √(y : ℝ)) := by gcongr
  have h3 : √(y : ℝ) * √(y : ℝ) = y := Real.mul_self_sqrt (by linarith)
  nlinarith

/-- The decisive inequality: for any `n` and every `y ≥ 6` with `log (y#) ≥ y/2`,
`F n ≥ 1 - (log 2 / log y + 2 log 2 / y)`. -/
lemma one_sub_le_F (n y : ℕ) (hy : 6 ≤ y) (hL : (y : ℝ) / 2 ≤ log (primorial y : ℝ)) :
    1 - (log 2 / log y + 2 * log 2 / y) ≤ Erdos1203.F n := by
  obtain ⟨k, hk⟩ := exists_term_ge n y (by omega)
  have hF : term n k ≤ Erdos1203.F n := le_ciSup (bddAbove_term n) k
  refine le_trans ?_ (hk.trans hF)
  set r : ℝ := ((Nat.primesLE y).card : ℝ)
  set L := log (primorial y : ℝ)
  have hyR : (6 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : log 2 < log y := log_lt_log (by norm_num) (by linarith)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlyp : 0 < log y := by linarith
  have hLpos : 0 < L := by linarith
  have hrL : L ≤ r * log y := log_primorial_le y
  have hr : L / log y ≤ r := by rw [div_le_iff₀ hlyp]; exact hrL
  have hlogL : log y - log 2 ≤ log L := by
    rw [← log_div (by linarith) (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have hlogL0 : 0 ≤ log y - log 2 := by linarith
  -- r * (log L / (L + log 2)) ≥ (L / log y) * ((log y - log 2) / (L + log 2))
  have step1 : (L / log y) * ((log y - log 2) / (L + log 2)) ≤ r * (log L / (L + log 2)) := by
    gcongr
  refine le_trans ?_ step1
  -- now pure algebra
  have e : (L / log y) * ((log y - log 2) / (L + log 2)) =
      (1 - log 2 / log y) * (1 - log 2 / (L + log 2)) := by
    field_simp
    ring
  rw [e]
  have ha : 0 ≤ log 2 / log y := by positivity
  have ha1 : log 2 / log y ≤ 1 := by rw [div_le_one hlyp]; linarith
  have hb : log 2 / (L + log 2) ≤ 2 * log 2 / y := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hb0 : 0 ≤ log 2 / (L + log 2) := by positivity
  nlinarith

/-- **Theorem (B).** `F n ≥ 1` for every `n`. -/
theorem one_le_F (n : ℕ) : 1 ≤ Erdos1203.F n := by
  have hlim : Tendsto (fun y : ℕ => 1 - (log 2 / log y + 2 * log 2 / y)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun y : ℕ => log 2 / log (y : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun y : ℕ => 2 * log 2 / (y : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (h1.add h2)
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_half_le_log_primorial, eventually_ge_atTop 6] with y hL hy
  exact one_sub_le_F n y hy hL

/-- The `lower_bound` variant of formal-conjectures, in its exact form. -/
theorem erdos_1203_lower_bound :
    ∀ ε > 0, ∀ᶠ n in atTop, Erdos1203.F n ≥ 1 - ε := by
  intro ε hε
  exact Eventually.of_forall fun n => le_trans (by linarith) (one_le_F n)

end Erdos1203Work
