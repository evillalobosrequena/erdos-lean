import ErdosLean.Erdos458
import Mathlib.NumberTheory.Chebyshev

/-!
# Erdős 458: las excepciones tienen densidad cero

Incondicionalmente, el conjunto de `k` para los que falla la desigualdad de Erdős 458 tiene
densidad natural cero:

`#{k < N : falla} / N → 0`.

Idea: si falla para `k`, el hueco `(p_k, p_{k+1})` contiene una potencia de primo, que no es primo,
luego es `q^j` con `j ≥ 2`. Los huecos son disjuntos, así que hay a lo sumo tantas excepciones
`k < N` como potencias propias de primo `< p_N`, que son `O(√p_N · log p_N)`. Con la cota de
Chebyshev de Mathlib (`Chebyshev.pi_ge`), `N + 1 = π(p_N) ≫ p_N / log p_N`, y el cociente tiende a
cero.
-/

namespace Erdos458Work

open Erdos458 Filter Asymptotics Real Topology

/-- `k` es una excepción de Erdős 458. -/
def Bad (k : ℕ) : Prop :=
  ¬ lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime)

theorem no_prime_in_gap (k : ℕ) :
    ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime := by
  intro c hc1 hc2 hc
  have := Nat.le_nth_of_lt_nth_succ hc1 hc
  omega

/-- Una excepción da una potencia propia de primo `q^j` dentro del hueco. -/
theorem exists_pow_of_bad {k : ℕ} (hk : Bad k) :
    ∃ q j, q.Prime ∧ 2 ≤ j ∧ Nat.nth Nat.Prime k < q ^ j ∧ q ^ j < Nat.nth Nat.Prime (k + 1) := by
  have hlt := nth_prime_lt_succ k
  have hp := Nat.prime_nth_prime k
  by_contra hcon
  apply hk
  rw [erdos_458_iff, nth_Prime_eq]
  have h1 : gapFactor (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1) - 1) = 1 := by
    unfold gapFactor
    rw [Finset.filter_false_of_mem, Finset.prod_empty]
    intro m hm hpp
    obtain ⟨q, j, hq, hj, hqm, _⟩ := primePow_of_mem_gap (no_prime_in_gap k) hm hpp
    rw [Finset.mem_Ioc] at hm
    exact hcon ⟨q, j, hq, hj, by omega, by omega⟩
  rw [h1]
  exact hp.one_lt

open Classical in
/-- La potencia elegida para cada excepción. -/
noncomputable def badPow (k : ℕ) : ℕ :=
  if h : Bad k then (exists_pow_of_bad h).choose ^ (exists_pow_of_bad h).choose_spec.choose
  else 0

/-- Número de excepciones `k < N`. -/
noncomputable def badCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun k =>
    ¬ lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime)).card

theorem badCount_le (N : ℕ) :
    badCount N ≤ (Nat.sqrt (Nat.nth Nat.Prime N) + 1) * (Nat.log 2 (Nat.nth Nat.Prime N) + 1) := by
  set P := Nat.nth Nat.Prime N
  have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  let t := (Finset.range (Nat.sqrt P + 1) ×ˢ Finset.range (Nat.log 2 P + 1)).image
    (fun x : ℕ × ℕ => x.1 ^ x.2)
  have hspec : ∀ k, Bad k → ∃ q j, q.Prime ∧ 2 ≤ j ∧ badPow k = q ^ j ∧
      Nat.nth Nat.Prime k < badPow k ∧ badPow k < Nat.nth Nat.Prime (k + 1) := by
    intro k hk
    obtain ⟨hq, hj, h1, h2⟩ := (exists_pow_of_bad hk).choose_spec.choose_spec
    have hb : badPow k = (exists_pow_of_bad hk).choose ^
        (exists_pow_of_bad hk).choose_spec.choose := by
      simp only [badPow, hk, ↓reduceDIte]
    exact ⟨_, _, hq, hj, hb, hb ▸ h1, hb ▸ h2⟩
  calc badCount N ≤ t.card := by
        apply Finset.card_le_card_of_injOn badPow
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨q, j, hq, hj, he, _, h2⟩ := hspec k hk.2
          have hP : badPow k < P := lt_of_lt_of_le h2 (hmono (by omega))
          rw [Finset.mem_coe, Finset.mem_image]
          refine ⟨(q, j), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
          · show q ∈ Finset.range (Nat.sqrt P + 1)
            rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
            have : q * q ≤ q ^ j := by
              rw [← pow_two]; exact Nat.pow_le_pow_right hq.pos hj
            omega
          · show j ∈ Finset.range (Nat.log 2 P + 1)
            rw [Finset.mem_range, Nat.lt_succ_iff]
            apply Nat.le_log_of_pow_le (by norm_num)
            have : 2 ^ j ≤ q ^ j := Nat.pow_le_pow_left hq.two_le j
            omega
        · intro k1 hk1 k2 hk2 he
          rw [Finset.mem_coe, Finset.mem_filter] at hk1 hk2
          obtain ⟨_, _, _, _, _, a1, b1⟩ := hspec k1 hk1.2
          obtain ⟨_, _, _, _, _, a2, b2⟩ := hspec k2 hk2.2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have : Nat.nth Nat.Prime (k1 + 1) ≤ Nat.nth Nat.Prime k2 := hmono (by omega)
            omega
          · have : Nat.nth Nat.Prime (k2 + 1) ≤ Nat.nth Nat.Prime k1 := hmono (by omega)
            omega
    _ ≤ (Finset.range (Nat.sqrt P + 1) ×ˢ Finset.range (Nat.log 2 P + 1)).card :=
        Finset.card_image_le
    _ = _ := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- `π(p_N) = N + 1`. -/
theorem primeCounting_nth (N : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime N) = N + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    Nat.primeCounting'_nth_eq]
  simp [Nat.prime_nth_prime N]

/- ### Parte real -/

/-- Numerador: `(√x + 1)(log x / log 2 + 1) log x`. -/
noncomputable def numF (x : ℝ) : ℝ := (√x + 1) * (log x / log 2 + 1) * log x

/-- Denominador: `x log 2 - log (x + 1)`. -/
noncomputable def denF (x : ℝ) : ℝ := x * log 2 - log (x + 1)

theorem log_succ_le {x : ℝ} (hx : 100 ≤ x) : log (x + 1) ≤ log 2 / 2 * x := by
  have h2 := Real.log_two_gt_d9
  have hle : log (x + 1) ≤ (x + 1) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at hle
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ x + 1 by linarith)
  have hs0 := Real.sqrt_nonneg (x + 1)
  have hs7 : 10 ≤ √(x + 1) := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith

theorem denF_ge {x : ℝ} (hx : 100 ≤ x) : log 2 / 2 * x ≤ denF x := by
  unfold denF; linarith [log_succ_le hx]

theorem numF_isLittleO : numF =o[atTop] (fun x : ℝ => x) := by
  have hl : log =o[atTop] fun x : ℝ => x ^ (1 / 4 : ℝ) := isLittleO_log_rpow_atTop (by norm_num)
  have ha : (fun x : ℝ => √x + 1) =O[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := by
    apply IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : 1 ≤ √x := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    linarith
  have hb : (fun x : ℝ => log x / log 2 + 1) =O[atTop] log := by
    apply IsBigO.of_bound (1 / log 2 + 1)
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlx : 1 ≤ log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h2 : 0 < log 2 := Real.log_pos (by norm_num)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith
  have := ha.mul_isLittleO ((hb.trans_isLittleO hl).mul hl)
  refine (this.congr_left fun x => by unfold numF; ring).trans_isBigO ?_
  apply EventuallyEq.isBigO
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

theorem id_isBigO_denF : (fun x : ℝ => x) =O[atTop] denF := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound (2 / log 2)
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with x hx
  have := denF_ge hx
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by nlinarith)]
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  nlinarith

theorem tendsto_numF_div_denF : Tendsto (fun x => numF x / denF x) atTop (𝓝 0) :=
  (numF_isLittleO.trans_isBigO id_isBigO_denF).tendsto_div_nhds_zero

/-- Cota de las excepciones por la parte real, para `p_N ≥ 100`. -/
theorem badCount_div_le {N : ℕ} (hP : 100 ≤ (Nat.nth Nat.Prime N : ℝ)) :
    (badCount N : ℝ) / (N + 1) ≤ numF (Nat.nth Nat.Prime N) / denF (Nat.nth Nat.Prime N) := by
  set P := Nat.nth Nat.Prime N
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hlogP : 0 < log (P : ℝ) := Real.log_pos (by linarith)
  have hden : 0 < denF P := lt_of_lt_of_le (by positivity) (denF_ge hP)
  have hP0 : P ≠ 0 := (Nat.prime_nth_prime N).ne_zero
  -- numerador
  have hnum : (badCount N : ℝ) ≤ (√(P : ℝ) + 1) * (log P / log 2 + 1) := by
    have h := badCount_le N
    have hs : (Nat.sqrt P : ℝ) ≤ √(P : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hl : (Nat.log 2 P : ℝ) ≤ log P / log 2 := by
      rw [le_div_iff₀ h2, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 hP0
    calc (badCount N : ℝ) ≤ ((Nat.sqrt P + 1) * (Nat.log 2 P + 1) : ℕ) := by exact_mod_cast h
      _ = ((Nat.sqrt P : ℝ) + 1) * ((Nat.log 2 P : ℝ) + 1) := by push_cast; ring
      _ ≤ _ := by gcongr
  -- denominador
  have hpi : denF P / log P ≤ (N : ℝ) + 1 := by
    have := Chebyshev.pi_ge P
    rw [primeCounting_nth] at this
    push_cast at this
    unfold denF
    linarith
  have hpos : 0 < denF P / log P := div_pos hden hlogP
  calc (badCount N : ℝ) / (N + 1) ≤ ((√(P : ℝ) + 1) * (log P / log 2 + 1)) / (denF P / log P) := by
        apply div_le_div₀ (by positivity) hnum hpos hpi
    _ = numF P / denF P := by unfold numF; field_simp

/-- **Erdős 458 se cumple para casi todo `k`**: las excepciones tienen densidad natural cero. -/
theorem erdos_458_density_zero :
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun k =>
      ¬ lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime)).card : ℝ) / N)
      atTop (𝓝 0) := by
  have hP : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hlim := (tendsto_numF_div_denF.comp hP).const_mul 2
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [hP.eventually_ge_atTop 100, eventually_ge_atTop 1] with N hN hN1
    have h := badCount_div_le hN
    rw [show ((Finset.range N).filter fun k =>
        ¬ lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime)).card =
        badCount N from rfl]
    simp only [Function.comp]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hb : (0 : ℝ) ≤ badCount N := Nat.cast_nonneg _
    calc (badCount N : ℝ) / N = 2 * ((badCount N : ℝ) / (2 * N)) := by field_simp
      _ ≤ 2 * ((badCount N : ℝ) / (N + 1)) := by
          gcongr
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
          linarith
      _ ≤ _ := by gcongr

end Erdos458Work
