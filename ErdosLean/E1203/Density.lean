import ErdosLean.E1203.LowerBound
import ErdosLean.E1203.Turan

/-!
# Erdős 1203: `F n → ∞` outside a set of density zero

`F n ≥ ω(n+16) · c` with `c = log log 16 / log 16 > 0`, and by Turán's inequality together with
the divergence of `∑ 1/p`, the integers with `ω(m) ≤ t` have density zero for every `t`.
-/

open Real Finset Filter Topology
open scoped ArithmeticFunction.omega

namespace Erdos1203Work

lemma cnt_le_omega (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    cnt S m ≤ ω m := by
  unfold cnt
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    omega_eq_card]
  exact_mod_cast Finset.card_le_card fun p hp => by
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp.1, hp.2, hm⟩

/-- Finite sets of primes with arbitrarily large `∑ 1/p`. -/
lemma exists_primes_recip_ge (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B ≤ recip S := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => Set.indicator_nonneg
    (fun n _ => by positivity) n)).1 not_summable_one_div_on_primes
  obtain ⟨K, hK⟩ := (h.eventually (eventually_ge_atTop B)).exists
  refine ⟨(range K).filter Nat.Prime, fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  refine hK.trans (le_of_eq ?_)
  unfold recip
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime <;> simp [Set.indicator, hn]

lemma c16_pos : 0 < log (log (16 : ℝ)) / log 16 := by
  have h16 : 1 < log (16 : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
  exact div_pos (log_pos h16) (by linarith)

/-- **Theorem (C).** For every `M`, the set `{n | F n ≤ M}` has natural density zero. -/
theorem density_F_le_zero (M : ℝ) :
    Tendsto (fun N : ℕ => (#{n ∈ range N | Erdos1203.F n ≤ M} : ℝ) / N) atTop (𝓝 0) := by
  set c := log (log (16 : ℝ)) / log 16
  have hc := c16_pos
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity),
    fun ε hε => ?_⟩
  obtain ⟨S, hS, hSB⟩ := exists_primes_recip_ge (max (2 * (M / c) + 2) (16 / ε))
  set s := recip S
  have hs1 : 2 * (M / c) + 2 ≤ s := le_trans (le_max_left _ _) hSB
  have hs2 : 16 / ε ≤ s := le_trans (le_max_right _ _) hSB
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs2
  have hεs : 4 / s ≤ ε / 4 := by
    rw [div_le_iff₀ hspos]; rw [div_le_iff₀ hε] at hs2; nlinarith
  set C : ℝ := 8 * S.card / s
  -- counting bound for every N
  have hcount : ∀ N : ℕ, (#{n ∈ range N | Erdos1203.F n ≤ M} : ℝ) ≤
      4 * (N + 16 : ℕ) / s + C := by
    intro N
    refine le_trans ?_ (card_cnt_le hS (N + 16) hspos)
    exact_mod_cast Finset.card_le_card_of_injOn (fun n => n + 16)
      (fun n hn => by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
        have hnN := hn.1
        show (0 < n + 16 ∧ n + 16 ≤ N + 16) ∧ cnt S (n + 16) ≤ s / 2
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hF : term n 16 ≤ Erdos1203.F n := le_ciSup (bddAbove_term n) 16
        have h1 : (ω (n + 16) : ℝ) * c ≤ M := by
          have := hF.trans hn.2; unfold term at this; push_cast at this; exact this
        have h2 : (ω (n + 16) : ℝ) ≤ M / c := by rw [le_div_iff₀ hc]; exact h1
        have h3 := cnt_le_omega S hS (m := n + 16) (by omega)
        linarith)
      (fun a _ b _ h => by simpa using h)
  have hev : ∀ᶠ N : ℕ in atTop, (4 * ε + C) * 4 / (3 * ε) < N :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [div_lt_iff₀ hNR]
  have hC : 0 ≤ C := by positivity
  calc (#{n ∈ range N | Erdos1203.F n ≤ M} : ℝ)
      ≤ 4 * (N + 16 : ℕ) / s + C := hcount N
    _ = (4 / s) * (N + 16) + C := by push_cast; ring
    _ ≤ (ε / 4) * (N + 16) + C := by gcongr
    _ < ε * N := by
        rw [div_lt_iff₀ (by positivity)] at hN
        nlinarith

end Erdos1203Work
