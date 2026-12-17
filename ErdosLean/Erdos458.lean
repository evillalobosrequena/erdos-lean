import FormalConjectures.ErdosProblems.«458»

/-!
# Erdős 458: trabajo propio

El enunciado oficial es `Erdos458.erdos_458` (formal-conjectures).
Plan: (1) lema de un paso del mcm, (2) reducción a potencias de primos en el hueco
`(p_k, p_{k+1})`, (3) implicación condicional desde una hipótesis tipo Legendre,
(4) verificación finita de los `k` pequeños.
-/

namespace Erdos458Work

open Erdos458

#check @erdos_458

/-- El mcm de `{1, …, n}` no es cero. -/
theorem lcm_upto_ne_zero (n : ℕ) : lcm_upto n ≠ 0 := by
  unfold lcm_upto
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

/-- Todo `j ∈ [1, n]` divide a `lcm_upto n`. -/
theorem dvd_lcm_upto {j n : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : j ∣ lcm_upto n :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

/-- Si una potencia de primo divide al mcm de un conjunto sin ceros, divide a algún elemento. -/
theorem exists_pow_dvd_of_pow_dvd_lcm {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∀ s : Finset ℕ, 0 ∉ s → p ^ k ∣ s.lcm id → ∃ a ∈ s, p ^ k ∣ a := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    rw [Finset.lcm_empty] at h
    have h1 := Nat.le_of_dvd one_pos h
    have h2 := Nat.one_lt_pow hk.ne' hp.one_lt
    omega
  | insert a s ha ih =>
    intro h0 h
    rw [Finset.lcm_insert] at h
    have ha0 : a ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self _ _)
    have hs0 : 0 ∉ s := fun e => h0 (Finset.mem_insert_of_mem e)
    have hL0 : s.lcm id ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]; simpa using hs0
    change p ^ k ∣ Nat.lcm a (s.lcm id) at h
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha0 hL0),
      Nat.factorization_lcm ha0 hL0, Finsupp.sup_apply, le_sup_iff] at h
    rcases h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, (hp.pow_dvd_iff_le_factorization ha0).mpr h⟩
    · obtain ⟨b, hb, hb'⟩ := ih hs0 ((hp.pow_dvd_iff_le_factorization hL0).mpr h)
      exact ⟨b, Finset.mem_insert_of_mem hb, hb'⟩

/-- Paso 1: el mcm de `{1, …, n+1}` sólo cambia cuando `n+1` es potencia de un primo `q`,
y entonces se multiplica exactamente por `q`. -/
theorem lcm_upto_succ (n : ℕ) :
    lcm_upto (n + 1) =
      if IsPrimePow (n + 1) then (n + 1).minFac * lcm_upto n else lcm_upto n := by
  have hstep : lcm_upto (n + 1) = Nat.lcm (n + 1) (lcm_upto n) := by
    unfold lcm_upto
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.lcm_insert]
    rfl
  have hL := lcm_upto_ne_zero n
  rw [hstep]
  split_ifs with hpp
  · obtain ⟨p, k, hp, hk, hm⟩ := (isPrimePow_nat_iff _).mp hpp
    rw [← hm, hp.pow_minFac hk.ne']
    have hm0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    -- valuación p-ádica de `lcm_upto n`
    have hlow : k - 1 ≤ (lcm_upto n).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hL]
      apply dvd_lcm_upto (Nat.one_le_pow _ _ hp.pos)
      have : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hhigh : (lcm_upto n).factorization p < k := by
      by_contra hc
      push Not at hc
      rw [← hp.pow_dvd_iff_le_factorization hL] at hc
      obtain ⟨a, ha, hdvd⟩ := exists_pow_dvd_of_pow_dvd_lcm hp hk _ (by simp) hc
      rw [Finset.mem_Icc] at ha
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    apply Nat.eq_of_factorization_eq (Nat.lcm_ne_zero hm0 hL)
      (mul_ne_zero hp.ne_zero hL)
    intro q
    rw [Nat.factorization_lcm hm0 hL, Nat.factorization_mul hp.ne_zero hL, Finsupp.sup_apply,
      Finsupp.add_apply, hp.factorization_pow, hp.factorization]
    by_cases hq : q = p
    · subst hq
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      omega
    · simp [Ne.symm hq]
  · apply Nat.lcm_eq_right
    by_cases h1 : n + 1 = 1
    · rw [h1]; exact one_dvd _
    have hm0 : n + 1 ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd hm0 hL]
    intro q
    by_cases hq0 : (n + 1).factorization q = 0
    · rw [hq0]; exact Nat.zero_le _
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq0)
    rw [← hq.pow_dvd_iff_le_factorization hL]
    have hdvd := Nat.ordProj_dvd (n + 1) q
    have hle := Nat.le_of_dvd (by omega) hdvd
    have hne : q ^ (n + 1).factorization q ≠ n + 1 := fun e =>
      hpp ((isPrimePow_nat_iff _).mpr ⟨q, _, hq, Nat.pos_of_ne_zero hq0, e⟩)
    exact dvd_lcm_upto (Nat.one_le_pow _ _ hq.pos) (by omega)

/- ## Paso 2: reducción al factor de hueco -/

/-- Producto de `minFac m` sobre las potencias de primo `m ∈ (a, b]`. -/
def gapFactor (a b : ℕ) : ℕ :=
  ∏ m ∈ Finset.Ioc a b with IsPrimePow m, m.minFac

/-- Para `a ≤ b`, `lcm(1, …, b) = gapFactor a b * lcm(1, …, a)`. -/
theorem lcm_upto_eq_gapFactor_mul (a b : ℕ) (h : a ≤ b) :
    lcm_upto b = gapFactor a b * lcm_upto a := by
  induction b, h using Nat.le_induction with
  | base => simp [gapFactor]
  | succ b hab ih =>
    rw [lcm_upto_succ, gapFactor, Finset.prod_filter, Finset.prod_Ioc_succ_top hab,
      ← Finset.prod_filter, ← gapFactor]
    split_ifs <;> rw [ih] <;> ring

/-- `nth Prime` (primo en el sentido de monoides) coincide con `nth Nat.Prime`. -/
theorem nth_Prime_eq : Nat.nth (Prime : ℕ → Prop) = Nat.nth Nat.Prime :=
  congrArg Nat.nth (funext fun _ => propext Nat.prime_iff.symm)

theorem nth_prime_lt_succ (k : ℕ) : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)

/-- La desigualdad de Erdős 458 para `k` equivale a `gapFactor p_k (p_{k+1} - 1) < p_k`. -/
theorem erdos_458_iff (k : ℕ) :
    lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) ↔
      gapFactor (k.nth Prime) ((k + 1).nth Prime - 1) < k.nth Prime := by
  rw [nth_Prime_eq]
  have hlt := nth_prime_lt_succ k
  rw [lcm_upto_eq_gapFactor_mul (Nat.nth Nat.Prime k) _ (by omega)]
  exact Nat.mul_lt_mul_right (Nat.pos_of_ne_zero (lcm_upto_ne_zero _))

/-- El problema 458 completo equivale a la cota del factor de hueco para todo `k`. -/
theorem erdos_458_iff_gapFactor :
    (∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime)) ↔
      ∀ k : ℕ, gapFactor (k.nth Prime) ((k + 1).nth Prime - 1) < k.nth Prime :=
  forall_congr' erdos_458_iff

/-- En el hueco `(p_k, p_{k+1})` no hay primos, así que toda potencia de primo `m` ahí
es `q^j` con `j ≥ 2`; en particular `minFac m ^ 2 ≤ m`. -/
theorem minFac_sq_le_of_mem_gap {k m : ℕ} (hm : m ∈ Finset.Ioc (k.nth Prime) ((k + 1).nth Prime - 1))
    (hpp : IsPrimePow m) : m.minFac ^ 2 ≤ m := by
  rw [nth_Prime_eq, Finset.mem_Ioc] at hm
  obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [hq.pow_minFac hj.ne']
  have hj2 : 2 ≤ j := by
    by_contra hc
    have hj1 : j = 1 := by omega
    subst hj1
    rw [pow_one] at hm
    have := Nat.le_nth_of_lt_nth_succ (k := k) (by omega) hq
    omega
  exact Nat.pow_le_pow_right hq.pos hj2

-- Comprobaciones rápidas
example : lcm_upto 8 = 2 * lcm_upto 7 := by decide
example : lcm_upto 6 = lcm_upto 5 := by decide
example : gapFactor 7 10 = 6 := by decide +kernel
example : gapFactor 23 28 = 15 := by decide +kernel

end Erdos458Work
