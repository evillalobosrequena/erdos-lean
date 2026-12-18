import FormalConjectures.ErdosProblems.«458»
import FormalConjectures.Wikipedia.LegendreConjecture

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

/- ## Paso 3: teorema condicional -/

/-- Toda potencia de primo de un hueco sin primos `(p, p')` es `q ^ j` con `j ≥ 2`. -/
theorem primePow_of_mem_gap {p p' m : ℕ} (hno : ∀ c < p', p < c → ¬ c.Prime)
    (hm : m ∈ Finset.Ioc p (p' - 1)) (hpp : IsPrimePow m) :
    ∃ q j, q.Prime ∧ 2 ≤ j ∧ q ^ j = m ∧ m.minFac = q := by
  obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
  refine ⟨q, j, hq, ?_, rfl, hq.pow_minFac hj.ne'⟩
  rw [Finset.mem_Ioc] at hm
  by_contra hc
  have hj1 : j = 1 := by omega
  subst hj1
  rw [pow_one] at hm
  exact hno q (by omega) (by omega) hq

/-- Cota aritmética: si `a² < 2p`, `b³ < 2p` y `p ≥ 32`, entonces `a·b < p`
(porque `(ab)^6 < (2p)^5 ≤ p^6`). -/
theorem mul_lt_of_sq_cube {a b p : ℕ} (h32 : 32 ≤ p) (ha : a ^ 2 < 2 * p) (hb : b ^ 3 < 2 * p) :
    a * b < p := by
  have h1 : (a * b) ^ 6 = (a ^ 2) ^ 3 * (b ^ 3) ^ 2 := by ring
  have h2 : (a ^ 2) ^ 3 * (b ^ 3) ^ 2 < (2 * p) ^ 3 * (2 * p) ^ 2 :=
    Nat.mul_lt_mul'' (Nat.pow_lt_pow_left ha (by norm_num)) (Nat.pow_lt_pow_left hb (by norm_num))
  have h3 : (2 * p) ^ 3 * (2 * p) ^ 2 ≤ p ^ 6 := by
    calc (2 * p) ^ 3 * (2 * p) ^ 2 = 32 * p ^ 5 := by ring
      _ ≤ p * p ^ 5 := Nat.mul_le_mul_right _ h32
      _ = p ^ 6 := by ring
  exact lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) (by omega)

/-- Núcleo del paso condicional, con las hipótesis en forma abstracta. Sea `(p, p')` un hueco
sin primos con `p ≥ 32` y `p' ≤ 2p`. Si el hueco no contiene dos cuadrados de primos `a² < b²` y contiene
como mucho dos potencias de primo, entonces `gapFactor p (p' - 1) < p`. -/
theorem gapFactor_lt_core {p p' : ℕ} (h32 : 32 ≤ p) (h2p : p' ≤ 2 * p)
    (hno : ∀ c < p', p < c → ¬ c.Prime)
    (hsq : ∀ a b : ℕ, a.Prime → b.Prime → p < a ^ 2 → a < b → b ^ 2 < p' → False)
    (H2 : ((Finset.Ioc p (p' - 1)).filter IsPrimePow).card ≤ 2) :
    gapFactor p (p' - 1) < p := by
  set S := (Finset.Ioc p (p' - 1)).filter IsPrimePow with hS
  have hgap : gapFactor p (p' - 1) = ∏ m ∈ S, m.minFac := rfl
  have hmem : ∀ m ∈ S, m ∈ Finset.Ioc p (p' - 1) ∧ IsPrimePow m := fun m hm =>
    Finset.mem_filter.mp hm
  rw [hgap]
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h
  · rw [Finset.card_eq_zero.mp h, Finset.prod_empty]; omega
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
    rw [hx, Finset.prod_singleton]
    obtain ⟨hxI, hxp⟩ := hmem x (by rw [hx]; exact Finset.mem_singleton_self x)
    obtain ⟨q, j, hq, hj, rfl, hmin⟩ := primePow_of_mem_gap hno hxI hxp
    rw [hmin]
    rw [Finset.mem_Ioc] at hxI
    have hq2 : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj
    by_contra hc
    push Not at hc
    have : p * p ≤ q * q := Nat.mul_le_mul hc hc
    have hx2 : q ^ j < 2 * p := by omega
    have hsq : q ^ 2 = q * q := by ring
    nlinarith
  · obtain ⟨x, y, hxy, hxyS⟩ := Finset.card_eq_two.mp h
    rw [hxyS, Finset.prod_pair hxy]
    -- caso ordenado `x < y`
    have key : ∀ x y, x ∈ S → y ∈ S → x < y → x.minFac * y.minFac < p := by
      intro x y hx hy hlt'
      obtain ⟨hxI, hxp⟩ := hmem x hx
      obtain ⟨hyI, hyp⟩ := hmem y hy
      obtain ⟨a, i, ha, hi, rfl, hma⟩ := primePow_of_mem_gap hno hxI hxp
      obtain ⟨b, j, hb, hj, rfl, hmb⟩ := primePow_of_mem_gap hno hyI hyp
      rw [hma, hmb]
      rw [Finset.mem_Ioc] at hxI hyI
      have ha2 : a ^ 2 ≤ a ^ i := Nat.pow_le_pow_right ha.pos hi
      have hb2 : b ^ 2 ≤ b ^ j := Nat.pow_le_pow_right hb.pos hj
      by_cases hi3 : 3 ≤ i
      · have ha3 : a ^ 3 ≤ a ^ i := Nat.pow_le_pow_right ha.pos hi3
        rw [mul_comm]
        exact mul_lt_of_sq_cube h32 (by omega) (by omega)
      by_cases hj3 : 3 ≤ j
      · have hb3 : b ^ 3 ≤ b ^ j := Nat.pow_le_pow_right hb.pos hj3
        exact mul_lt_of_sq_cube h32 (by omega) (by omega)
      -- dos cuadrados de primos `a² < b²` en el hueco: lo excluye `hsq`
      exfalso
      have hi2 : i = 2 := by omega
      have hj2 : j = 2 := by omega
      subst hi2 hj2
      have hab : a < b := (Nat.pow_lt_pow_iff_left two_ne_zero).mp hlt'
      exact hsq a b ha hb hxI.1 hab (by omega)
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact key x y (by rw [hxyS]; simp) (by rw [hxyS]; simp) hl
    · rw [mul_comm]; exact key y x (by rw [hxyS]; simp) (by rw [hxyS]; simp) hl

/-- Versión con `H1`: sea `(p, p')` un hueco entre primos consecutivos con `p ≥ 32`. Si
`(p' - p)² ≤ p` (hipótesis tipo Legendre fuerte) y el hueco contiene como mucho dos potencias de
primo, entonces `gapFactor p (p' - 1) < p`. -/
theorem gapFactor_lt_of_hyp {p p' : ℕ} (h32 : 32 ≤ p) (hlt : p < p')
    (hno : ∀ c < p', p < c → ¬ c.Prime) (H1 : (p' - p) ^ 2 ≤ p)
    (H2 : ((Finset.Ioc p (p' - 1)).filter IsPrimePow).card ≤ 2) :
    gapFactor p (p' - 1) < p := by
  have hd : p' - p ≤ p := le_trans (Nat.le_self_pow two_ne_zero _) H1
  refine gapFactor_lt_core h32 (by omega) hno ?_ H2
  intro a b _ _ hpa hab hbp
  obtain ⟨d, hd'⟩ : ∃ d, p' = p + d := ⟨p' - p, by omega⟩
  rw [hd', Nat.add_sub_cancel_left] at H1
  have hda : d < a := by
    by_contra hc
    push Not at hc
    have : a * a ≤ d * d := Nat.mul_le_mul hc hc
    nlinarith
  have hab1 : a + 1 ≤ b := hab
  have e2 : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hab1 hab1
  have hsa : a ^ 2 = a * a := by ring
  have hsb : b ^ 2 = b * b := by ring
  nlinarith

/-- Verificación finita: para todo primo `a < 127` y su primo siguiente `b ≤ 2a`,
`gapFactor a (b - 1) < a`. -/
theorem gapFactor_lt_small :
    ∀ a ∈ Finset.range 127, a.Prime → ∀ b ∈ Finset.range (2 * a + 1), b.Prime → a < b →
      (∀ c ∈ Finset.Ioo a b, ¬ c.Prime) → gapFactor a (b - 1) < a := by
  decide +kernel

/-- Hipótesis sobre el hueco `(p_k, p_{k+1})`:
* `H1`: `(p_{k+1} - p_k)² ≤ p_k` (huecos menores que `√p_k`, tipo Legendre/Cramér);
* `H2`: el hueco contiene como mucho dos potencias de primo.

Contexto numérico (comprobado fuera de Lean hasta `10^8`): ningún hueco contiene tres o más
potencias de primo; los únicos huecos con potencias de primo y `p_{k+1} - p_k ≥ √p_k` son
`(3,5)`, `(7,11)`, `(13,17)`, `(23,29)`, `(31,37)`, `(47,53)` y `(113,127)`, todos con
`p_k < 127`, que se cubren con la verificación finita `gapFactor_lt_small`. -/
def GapHyp (k : ℕ) : Prop :=
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 ≤ Nat.nth Nat.Prime k ∧
    ((Finset.Ioc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1) - 1)).filter
      IsPrimePow).card ≤ 2

/-- La cota del factor de hueco vale para `p_k < 127` (verificación finita + Bertrand) y,
para `p_k ≥ 127`, bajo `GapHyp k`. -/
theorem gapFactor_lt_of_gapHyp (k : ℕ) (h : 127 ≤ Nat.nth Nat.Prime k → GapHyp k) :
    gapFactor (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1) - 1) < Nat.nth Nat.Prime k := by
  have hlt := nth_prime_lt_succ k
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime :=
    fun c hc1 hc2 hc => by
      have := Nat.le_nth_of_lt_nth_succ (k := k) hc1 hc
      omega
  by_cases h127 : 127 ≤ Nat.nth Nat.Prime k
  · obtain ⟨H1, H2⟩ := h h127
    exact gapFactor_lt_of_hyp (by omega) hlt hno H1 H2
  · obtain ⟨q, hq, hpq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
    have hp'q : Nat.nth Nat.Prime (k + 1) ≤ q := by
      by_contra hc
      push Not at hc
      exact hno q hc hpq hq
    refine gapFactor_lt_small _ (Finset.mem_range.mpr (by omega)) hp _
      (Finset.mem_range.mpr (by omega)) (Nat.prime_nth_prime (k + 1)) hlt ?_
    intro c hc
    rw [Finset.mem_Ioo] at hc
    exact hno c hc.2 hc.1

/-- **Teorema condicional del #458.** Si todo hueco `(p_k, p_{k+1})` con `p_k ≥ 127`
satisface `GapHyp k`, entonces se cumple el enunciado de `Erdos458.erdos_458`. -/
theorem erdos_458_of_gapHyp (h : ∀ k, 127 ≤ Nat.nth Nat.Prime k → GapHyp k) :
    ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k
  rw [erdos_458_iff, nth_Prime_eq]
  exact gapFactor_lt_of_gapHyp k (h k)

/- ## Versión con la conjetura de Legendre -/

/-- Enunciado de la conjetura de Legendre, copiado literalmente de
`LegendreConjecture.legendre_conjecture` (formal-conjectures,
`FormalConjectures/Wikipedia/LegendreConjecture.lean`): siempre hay un primo entre dos
cuadrados consecutivos. -/
abbrev LegendreStatement : Prop :=
  ∀ n ≥ 1, ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- `LegendreStatement` es exactamente el tipo de `LegendreConjecture.legendre_conjecture`. -/
example : LegendreStatement = type_of% @LegendreConjecture.legendre_conjecture := rfl

/-- Bajo Legendre, un hueco sin primos `(p, p')` no contiene dos cuadrados `a² < b²`:
entre `a²` y `(a+1)² ≤ b²` habría un primo. -/
theorem no_two_squares_of_legendre (hL : LegendreStatement) {p p' : ℕ}
    (hno : ∀ c < p', p < c → ¬ c.Prime) (a b : ℕ) (hpa : p < a ^ 2) (hab : a < b)
    (hbp : b ^ 2 < p') : False := by
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hpa
    · exact h
  obtain ⟨c, hc, hcp⟩ := hL a ha1
  rw [Set.mem_Ioo] at hc
  have hab2 : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  exact hno c (by omega) (by omega) hcp

/-- Bertrand: `p_{k+1} ≤ 2 p_k`. -/
theorem nth_prime_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  obtain ⟨q, hq, hpq, hq2⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.prime_nth_prime k).ne_zero
  by_contra hc
  push Not at hc
  have := Nat.le_nth_of_lt_nth_succ (k := k) (by omega) hq
  omega

/-- Hipótesis `H2` sobre el hueco `(p_k, p_{k+1})`: contiene como mucho dos potencias de primo. -/
def GapH2 (k : ℕ) : Prop :=
  ((Finset.Ioc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1) - 1)).filter
    IsPrimePow).card ≤ 2

/-- **Teorema condicional del #458 con Legendre.** Si se cumple la conjetura de Legendre y todo
hueco `(p_k, p_{k+1})` con `p_k ≥ 127` contiene como mucho dos potencias de primo, entonces se
cumple el enunciado de `Erdos458.erdos_458`. -/
theorem erdos_458_of_legendre (hL : LegendreStatement)
    (hH2 : ∀ k, 127 ≤ Nat.nth Nat.Prime k → GapH2 k) :
    ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k
  rw [erdos_458_iff, nth_Prime_eq]
  have hlt := nth_prime_lt_succ k
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime :=
    fun c hc1 hc2 hc => by
      have := Nat.le_nth_of_lt_nth_succ (k := k) hc1 hc
      omega
  have h2p := nth_prime_succ_le_two_mul k
  by_cases h127 : 127 ≤ Nat.nth Nat.Prime k
  · exact gapFactor_lt_core (by omega) h2p hno (fun a b _ _ => no_two_squares_of_legendre hL hno a b) (hH2 k h127)
  · refine gapFactor_lt_small _ (Finset.mem_range.mpr (by omega)) hp _
      (Finset.mem_range.mpr (by omega)) (Nat.prime_nth_prime (k + 1)) hlt ?_
    intro c hc
    rw [Finset.mem_Ioo] at hc
    exact hno c hc.2 hc.1

/- ## Versión con una hipótesis más débil que Legendre -/

/-- Hipótesis "Legendre para cuadrados de primos": entre los cuadrados de dos primos
consecutivos `p_k² < p_{k+1}²` siempre hay un primo. Es consecuencia de Legendre
(`primeSqGap_of_legendre`) y es lo único que el argumento necesita de ella. -/
def PrimeSqGap : Prop :=
  ∀ k : ℕ, ∃ c, c.Prime ∧ Nat.nth Nat.Prime k ^ 2 < c ∧ c < Nat.nth Nat.Prime (k + 1) ^ 2

/-- Legendre implica `PrimeSqGap`. -/
theorem primeSqGap_of_legendre (hL : LegendreStatement) : PrimeSqGap := by
  intro k
  have hlt := nth_prime_lt_succ k
  have h1 : 1 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).one_lt.le
  obtain ⟨c, hc, hcp⟩ := hL _ h1
  rw [Set.mem_Ioo] at hc
  have : (Nat.nth Nat.Prime k + 1) ^ 2 ≤ Nat.nth Nat.Prime (k + 1) ^ 2 :=
    Nat.pow_le_pow_left hlt 2
  exact ⟨c, hcp, hc.1, by omega⟩

/-- Bajo `PrimeSqGap`, un hueco sin primos `(p, p')` no contiene dos cuadrados de primos. -/
theorem no_two_prime_squares_of_primeSqGap (hP : PrimeSqGap) {p p' : ℕ}
    (hno : ∀ c < p', p < c → ¬ c.Prime) (a b : ℕ) (ha : a.Prime) (hb : b.Prime)
    (hpa : p < a ^ 2) (hab : a < b) (hbp : b ^ 2 < p') : False := by
  -- `a` es el primo número `i = count a`; el siguiente primo es `≤ b`
  set i := Nat.count Nat.Prime a with hi
  have hai : Nat.nth Nat.Prime i = a := Nat.nth_count ha
  have hnext : Nat.nth Nat.Prime (i + 1) ≤ b := by
    by_contra hcon
    push Not at hcon
    have := Nat.le_nth_of_lt_nth_succ (k := i) hcon hb
    omega
  obtain ⟨c, hc, h1, h2⟩ := hP i
  rw [hai] at h1
  have : Nat.nth Nat.Prime (i + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hnext 2
  exact hno c (by omega) (by omega) hc

/-- **Teorema condicional del #458 con `PrimeSqGap`** (más débil que Legendre). -/
theorem erdos_458_of_primeSqGap (hP : PrimeSqGap)
    (hH2 : ∀ k, 127 ≤ Nat.nth Nat.Prime k → GapH2 k) :
    ∀ k : ℕ, lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k
  rw [erdos_458_iff, nth_Prime_eq]
  have hlt := nth_prime_lt_succ k
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime :=
    fun c hc1 hc2 hc => by
      have := Nat.le_nth_of_lt_nth_succ (k := k) hc1 hc
      omega
  have h2p := nth_prime_succ_le_two_mul k
  by_cases h127 : 127 ≤ Nat.nth Nat.Prime k
  · exact gapFactor_lt_core (by omega) h2p hno (no_two_prime_squares_of_primeSqGap hP hno)
      (hH2 k h127)
  · refine gapFactor_lt_small _ (Finset.mem_range.mpr (by omega)) hp _
      (Finset.mem_range.mpr (by omega)) (Nat.prime_nth_prime (k + 1)) hlt ?_
    intro c hc
    rw [Finset.mem_Ioo] at hc
    exact hno c hc.2 hc.1

-- Comprobaciones rápidas
example : lcm_upto 8 = 2 * lcm_upto 7 := by decide
example : lcm_upto 6 = lcm_upto 5 := by decide
example : gapFactor 7 10 = 6 := by decide +kernel
example : gapFactor 23 28 = 15 := by decide +kernel

end Erdos458Work
