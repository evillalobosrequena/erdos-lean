import ErdosLean.Erdos458

/-!
# Erdős 458: verificación incondicional hasta una cota `X`

Certificado comprobable por el kernel (sólo `decide +kernel`, sin `native_decide`).

Idea. Sea `(p, p')` un hueco entre primos consecutivos con `p ≤ X`. Si contiene alguna potencia
de primo, sea `m = q^j` (`j ≥ 2`) la menor. El certificado `certPow m` encuentra un primo `r > m`
y comprueba que ningún `x ∈ (m, r)` es potencia de primo, salvo la "pareja" excepcional
`partner m` (sólo hay cinco: `(8,9)`, `(25,27)`, `(121,125)`, `(2187,2197)`, `(32761,32768)`).
Como `p' ≤ r`, el hueco contiene como mucho `{m, partner m}`, y en ambos casos
`gapFactor p (p' - 1) < p`.

Todas las funciones usan recursión explícita sobre un "combustible" (`Nat.rec`) para que el
kernel las evalúe rápido; sólo se demuestra su corrección en la dirección necesaria (si el
cálculo devuelve `true`, la propiedad se cumple), así que el combustible nunca afecta a la
validez, sólo a si el cálculo tiene éxito.
-/

namespace Erdos458Work

open Erdos458

/- ### Comparaciones booleanas rápidas

El kernel evalúa `Nat.blt`, `Nat.ble` y `Nat.beq` con aritmética nativa, mucho más deprisa que
un `if` sobre una proposición decidible. Estos lemas las traducen a `if`/`decide`. -/

theorem blt_eq_decide (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]

theorem ble_eq_decide (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]

theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]

/- ### Búsqueda de divisores -/

/-- Combustible para la búsqueda de divisores (basta con `≥ √c / 2`). -/
abbrev divFuel : ℕ := 2000000

/-- `minDivOdd c fuel d`: busca un divisor impar `e ∈ {d, d+2, d+4, …}` de `c` con
`e * e ≤ c`. Devuelve `0` si no hay ninguno, el divisor si lo encuentra y `1` si se acaba el
combustible. -/
def minDivOdd (c : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ ih d => cond (Nat.blt c (d * d)) 0 (cond (Nat.beq (c % d) 0) d (ih (d + 2)))) fuel

theorem minDivOdd_succ (c f d : ℕ) :
    minDivOdd c (f + 1) d =
      if c < d * d then 0 else if c % d = 0 then d else minDivOdd c f (d + 2) := by
  show cond (Nat.blt c (d * d)) 0 (cond (Nat.beq (c % d) 0) d (minDivOdd c f (d + 2))) = _
  rw [blt_eq_decide, beq_eq_decide, Bool.cond_decide, Bool.cond_decide]

theorem minDivOdd_eq_zero {c f d : ℕ} (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (h : minDivOdd c f d = 0) : ∀ e, d ≤ e → e % 2 = 1 → e * e ≤ c → ¬ e ∣ c := by
  induction f generalizing d with
  | zero => simp [minDivOdd] at h
  | succ f ih =>
    rw [minDivOdd_succ] at h
    intro e hde he hec hdvd
    split_ifs at h with h1 h2
    · have := Nat.mul_le_mul hde hde
      omega
    · omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (by omega) (by omega) h e (by omega) he hec hdvd

theorem minDivOdd_ge_two {c f d : ℕ} (hd : 2 ≤ d) (h : 2 ≤ minDivOdd c f d) :
    minDivOdd c f d ∣ c ∧ minDivOdd c f d * minDivOdd c f d ≤ c := by
  induction f generalizing d with
  | zero => simp [minDivOdd] at h
  | succ f ih =>
    rw [minDivOdd_succ] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · omega
    · exact ⟨Nat.dvd_of_mod_eq_zero h2, by omega⟩
    · exact ih (by omega) h

/-- Menor divisor "pequeño" de `c`: `0` si `c` no tiene divisores en `[2, √c]` (o `c = 2`),
`1` si se agota el combustible, y si no un divisor `d ≥ 2` de `c`. Prueba primero el `2` y luego
sólo impares. -/
def minDiv (c : ℕ) : ℕ :=
  cond (Nat.beq (c % 2) 0) (cond (Nat.beq c 2) 0 2) (minDivOdd c divFuel 3)

theorem minDiv_eq (c : ℕ) :
    minDiv c = if c % 2 = 0 then (if c = 2 then 0 else 2) else minDivOdd c divFuel 3 := by
  simp only [minDiv, beq_eq_decide, Bool.cond_decide]

theorem prime_of_minDiv {c : ℕ} (hc : 2 ≤ c) (h : minDiv c = 0) : c.Prime := by
  rw [minDiv_eq] at h
  split_ifs at h with h1 h2
  · subst h2; norm_num
  · rw [Nat.prime_def_le_sqrt]
    refine ⟨hc, fun m hm hms => ?_⟩
    have hmm := Nat.le_sqrt.mp hms
    intro hdvd
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : 2 ∣ c := Dvd.dvd.trans ⟨t, by omega⟩ hdvd
      omega
    · exact minDivOdd_eq_zero le_rfl rfl h m (by omega) (by omega) hmm hdvd

theorem not_prime_of_minDiv {c : ℕ} (h : 2 ≤ minDiv c) : ¬ c.Prime := by
  intro hc
  rw [minDiv_eq] at h
  by_cases h1 : c % 2 = 0
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c = 2
    · simp only [h2, ↓reduceIte] at h; omega
    · rcases hc.eq_two_or_odd with h3 | h3 <;> omega
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨hdvd, hsq⟩ := minDivOdd_ge_two (by norm_num) h
    rcases (Nat.dvd_prime hc).mp hdvd with h3 | h3
    · omega
    · rw [h3] at hsq
      have := hc.two_le
      nlinarith

/- ### Certificado de "no es potencia de primo" -/

/-- Comprueba que `c = (c / B) * B` con ambos factores `≥ 2` y coprimos. -/
def splitOK (c B : ℕ) : Bool :=
  Nat.beq (c % B) 0 && Nat.ble 2 B && Nat.ble 2 (c / B) && Nat.beq (Nat.gcd (c / B) B) 1

theorem not_isPrimePow_of_splitOK {c B : ℕ} (h : splitOK c B = true) : ¬ IsPrimePow c := by
  simp only [splitOK, beq_eq_decide, ble_eq_decide, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmod, hB⟩, hA⟩, hg⟩ := h
  have hc : c / B * B = c := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  intro hpp
  have hdvd : c ∣ c / B * B := by rw [hc]
  rcases (Nat.Coprime.isPrimePow_dvd_mul hg hpp).mp hdvd with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1
    have : c / B * 2 ≤ c / B * B := Nat.mul_le_mul_left _ hB
    omega
  · have := Nat.le_of_dvd (by omega) h1
    have : 2 * B ≤ c / B * B := Nat.mul_le_mul_right _ hA
    omega

/-- Quita de `c` todos los factores `d` (con combustible). No necesita demostración: el
resultado sólo se usa a través de `splitOK`. -/
def strip (d : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun c => c)
    (fun _ ih c => cond (Nat.beq (c % d) 0) (ih (c / d)) c) fuel

/- ### Las cinco parejas excepcionales -/

/-- Potencia de primo que sigue a `m` sin primo en medio (o `0` si no hay). -/
def partner (m : ℕ) : ℕ :=
  if m = 8 then 9 else if m = 25 then 27 else if m = 121 then 125
  else if m = 2187 then 2197 else if m = 32761 then 32768 else 0

theorem partner_spec (m : ℕ) (h : partner m ≠ 0) :
    m < partner m ∧ ∃ w, w.Prime ∧ w < m ∧ m.minFac * (partner m).minFac < w := by
  unfold partner at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4 h5
  · subst h1; exact ⟨by norm_num, 7, by norm_num, by norm_num, by decide +kernel⟩
  · subst h2; exact ⟨by norm_num, 23, by norm_num, by norm_num, by decide +kernel⟩
  · subst h3; exact ⟨by norm_num, 113, by norm_num, by norm_num, by decide +kernel⟩
  · subst h4; exact ⟨by norm_num, 41, by norm_num, by norm_num, by decide +kernel⟩
  · subst h5; exact ⟨by norm_num, 367, by norm_num, by norm_num, by decide +kernel⟩
  · exact absurd rfl h

/- ### Escaneo desde una potencia hasta el primo siguiente -/

/-- Un paso del escaneo, con `d = minDiv c` ya calculado. -/
def scanBody (pm c d : ℕ) (rest : Bool) : Bool :=
  cond (Nat.beq d 0) (Nat.ble 2 c) (cond (Nat.beq d 1) false
    (cond (Nat.beq c pm) rest (splitOK c (strip d 64 c) && rest)))

theorem scanBody_eq (pm c d : ℕ) (rest : Bool) :
    scanBody pm c d rest =
      if d = 0 then decide (2 ≤ c)
      else if d = 1 then false
      else if c = pm then rest
      else splitOK c (strip d 64 c) && rest := by
  simp only [scanBody, beq_eq_decide, ble_eq_decide, Bool.cond_decide]

/-- `scanOK pm fuel c`: recorre `c, c+1, …` hasta encontrar un primo; cada número compuesto
anterior debe ser `pm` o tener un certificado de no ser potencia de primo. -/
def scanOK (pm : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih c => scanBody pm c (minDiv c) (ih (c + 1))) fuel

theorem scanOK_succ (pm f c : ℕ) :
    scanOK pm (f + 1) c = scanBody pm c (minDiv c) (scanOK pm f (c + 1)) := rfl

theorem scanOK_sound {pm f c : ℕ} (h : scanOK pm f c = true) :
    ∃ r, c ≤ r ∧ r.Prime ∧ ∀ x, c ≤ x → x < r → IsPrimePow x → x = pm := by
  induction f generalizing c with
  | zero => simp [scanOK] at h
  | succ f ih =>
    rw [scanOK_succ] at h
    generalize hd : minDiv c = d at h
    rw [scanBody_eq] at h
    split_ifs at h with h0 h1 h2
    · subst h0
      exact ⟨c, le_rfl, prime_of_minDiv (by simpa using h) hd, fun x h1 h2 => by omega⟩
    · obtain ⟨r, hr, hrp, hx⟩ := ih h
      refine ⟨r, by omega, hrp, fun x hx1 hx2 hpp => ?_⟩
      rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
      · exact h2
      · exact hx x hlt hx2 hpp
    · rw [Bool.and_eq_true] at h
      obtain ⟨hs, hrest⟩ := h
      obtain ⟨r, hr, hrp, hx⟩ := ih hrest
      refine ⟨r, by omega, hrp, fun x hx1 hx2 hpp => ?_⟩
      rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
      · exact absurd hpp (not_isPrimePow_of_splitOK hs)
      · exact hx x hlt hx2 hpp

/-- Combustible del escaneo (mayor que cualquier hueco entre primos del rango). -/
abbrev gapFuel : ℕ := 2000

/-- Certificado para una potencia `m`. -/
def certPow (m : ℕ) : Bool := scanOK (partner m) gapFuel (m + 1)

theorem certPow_sound {m : ℕ} (h : certPow m = true) :
    ∃ r, m < r ∧ r.Prime ∧ ∀ x, m < x → x < r → IsPrimePow x → x = partner m := by
  obtain ⟨r, hr, hrp, hx⟩ := scanOK_sound h
  exact ⟨r, by omega, hrp, fun x h1 h2 h3 => hx x h1 h2 h3⟩

/- ### Recorrido de todas las potencias `q^j ≤ L` -/

/-- Comprueba `certPow` en `m, m·n, m·n², …` mientras no pase de `L`. -/
def powsOK (n L : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih m => cond (Nat.blt L m) true (certPow m && ih (m * n))) fuel

theorem powsOK_succ (n L f m : ℕ) :
    powsOK n L (f + 1) m = if L < m then true else certPow m && powsOK n L f (m * n) := by
  show cond (Nat.blt L m) true (certPow m && powsOK n L f (m * n)) = _
  rw [blt_eq_decide, Bool.cond_decide]

theorem powsOK_sound {n L f j0 : ℕ} (hn : 1 ≤ n) (h : powsOK n L f (n ^ j0) = true) :
    ∀ j, j0 ≤ j → n ^ j ≤ L → certPow (n ^ j) = true := by
  induction f generalizing j0 with
  | zero => simp [powsOK] at h
  | succ f ih =>
    rw [powsOK_succ] at h
    intro j hj hjL
    split_ifs at h with hL
    · have := Nat.pow_le_pow_right hn hj
      omega
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact h.1
      · rw [← pow_succ] at h
        exact ih h.2 j hlt hjL

/-- Recorre las bases `n ∈ [lo, hi)`; si `n` tiene un divisor pequeño se salta (no es primo), y
si no, comprueba todas sus potencias `n^j ≤ L` con `j ≥ 2`. -/
def rangeOK (L hi : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih n => cond (Nat.ble hi n) true
      (cond (Nat.ble 2 (minDiv n)) true (powsOK n L 64 (n * n)) && ih (n + 1))) fuel

theorem rangeOK_succ (L hi f n : ℕ) :
    rangeOK L hi (f + 1) n = if hi ≤ n then true else
      (if 2 ≤ minDiv n then true else powsOK n L 64 (n * n)) &&
        rangeOK L hi f (n + 1) := by
  show cond (Nat.ble hi n) true
    (cond (Nat.ble 2 (minDiv n)) true (powsOK n L 64 (n * n)) && rangeOK L hi f (n + 1)) = _
  rw [ble_eq_decide, ble_eq_decide, Bool.cond_decide, Bool.cond_decide]

theorem rangeOK_sound {L hi f lo : ℕ} (h : rangeOK L hi f lo = true) :
    ∀ q, lo ≤ q → q < hi → q.Prime → ∀ j, 2 ≤ j → q ^ j ≤ L → certPow (q ^ j) = true := by
  induction f generalizing lo with
  | zero => simp [rangeOK] at h
  | succ f ih =>
    rw [rangeOK_succ] at h
    intro q hq1 hq2 hq j hj hjL
    by_cases hhi : hi ≤ lo
    · omega
    simp only [hhi, ↓reduceIte, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hq1 with heq | hlt
    · subst heq
      by_cases hd : 2 ≤ minDiv lo
      · exact absurd hq (not_prime_of_minDiv hd)
      · have h1 := h.1
        simp only [hd, ↓reduceIte] at h1
        rw [← pow_two] at h1
        exact powsOK_sound hq.one_lt.le h1 j hj hjL
    · exact ih h.2 q hlt hq2 hq j hj hjL

/- ### Del certificado a la cota del factor de hueco -/

/-- Si todas las potencias de primo `q^j ≤ L` (`j ≥ 2`) tienen certificado y `2p ≤ L`, entonces
`gapFactor p (p' - 1) < p` para el hueco `(p, p')`. -/
theorem gapFactor_lt_of_certPow {p p' L : ℕ} (hp : p.Prime) (h2p : p' ≤ 2 * p)
    (hno : ∀ c < p', p < c → ¬ c.Prime) (hL : 2 * p ≤ L)
    (hc : ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ L → certPow (q ^ j) = true) :
    gapFactor p (p' - 1) < p := by
  have hp2 := hp.two_le
  set S := (Finset.Ioc p (p' - 1)).filter IsPrimePow with hS
  have hgap : gapFactor p (p' - 1) = ∏ m ∈ S, m.minFac := rfl
  have hmem : ∀ x ∈ S, x ∈ Finset.Ioc p (p' - 1) ∧ IsPrimePow x := fun x hx =>
    Finset.mem_filter.mp hx
  rw [hgap]
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.prod_empty]; omega
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hmin : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨hmI, hmp⟩ := hmem m hmS
  obtain ⟨q, j, hq, hj, hqm, hmf⟩ := primePow_of_mem_gap hno hmI hmp
  have hmI' := Finset.mem_Ioc.mp hmI
  obtain ⟨r, hmr, hrp, hx⟩ := certPow_sound (hc q j hq hj (by rw [hqm]; omega))
  rw [hqm] at hmr hx
  have hp'r : p' ≤ r := by
    by_contra hcon
    exact hno r (by omega) (by omega) hrp
  have hsub : ∀ x ∈ S, x = m ∨ x = partner m := by
    intro x hxS
    obtain ⟨hxI, hxp⟩ := hmem x hxS
    have hxI' := Finset.mem_Ioc.mp hxI
    rcases Nat.eq_or_lt_of_le (hmin x hxS) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hx x h (by omega) hxp)
  -- cota para un único elemento: `q² ≤ m < 2p`, luego `q < p`
  have hq_lt : m.minFac < p := by
    rw [hmf]
    have hq2 : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj
    by_contra hcon
    push Not at hcon
    have : p * p ≤ q * q := Nat.mul_le_mul hcon hcon
    have hsq : q ^ 2 = q * q := by ring
    have hm2 : q ^ j < 2 * p := by rw [hqm]; omega
    nlinarith
  by_cases hpm : partner m = 0
  · have hsub1 : S ⊆ {m} := by
      intro x hxS
      rcases hsub x hxS with h | h
      · simp [h]
      · have := (Finset.mem_Ioc.mp (hmem x hxS).1).1
        omega
    calc ∏ x ∈ S, x.minFac ≤ ∏ x ∈ ({m} : Finset ℕ), x.minFac :=
          Finset.prod_le_prod_of_subset_of_one_le hsub1 (fun i _ _ => Nat.minFac_pos i)
      _ = m.minFac := Finset.prod_singleton _ _
      _ < p := hq_lt
  · obtain ⟨hlt, w, hw, hwm, hprod⟩ := partner_spec m hpm
    have hsub2 : S ⊆ {m, partner m} := by
      intro x hxS
      rcases hsub x hxS with h | h <;> simp [h]
    have hwp : w ≤ p := by
      by_contra hcon
      exact hno w (by omega) (by omega) hw
    calc ∏ x ∈ S, x.minFac ≤ ∏ x ∈ ({m, partner m} : Finset ℕ), x.minFac :=
          Finset.prod_le_prod_of_subset_of_one_le hsub2 (fun i _ _ => Nat.minFac_pos i)
      _ = m.minFac * (partner m).minFac := Finset.prod_pair (by omega)
      _ < p := by omega

/-- Versión con la cota `X`: si el certificado vale para `L = 2X`, la desigualdad de Erdős 458 se
cumple para todo `k` con `p_k ≤ X`. -/
theorem erdos_458_upto_of_cert (X : ℕ)
    (hc : ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ 2 * X → certPow (q ^ j) = true) :
    ∀ k : ℕ, k.nth Prime ≤ X →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k hk
  rw [erdos_458_iff]
  rw [nth_Prime_eq] at hk ⊢
  have hlt := nth_prime_lt_succ k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime :=
    fun c hc1 hc2 hcp => by
      have := Nat.le_nth_of_lt_nth_succ (k := k) hc1 hcp
      omega
  exact gapFactor_lt_of_certPow (Nat.prime_nth_prime k) (nth_prime_succ_le_two_mul k) hno
    (by omega) hc

/-- Reúne trozos `[lo, hi)` del certificado: si cubren `[2, B)` y `L < B * B`, el certificado
vale para todas las potencias `q^j ≤ L`. -/
theorem certPow_all_of_range {L B : ℕ} (hB : L < B * B)
    (h : ∀ q, 2 ≤ q → q < B → q.Prime → ∀ j, 2 ≤ j → q ^ j ≤ L → certPow (q ^ j) = true) :
    ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ L → certPow (q ^ j) = true := by
  intro q j hq hj hjL
  refine h q hq.two_le ?_ hq j hj hjL
  by_contra hcon
  push Not at hcon
  have h1 : q * q ≤ q ^ j := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hq.pos hj
  have := Nat.mul_le_mul hcon hcon
  omega

end Erdos458Work
