import ErdosLean.Lucas

/-!
# Certificado v3: rangos grandes (hacia `10^16`)

Igual que el v2 (`Lucas.lean`), pero:

* el resultado de cada trozo es `RangeGood L lo hi`, y los trozos se encadenan con
  `RangeGood.trans`, sin `omega` sobre cientos de casos;
* las bases compuestas sin factores `< 1000` se descartan con una pista de factor (`divB`) en vez
  de tratarlas como bases.

Así cada módulo puede contener muchos teoremas pequeños: la memoria del kernel se libera entre
teoremas y Mathlib se importa una sola vez por módulo.
-/

namespace Erdos458Work

open Erdos458

/-- Todas las potencias `q^j ≤ L` (`j ≥ 2`) de primos `q ∈ [lo, hi)` cumplen `GoodPow`. -/
def RangeGood (L lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → ∀ j, 2 ≤ j → q ^ j ≤ L → GoodPow (q ^ j)

theorem RangeGood.trans {L a b c : ℕ} (h1 : RangeGood L a b) (h2 : RangeGood L b c) :
    RangeGood L a c := by
  intro q ha hc hq j hj hjL
  by_cases hb : q < b
  · exact h1 q ha hb hq j hj hjL
  · exact h2 q (by omega) hc hq j hj hjL

theorem RangeGood.mono {L L' lo hi : ℕ} (h : RangeGood L lo hi) (hL : L' ≤ L) :
    RangeGood L' lo hi :=
  fun q h1 h2 hq j hj hjL => h q h1 h2 hq j hj (le_trans hjL hL)

theorem RangeGood.mono_hi {L lo hi hi' : ℕ} (h : RangeGood L lo hi) (hh : hi' ≤ hi) :
    RangeGood L lo hi' :=
  fun q h1 h2 hq j hj hjL => h q h1 (by omega) hq j hj hjL

/-- Del certificado de rangos a Erdős 458 hasta `X`. -/
theorem erdos_458_upto_of_rangeGood (X B : ℕ) (hB : 2 * X < B * B) (h : RangeGood (2 * X) 2 B) :
    ∀ k : ℕ, k.nth Prime ≤ X →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) :=
  erdos_458_upto_of_goodPow X (goodPow_all_of_range hB h)

/-- `f` es un divisor propio de `n`. -/
def divB (n f : ℕ) : Bool := Nat.blt 1 f && Nat.blt f n && Nat.beq (n % f) 0

theorem not_prime_of_divB {n f : ℕ} (h : divB n f = true) : ¬ n.Prime := by
  simp only [divB, Bool.and_eq_true, blt_eq_decide, beq_eq_decide, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  intro hn
  rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h3) with h4 | h4 <;> omega

/-- Un paso del recorrido de bases (`k` es la continuación). -/
def r3step (L hi n : ℕ) (d : List PowRec) (cs : List ℕ)
    (k : ℕ → List PowRec → List ℕ → Bool) : Bool :=
  cond (Nat.ble hi n) true (cond (skipB n) (k (n + 1) d cs)
    (match cs with
      | c :: cs' => cond (divB n c) (k (n + 1) d cs')
          (match powsData n L 64 (n * n) d with
            | none => false
            | some d' => k (n + 1) d' cs)
      | [] => match powsData n L 64 (n * n) d with
            | none => false
            | some d' => k (n + 1) d' cs))

/-- Recorrido de las bases con pistas de factor `cs` para las compuestas. -/
def rangeData3 (L hi : ℕ) (fuel : ℕ) : ℕ → List PowRec → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List PowRec → List ℕ → Bool) (fun _ _ _ => false)
    (fun _ ih n d cs => r3step L hi n d cs ih) fuel

theorem rangeData3_succ_eq (L hi f n : ℕ) (d : List PowRec) (cs : List ℕ) :
    rangeData3 L hi (f + 1) n d cs = r3step L hi n d cs (rangeData3 L hi f) := rfl

theorem r3step_cases {L hi n : ℕ} {d : List PowRec} {cs : List ℕ}
    {k : ℕ → List PowRec → List ℕ → Bool} (h : r3step L hi n d cs k = true) :
    hi ≤ n ∨ (skipB n = true ∧ k (n + 1) d cs = true) ∨
      (∃ c cs', cs = c :: cs' ∧ divB n c = true ∧ k (n + 1) d cs' = true) ∨
      (∃ d', powsData n L 64 (n * n) d = some d' ∧ k (n + 1) d' cs = true) := by
  unfold r3step at h
  rw [ble_eq_decide] at h
  by_cases hhi : hi ≤ n
  · exact Or.inl hhi
  simp only [hhi, decide_false, Bool.cond_false] at h
  by_cases hs : skipB n = true
  · simp only [hs, Bool.cond_true] at h
    exact Or.inr (Or.inl ⟨hs, h⟩)
  simp only [Bool.not_eq_true] at hs
  simp only [hs, Bool.cond_false] at h
  right; right
  have hp : (match powsData n L 64 (n * n) d with
              | none => false
              | some d' => k (n + 1) d' cs) = true →
      ∃ d', powsData n L 64 (n * n) d = some d' ∧ k (n + 1) d' cs = true := by
    intro h'
    generalize powsData n L 64 (n * n) d = r at h'
    match r, h' with
    | some d', h' => exact ⟨d', rfl, h'⟩
  rcases cs with _ | ⟨c, cs'⟩
  · exact Or.inr (hp h)
  · simp only at h
    by_cases hc : divB n c = true
    · simp only [hc, Bool.cond_true] at h
      exact Or.inl ⟨c, cs', rfl, hc, h⟩
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.cond_false] at h
      exact Or.inr (hp h)

theorem rangeData3_sound {L hi : ℕ} : ∀ {f lo : ℕ} {d : List PowRec} {cs : List ℕ},
    rangeData3 L hi f lo d cs = true → RangeGood L lo hi := by
  intro f
  induction f with
  | zero => intro lo d cs h; simp [rangeData3] at h
  | succ f ih =>
    intro lo d cs h q hq1 hq2 hq j hj hjL
    rw [rangeData3_succ_eq] at h
    rcases r3step_cases h with hhi | ⟨hs, h⟩ | ⟨c, cs', _, hc, h⟩ | ⟨d', hp, h⟩
    · omega
    · rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
      · exact absurd hq (not_prime_of_skipB hs)
      · exact ih h q hlt hq2 hq j hj hjL
    · rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
      · exact absurd hq (not_prime_of_divB hc)
      · exact ih h q hlt hq2 hq j hj hjL
    · rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
      · rw [← pow_two] at hp
        exact powsData_sound hq.one_lt.le hp j hj hjL
      · exact ih h q hlt hq2 hq j hj hjL

end Erdos458Work
