import ErdosLean.Big
import ErdosLean.Upto1e10

/-!
# H2 en rangos explícitos

`GapH2 k`: entre `p_k` y `p_{k+1}` hay a lo sumo dos potencias de primo. Los mismos certificados
que prueban la desigualdad de Erdős 458 hasta `X` prueban también H2 para todo `p_k ≤ X`.
-/

namespace Erdos458Work

/-- Si toda potencia propia de primo `≤ 2X` cumple `GoodPow`, entonces H2 vale si `p_k ≤ X`. -/
theorem gapH2_upto_of_goodPow (X : ℕ)
    (hc : ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ 2 * X → GoodPow (q ^ j)) :
    ∀ k : ℕ, Nat.nth Nat.Prime k ≤ X → GapH2 k := by
  intro k hk
  have h2p := nth_prime_succ_le_two_mul k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime := by
    intro c hc1 hc2 hcp
    have := Nat.le_nth_of_lt_nth_succ hc1 hcp
    omega
  unfold GapH2
  set s := (Finset.Ioc (Nat.nth Nat.Prime k) (Nat.nth Nat.Prime (k + 1) - 1)).filter IsPrimePow
    with hs
  rcases s.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hm := s.min'_mem hne
  set m := s.min' hne with hmdef
  obtain ⟨hmI, hmpp⟩ := Finset.mem_filter.mp hm
  obtain ⟨q, j, hq, hj, hqm, _⟩ := primePow_of_mem_gap hno hmI hmpp
  rw [Finset.mem_Ioc] at hmI
  obtain ⟨r, hmr, hrp, hx⟩ := hc q j hq hj (by rw [hqm]; omega)
  rw [hqm] at hmr hx
  have hr : Nat.nth Nat.Prime (k + 1) ≤ r := by
    by_contra hlt
    exact hno r (by omega) (by omega) hrp
  have hsub : s ⊆ {m, partner m} := by
    intro x hxs
    have hmx : m ≤ x := s.min'_le x hxs
    obtain ⟨hxI, hxpp⟩ := Finset.mem_filter.mp hxs
    rw [Finset.mem_Ioc] at hxI
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.eq_or_lt_of_le hmx with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hx x h (by omega) hxpp)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Versión para los certificados v3 (`RangeGood`). -/
theorem gapH2_upto_of_rangeGood (X B : ℕ) (hB : 2 * X < B * B) (h : RangeGood (2 * X) 2 B) :
    ∀ k : ℕ, Nat.nth Nat.Prime k ≤ X → GapH2 k :=
  gapH2_upto_of_goodPow X (goodPow_all_of_range hB h)

/-- **H2 incondicional hasta `10^10`.** -/
theorem gapH2_upto1e10 : ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 10000000000 → GapH2 k :=
  gapH2_upto_of_goodPow 10000000000 (by norm_num; exact goodPow_le_upto1e10)

end Erdos458Work
