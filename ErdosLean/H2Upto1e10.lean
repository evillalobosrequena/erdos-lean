import ErdosLean.H2
import ErdosLean.Upto1e10

/-! # H2 hasta `10^10` -/

namespace Erdos458Work

/-- **H2 incondicional hasta `10^10`.** -/
theorem gapH2_upto1e10 : ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 10000000000 → GapH2 k :=
  gapH2_upto_of_goodPow 10000000000 (by norm_num; exact goodPow_le_upto1e10)

end Erdos458Work
