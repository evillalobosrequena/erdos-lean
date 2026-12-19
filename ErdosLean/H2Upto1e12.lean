import ErdosLean.H2
import ErdosLean.Upto1e12

/-! # H2 hasta `10^12` (se compila aparte, con el workflow `cert-1e12`) -/

namespace Erdos458Work

/-- **H2 incondicional hasta `10^12`.** -/
theorem gapH2_upto1e12 : ∀ k : ℕ, Nat.nth Nat.Prime k ≤ 1000000000000 → GapH2 k :=
  gapH2_upto_of_goodPow 1000000000000 (by norm_num; exact goodPow_le_upto1e12)

end Erdos458Work
