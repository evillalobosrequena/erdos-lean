import ErdosLean.Cert

/-! Trozo 6 del certificado para `L = 2·10^8`: bases `q ∈ [12248, 13229)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk6 : rangeOK 200000000 13229 982 12248 = true := by decide +kernel

end Erdos458Work
