import ErdosLean.Cert

/-! Trozo 7 del certificado para `L = 2·10^8`: bases `q ∈ [13229, 14143)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk7 : rangeOK 200000000 14143 915 13229 = true := by decide +kernel

end Erdos458Work
