import ErdosLean.Cert

/-! Trozo 0 del certificado para `L = 2·10^8`: bases `q ∈ [2, 5000)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk0 : rangeOK 200000000 5000 4999 2 = true := by decide +kernel

end Erdos458Work
