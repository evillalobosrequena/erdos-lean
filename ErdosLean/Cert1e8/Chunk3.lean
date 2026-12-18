import ErdosLean.Cert

/-! Trozo 3 del certificado para `L = 2·10^8`: bases `q ∈ [8660, 10000)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk3 : rangeOK 200000000 10000 1341 8660 = true := by decide +kernel

end Erdos458Work
