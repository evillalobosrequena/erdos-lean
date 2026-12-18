import ErdosLean.Cert

/-! Trozo 2 del certificado para `L = 2·10^8`: bases `q ∈ [7071, 8660)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk2 : rangeOK 200000000 8660 1590 7071 = true := by decide +kernel

end Erdos458Work
