import ErdosLean.Cert

/-! Trozo 4 del certificado para `L = 2·10^8`: bases `q ∈ [10000, 11181)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk4 : rangeOK 200000000 11181 1182 10000 = true := by decide +kernel

end Erdos458Work
