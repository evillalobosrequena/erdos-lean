import ErdosLean.Cert

/-! Trozo 5 del certificado para `L = 2·10^8`: bases `q ∈ [11181, 12248)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk5 : rangeOK 200000000 12248 1068 11181 = true := by decide +kernel

end Erdos458Work
