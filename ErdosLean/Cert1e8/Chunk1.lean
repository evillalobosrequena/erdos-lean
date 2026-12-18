import ErdosLean.Cert

/-! Trozo 1 del certificado para `L = 2·10^8`: bases `q ∈ [5000, 7071)`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
theorem cert1e8_chunk1 : rangeOK 200000000 7071 2072 5000 = true := by decide +kernel

end Erdos458Work
