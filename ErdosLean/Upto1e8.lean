import ErdosLean.Cert1e8.Chunk0
import ErdosLean.Cert1e8.Chunk1
import ErdosLean.Cert1e8.Chunk2
import ErdosLean.Cert1e8.Chunk3
import ErdosLean.Cert1e8.Chunk4
import ErdosLean.Cert1e8.Chunk5
import ErdosLean.Cert1e8.Chunk6
import ErdosLean.Cert1e8.Chunk7

/-!
# Erdős 458: verificación incondicional para `p_k ≤ 10^8`

El certificado `rangeOK` se comprueba con `decide +kernel` (sin `native_decide`) en 8 módulos
`ErdosLean/Cert1e8/Chunk*.lean`, que se compilan en paralelo.
-/

namespace Erdos458Work

open Erdos458

/-- Todas las potencias de primo `q^j ≤ 2·10^8` (`j ≥ 2`) tienen certificado. -/
theorem certPow_le_2e8 :
    ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ 200000000 → certPow (q ^ j) = true :=
  certPow_all_of_range (B := 14143) (by norm_num) fun q h2 hB hq j hj hjL => by
    rcases (show (2 ≤ q ∧ q < 5000) ∨ (5000 ≤ q ∧ q < 7071) ∨ (7071 ≤ q ∧ q < 8660) ∨ (8660 ≤ q ∧ q < 10000) ∨ (10000 ≤ q ∧ q < 11181) ∨ (11181 ≤ q ∧ q < 12248) ∨ (12248 ≤ q ∧ q < 13229) ∨ (13229 ≤ q ∧ q < 14143) by omega) with h | h | h | h | h | h | h | h
    · exact rangeOK_sound cert1e8_chunk0 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk1 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk2 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk3 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk4 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk5 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk6 q h.1 h.2 hq j hj hjL
    · exact rangeOK_sound cert1e8_chunk7 q h.1 h.2 hq j hj hjL

/-- **Erdős 458 incondicional hasta `10^8`**: para todo `k` con `p_k ≤ 10^8`,
`lcm(1, …, p_{k+1} - 1) < p_k · lcm(1, …, p_k)`. -/
theorem erdos_458_upto_1e8 :
    ∀ k : ℕ, k.nth Prime ≤ 10 ^ 8 →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) :=
  erdos_458_upto_of_cert (10 ^ 8) (by norm_num; exact certPow_le_2e8)

end Erdos458Work
