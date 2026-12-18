import ErdosLean.Upto1e10.Chunk0
import ErdosLean.Upto1e10.Chunk1
import ErdosLean.Upto1e10.Chunk2
import ErdosLean.Upto1e10.Chunk3
import ErdosLean.Upto1e10.Chunk4
import ErdosLean.Upto1e10.Chunk5
import ErdosLean.Upto1e10.Chunk6
import ErdosLean.Upto1e10.Chunk7
import ErdosLean.Upto1e10.Chunk8
import ErdosLean.Upto1e10.Chunk9
import ErdosLean.Upto1e10.Chunk10
import ErdosLean.Upto1e10.Chunk11
import ErdosLean.Upto1e10.Chunk12
import ErdosLean.Upto1e10.Chunk13
import ErdosLean.Upto1e10.Chunk14
import ErdosLean.Upto1e10.Chunk15

/-!
# Erdős 458: verificación incondicional para `p_k ≤ 10000000000`

Certificado v2 (Lucas + pistas), comprobado con `decide +kernel` en 16 módulos.
Generado por `scripts/gen_cert.py 10000000000 16 Upto1e10`.
-/

namespace Erdos458Work

open Erdos458

theorem goodPow_le_upto1e10 :
    ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ 20000000000 → GoodPow (q ^ j) :=
  goodPow_all_of_range (B := 141422) (by norm_num) fun q h2 hB hq j hj hjL => by
    rcases (show (2 ≤ q ∧ q < 8840) ∨ (8840 ≤ q ∧ q < 17679) ∨ (17679 ≤ q ∧ q < 26518) ∨ (26518 ≤ q ∧ q < 35357) ∨ (35357 ≤ q ∧ q < 44195) ∨ (44195 ≤ q ∧ q < 53034) ∨ (53034 ≤ q ∧ q < 61873) ∨ (61873 ≤ q ∧ q < 70712) ∨ (70712 ≤ q ∧ q < 79550) ∨ (79550 ≤ q ∧ q < 88389) ∨ (88389 ≤ q ∧ q < 97228) ∨ (97228 ≤ q ∧ q < 106067) ∨ (106067 ≤ q ∧ q < 114905) ∨ (114905 ≤ q ∧ q < 123744) ∨ (123744 ≤ q ∧ q < 132583) ∨ (132583 ≤ q ∧ q < 141422) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact rangeData_sound upto1e10_chunk0 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk1 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk2 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk3 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk4 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk5 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk6 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk7 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk8 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk9 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk10 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk11 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk12 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk13 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk14 q h.1 h.2 hq j hj hjL
    · exact rangeData_sound upto1e10_chunk15 q h.1 h.2 hq j hj hjL

/-- **Erdős 458 incondicional hasta `10000000000`.** -/
theorem erdos_458_upto1e10 :
    ∀ k : ℕ, k.nth Prime ≤ 10000000000 →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) :=
  erdos_458_upto_of_goodPow 10000000000 (by norm_num; exact goodPow_le_upto1e10)

end Erdos458Work
