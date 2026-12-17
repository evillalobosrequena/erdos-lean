import FormalConjectures.ErdosProblems.«458»

/-!
# Erdős 458: trabajo propio

El enunciado oficial es `Erdos458.erdos_458` (formal-conjectures).
Plan: (1) lema de un paso del mcm, (2) reducción a potencias de primos en el hueco
`(p_k, p_{k+1})`, (3) implicación condicional desde una hipótesis tipo Legendre,
(4) verificación finita de los `k` pequeños.
-/

namespace Erdos458Work

open Erdos458

#check @erdos_458

/-- Paso 1: el mcm de `{1, …, n+1}` sólo cambia cuando `n+1` es potencia de un primo `q`,
y entonces se multiplica exactamente por `q`. -/
theorem lcm_upto_succ (n : ℕ) :
    lcm_upto (n + 1) =
      if h : IsPrimePow (n + 1) then (n + 1).minFac * lcm_upto n else lcm_upto n := by
  sorry

end Erdos458Work
