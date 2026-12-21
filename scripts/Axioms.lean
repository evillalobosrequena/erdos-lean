import ErdosLean

/-!
# Informe de axiomas

Recorre automáticamente todos los teoremas de los espacios de nombres `Erdos458Work` y `Erdos1203Work` (no hace falta
añadir aquí los teoremas nuevos) e imprime, para cada uno, una línea

    ESTADO nombre [axiomas]

donde `ESTADO` es `OK` (sólo axiomas estándar), `PENDIENTE` (usa `sorry` pero está en la lista
`pendientes` de abajo) o `SORRY` (usa `sorry` sin estar permitido: el CI falla).
-/

open Lean Elab Command

/-- Teoremas que pueden usar `sorry` de momento: se muestran como "pendientes" y no rompen el
CI. Añade aquí, p. ej., `` `Erdos458Work.mi_lema ``. -/
def pendientes : List Name := []

/-- Espacios de nombres que se revisan. -/
def espacios : List Name := [`Erdos458Work, `Erdos1203Work]

elab "#axiom_report" : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if espacios.any (·.isPrefixOf n) && !n.isInternalDetail then
        names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  for n in names do
    let axs ← collectAxioms n
    let estado :=
      if axs.contains ``sorryAx then
        if pendientes.contains n then "PENDIENTE" else "SORRY"
      else "OK"
    logInfo m!"{estado} {n} {axs.toList}"

#axiom_report
