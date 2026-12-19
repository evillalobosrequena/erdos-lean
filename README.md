# erdos-lean

Trabajo en problemas abiertos de Erdős con Lean 4 + Mathlib, usando
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) como dependencia.

Instalación local: instalar elan, clonar este repo, y en la carpeta ejecutar
`lake exe cache get` y luego `lake build`.

## Erdős #458 (`ErdosLean/`)

Enunciado oficial: `Erdos458.erdos_458` de formal-conjectures,
`lcm(1, …, p_{k+1} - 1) < p_k · lcm(1, …, p_k)` para todo `k`.

| Resultado | Teorema | Archivo |
|---|---|---|
| Equivalencia con el factor de hueco `G(k) < p_k` | `erdos_458_iff_gapFactor` | `Erdos458.lean` |
| Condicional: Legendre + H2 ⇒ #458 | `erdos_458_of_legendre` | `Erdos458.lean` |
| Condicional más débil: primo entre `p_k²` y `p_{k+1}²` + H2 ⇒ #458 | `erdos_458_of_primeSqGap` | `Erdos458.lean` |
| Incondicional: las excepciones tienen densidad natural 0 | `erdos_458_density_zero` | `Density.lean` |
| Incondicional para `p_k ≤ 10^10` (CI principal) | `erdos_458_upto1e10` | `Upto1e10.lean` |
| Incondicional para `p_k ≤ 10^12` (workflow `cert-1e12`) | `erdos_458_upto1e12` | `Upto1e12.lean` |
| H2 (a lo sumo dos potencias de primo por hueco) para `p_k ≤ 10^10` | `gapH2_upto1e10` | `H2Upto1e10.lean` |
| H2 para `p_k ≤ 10^12` (workflow `cert-1e12`) | `gapH2_upto1e12` | `H2Upto1e12.lean` |
| H2 para `p_k ≤ 10^14` (ver abajo) | `gapH2_upto1e14` | generado |
| Incondicional para `p_k ≤ 10^14` (ver abajo) | `erdos_458_upto1e14` | generado |

Todo usa sólo `propext`, `Classical.choice` y `Quot.sound`; las verificaciones numéricas se
comprueban con `decide +kernel` (nunca `native_decide`). Los datos de los certificados los genera
un script de Python, pero el kernel de Lean comprueba cada dato: un dato erróneo sólo hace fallar
la compilación.

### Reproducir la verificación hasta 10^14

En GitHub: workflow manual `cert-1e14` (`.github/workflows/cert-shards.yml`), que reparte los
módulos entre 20 máquinas. En local:

Los datos (232 módulos, ~223 MB de Lean) no están en el repositorio. Se regeneran de forma
determinista y se comprueban contra `scripts/Upto1e14.sha256`:

```
python scripts/gen_big.py 100000000000000 Upto1e14 8
sha256sum -c scripts/Upto1e14.sha256
bash scripts/build_big.sh Upto1e14 8      # 7 h 45 min en 16 núcleos / 32 GB, reanudable
lake env lean scripts/Axioms14.lean
```

`build_big.sh` compila 8 módulos a la vez (cada proceso de Lean usa unos 3 GB) y se puede
interrumpir y relanzar sin perder lo hecho. Los ficheros compilados ocupan varios GB en
`.lake/build/lib/lean/ErdosLean/Upto1e14/`.
