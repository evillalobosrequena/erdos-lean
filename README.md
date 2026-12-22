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

### Nota sobre el recuento de potencias (certificado hasta 10^12)

Las cabeceras de los trozos de `ErdosLean/Upto1e12/` suman 110.788 registros. No son todas potencias
propias de primo: `gen_cert.py` recorre las bases `q < ⌊√(2·10^12)⌋ + 1 = 1.414.214` que no tienen
ningún factor primo menor que 1000 (salvo ser ellas mismas ese primo) y emite un registro por cada
`q^j ≤ 2·10^12` con `j ≥ 2`. Así entran, además de los primos, 791 bases compuestas entre 10^6 y
1.414.214 cuyos dos factores primos son ≥ 1009; para ellas sólo cabe `j = 2`. Por tanto:

- potencias propias de primo `q^j ≤ 2·10^12`: 109.997
- cuadrados de esas 791 bases compuestas: 791
- total de registros: 110.788

Los 791 registros extra son redundantes pero inofensivos: el kernel los comprueba igual y el
teorema sólo usa los de base prima.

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

## Erdős #1203 (`ErdosLean/E1203/`)

Enunciado oficial: `Erdos1203.erdos_1203` de formal-conjectures, con
`F(n) = ⨆ k, ω(n+k) · log log k / log k`; la pregunta es si `F(n) → ∞`. Sigue abierto.

| Resultado | Teorema | Archivo |
|---|---|---|
| El supremo está acotado para cada `n` (sin esto el `⨆` de Lean valdría 0) | `bddAbove_term` | `E1203/Omega.lean` |
| Cota elemental `ω(m) ≤ z + log m / log z` para todo `z > 1` | `omega_le` | `E1203/Omega.lean` |
| `F(n) ≥ 1` para **todo** `n` | `one_le_F` | `E1203/LowerBound.lean` |
| La variante `erdos_1203.variants.lower_bound` (`F(n) ≥ 1 − ε` para `n` grande), enunciado literal | `erdos_1203_lower_bound` | `E1203/LowerBound.lean` |
| Desigualdad de Turán para los primos de un conjunto finito | `turan` | `E1203/Turan.lean` |
| Para cada `M`, `{n : F(n) ≤ M}` tiene densidad natural 0 (es decir, `F → ∞` en casi todo `n`) | `density_F_le_zero` | `E1203/Density.lean` |
| Condicional: `ShortIntervalOmega A ε` ⇒ `erdos_1203`, con `F(n) ≥ (ε/A)·log(A·log log n)` | `erdos_1203_of_shortInterval` | `E1203/Conditional.lean` |

Ideas: para `F(n) ≥ 1` se toma `k ∈ [y#, 2·y#)` con `y# ∣ n + k`, de modo que
`ω(n+k) ≥ π(y) ≥ log(y#)/log y`, y la cota de Chebyshev `log(y#) ≥ y/2` (de Mathlib) hace que el
cociente tienda a 1. Para la densidad, `F(n) ≥ ω(n+16) · log log 16 / log 16` y, por Turán y la
divergencia de `∑ 1/p`, los enteros con `ω(m) ≤ t` tienen densidad 0.

La hipótesis `ShortIntervalOmega A ε` dice que, para todo `n` grande, algún `m` en
`[n + 16, n + (log n)^A]` tiene al menos `ε · log log n` factores primos distintos. Un entero típico
cerca de `n` tiene unos `log log n`, así que se espera para todo `A ≥ 1` y `ε < 1`. Basta con un
solo par `A, ε > 0`.

Plausibilidad (detalle en inglés en [erdos-1203](https://github.com/evillalobosrequena/erdos-1203#the-short-interval-hypothesis)):
por Sathe–Selberg la proporción de `m ≤ x` con `ω(m) ≤ ε log log x` es `(log x)^{−Q(ε)+o(1)}` con
`Q(ε) = 1 − ε + ε log ε > 0`, de modo que en un modelo aleatorio la probabilidad de que toda la
ventana de `(log n)^A` enteros sea atípica es sumable en `n` para `A ≥ 1`. Además, el teorema chino
del resto ya da sin hipótesis un `m` de la ventana con `ω(m) ≥ (1+o(1)) A log log n / log log log n`:
la hipótesis sólo pide ganar un factor del orden de `log log log n`.

Por qué la versión completa es difícil: sólo ayudan los `k = n^{o(1)}`, y en intervalos tan cortos
el teorema chino del resto y la criba sólo controlan divisores menores que la longitud del
intervalo, lo que da exactamente la constante 1 de `one_le_F`.
