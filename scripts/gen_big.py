#!/usr/bin/env python3
"""Genera el certificado v3 (ErdosLean/Big.lean) para Erdős 458 hasta X.

Uso: python scripts/gen_big.py X NOMBRE [PROCESOS] [--shard K/N | --assemble]

--shard K/N   escribe sólo los módulos i con i % N == K (para repartir entre máquinas).
--assemble    escribe sólo los grupos, el teorema final y H2 (sin módulos).
Ninguno de los dos modos toca el manifiesto.

Escribe ErdosLean/<NOMBRE>/M<i>.lean (módulos), G<g>.lean (grupos) y ErdosLean/<NOMBRE>.lean
(teorema final), y el manifiesto scripts/<NOMBRE>.sha256 con la huella de cada archivo.
Es determinista (misma entrada → mismos archivos) y reanudable: no reescribe un módulo que ya
existe con la huella correcta.

El kernel de Lean comprueba los datos; un dato erróneo sólo hace fallar la compilación.
"""
import argparse, hashlib, math, os, random, sys
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_cert as gc  # reutiliza primalidad, factorización, registros y pistas

SUB_RECS = 100      # registros por teorema
MOD_SUBS = 40       # teoremas por módulo
GROUP_MODS = 50     # módulos por grupo


def skip(n):
    g = math.gcd(n, gc.P)
    return 1 < g and (g < n or gc.min_div(n) >= 2)


def nrecs(q, L):
    c, m = 0, q * q
    while m <= L:
        c += 1
        m *= q
    return c


def plan(L, B):
    """Cortes [lo, hi) de teoremas, agrupados en módulos (sólo cuenta registros, barato)."""
    sieve = gc.sieve(B)
    subs, lo, cnt = [], 2, 0
    for n in range(2, B):
        if sieve[n]:
            cnt += nrecs(n, L)
        if cnt >= SUB_RECS:
            subs.append((lo, n + 1))
            lo, cnt = n + 1, 0
    if lo < B:
        subs.append((lo, B))
    return [subs[i:i + MOD_SUBS] for i in range(0, len(subs), MOD_SUBS)]


def lean_list(xs):
    return "[" + ", ".join(xs) + "]"


def gen_module(args):
    name, L, i, subs = args
    random.seed(458 + i)
    pre = name.lower()
    out = [f"import ErdosLean.Big\n\n/-! Módulo {i} del certificado `{name}` (`L = {L}`), "
           f"bases `[{subs[0][0]}, {subs[-1][1]})`. Generado por `scripts/gen_big.py`. -/\n\n"
           f"namespace Erdos458Work\n"]
    for s, (lo, hi) in enumerate(subs):
        recs, hints = [], []
        for n in range(lo, hi):
            if skip(n):
                continue
            if not gc.is_prime(n):
                hints.append(str(min(gc.factor(n))))
                continue
            m = n * n
            while m <= L:
                recs.append(gc.lean_rec(gc.record(m)))
                m *= n
        out.append(f"""
set_option maxRecDepth 100000 in
/-- Datos del teorema {i}.{s}. -/
noncomputable def {pre}D{i}_{s} : List PowRec :=
  {lean_list(recs)}

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem {pre}T{i}_{s} : RangeGood {L} {lo} {hi} :=
  rangeData3_sound (f := {hi - lo + 1}) (d := {pre}D{i}_{s}) (cs := {lean_list(hints)})
    (by decide +kernel)
""")
    chain = f"{pre}T{i}_0"
    for s in range(1, len(subs)):
        chain = f"({chain}).trans {pre}T{i}_{s}"
    out.append(f"""
theorem {pre}M{i} : RangeGood {L} {subs[0][0]} {subs[-1][1]} :=
  {chain}

end Erdos458Work
""")
    return "".join(out)


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("X", type=int)
    ap.add_argument("name")
    ap.add_argument("procs", type=int, nargs="?", default=max(1, os.cpu_count() - 2))
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--shard")
    mode.add_argument("--assemble", action="store_true")
    a = ap.parse_args()
    X, name, procs = a.X, a.name, a.procs
    k, n = map(int, a.shard.split("/")) if a.shard else (0, 1)
    L = 2 * X; B = math.isqrt(L) + 1
    pre = name.lower()
    mods = plan(L, B)
    os.makedirs(f"ErdosLean/{name}", exist_ok=True)
    print(f"{len(mods)} módulos, {sum(len(m) for m in mods)} teoremas", flush=True)
    todo = [(name, L, i, subs) for i, subs in enumerate(mods)
            if not a.assemble and i % n == k and not os.path.exists(f"ErdosLean/{name}/M{i}.lean")]
    with Pool(procs) as pool:
        for k, text in enumerate(pool.imap(gen_module, todo)):
            i = todo[k][2]
            write(f"ErdosLean/{name}/M{i}.lean", text)
            if k % 10 == 0:
                print(f"módulo {i} escrito ({k + 1}/{len(todo)})", flush=True)
    if a.shard:
        return
    # grupos
    groups = [list(range(g, min(g + GROUP_MODS, len(mods)))) for g in range(0, len(mods), GROUP_MODS)]
    for g, ms in enumerate(groups):
        imports = "\n".join(f"import ErdosLean.{name}.M{i}" for i in ms)
        chain = f"{pre}M{ms[0]}"
        for i in ms[1:]:
            chain = f"({chain}).trans {pre}M{i}"
        write(f"ErdosLean/{name}/G{g}.lean", f"""{imports}

namespace Erdos458Work

theorem {pre}G{g} : RangeGood {L} {mods[ms[0]][0][0]} {mods[ms[-1]][-1][1]} :=
  {chain}

end Erdos458Work
""")
    imports = "\n".join(f"import ErdosLean.{name}.G{g}" for g in range(len(groups)))
    chain = f"{pre}G0"
    for g in range(1, len(groups)):
        chain = f"({chain}).trans {pre}G{g}"
    write(f"ErdosLean/{name}.lean", f"""{imports}

/-!
# Erdős 458: verificación incondicional para `p_k ≤ {X}`

Certificado v3 (`ErdosLean/Big.lean`) comprobado con `decide +kernel`, generado por
`python scripts/gen_big.py {X} {name}` (huellas en `scripts/{name}.sha256`).
-/

namespace Erdos458Work

open Erdos458

theorem {pre}_range : RangeGood {L} 2 {B} :=
  {chain}

/-- **Erdős 458 incondicional hasta `{X}`.** -/
theorem erdos_458_{pre} :
    ∀ k : ℕ, k.nth Prime ≤ {X} →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) :=
  erdos_458_upto_of_rangeGood {X} {B} (by norm_num) {pre}_range

end Erdos458Work
""")
    write(f"ErdosLean/{name}H2.lean", f"""import ErdosLean.H2
import ErdosLean.{name}

/-! # H2 para `p_k ≤ {X}` (generado por `scripts/gen_big.py`) -/

namespace Erdos458Work

/-- **H2 incondicional hasta `{X}`.** -/
theorem gapH2_{pre} : ∀ k : ℕ, Nat.nth Nat.Prime k ≤ {X} → GapH2 k :=
  gapH2_upto_of_rangeGood {X} {B} (by norm_num) {pre}_range

end Erdos458Work
""")
    if a.assemble:
        return
    files = sorted(os.listdir(f"ErdosLean/{name}"), key=lambda s: (s[0], int(s[1:-5])))
    with open(f"scripts/{name}.sha256", "w", encoding="utf-8", newline="\n") as f:
        paths = [f"ErdosLean/{name}/{fn}" for fn in files]
        for p in paths + [f"ErdosLean/{name}.lean", f"ErdosLean/{name}H2.lean"]:
            f.write(f"{sha(open(p, encoding='utf-8').read())}  {p}\n")
    print("listo", flush=True)


if __name__ == "__main__":
    main()
