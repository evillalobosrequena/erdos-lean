#!/usr/bin/env python3
"""Genera los datos del certificado v2 (ErdosLean/Lucas.lean) para Erdős 458.

Uso: python scripts/gen_cert.py X NCHUNKS NOMBRE
Escribe ErdosLean/<NOMBRE>/Chunk*.lean y ErdosLean/<NOMBRE>.lean, que demuestran
`∀ k, p_k ≤ X → desigualdad de erdos_458` con `decide +kernel`.

El script replica exactamente lo que hace el kernel (`rangeData`); un dato incorrecto sólo
haría fallar la comprobación en Lean, nunca daría un teorema falso.
"""
import math, random, sys, os

def sieve(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s

SMALL = [p for p in range(2, 1000) if all(p % d for d in range(2, math.isqrt(p) + 1))]
P = 1
for p in SMALL: P *= p

def is_prime(n):
    if n < 2: return False
    for p in SMALL[:20]:
        if n % p == 0: return n == p
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def rho(n):
    if n % 2 == 0: return 2
    while True:
        c = random.randrange(1, n); f = lambda x: (x * x + c) % n
        x = y = random.randrange(2, n); d = 1
        while d == 1:
            x = f(x); y = f(f(y)); d = math.gcd(abs(x - y), n)
        if d != n: return d

def factor(n, out=None):
    if out is None: out = {}
    if n == 1: return out
    for p in SMALL:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1: continue
        if is_prime(m): out[m] = out.get(m, 0) + 1; continue
        d = rho(m); stack += [d, m // d]
    return out

def min_div(c):  # replica de minDiv (para q < 1000 basta)
    if c % 2 == 0: return 0 if c == 2 else 2
    d = 3
    while d * d <= c:
        if c % d == 0: return d
        d += 2
    return 0

def lucas_entries(r, done, out):
    """Añade a `out` las entradas de Lucas necesarias para `r` (dependencias primero)."""
    if r in done: return
    fs = factor(r - 1)
    for q in sorted(fs):
        if q >= 1000: lucas_entries(q, done, out)
    for a in range(2, r):
        if pow(a, r - 1, r) == 1 and all(pow(a, (r - 1) // q, r) != 1 for q in fs):
            break
    out.append((r, a, sorted(fs.items())))
    done.add(r)

def split_ok(c, B):
    return B != 0 and c % B == 0 and B >= 2 and c // B >= 2 and math.gcd(c // B, B) == 1

def cut(c, d):
    return c // math.gcd(c, d ** 64)

PARTNER = {8: 9, 25: 27, 121: 125, 2187: 2197, 32761: 32768}

def record(m):
    pm = PARTNER.get(m, 0)
    r = m + 1
    while not is_prime(r): r += 1
    hints = []
    for c in range(m + 1, r):
        if c == pm: continue
        if split_ok(c, cut(c, 2)) or split_ok(c, cut(c, math.gcd(c, P))): continue
        p = min(factor(c))
        if not split_ok(c, cut(c, p)):
            raise SystemExit(f"¡{c} es potencia de primo entre {m} y {r}!")
        hints.append(p)
    es = []
    if r >= 1000000: lucas_entries(r, set(), es)
    return (r, es, hints)

def skip(n):
    g = math.gcd(n, P)
    return 1 < g and (g < n or min_div(n) >= 2)

def lean_rec(rc):
    r, es, hints = rc
    ess = ", ".join(f"({n}, {a}, [{', '.join(f'({q}, {e})' for q, e in fs)}])" for n, a, fs in es)
    return f"({r}, [{ess}], [{', '.join(map(str, hints))}])"

def main():
    X = int(sys.argv[1]); n = int(sys.argv[2]); name = sys.argv[3]
    L = 2 * X; B = math.isqrt(L) + 1
    # cortes con trabajo parecido (∝ número de bases)
    bounds = [2] + [2 + (B - 2) * i // n for i in range(1, n)] + [B]
    os.makedirs(f"ErdosLean/{name}", exist_ok=True)
    total = 0
    for i in range(n):
        lo, hi = bounds[i], bounds[i + 1]
        recs = []
        for q in range(lo, hi):
            if skip(q): continue
            m = q * q
            while m <= L:
                recs.append(record(m)); m *= q
        total += len(recs)
        body = ",\n  ".join(lean_rec(rc) for rc in recs)
        with open(f"ErdosLean/{name}/Chunk{i}.lean", "w", encoding="utf-8", newline="\n") as f:
            f.write(f"""import ErdosLean.Lucas

/-! Trozo {i} del certificado v2 para `L = {L}`: bases `q ∈ [{lo}, {hi})`
({len(recs)} potencias). Generado por `scripts/gen_cert.py`. -/

namespace Erdos458Work

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Datos del trozo {i}. -/
def {name.lower()}Data{i} : List PowRec := [
  {body}]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem {name.lower()}_chunk{i} : rangeData {L} {hi} {hi - lo + 1} {lo} {name.lower()}Data{i} = true := by
  decide +kernel

end Erdos458Work
""")
        print(f"chunk {i}: [{lo},{hi}) {len(recs)} registros", flush=True)
    imports = "\n".join(f"import ErdosLean.{name}.Chunk{i}" for i in range(n))
    cases = " ∨ ".join(f"({bounds[i]} ≤ q ∧ q < {bounds[i+1]})" for i in range(n))
    pats = " | ".join("h" for _ in range(n))
    bullets = "\n".join(f"    · exact rangeData_sound {name.lower()}_chunk{i} q h.1 h.2 hq j hj hjL"
                        for i in range(n))
    with open(f"ErdosLean/{name}.lean", "w", encoding="utf-8", newline="\n") as f:
        f.write(f"""{imports}

/-!
# Erdős 458: verificación incondicional para `p_k ≤ {X}`

Certificado v2 (Lucas + pistas), comprobado con `decide +kernel` en {n} módulos.
Generado por `scripts/gen_cert.py {X} {n} {name}`.
-/

namespace Erdos458Work

open Erdos458

theorem goodPow_le_{name.lower()} :
    ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ {L} → GoodPow (q ^ j) :=
  goodPow_all_of_range (B := {B}) (by norm_num) fun q h2 hB hq j hj hjL => by
    rcases (show {cases} by omega) with {pats}
{bullets}

/-- **Erdős 458 incondicional hasta `{X}`.** -/
theorem erdos_458_{name.lower()} :
    ∀ k : ℕ, k.nth Prime ≤ {X} →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) :=
  erdos_458_upto_of_goodPow {X} (by norm_num; exact goodPow_le_{name.lower()})

end Erdos458Work
""")
    print("total", total)

if __name__ == "__main__":
    main()
