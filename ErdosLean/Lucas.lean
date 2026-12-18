import ErdosLean.Cert
import Mathlib.NumberTheory.LucasPrimality

/-!
# Certificado v2: primalidad por el criterio de Lucas y pistas de factorización

Para llegar más lejos que con división de prueba, el primo `r` que sigue a cada potencia `m` se
certifica con el criterio de Lucas (`lucas_primality` de Mathlib): una lista de entradas
`(n, a, [(q₁,e₁), …])` con `n - 1 = ∏ qᵢ^eᵢ`, `a^(n-1) ≡ 1` y `a^((n-1)/qᵢ) ≢ 1 (mod n)`,
donde cada `qᵢ` es un primo pequeño (división de prueba) o aparece antes en la lista.
Los números compuestos entre `m` y `r` se separan en dos factores coprimos usando el
`mcd` con el primorial de los primos `< 1000`, o una pista de factor dada en los datos.

Los datos (`r`, entradas de Lucas, pistas) los genera un script externo; el kernel sólo los
comprueba, así que un dato erróneo hace fallar la comprobación, nunca da un resultado falso.
-/

namespace Erdos458Work

open Erdos458

/- ### Exponenciación modular -/

/-- `powModAux n fuel b e = b^e % n` si `e < 2^fuel`. -/
def powModAux (n : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1 % n)
    (fun _ ih b e => cond (Nat.beq e 0) (1 % n)
      (ih (b * b % n) (e / 2) * cond (Nat.beq (e % 2) 1) b 1 % n)) fuel

theorem powModAux_succ (n f b e : ℕ) :
    powModAux n (f + 1) b e =
      if e = 0 then 1 % n
      else powModAux n f (b * b % n) (e / 2) * (if e % 2 = 1 then b else 1) % n := by
  show cond (Nat.beq e 0) (1 % n)
    (powModAux n f (b * b % n) (e / 2) * cond (Nat.beq (e % 2) 1) b 1 % n) = _
  rw [beq_eq_decide, beq_eq_decide, Bool.cond_decide, Bool.cond_decide]

theorem powModAux_spec (n : ℕ) : ∀ f b e, e < 2 ^ f → powModAux n f b e = b ^ e % n := by
  intro f
  induction f with
  | zero =>
    intro b e he
    have : e = 0 := by simpa using he
    subst this; rfl
  | succ f ih =>
    intro b e he
    rw [powModAux_succ]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ (by rw [pow_succ] at he; omega), ← Nat.pow_mod, Nat.mod_mul_mod]
      congr 1
      have : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [this, pow_succ, pow_mul, sq]
    · rw [ih _ _ (by rw [pow_succ] at he; omega), ← Nat.pow_mod, Nat.mod_mul_mod]
      congr 1
      have : e = 2 * (e / 2) := by omega
      conv_rhs => rw [this, pow_mul, sq]
      simp

/-- `b^e % n` para `e < 2^64`. -/
def powMod (n b e : ℕ) : ℕ := powModAux n 64 b e

theorem powMod_spec {n b e : ℕ} (he : e < 2 ^ 64) : powMod n b e = b ^ e % n :=
  powModAux_spec n 64 b e he

/- ### Entradas de Lucas -/

/-- Pertenencia rápida a una lista de naturales. -/
def elemB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || elemB x ys

theorem mem_of_elemB {x : ℕ} : ∀ {l : List ℕ}, elemB x l = true → x ∈ l
  | [], h => by simp [elemB] at h
  | y :: ys, h => by
    simp only [elemB, Bool.or_eq_true, beq_eq_decide, decide_eq_true_eq] at h
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (mem_of_elemB h)

/-- Primalidad de `q`: o está en la lista de primos ya verificados, o es `< 1000` y la división
de prueba lo confirma. -/
def primeB (ver : List ℕ) (q : ℕ) : Bool :=
  elemB q ver || (Nat.ble 2 q && Nat.blt q 1000 && Nat.beq (minDiv q) 0)

theorem prime_of_primeB {ver : List ℕ} (hver : ∀ v ∈ ver, v.Prime) {q : ℕ}
    (h : primeB ver q = true) : q.Prime := by
  simp only [primeB, Bool.or_eq_true, Bool.and_eq_true, ble_eq_decide, blt_eq_decide,
    beq_eq_decide, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, _⟩, h3⟩
  · exact hver q (mem_of_elemB h)
  · exact prime_of_minDiv h1 h3

/-- Producto `∏ qᵢ^eᵢ`. -/
def factProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: fs => q ^ e * factProd fs

/-- Comprueba todos los factores: primos y `a^((n-1)/q) % n ≠ 1`. -/
def factorsOK (ver : List ℕ) (n a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: fs => primeB ver q && !(Nat.beq (powMod n a ((n - 1) / q)) 1) &&
      factorsOK ver n a fs

theorem factorsOK_spec {ver : List ℕ} (hver : ∀ v ∈ ver, v.Prime) {n a : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, factorsOK ver n a fs = true →
      ∀ q : ℕ, q.Prime → q ∣ factProd fs → q.Prime ∧ powMod n a ((n - 1) / q) ≠ 1
  | [], _, q, hq, hdvd => by
    simp only [factProd, Nat.dvd_one] at hdvd
    exact absurd hdvd hq.one_lt.ne'
  | (q', e) :: fs, h, q, hq, hdvd => by
    simp only [factorsOK, Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide,
      decide_eq_false_iff_not] at h
    obtain ⟨⟨hq', hpow⟩, hrest⟩ := h
    simp only [factProd] at hdvd
    rcases (Nat.Prime.dvd_mul hq).mp hdvd with h1 | h1
    · have hq'p := prime_of_primeB hver hq'
      have := (Nat.prime_dvd_prime_iff_eq hq hq'p).mp (hq.dvd_of_dvd_pow h1)
      subst this
      exact ⟨hq, hpow⟩
    · exact factorsOK_spec hver hrest q hq h1

/-- Una entrada de Lucas `(n, a, fs)`. -/
def lucasOK (ver : List ℕ) (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 n && Nat.blt n (2 ^ 63) && Nat.beq (factProd fs) (n - 1) &&
    Nat.beq (powMod n a (n - 1)) 1 && factorsOK ver n a fs

theorem prime_of_lucasOK {ver : List ℕ} (hver : ∀ v ∈ ver, v.Prime) {n a : ℕ}
    {fs : List (ℕ × ℕ)} (h : lucasOK ver n a fs = true) : n.Prime := by
  simp only [lucasOK, Bool.and_eq_true, ble_eq_decide, blt_eq_decide, beq_eq_decide,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn2, hn63⟩, hprod⟩, hpow⟩, hfs⟩ := h
  have hn1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have hlt : n - 1 < 2 ^ 64 := by
    have : (2 : ℕ) ^ 63 < 2 ^ 64 := by norm_num
    omega
  refine lucas_primality n (a : ZMod n) ?_ ?_
  · rw [powMod_spec hlt] at hpow
    have : ((a ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [hpow, hn1])
    simpa using this
  · intro q hq hdvd hcon
    rw [← hprod] at hdvd
    obtain ⟨_, hne⟩ := factorsOK_spec hver hfs q hq hdvd
    apply hne
    rw [powMod_spec (lt_of_le_of_lt (Nat.div_le_self _ _) hlt)]
    have : ((a ^ ((n - 1) / q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using hcon
    rw [ZMod.natCast_eq_natCast_iff', hn1] at this
    exact this

/-- Lista de entradas, cada una puede usar los primos de las anteriores. -/
def entriesOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | (n, a, fs) :: es, ver => lucasOK ver n a fs && entriesOK es (n :: ver)

theorem entriesOK_spec : ∀ {es : List (ℕ × ℕ × List (ℕ × ℕ))} {ver : List ℕ},
    entriesOK es ver = true → (∀ v ∈ ver, v.Prime) →
      ∀ e ∈ es, e.1.Prime
  | [], _, _, _, e, he => by simp at he
  | (n, a, fs) :: es, ver, h, hver, e, he => by
    simp only [entriesOK, Bool.and_eq_true] at h
    have hn := prime_of_lucasOK hver h.1
    have hver' : ∀ v ∈ n :: ver, v.Prime := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hn
      · exact hver v hv
    rcases List.mem_cons.mp he with rfl | he
    · exact hn
    · exact entriesOK_spec h.2 hver' e he

/-- `r` es primo según las entradas (o es pequeño). -/
def rPrimeB (r : ℕ) (es : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  (entriesOK es [] && elemB r (es.map (·.1))) || (Nat.ble 2 r && Nat.blt r 1000000 &&
    Nat.beq (minDiv r) 0)

theorem prime_of_rPrimeB {r : ℕ} {es : List (ℕ × ℕ × List (ℕ × ℕ))}
    (h : rPrimeB r es = true) : r.Prime := by
  simp only [rPrimeB, Bool.or_eq_true, Bool.and_eq_true, ble_eq_decide, blt_eq_decide,
    beq_eq_decide, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨⟨h1, _⟩, h3⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (mem_of_elemB h2)
    exact entriesOK_spec h1 (by simp) e he
  · exact prime_of_minDiv h1 h3

/- ### Compuestos entre `m` y `r` -/

/-- Primorial de los primos `< 1000` (sólo se usa para generar factores; no hace falta saber
nada de él). -/
def smallPrimorial : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910

/-- Parte de `c` coprima con `d`: `c / mcd(c, d^64)`. -/
def cut (c d : ℕ) : ℕ := c / Nat.gcd c (d ^ 64)

/-- Separación automática: quitando el factor `2`, o los primos `< 1000`. -/
def autoSplit (c : ℕ) : Bool :=
  splitOK c (cut c 2) || splitOK c (cut c (Nat.gcd c smallPrimorial))

theorem not_isPrimePow_of_autoSplit {c : ℕ} (h : autoSplit c = true) : ¬ IsPrimePow c := by
  simp only [autoSplit, Bool.or_eq_true] at h
  rcases h with h | h <;> exact not_isPrimePow_of_splitOK h

/-- Escaneo con pistas: recorre `c ∈ [c₀, r)`; cada `c` debe ser `pm` o separarse en dos
factores coprimos, primero con el primorial y si no con la siguiente pista. -/
def scanHint (pm r : ℕ) (fuel : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ _ => false)
    (fun _ ih c hs => cond (Nat.ble r c) (Nat.beq c r) (cond (Nat.beq c pm) (ih (c + 1) hs)
      (cond (autoSplit c) (ih (c + 1) hs)
        (match hs with
          | [] => false
          | h :: hs' => splitOK c (cut c h) && ih (c + 1) hs')))) fuel

theorem scanHint_succ (pm r f c : ℕ) (hs : List ℕ) :
    scanHint pm r (f + 1) c hs =
      if r ≤ c then decide (c = r) else if c = pm then scanHint pm r f (c + 1) hs
      else if autoSplit c = true then scanHint pm r f (c + 1) hs
      else match hs with
        | [] => false
        | h :: hs' => splitOK c (cut c h) && scanHint pm r f (c + 1) hs' := by
  show cond (Nat.ble r c) (Nat.beq c r) (cond (Nat.beq c pm) (scanHint pm r f (c + 1) hs)
      (cond (autoSplit c) (scanHint pm r f (c + 1) hs)
        (match hs with
          | [] => false
          | h :: hs' => splitOK c (cut c h) && scanHint pm r f (c + 1) hs'))) = _
  rw [ble_eq_decide, beq_eq_decide, beq_eq_decide, Bool.cond_decide, Bool.cond_decide]
  by_cases h : autoSplit c = true <;> simp [h]

theorem scanHint_sound {pm r : ℕ} : ∀ {f c : ℕ} {hs : List ℕ}, scanHint pm r f c hs = true →
    c ≤ r ∧ ∀ x, c ≤ x → x < r → IsPrimePow x → x = pm := by
  intro f
  induction f with
  | zero => intro c hs h; simp [scanHint] at h
  | succ f ih =>
    intro c hs h
    rw [scanHint_succ] at h
    by_cases hrc : r ≤ c
    · simp only [hrc, ↓reduceIte, decide_eq_true_eq] at h
      exact ⟨by omega, fun x h1 h2 _ => by omega⟩
    simp only [hrc, ↓reduceIte] at h
    by_cases hpm : c = pm
    · simp only [eq_true hpm, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, fun x hx1 hx2 hpp => ?_⟩
      rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
      · exact hpm
      · exact h2 x hlt hx2 hpp
    simp only [hpm, ↓reduceIte] at h
    by_cases hsp : autoSplit c = true
    · simp only [hsp, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, fun x hx1 hx2 hpp => ?_⟩
      rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
      · exact absurd hpp (not_isPrimePow_of_autoSplit hsp)
      · exact h2 x hlt hx2 hpp
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
      match hs, h with
      | [], h => simp at h
      | hh :: hs', h =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := ih h.2
        refine ⟨by omega, fun x hx1 hx2 hpp => ?_⟩
        rcases Nat.eq_or_lt_of_le hx1 with rfl | hlt
        · exact absurd hpp (not_isPrimePow_of_splitOK h.1)
        · exact h2 x hlt hx2 hpp

/- ### Registro por potencia y recorrido de las bases -/

/-- Datos para una potencia `m`: el primo siguiente `r`, sus entradas de Lucas y las pistas. -/
abbrev PowRec := ℕ × List (ℕ × ℕ × List (ℕ × ℕ)) × List ℕ

/-- La propiedad que necesita el argumento del hueco. -/
def GoodPow (m : ℕ) : Prop :=
  ∃ r, m < r ∧ r.Prime ∧ ∀ x, m < x → x < r → IsPrimePow x → x = partner m

def recOK (m : ℕ) (rc : PowRec) : Bool :=
  Nat.blt m rc.1 && rPrimeB rc.1 rc.2.1 && scanHint (partner m) rc.1 gapFuel (m + 1) rc.2.2

theorem goodPow_of_recOK {m : ℕ} {rc : PowRec} (h : recOK m rc = true) : GoodPow m := by
  simp only [recOK, Bool.and_eq_true, blt_eq_decide, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨_, h4⟩ := scanHint_sound h3
  exact ⟨rc.1, h1, prime_of_rPrimeB h2, fun x hx1 hx2 hpp => h4 x hx1 hx2 hpp⟩

/-- Recorre `m, m·n, …` (`≤ L`) consumiendo un registro por potencia. Devuelve los registros
restantes, o `none` si algo falla. -/
def powsData (n L : ℕ) (fuel : ℕ) : ℕ → List PowRec → Option (List PowRec) :=
  Nat.rec (motive := fun _ => ℕ → List PowRec → Option (List PowRec)) (fun _ _ => none)
    (fun _ ih m d => cond (Nat.blt L m) (some d)
      (match d with
        | [] => none
        | rc :: rest => cond (recOK m rc) (ih (m * n) rest) none)) fuel

theorem powsData_succ (n L f m : ℕ) (d : List PowRec) :
    powsData n L (f + 1) m d = if L < m then some d else
      match d with
        | [] => none
        | rc :: rest => if recOK m rc = true then powsData n L f (m * n) rest else none := by
  show cond (Nat.blt L m) (some d)
      (match d with
        | [] => none
        | rc :: rest => cond (recOK m rc) (powsData n L f (m * n) rest) none) = _
  rw [blt_eq_decide, Bool.cond_decide]
  rcases d with _ | ⟨rc, rest⟩
  · rfl
  · by_cases h : recOK m rc = true <;> simp [h]

theorem powsData_sound {n L : ℕ} (hn : 1 ≤ n) : ∀ {f j0 : ℕ} {d d' : List PowRec},
    powsData n L f (n ^ j0) d = some d' → ∀ j, j0 ≤ j → n ^ j ≤ L → GoodPow (n ^ j) := by
  intro f
  induction f with
  | zero => intro j0 d d' h; simp [powsData] at h
  | succ f ih =>
    intro j0 d d' h j hj hjL
    rw [powsData_succ] at h
    by_cases hL : L < n ^ j0
    · have := Nat.pow_le_pow_right hn hj
      omega
    simp only [hL, ↓reduceIte] at h
    match d, h with
    | [], h => simp at h
    | rc :: rest, h =>
      simp only at h
      by_cases hr : recOK (n ^ j0) rc = true
      · simp only [hr, ↓reduceIte] at h
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact goodPow_of_recOK hr
        · rw [← pow_succ] at h
          exact ih h j hlt hjL
      · simp [hr] at h

/-- Se salta la base `n` si es visiblemente compuesta: su `mcd` con el primorial es un divisor
propio, o (si `n` es producto de primos pequeños distintos) la división de prueba lo muestra. -/
def skipB (n : ℕ) : Bool :=
  Nat.blt 1 (Nat.gcd n smallPrimorial) &&
    (Nat.blt (Nat.gcd n smallPrimorial) n || Nat.ble 2 (minDiv n))

theorem not_prime_of_skipB {n : ℕ} (h : skipB n = true) : ¬ n.Prime := by
  simp only [skipB, Bool.and_eq_true, Bool.or_eq_true, blt_eq_decide, ble_eq_decide,
    decide_eq_true_eq] at h
  obtain ⟨h1, h2 | h2⟩ := h
  · intro hn
    rcases (Nat.dvd_prime hn).mp (Nat.gcd_dvd_left n smallPrimorial) with h3 | h3 <;> omega
  · exact not_prime_of_minDiv h2

/-- Recorre las bases `n ∈ [lo, hi)` consumiendo los registros en orden. -/
def rangeData (L hi : ℕ) (fuel : ℕ) : ℕ → List PowRec → Bool :=
  Nat.rec (motive := fun _ => ℕ → List PowRec → Bool) (fun _ _ => false)
    (fun _ ih n d => cond (Nat.ble hi n) true (cond (skipB n) (ih (n + 1) d)
      (match powsData n L 64 (n * n) d with
        | none => false
        | some d' => ih (n + 1) d'))) fuel

theorem rangeData_succ (L hi f n : ℕ) (d : List PowRec) :
    rangeData L hi (f + 1) n d = if hi ≤ n then true else if skipB n = true then
      rangeData L hi f (n + 1) d else
      match powsData n L 64 (n * n) d with
        | none => false
        | some d' => rangeData L hi f (n + 1) d' := by
  show cond (Nat.ble hi n) true (cond (skipB n) (rangeData L hi f (n + 1) d)
      (match powsData n L 64 (n * n) d with
        | none => false
        | some d' => rangeData L hi f (n + 1) d')) = _
  rw [ble_eq_decide, Bool.cond_decide]
  by_cases h : skipB n = true <;> simp [h]

theorem rangeData_sound {L hi : ℕ} : ∀ {f lo : ℕ} {d : List PowRec},
    rangeData L hi f lo d = true →
      ∀ q, lo ≤ q → q < hi → q.Prime → ∀ j, 2 ≤ j → q ^ j ≤ L → GoodPow (q ^ j) := by
  intro f
  induction f with
  | zero => intro lo d h; simp [rangeData] at h
  | succ f ih =>
    intro lo d h q hq1 hq2 hq j hj hjL
    rw [rangeData_succ] at h
    by_cases hhi : hi ≤ lo
    · omega
    simp only [hhi, ↓reduceIte] at h
    by_cases hs : skipB lo = true
    · simp only [hs, ↓reduceIte] at h
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
      · exact absurd hq (not_prime_of_skipB hs)
      · exact ih h q hlt hq2 hq j hj hjL
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
      generalize hp : powsData lo L 64 (lo * lo) d = res at h
      match res, h with
      | none, h => simp at h
      | some d', h =>
        simp only at h
        rcases Nat.eq_or_lt_of_le hq1 with rfl | hlt
        · rw [← pow_two] at hp
          exact powsData_sound hq.one_lt.le hp j hj hjL
        · exact ih h q hlt hq2 hq j hj hjL

/- ### Del certificado v2 a la cota del factor de hueco -/

/-- Si todas las potencias de primo `q^j ≤ L` (`j ≥ 2`) cumplen `GoodPow` y `2p ≤ L`, entonces
`gapFactor p (p' - 1) < p` para el hueco `(p, p')`. -/
theorem gapFactor_lt_of_goodPow {p p' L : ℕ} (hp : p.Prime) (h2p : p' ≤ 2 * p)
    (hno : ∀ c < p', p < c → ¬ c.Prime) (hL : 2 * p ≤ L)
    (hc : ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ L → GoodPow (q ^ j)) :
    gapFactor p (p' - 1) < p := by
  have hp2 := hp.two_le
  set S := (Finset.Ioc p (p' - 1)).filter IsPrimePow with hS
  have hgap : gapFactor p (p' - 1) = ∏ m ∈ S, m.minFac := rfl
  have hmem : ∀ x ∈ S, x ∈ Finset.Ioc p (p' - 1) ∧ IsPrimePow x := fun x hx =>
    Finset.mem_filter.mp hx
  rw [hgap]
  rcases S.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.prod_empty]; omega
  set m := S.min' hne with hm
  have hmS : m ∈ S := S.min'_mem hne
  have hmin : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨hmI, hmp⟩ := hmem m hmS
  obtain ⟨q, j, hq, hj, hqm, hmf⟩ := primePow_of_mem_gap hno hmI hmp
  have hmI' := Finset.mem_Ioc.mp hmI
  obtain ⟨r, hmr, hrp, hx⟩ := hc q j hq hj (by rw [hqm]; omega)
  rw [hqm] at hmr hx
  have hp'r : p' ≤ r := by
    by_contra hcon
    exact hno r (by omega) (by omega) hrp
  have hsub : ∀ x ∈ S, x = m ∨ x = partner m := by
    intro x hxS
    obtain ⟨hxI, hxp⟩ := hmem x hxS
    have hxI' := Finset.mem_Ioc.mp hxI
    rcases Nat.eq_or_lt_of_le (hmin x hxS) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hx x h (by omega) hxp)
  -- cota para un único elemento: `q² ≤ m < 2p`, luego `q < p`
  have hq_lt : m.minFac < p := by
    rw [hmf]
    have hq2 : q ^ 2 ≤ q ^ j := Nat.pow_le_pow_right hq.pos hj
    by_contra hcon
    push Not at hcon
    have : p * p ≤ q * q := Nat.mul_le_mul hcon hcon
    have hsq : q ^ 2 = q * q := by ring
    have hm2 : q ^ j < 2 * p := by rw [hqm]; omega
    nlinarith
  by_cases hpm : partner m = 0
  · have hsub1 : S ⊆ {m} := by
      intro x hxS
      rcases hsub x hxS with h | h
      · simp [h]
      · have := (Finset.mem_Ioc.mp (hmem x hxS).1).1
        omega
    calc ∏ x ∈ S, x.minFac ≤ ∏ x ∈ ({m} : Finset ℕ), x.minFac :=
          Finset.prod_le_prod_of_subset_of_one_le hsub1 (fun i _ _ => Nat.minFac_pos i)
      _ = m.minFac := Finset.prod_singleton _ _
      _ < p := hq_lt
  · obtain ⟨hlt, w, hw, hwm, hprod⟩ := partner_spec m hpm
    have hsub2 : S ⊆ {m, partner m} := by
      intro x hxS
      rcases hsub x hxS with h | h <;> simp [h]
    have hwp : w ≤ p := by
      by_contra hcon
      exact hno w (by omega) (by omega) hw
    calc ∏ x ∈ S, x.minFac ≤ ∏ x ∈ ({m, partner m} : Finset ℕ), x.minFac :=
          Finset.prod_le_prod_of_subset_of_one_le hsub2 (fun i _ _ => Nat.minFac_pos i)
      _ = m.minFac * (partner m).minFac := Finset.prod_pair (by omega)
      _ < p := by omega

/-- Versión con la cota `X`: si el certificado vale para `L = 2X`, la desigualdad de Erdős 458 se
cumple para todo `k` con `p_k ≤ X`. -/
theorem erdos_458_upto_of_goodPow (X : ℕ)
    (hc : ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ 2 * X → GoodPow (q ^ j)) :
    ∀ k : ℕ, k.nth Prime ≤ X →
      lcm_upto ((k + 1).nth Prime - 1) < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k hk
  rw [erdos_458_iff]
  rw [nth_Prime_eq] at hk ⊢
  have hlt := nth_prime_lt_succ k
  have hno : ∀ c < Nat.nth Nat.Prime (k + 1), Nat.nth Nat.Prime k < c → ¬ c.Prime :=
    fun c hc1 hc2 hcp => by
      have := Nat.le_nth_of_lt_nth_succ (k := k) hc1 hcp
      omega
  exact gapFactor_lt_of_goodPow (Nat.prime_nth_prime k) (nth_prime_succ_le_two_mul k) hno
    (by omega) hc

/-- Reúne trozos del certificado v2. -/
theorem goodPow_all_of_range {L B : ℕ} (hB : L < B * B)
    (h : ∀ q, 2 ≤ q → q < B → q.Prime → ∀ j, 2 ≤ j → q ^ j ≤ L → GoodPow (q ^ j)) :
    ∀ q j, q.Prime → 2 ≤ j → q ^ j ≤ L → GoodPow (q ^ j) := by
  intro q j hq hj hjL
  refine h q hq.two_le ?_ hq j hj hjL
  by_contra hcon
  push Not at hcon
  have h1 : q * q ≤ q ^ j := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hq.pos hj
  have := Nat.mul_le_mul hcon hcon
  omega

end Erdos458Work
