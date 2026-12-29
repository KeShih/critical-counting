import CritFPTAS.KLADefs
import CritFPTAS.LinOracleTRep
import CritFPTAS.SpecV3Endpoint

/-!
# LO-PERC (computable layer, Step 4): the computable linear oracle `lmoPerc` (pure definitions)

Obligation `loperc`; design log `formalization/reports/LOPERC-design.md`.  Specification:
`reports/simplify/COMPUTABLE-SIMPLIFIED.md` §1.2 ("LMO-PERC (learner.md §5.2–5.4, with S1 of
linoracle.md)") and §3 Step 4; sources `reports/simplify/computable/learner.md` §5.2–§5.4
(Lemmas 3–10) and `linoracle.md` §3 (S1), with the reviews `learner.check.md`, `linoracle.check.md`.

**This file contains definitions only (no theorem, no `sorry`).**  Every definition used by the
procedure is computable (guard G1) and uses no `Classical`.  The real-valued predicates of the
analysis (`RegFeas`, …) are `Prop`s or `noncomputable` real data and are not used by the procedure.

## The procedure (`lmoPerc V o t η₀`)

1. **Preparation.** `o' := LOT.ObjMerge.merge o` (distinct keys; "Merge inside the oracle",
   learner review P1).  Entries of time `≥ t` are kept: their cores vanish at every layer `< t`
   (uniform indexing of `GramSDP.SDPFeasible`, letters = all entries), so they only add harmless
   variables (judgment call J2 of the report).
2. **Endpoint scale** `cO o' = ⌈max(1, ‖f‖₂⁺, ‖e‖₂⁺)⌉` with upper square-root brackets `sqrtHi`.
3. **The noise-relaxed program `SDP_ε`** on `Pt o' t = Fin t → Matrix (Fin N) (Fin N) ℚ`,
   `N = m·r` (`m` entries, width `r`; coordinate `a ↔ (a.divNat, a.modNat)` = (entry, row)):
   `G_0 = f fᵀ`, `G_{j+1} = V_j H_j V_jᵀ` (`gq`), `S_{j,i} = G_j + εI − H_j[i,i]` (`smat`),
   value `eᵀ G_t e` (`valq`).
4. **Separation** (`sepQ`): exact `ldlQ` of the symmetrized constraint matrices; the cut is the sum
   of the gradients of all violated constraints (judgment call J3: a sum of valid cuts is valid).
5. **Relaxation method** (`relaxQ`, learner.md Lemma 7) from the strict point `H^s = (ε/2)I`
   (`hsPt`), step `x ← Rnd(x + (ρ/s) a)`, `s` a relative lower bracket of `‖a‖` (`sqrtLoRel`),
   `Rnd` = `KLA.shrinkRound 0 Ng` entrywise; `K + 1` separation calls.
6. **Value search** by the invariant bisection `bisect` (old project) on `θ' = k·δb`, `k ∈ [0, Hb]`.
7. **Mix** with the strict point (slack), **extract** (learner.md Lemma 9: exact `ldlQ`, `sqrtLoRel`
   pivot brackets, `F_j = diag(s) Lᵀ`, noise-augmented aggregates `Ẑ_j`, `M = Y Ĝ⁻¹ Ẑᵀ` with
   `Ĝ⁻¹ = invQ`), on the width `W = (t+1)(N + r + 1)` (block `j` holds the images of layer `j−1`,
   the noise of layer `j`, and in block `0` the start vector `u`).
8. **Certificates** (learner.md Lemma 10): `KLA.contrCertOfLDL`; an entry whose matrix fails the
   certificate is replaced by the certified `0` (`contrCert_zero`), so the output is admissible for
   every input.  Readout `v = w / sqrtHi(‖w‖², τa)`.

The parameters (`mkPrm`) are those of learner.md §5.3 with the review's corrections, adapted to
rational arithmetic (report §2.3: `ε = σ²` with rational `σ`, `e ≤ 3`, upper ends `t+1`, `r+1`,
`m+1`).

**v1 (statement review P1, 2026-12-23).** The accuracy is sanitized: `η := 1/⌈η₀⁻¹⌉₊` in place of
`min(η₀, 1)`.  Then `0 < η ≤ min(η₀, 1)` for `η₀ > 0` (so the accuracy analysis is unchanged), and
every parameter and every output has bit size polynomial in `⌈η₀⁻¹⌉₊` alone (the v0 `min(η₀, 1)`
carried the bits of `η₀` into the output, which made the size clause of `LinOracleSpecCCP` false).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc

open Matrix
open CritFPTAS.KLA
open CriticalCounting.Walks.HardCore.Arith (bisect)

section Defs

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Small rational helpers -/

/-- `max` by one comparison (the mirror's evaluation order). -/
def maxQ (a b : ℚ) : ℚ := if a < b then b else a

/-- `min` by one comparison. -/
def minQ (a b : ℚ) : ℚ := if a < b then a else b

/-- Symmetrization `(S + Sᵀ)/2` (same quadratic form; `ldlQ` needs symmetric input). -/
def symQ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun a b => (S a b + S b a) / 2

/-- The outer product `y yᵀ`. -/
def outerQ {n : ℕ} (y : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := fun a b => y a * y b

/-- The negative direction of an `ldlQ` result (`0` on success). -/
def negVec {n : ℕ} : LDLRes n → Fin n → ℚ
  | .psd _ _ => fun _ => 0
  | .neg x => x

/-- The violation indicator of an `ldlQ` result (`1` iff a negative direction was found). -/
def negInd {n : ℕ} : LDLRes n → ℚ
  | .psd _ _ => 0
  | .neg _ => 1

/-! ## 2. The noise-relaxed layered Gram program on rational data -/

/-- `N = m·r`: Gram-program coordinates per layer, `a ↔ (entry a.divNat, row a.modNat)`. -/
abbrev nH (o : ObjRepT V d) : ℕ := o.ent.length * o.r

/-- **The stacked cores** `V_j = [C_{j,1} ⋯ C_{j,m}]` (learner.md Lemma 3), `V_j[p, (i,q)] =
C_{j,i}[p,q]`, with the uniform letter indexing of `GramSDP` (cores of other layers are `0`). -/
def vmat (o : ObjRepT V d) (j : ℕ) : Matrix (Fin o.r) (Fin (nH o)) ℚ :=
  fun p a => coreQ o j a.divNat p a.modNat

/-- A point of the program: one `N × N` matrix `H_j` per layer `j < t`. -/
abbrev Pt (o : ObjRepT V d) (t : ℕ) : Type := Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ

/-- `V_j H V_jᵀ`, evaluated as `Σ_a V[p,a] (Σ_b H[a,b] V[p',b])`. -/
def congrV (o : ObjRepT V d) (j : ℕ) (H : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) :
    Matrix (Fin o.r) (Fin o.r) ℚ :=
  fun p p' => ∑ a, vmat o j p a * ∑ b, H a b * vmat o j p' b

/-- **`G_j(H)`** (learner.md §5.2): `G_0 = f fᵀ`, `G_{j+1} = V_j H_j V_jᵀ`. -/
def gq (o : ObjRepT V d) (t : ℕ) (H : Pt o t) : ℕ → Matrix (Fin o.r) (Fin o.r) ℚ
  | 0 => fun p p' => o.f p * o.f p'
  | j + 1 => if h : j < t then congrV o j (H ⟨j, h⟩) else 0

/-- The diagonal block `H[i,i]` (rows and columns of entry `i`). -/
def blk (o : ObjRepT V d) (H : Matrix (Fin (nH o)) (Fin (nH o)) ℚ) (i : Fin o.ent.length) :
    Matrix (Fin o.r) (Fin o.r) ℚ :=
  fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))

/-- **`S_{j,i}(H) = G_j(H) + εI − H_j[i,i]`** (learner.md §5.2). -/
def smat (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (H : Pt o t) (j : Fin t) (i : Fin o.ent.length) :
    Matrix (Fin o.r) (Fin o.r) ℚ :=
  fun q q' => gq o t H j q q' + (if (q : ℕ) = q' then ε else 0) - blk o (H j) i q q'

/-- **The value `eᵀ G_t(H) e`**. -/
def valq (o : ObjRepT V d) (t : ℕ) (H : Pt o t) : ℚ :=
  ∑ p, o.e p * ∑ p', gq o t H t p p' * o.e p'

/-- `V_jᵀ y`. -/
def vtq (o : ObjRepT V d) (j : ℕ) (y : Fin o.r → ℚ) : Fin (nH o) → ℚ :=
  fun a => ∑ p, vmat o j p a * y p

/-- The rank-one block `(e_i ⊗ y)(e_i ⊗ y)ᵀ`. -/
def blkOuter (o : ObjRepT V d) (i : Fin o.ent.length) (y : Fin o.r → ℚ) :
    Matrix (Fin (nH o)) (Fin (nH o)) ℚ :=
  fun a b => if a.divNat = i ∧ b.divNat = i then y a.modNat * y b.modNat else 0

/-- **The strict point `H^s = (ε/2) I`** (learner.md Lemma 6). -/
def hsPt (o : ObjRepT V d) (t : ℕ) (ε : ℚ) : Pt o t :=
  fun _ a b => if (a : ℕ) = b then ε / 2 else 0

/-! ## 3. Separation (learner.md Lemma 8, by exact `ldlQ`) -/

/-- `ldlQ` on `sym(H_j)` (the constraint `H_j ⪰ 0`). -/
def resP (o : ObjRepT V d) (t : ℕ) (H : Pt o t) (j : Fin t) : LDLRes (nH o) :=
  ldlQ (nH o) (symQ (H j))

/-- `ldlQ` on `sym(S_{j,i}(H))` (the constraint `H_j[i,i] ⪯ G_j + εI`). -/
def resB (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (H : Pt o t) (j : Fin t) (i : Fin o.ent.length) :
    LDLRes o.r :=
  ldlQ o.r (symQ (smat o t ε H j i))

/-- The cut of `H_j ⪰ 0` at witness `y`: gradient `y yᵀ` of `yᵀ H_j y` in slot `j`. -/
def cutP (o : ObjRepT V d) (t : ℕ) (j : Fin t) (y : Fin (nH o) → ℚ) : Pt o t :=
  fun j' a b => if (j' : ℕ) = j then outerQ y a b else 0

/-- The cut of `S_{j,i} ⪰ 0` at witness `y`: the gradient of `yᵀ S_{j,i}(H) y`, i.e.
`(V_{j−1}ᵀy)(V_{j−1}ᵀy)ᵀ` in slot `j−1` minus the block `(e_i⊗y)(e_i⊗y)ᵀ` in slot `j`. -/
def cutB (o : ObjRepT V d) (t : ℕ) (j : Fin t) (i : Fin o.ent.length) (y : Fin o.r → ℚ) :
    Pt o t :=
  fun j' a b =>
    (if (j' : ℕ) + 1 = j then outerQ (vtq o j' y) a b else 0) -
      (if (j' : ℕ) = j then blkOuter o i y a b else 0)

/-- The cut of the value constraint `eᵀ G_t e ≥ θ'`: `(V_{t−1}ᵀe)(V_{t−1}ᵀe)ᵀ` in slot `t−1`. -/
def cutV (o : ObjRepT V d) (t : ℕ) : Pt o t :=
  fun j' a b => if (j' : ℕ) + 1 = t then outerQ (vtq o j' o.e) a b else 0

/-- The value-constraint indicator. -/
def indV (o : ObjRepT V d) (t : ℕ) (θ' : ℚ) (H : Pt o t) : ℚ :=
  if valq o t H < θ' then 1 else 0

/-- **The separation oracle**: `none` if every constraint is certified (all `ldlQ` succeed and the
value is `≥ θ'`), otherwise `some a` with `a` the sum of the cuts of the violated constraints. -/
def sepQ (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) : Option (Pt o t) :=
  let rp := fun j => resP o t H j
  let rb := fun j i => resB o t ε H j i
  let iv := indV o t θ' H
  let ind := (∑ j, negInd (rp j)) + (∑ j, ∑ i, negInd (rb j i)) + iv
  if 0 < ind then
    some fun j' a b =>
      (∑ j, cutP o t j (negVec (rp j)) j' a b) +
        (∑ j, ∑ i, cutB o t j i (negVec (rb j i)) j' a b) + iv * cutV o t j' a b
  else none

/-! ## 4. The relaxation method (learner.md Lemma 7) -/

/-- `‖a‖²` (Frobenius). -/
def nrm2 (o : ObjRepT V d) (t : ℕ) (a : Pt o t) : ℚ := ∑ j, ∑ x, ∑ y, a j x y * a j x y

/-- **One step** `x ← Rnd(x + (ρ/s) a)`, `s = sqrtLoRel(‖a‖², 1/2)` (so `‖a‖/√2 ≤ s ≤ ‖a‖`),
`Rnd = shrinkRound 0 Ng` on each slot. -/
def stepQ (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ) (H a : Pt o t) : Pt o t :=
  let s := sqrtLoRel (nrm2 o t a) (1 / 2)
  let κ := ρ / s
  fun j => shrinkRound 0 Ng (fun x y => H j x y + κ * a j x y)

/-- **The relaxation loop**: at most `k + 1` separation calls; returns the first certified
iterate.  A zero cut stops with `none` (judgment call J4: a valid cut `a = 0` certifies that the
feasible set is empty, so the run cannot succeed; this only saves time). -/
def relaxQ (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng : ℕ) : ℕ → Pt o t → Option (Pt o t)
  | 0, H => match sepQ o t ε θ' H with
    | none => some H
    | some _ => none
  | k + 1, H => match sepQ o t ε θ' H with
    | none => some H
    | some a => if 0 < nrm2 o t a then relaxQ o t ε θ' ρ Ng k (stepQ o t ρ Ng H a) else none

/-! ## 5. Parameters (learner.md §5.3, corrected exponents; report §2.3) -/

/-- The parameter record. -/
structure LPrm where
  /-- sanitized accuracy `1/⌈η₀⁻¹⌉₊` (v1, statement review P1: `0 < η ≤ min(η₀, 1)` for `η₀ > 0`,
  and its bit size depends only on `⌈η₀⁻¹⌉₊`, not on `sizeQ η₀`) -/
  η : ℚ
  /-- endpoint scale `c(o) ≥ 1` -/
  c : ℚ
  /-- `θ_t = 1 + 1/(t+1)` -/
  θ : ℚ
  /-- noise amplitude, `ε = σ²` -/
  σ : ℚ
  /-- regularization `ε` -/
  ε : ℚ
  /-- value bound `B = 18 c⁴` -/
  B : ℚ
  /-- mixing weight `λ = λ' = η²/(64B)` -/
  lam : ℚ
  /-- inner-ball radius `ρ = λε/(2(1+θ²))` -/
  ρ : ℚ
  /-- outer radius -/
  R : ℚ
  /-- rounding budget `ζ = ρ²/(16R)` -/
  ζ : ℚ
  /-- grid denominator -/
  Ng : ℕ
  /-- relaxation steps `⌈4R²/ρ²⌉` -/
  K : ℕ
  /-- bisection resolution `η²/64` -/
  δb : ℚ
  /-- bisection range `⌈B/δb⌉ + 1` -/
  Hb : ℕ
  /-- bisection depth `clog₂ Hb` -/
  nb : ℕ
  /-- pivot-bracket tolerance -/
  τ : ℚ
  /-- readout tolerance `η/16` -/
  τa : ℚ

/-- **The parameters** for endpoint scale `c`, `m` entries, width `r`, `N` coordinates per layer,
`t` layers and accuracy `η₀`. -/
def mkPrm (cn m r N t : ℕ) (η₀ : ℚ) : LPrm :=
  let η : ℚ := 1 / ((⌈η₀⁻¹⌉₊ : ℕ) : ℚ)
  let c : ℚ := cn
  let tq : ℚ := t
  let θ : ℚ := 1 + 1 / (tq + 1)
  let σ : ℚ := η / (24 * c * (tq + 1) * ((r : ℚ) + 1))
  let ε : ℚ := σ * σ
  let B : ℚ := 18 * (c * c * (c * c))
  let lam : ℚ := η * η / (64 * B)
  let ρ : ℚ := lam * ε / (2 * (1 + θ * θ))
  let R : ℚ := 20 * (tq + 1) * ((m : ℚ) + 1) * ((r : ℚ) + 1) * (c * c)
  let ζ : ℚ := ρ * ρ / (16 * R)
  let Ng : ℕ := ⌈(tq * (N : ℚ) * (N : ℚ) + 1) / ζ⌉₊
  let K : ℕ := ⌈4 * (R * R) / (ρ * ρ)⌉₊
  let δb : ℚ := η * η / 64
  let Hb : ℕ := ⌈B / δb⌉₊ + 1
  let nb : ℕ := Nat.clog 2 Hb
  let Γ : ℚ := 9 * (c * c + 1)
  let τ : ℚ := lam * ε / 2 * (η * η) / (512 * B * (Γ + 1))
  let τa : ℚ := η / 16
  ⟨η, c, θ, σ, ε, B, lam, ρ, R, ζ, Ng, K, δb, Hb, nb, τ, τa⟩

/-- **The endpoint scale** `c(o) = ⌈max(1, ‖f‖₂⁺, ‖e‖₂⁺)⌉` (COMPUTABLE-SIMPLIFIED §1.2 step 2: "Compute
`c(o) := ⌈max(1, ‖f‖₂, ‖e‖₂)⌉` (upper square-root bracket)"), with `sqrtHi · 1`. -/
def cO (o : ObjRepT V d) : ℕ :=
  ⌈maxQ 1 (maxQ (sqrtHi (∑ p, o.f p * o.f p) 1) (sqrtHi (∑ p, o.e p * o.e p) 1))⌉₊

/-- The parameters of the merged objective `o` at level `t`. -/
def prmOf (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : LPrm :=
  mkPrm (cO o) o.ent.length o.r (nH o) t η₀

/-! ## 6. Value search and mixing -/

/-- The bisection test: does the relaxation certify a point of value `≥ k·δb`? -/
def bisTest (o : ObjRepT V d) (t : ℕ) (P : LPrm) (k : ℕ) : Bool :=
  (relaxQ o t P.ε ((k : ℚ) * P.δb) P.ρ P.Ng P.K (hsPt o t P.ε)).isSome

/-- The bisection index. -/
def bisIdx (o : ObjRepT V d) (t : ℕ) (P : LPrm) : ℕ := bisect (bisTest o t P) P.nb 0 P.Hb

/-- **The certified point `H_f`** at the bisection index (the strict point if, impossibly, none). -/
def hfPt (o : ObjRepT V d) (t : ℕ) (P : LPrm) : Pt o t :=
  match relaxQ o t P.ε ((bisIdx o t P : ℚ) * P.δb) P.ρ P.Ng P.K (hsPt o t P.ε) with
  | some H => H
  | none => hsPt o t P.ε

/-- **The mixed point `H° = (1−λ)H_f + λH^s`** (learner.md §5.3 step 2). -/
def hoPt (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) : Pt o t :=
  fun j a b => (1 - P.lam) * Hf j a b + P.lam * hsPt o t P.ε j a b

/-! ## 7. Extraction (learner.md Lemma 9) on the width `W = (t+1)(N + r + 1)` -/

/-- **The factor `F = diag(s) Lᵀ`** of `sym(H)` (`ldlQ`, pivot brackets `sqrtLoRel · τ`);
`F[k, a] = s_k L[a, k]`. -/
def facQ {n : ℕ} (τ : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  match ldlQ n (symQ H) with
  | .psd L D => fun k a => sqrtLoRel (D k) τ * L a k
  | .neg _ => 0

/-- The factors of all layers of `H°`. -/
def facs (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) :
    Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ :=
  fun j => facQ P.τ (hoPt o t P Hf j)

/-- Block size `N + (r + 1)`. -/
abbrev bsz (o : ObjRepT V d) : ℕ := nH o + (o.r + 1)

/-- The output width `W = (t+1)(N + r + 1)`. -/
abbrev wdt (o : ObjRepT V d) (t : ℕ) : ℕ := (t + 1) * bsz o

/-- The coordinates of the aggregate `Z_j(q)` inside block `j` (`0` at `j = 0`, where `Z_0 = f ⊗ u`
uses the `u` coordinate): `Z_{j+1}[k, q] = Σ_a F_j[k,a] V_j[q,a]` (learner.md Lemma 9:
"Aggregates are `Z_{j+1} := F_j V_jᵀ`"). -/
def zcoord (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin (t + 1)) (k : Fin (nH o)) (q : Fin o.r) : ℚ :=
  Fin.cases (motive := fun _ => ℚ) 0 (fun j' => ∑ a, F j' k a * vmat o j' q a) j

/-- **The extended aggregate `Ẑ_j(q) = Z_j(q) + s·n_{j,q}`** as a vector of `ℚ^W` (`s = σ` gives
`Ẑ`, `s = 0` gives `Z`): block `j`; image coordinates `zcoord`; noise coordinate `N + q`; in block
`0` the start coordinate `N + r` carries `f_q`. -/
def zvec (o : ObjRepT V d) (t : ℕ) (s : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin (t + 1)) (q : Fin o.r) (α : Fin (wdt o t)) : ℚ :=
  if (finProdFinEquiv.symm α).1 = j then
    match finSumFinEquiv.symm (finProdFinEquiv.symm α).2 with
    | .inl k => zcoord o t F j k q
    | .inr q' => if (q' : ℕ) = q then s else
        if (q' : ℕ) = o.r then (if (j : ℕ) = 0 then o.f q else 0) else 0
  else 0

/-- **The image `Y_{j,a}`** (column `a` of `F_j`, in block `j+1`). -/
def yvec (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin t) (a : Fin (nH o)) (α : Fin (wdt o t)) : ℚ :=
  if ((finProdFinEquiv.symm α).1 : ℕ) = j + 1 then
    match finSumFinEquiv.symm (finProdFinEquiv.symm α).2 with
    | .inl k => F j k a
    | .inr _ => 0
  else 0

/-- The start coordinate: block `0`, offset `N + r`. -/
def uIdx (o : ObjRepT V d) (t : ℕ) : Fin (wdt o t) :=
  finProdFinEquiv (0, finSumFinEquiv (Sum.inr (Fin.last o.r)))

/-- **The start vector `u = e_{uIdx}`** (coordinate `N + r` of block `0`). -/
def uvec (o : ObjRepT V d) (t : ℕ) (α : Fin (wdt o t)) : ℚ :=
  if (α : ℕ) = uIdx o t then 1 else 0

/-- `Ĝ_j = Gram(Ẑ_j)` (`r × r`). -/
def ghat (o : ObjRepT V d) (t : ℕ) (σ : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin (t + 1)) : Matrix (Fin o.r) (Fin o.r) ℚ :=
  fun q q' => ∑ α, zvec o t σ F j q α * zvec o t σ F j q' α

/-- `P_j = Ĝ_j⁻¹ Ẑ_jᵀ` (`r × W`), `Ĝ_j⁻¹ = invQ`. -/
def pmat (o : ObjRepT V d) (t : ℕ) (σ : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (j : Fin (t + 1)) : Fin o.r → Fin (wdt o t) → ℚ :=
  let Gi := invQ o.r (ghat o t σ F j)
  fun q β => ∑ q', Gi q q' * zvec o t σ F j q' β

/-- **The extracted operator of entry `i`** (learner.md Lemma 9: "`M_{κ_i} := Y_{j,i} Ĝ_j^{-1}
Ẑ_jᵀ`"), at the layer `j` = time of its key if `j < t`, else `0`. -/
def mEnt (o : ObjRepT V d) (t : ℕ) (σ : ℚ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (i : Fin o.ent.length) : Matrix (Fin (wdt o t)) (Fin (wdt o t)) ℚ :=
  if h : (o.ent.get i).1.1 < t then
    let P := pmat o t σ F (Fin.castSucc ⟨(o.ent.get i).1.1, h⟩)
    fun α β => ∑ q, yvec o t F ⟨(o.ent.get i).1.1, h⟩ (finProdFinEquiv (i, q)) α * P q β
  else 0

/-- `w = Σ_p e_p Z_t(p)` (the readout direction before normalization). -/
def wvec (o : ObjRepT V d) (t : ℕ) (F : Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
    (α : Fin (wdt o t)) : ℚ :=
  ∑ p, o.e p * zvec o t 0 F (Fin.last t) p α

/-- **The certified entry**: the `ContrCert` of `KLA.contrCertOfLDL` (learner.md Lemma 10), or the
certified zero matrix if the certificate fails. -/
def certEnt {r : ℕ} (κ : TKey V d) (A : Matrix (Fin r) (Fin r) ℚ) : CEntry V d r :=
  match contrCertOfLDL A with
  | some (L, D) => ⟨κ, A, L, D⟩
  | none => ⟨κ, 0, 1, fun _ => 1⟩

/-- **The extracted product** from a certified point `Hf` (mixing, extraction, certificates). -/
def outRepAt (o : ObjRepT V d) (t : ℕ) (P : LPrm) (Hf : Pt o t) : CPRepT V d :=
  let F := facs o t P Hf
  let w := wvec o t F
  let nw := sqrtHi (∑ α, w α * w α) P.τa
  ⟨wdt o t, (List.finRange o.ent.length).map (fun i => certEnt (o.ent.get i).1 (mEnt o t P.σ F i)),
    uvec o t, fun α => w α / nw⟩

/-- **The output product** of the merged objective `o` at level `t` with parameters `P`. -/
def outRep (o : ObjRepT V d) (t : ℕ) (P : LPrm) : CPRepT V d := outRepAt o t P (hfPt o t P)

/-- **LMO-PERC** (COMPUTABLE-SIMPLIFIED §3 Step 4: "`lmoPerc : LinOracleProcT d`"): merge, then
the relaxation-method oracle on the noise-relaxed program; a single certified product. -/
def lmoPerc : LinOracleProcT d := fun _ _ _ o t η₀ =>
  let o' := LOT.ObjMerge.merge o
  MixRepT.single 1 (outRep o' t (prmOf o' t η₀))

end Defs

/-! ## 8. Real-valued predicates of the analysis (not used by the procedure) -/

section Real

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- A real point of the program. -/
abbrev PtR (o : ObjRepT V d) (t : ℕ) : Type := Fin t → Matrix (Fin (nH o)) (Fin (nH o)) ℝ

/-- The real image of a rational point. -/
noncomputable def ptR {o : ObjRepT V d} {t : ℕ} (H : Pt o t) : PtR o t :=
  fun j a b => (H j a b : ℝ)

/-- Real stacked cores. -/
noncomputable def vmatR (o : ObjRepT V d) (j : ℕ) : Matrix (Fin o.r) (Fin (nH o)) ℝ :=
  fun p a => (vmat o j p a : ℝ)

/-- Real `G_j(H)`. -/
noncomputable def gR (o : ObjRepT V d) (t : ℕ) (H : PtR o t) : ℕ → Matrix (Fin o.r) (Fin o.r) ℝ
  | 0 => fun p p' => (o.f p : ℝ) * o.f p'
  | j + 1 => if h : j < t then
      fun p p' => ∑ a, vmatR o j p a * ∑ b, H ⟨j, h⟩ a b * vmatR o j p' b else 0

/-- Real diagonal block. -/
def blkR (o : ObjRepT V d) (H : Matrix (Fin (nH o)) (Fin (nH o)) ℝ) (i : Fin o.ent.length) :
    Matrix (Fin o.r) (Fin o.r) ℝ :=
  fun q q' => H (finProdFinEquiv (i, q)) (finProdFinEquiv (i, q'))

/-- Real `S_{j,i}(H)`. -/
noncomputable def sR (o : ObjRepT V d) (t : ℕ) (ε : ℝ) (H : PtR o t) (j : Fin t)
    (i : Fin o.ent.length) : Matrix (Fin o.r) (Fin o.r) ℝ :=
  fun q q' => gR o t H j q q' + (if q = q' then ε else 0) - blkR o (H j) i q q'

/-- Real value `eᵀ G_t e`. -/
noncomputable def valR (o : ObjRepT V d) (t : ℕ) (H : PtR o t) : ℝ :=
  ∑ p, (o.e p : ℝ) * ∑ p', gR o t H t p p' * o.e p'

/-- **Positive semidefinite in the quadratic-form sense** (no symmetry required). -/
def QPSD {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)

/-- **Feasibility for `SDP_ε` with value `≥ θ'`** (learner.md §5.2: "Constraints: `H_j ⪰ 0`, and
`S_{j,i}(H) := G_j + εI_r − H_j[i,i] ⪰ 0` for every entry `i` of time `j`"; `Ω_{θ'} = {feasible,
Val ≥ θ'}` of §5.3), in the quadratic-form sense, with the uniform indexing (every entry, every
layer). -/
def RegFeas (o : ObjRepT V d) (t : ℕ) (ε θ' : ℝ) (H : PtR o t) : Prop :=
  (∀ j, QPSD (H j)) ∧ (∀ j i, QPSD (sR o t ε H j i)) ∧ θ' ≤ valR o t H

/-- Symmetry of a real point. -/
def SymPt {o : ObjRepT V d} {t : ℕ} (H : PtR o t) : Prop := ∀ j a b, H j a b = H j b a

/-- The Frobenius pairing of two real points. -/
noncomputable def frob {o : ObjRepT V d} {t : ℕ} (X Y : PtR o t) : ℝ :=
  ∑ j, ∑ a, ∑ b, X j a b * Y j a b

/-- The squared Frobenius norm. -/
noncomputable def frobSq {o : ObjRepT V d} {t : ℕ} (X : PtR o t) : ℝ := frob X X

/-- **The Frobenius space** of the relaxation method (learner.md Lemma 7: "`X` is a
finite-dimensional real inner product space, here tuples of symmetric matrices with the Frobenius
inner product"; symmetry is not imposed, judgment call J1). -/
noncomputable def toE {o : ObjRepT V d} {t : ℕ} (X : PtR o t) :
    EuclideanSpace ℝ (Fin t × Fin (nH o) × Fin (nH o)) :=
  WithLp.toLp 2 (fun x => X x.1 x.2.1 x.2.2)

end Real

end CritFPTAS.LOPerc
