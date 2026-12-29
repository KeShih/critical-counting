import CritFPTAS.AHM1
import CritFPTAS.AHRDMart
import CritFPTAS.AHRDLabel
import CritFPTAS.AHSchedule
import CritFPTAS.AHPacket
import CritFPTAS.AHClip
import CritFPTAS.AHParams

/-!
# APPROXHYP milestone M2: the abstract Φ interface, the readout model and its named inputs

Design: `formalization/reports/AHM2-design.md` §2 (targets), §3 (DAG), §4 (this interface and the
hypothesis ledger).  Obligation `ahm2b`: "the readout FORMAL-COND (RD5, RD8, RD9, RD11) over an
ABSTRACT Φ interface", with the binding changes of `reports/simplify/SPINCORE-SIMPLIFIED.md` §6.2.

Everything in this file is a **definition** (sorry-free).  The hypotheses are bundled in the
`Prop`-structure `RDHyps`, one field per named source input; the family statement is
`ReadoutHyp` (`ahm2bDefs.lean`; constants before inputs, P16).

**v1 (statement review 2026-12-23, design report §10.1):** H1 — `RDHyps` takes the static loss `ε`
of (R18) as a parameter and states `r18` at that one `ε` with the number `K.Cε`; H2 — the success
predicates `succ`, the hits `hitb` and `reqCount` take the priorities `ρ`; H3 — `auxPl` removed;
H4 — the readout polydisc has the original-variable radius `K.ru B` (was `1`), and `normQ` is
labelled an analytic D7 input.

## The variables (`proof/combination.md:3`, `readout.md:7`, `packets.md:27–29`)

`y : Fin 6 → ℂ` with `y 0, y 1, y 2 = ζ, x, w` (the three original variables `u` of (V2)),
`y 3 = z` (the cost variable), `y 4 = v` (the (Z4) argument, "Taylor orders … are counters in the
records"), `y 5 = e` (the **auxiliary degree** of `packets.md:27–29`: "We keep auxiliary degrees up
to `C H` …  Use a shift truncated at `CH` for the auxiliary degree").  Placement weights are
`RPol = ℂ[y]`; the value of (B25) is at `e = 1` (`setE1`).  A retained coefficient is
`coefRet α k β p = [u^α z^k v^β] (p at e = 1)`.

## The interface (`RDModel`): what is abstract and what is concrete

* **Φ (node D6, abstract):** a probability space `ΦHid` of Φ's own hidden data (W-L §4.2: cube,
  phases, `W_q`, (A20) pairs, thresholds; continuous laws are allowed, no finitization is assumed,
  G8 S9 being a CONJECTURE for the cube and `θ_v`), and Φ's term set in **W-D placement form**
  (`WD-geometry.md` §2.2–§2.3; G8 S7 "Define Φ once, in W-D's localized placement form"): pieces,
  names (implicit intervals), sites `Fin (t+1)` (the `t` departures and the terminal dummy,
  `packets.md:3`), supports, validity, weights, forbiddance, placements.  The coefficient functions
  `Φv w ρ α k : ℂ → ℂ` are `[u^α z^k] Φ` as functions of `v` (holomorphic, `combination.md:9`).
  The open shortening decision (simplification §3.7, risk R-02) changes only which term set is
  plugged in here, never this interface.
* **The readout data (node D7, abstract):** the attachment of every name to a scheduled interval
  (`readout.md:108`: "A name `a` consists of the physical terminal issuing site, numerical shape and
  type"), its kind (`O`, `P`, or `D` with its slot `x`), its shape `(k, l, G)` of (R18), the static
  coefficient `coef` and the terminal forecast `fore` (S class) resp. slot values `B_{jx}` (D class)
  into which its weight factors, the forecast envelopes `W_{s,m}`, the issued record clusters, the
  request success predicates and hits, the request product `Qb`, and the **realization** of
  `S`, `D`, `Q` on the fixed readout table T6 (`readTable`): local scalar factors `yS`, `yD`
  (`AHProduct.LocalScalar`) and labelled matrices `MQ` on the readTable-wide label kernel
  `readLabKernel` (`AHRDLabel`).
* **Concrete (fixed definitions):** the bare masked augmented law `bareE` (`maskBare`), the
  schedule (`AHSchedule.retained`, `drawLaw`, `pm`), the reverse-trial hit lengths `revHits` and
  their law `revHitLaw` (`AHRDLabel`), the increments `zS` (class S, `readout.md:43`), `cHat`,
  `wD` (class D, `readout.md:79–100`), the products `Sb`, `Db`, the placement data `toPD` fed to
  `PlacementSystem.packet_decomposition`, and the targets `phiLet` (`[κ]Φ^let`), `phiAt` (Φ).

The S and D increments are **defined** here from the attachments exactly as in the source, so that
RD5 (trial means, schedule identity), RD8 ((R20), (R21), POWPROD) and RD9 ((R22), (R23), MART) are
derivations, not hypotheses.
-/

namespace CritFPTAS.AH

open Finset MeasureTheory

/-! ## 1. Variables and coefficient operations -/

/-- Polynomials in the readout variables `y = (ζ, x, w, z, v, e)`. -/
abbrev RPol := MvPolynomial (Fin 6) ℂ

/-- The exponent of the retained monomial `u^α z^k v^β` (`u = (ζ, x, w)`; auxiliary exponent `0`). -/
noncomputable def retExp (α : ℕ × ℕ × ℕ) (k β : ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 α.1 + Finsupp.single 1 α.2.1 + Finsupp.single 2 α.2.2 +
    Finsupp.single 3 k + Finsupp.single 4 β

/-- Setting the auxiliary variable `e = y 5` to one (the value of (B25)). -/
noncomputable def setE1 : RPol →ₐ[ℂ] RPol :=
  MvPolynomial.aeval fun i : Fin 6 => if i = 5 then (1 : RPol) else MvPolynomial.X i

/-- The retained coefficient `[u^α z^k v^β]` at `e = 1`. -/
noncomputable def coefRet (α : ℕ × ℕ × ℕ) (k β : ℕ) (p : RPol) : ℂ :=
  AddMonoidAlgebra.coeff (setE1 p) (retExp α k β)

/-- The truncation of a polynomial at auxiliary degree `≤ cap` (`packets.md:29`, "a shift
truncated at `CH` for the auxiliary degree"). -/
noncomputable def truncE (cap : ℕ) (p : RPol) : RPol :=
  ∑ μ ∈ p.support.filter (fun μ => μ 5 ≤ cap), MvPolynomial.monomial μ (AddMonoidAlgebra.coeff p μ)

/-- The Taylor coefficient of order `β` at `0`. -/
noncomputable def taylorCoef (β : ℕ) (f : ℂ → ℂ) : ℂ :=
  ((β.factorial : ℂ))⁻¹ * iteratedDeriv β f 0

/-- The `ℓ¹` norm of the coefficients (the "total variation of coefficients" of (R18)). -/
noncomputable def l1Norm (p : RPol) : ℝ := ∑ μ ∈ p.support, ‖AddMonoidAlgebra.coeff p μ‖

/-- The degree in the three original variables `u = (ζ, x, w)`. -/
def uDeg (μ : Fin 6 →₀ ℕ) : ℕ := μ 0 + μ 1 + μ 2

/-- The exponent box `{0..D}³` of `u`. -/
def boxU (D : ℕ) : Finset (ℕ × ℕ × ℕ) := range (D + 1) ×ˢ range (D + 1) ×ˢ range (D + 1)

/-- The readout polydisc: `|u_i| ≤ r_u`, `|z| ≤ r_z`, `|v| ≤ r_v`, `|e| ≤ r_e` (`readout.md:7`, "Keep
the three original variables on circles of a sufficiently small common radius `t₀`"; the cost and
auxiliary variables on fixed circles, `packets.md:29`).  v1 (statement review H4): the radius `r_u`
of the original variables is a model constant (`RDConst.ru`, a function of `B`) instead of `1`, since
the source keeps `u` on circles of a *sufficiently small* radius and gives the record-transition norm
estimate only there; the readout chooses `t₀ ≤ r_u`. -/
def polyDisc (ru rz rv re : ℝ) : Set (Fin 6 → ℂ) :=
  {y | (∀ i : Fin 6, (i : ℕ) < 3 → ‖y i‖ ≤ ru) ∧ ‖y 3‖ ≤ rz ∧ ‖y 4‖ ≤ rv ∧ ‖y 5‖ ≤ re}

/-! ## 2. The bare masked augmented law (`combination.md:23–28`; W-L §4.1) -/

section Bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- **The bare rounded mask** (`combination.md:23`, "`E[1_𝒮 M_T exp(cℰ)]` … The left side here
and below uses the original mass before the priority restriction"; `pivots.md:106`): the rounded
vertex cost summed over the departed pivots of the **bare** path (`AHPivotData.pivAt`), at most `T`.
On live paths it agrees with `maskV` (the bare and live pivots coincide, `live_bare`); unlike
`maskV` it does not stop at the first live failure, so hypotheses stated with it are not stronger
than the source's. -/
noncomputable def maskBare (P : DirectedProblem V d) (n : ℕ) (T : ℝ) {t : ℕ} (w : Word d t) : ℝ :=
  if (((∑ k : Fin t, ⌈((n : ℝ) + 1) * vertexCost P (pivAt P w k)⌉₊ : ℕ) : ℝ) /
      ((n : ℝ) + 1) ≤ T) then 1 else 0

open Classical in
/-- **`E_bare[1_𝒮 M_T · ]`** at level `t`: the sum over bare-simple histories with the original
mass `(d!d)^{-t}`, the bare mask, and the generative priority law `postW` (`AHAug`; the joint law
of (letter, priority) is `genLaw`). -/
noncomputable def bareE (P : DirectedProblem V d) (Qd : Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (F : Word d t → (Fin t → Fin m) → ℝ) : ℝ :=
  ∑ w : Word d t, if (P.bareRun w).isSome then
    mass d t * maskBare P n T w * ∑ ρ, postW Qd w ρ * F w ρ else 0

/-- The chosen slot at the chronological departure `τ` (`none` at the terminal `τ = t`). -/
def slotChron {t : ℕ} (w : Word d t) (τ : ℕ) : Option (Fin d) :=
  if h : τ < t then some ((letterAt w ⟨τ, h⟩).1 (letterAt w ⟨τ, h⟩).2) else none

end Bare

/-- The processing time of a scheduled interval (`readout.md:11, 43, 72`): the pivot
`start + offset` for class `D` (`cls = true`), the last site `start + len − 1` for class `S`. -/
def procTime {t H : ℕ} (a : SchedInterval (t + 1) H) : Fin (t + 1) :=
  ⟨if a.cls then a.start + a.off else a.start + a.len - 1, by
    have h3 : a.off < a.len := a.data.2.2
    have h4 : 1 ≤ a.len := a.len_pos
    have h5 : (a.start : ℕ) + a.len ≤ t + 1 := a.fits
    split_ifs <;> omega⟩

/-! ## 3. The readout model -/

/-- The kind of an implicit name (`readout.md:11`, "the terminal directional pivot in class `D`. …
the other class `S`, consisting of types `O, P`"): paired `O`, priority `P`, or directional `D` with
its slot `x` at the pivot (`readout.md:72`, "The other multipliers for slot `x`"). -/
inductive NKind (d : ℕ) where
  | O : NKind d
  | P : NKind d
  | D (x : Fin d) : NKind d
  deriving DecidableEq

/-- The readout's own hidden data: the schedule (`readout.md:11`), the `W`-indices per site
(`packets.md:46`), the name-phase indices (`packets.md:110`), and the rest (register phases, …). -/
abbrev RHidT (t H WK mξ : ℕ) (Name Oth : Type) :=
  (Fin (t + 1) → Draw H) × (Fin (t + 1) → Fin WK) × (Name → Fin mξ) × Oth

/-- **The readout model at one instance** (see the module docstring).  Parameters: the problem,
the quadrature, the level `t`, and the readout table parameters `H` (cutoff), `Qlen` (request
length), `r₁` (ball radius), `κ, c` (R17), `B` (request base). -/
structure RDModel {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) where
  /-- Φ's own hidden data (W-L §4.2) and its law. -/
  ΦHid : Type
  [msΦ : MeasurableSpace ΦHid]
  μΦ : Measure ΦHid
  [probΦ : IsProbabilityMeasure μΦ]
  /-- Φ's term set in W-D placement form: recorded pieces and implicit names. -/
  Piece : Type
  Name : Type
  [fPiece : Fintype Piece]
  [dPiece : DecidableEq Piece]
  [fName : Fintype Name]
  [dName : DecidableEq Name]
  supp : Piece → Finset (Fin (t + 1))
  pad : Name → Finset (Fin (t + 1))
  csupp : Name → Finset (Fin (t + 1))
  Pl : Type
  [fPl : Fintype Pl]
  split : Pl → Finset Piece × Finset Name
  valid : Word d t → (Fin t → Fin m) → ΦHid → Finset Piece → Prop
  wrec : Word d t → (Fin t → Fin m) → ΦHid → Finset Piece → RPol
  xImp : Word d t → (Fin t → Fin m) → ΦHid → Name → RPol
  forbids : Word d t → (Fin t → Fin m) → ΦHid → Piece → Name → Prop
  permForb : Word d t → (Fin t → Fin m) → ΦHid → Name → Prop
  wPl : Word d t → (Fin t → Fin m) → ΦHid → Pl → RPol
  PValid : Word d t → (Fin t → Fin m) → ΦHid → Pl → Prop
  /-- `[u^α z^k] Φ(w, ρ)` as a function of `v` (including the exterior factor `M_T c_* U`). -/
  Φv : Word d t → (Fin t → Fin m) → ℕ × ℕ × ℕ → ℕ → ℂ → ℂ
  degU : ℕ
  degZ : ℕ
  /-- the open set on which the `Φv` are holomorphic -/
  dom : Set ℂ
  /-- readout attachments of the names (D7) -/
  nIv : Name → Option (SchedInterval (t + 1) H)
  nKind : Name → NKind d
  nShape : Name → ℕ × ℕ × ℕ
  coef : Word d t → (Fin t → Fin m) → ΦHid → Name → RPol
  fore : Word d t → Name → ℂ
  Wenv : Word d t → ℕ → ℕ → ℝ
  Bsl : Word d t → ℕ → Fin d → ℂ
  /-- the readout's own hidden laws: `W` (`packets.md:46`), name phases of order `mξ`, the rest -/
  WK : ℕ
  Wp : Fin WK → ℝ
  Wv : Fin WK → ℂ
  mξ : ℕ
  Oth : Type
  [fOth : Fintype Oth]
  othLaw : Oth → ℝ
  /-- records (packets §§1–5): the issued (certified) clusters, success predicates, hits, and the
  request product as a polynomial of the `8` request strings drawn at every departure.  The success
  predicates and hits may read the priorities (`packets.md:7`, "a predicate of the returned labels,
  current letter and hidden variables"; v1, statement review H2). -/
  issued : Word d t → (Fin t → Fin m) → ΦHid → Finset (Finset Piece × Finset Name)
  succ : Word d t → (Fin t → Fin m) → ΦHid → RHidT t H WK mξ Name Oth → Fin t → Fin (4 + 4) →
    List (Fin (d + 2)) → Prop
  hitb : Word d t → (Fin t → Fin m) → ΦHid → RHidT t H WK mξ Name Oth → Fin t →
    (Fin (4 + 4) → ReqLab Qlen d) → Prop
  Qb : Word d t → (Fin t → Fin m) → ΦHid → RHidT t H WK mξ Name Oth →
    (Fin t → Fin (4 + 4) → ReqLab Qlen d) → RPol
  /-- realization on the readout table T6 -/
  yS : ΦHid → (V × MoveType V d → Fin m) → RHidT t H WK mξ Name Oth → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  yD : ΦHid → (V × MoveType V d → Fin m) → RHidT t H WK mξ Name Oth → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Qlen r₁).k ℂ
  EQ : Type
  [nEQ : NormedAddCommGroup EQ]
  [iEQ : InnerProductSpace ℂ EQ]
  uQ : EQ
  vQ : EQ
  MQ : ΦHid → (V × MoveType V d → Fin m) → RHidT t H WK mξ Name Oth → (Fin 6 → ℂ) →
    LabMatsK ℂ V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab EQ
  hitQ : ΦHid → (V × MoveType V d → Fin m) → RHidT t H WK mξ Name Oth →
    LabHitPred V d (readTable P H κ c B Qlen r₁).k (readLabKernel P H κ c B Qlen r₁).Lab
  scaleQ : ℝ

attribute [instance] RDModel.msΦ RDModel.probΦ RDModel.fPiece RDModel.dPiece RDModel.fName
  RDModel.dName RDModel.fPl RDModel.fOth RDModel.nEQ RDModel.iEQ

namespace RDModel

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {P : DirectedProblem V d}
  {Qd : Quadrature d m} {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ}
  (𝓜 : RDModel P Qd t H Qlen r₁ κ c B)

/-- The readout hidden data of the model. -/
abbrev Hd := RHidT t H 𝓜.WK 𝓜.mξ 𝓜.Name 𝓜.Oth

/-- The law of the readout hidden data: the schedule `∏_τ drawLaw ξ H` (`readout.md:11`), the
`W`-law at every site, uniform name phases, and the rest. -/
noncomputable def hLaw (ξ : ℝ) (h : 𝓜.Hd) : ℝ :=
  (∏ τ, drawLaw ξ H (h.1 τ)) * (∏ τ, 𝓜.Wp (h.2.1 τ)) *
    ((𝓜.mξ : ℝ)⁻¹ ^ Fintype.card 𝓜.Name) * 𝓜.othLaw h.2.2.2

/-- The name phase `ξ_a` (`packets.md:110`; uniform `mξ`-th roots of unity, `AHPacket.unitRoot`). -/
noncomputable def ξof (h : 𝓜.Hd) (n : 𝓜.Name) : ℂ := unitRoot 𝓜.mξ (h.2.2.1 n)

/-- The site factor `W_s` (`packets.md:46`). -/
noncomputable def Wof (h : 𝓜.Hd) (s : Fin (t + 1)) : ℂ := 𝓜.Wv (h.2.1 s)

/-- The names attached to the scheduled interval `a`. -/
noncomputable def namesOf (a : SchedInterval (t + 1) H) : Finset 𝓜.Name :=
  univ.filter fun n => 𝓜.nIv n = some a

/-- **The class weight `X_a`** (`readout.md:15`, "For each retained interval sum the weights of that
class at these numerical parameters, including `1+ξ_a` for the names of (R15)"). -/
noncomputable def Xa (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (a : SchedInterval (t + 1) H) : RPol :=
  ∑ n ∈ 𝓜.namesOf a, 𝓜.xImp w ρ η n * (1 + MvPolynomial.C (𝓜.ξof h n))

/-- **The class-S increment `z_a`** (`readout.md:43`, "At the last departure of the scheduled
interval use (R17) of length `m−1` and divide by `q_{m−1}` on a hit, with zero on a miss. Use no
trial division at `m=1`"; `readout.md:15`, "and divide by `p_m`"). -/
noncomputable def zS (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) : RPol :=
  if a.len = 1 then MvPolynomial.C (((pm ξ 1 : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a
  else if ((hits (procTime a) : ℕ) = a.len - 1) then
    MvPolynomial.C (((pm ξ a.len * qRev d κ c (a.len - 1) : ℝ) : ℂ))⁻¹ * 𝓜.Xa w ρ η h a
  else 0

/-- **The reverse-trial estimator `ĉ_{ax}`** (`readout.md:80–86`:
`ĉ_{ax} = p_m^{-1}(c_{a0x} + ∑_{1≤G} 1{hit of length G} c_{aGx}/q_G)`, with `c_{aGx}` the sum of the
static coefficients (including the name phase) of the `D`-names of slot `x` and gap `G`). -/
noncomputable def cHat (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) (x : Fin d) : RPol :=
  MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
    ∑ n ∈ (𝓜.namesOf a).filter (fun n => 𝓜.nKind n = NKind.D x),
      (if (𝓜.nShape n).2.2 = 0 then 1
        else if ((hits (procTime a) : ℕ) = (𝓜.nShape n).2.2) then
          MvPolynomial.C (((qRev d κ c (𝓜.nShape n).2.2 : ℝ) : ℂ))⁻¹ else 0) *
        (𝓜.coef w ρ η n * (1 + MvPolynomial.C (𝓜.ξof h n)))

/-- **The class-D increment `w_j`** (`readout.md:100`: `w_j = ∑_x (1 − d 1{J_j = x}) B_{jx} ĉ_{ax}`
at the assigned pivot `j`). -/
noncomputable def wD (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) (a : SchedInterval (t + 1) H) : RPol :=
  ∑ x : Fin d, MvPolynomial.C ((1 - (d : ℂ) * (if slotChron w (procTime a) = some x then 1 else 0)) *
      𝓜.Bsl w (procTime a) x) * 𝓜.cHat ξ w ρ η h hits a x

/-- **`S = ∏_a (1 + z_a)`** over the retained class-S intervals (`readout.md:68`). -/
noncomputable def Sb (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) : RPol :=
  ∏ a ∈ (retained h.1).filter (fun a => a.cls = false), (1 + 𝓜.zS ξ w ρ η h hits a)

/-- **`D = ∏_j (1 + w_j)`** over the retained class-D intervals (`readout.md:102`). -/
noncomputable def Db (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd)
    (hits : Fin (t + 1) → Fin (H + 1)) : RPol :=
  ∏ a ∈ (retained h.1).filter (fun a => a.cls = true), (1 + 𝓜.wD ξ w ρ η h hits a)

/-- The support of a cluster `(pieces, corrections)` (`AHPacket.PlacementData.clusterSupp`). -/
noncomputable def clSupp (cl : Finset 𝓜.Piece × Finset 𝓜.Name) : Finset (Fin (t + 1)) :=
  cl.1.biUnion 𝓜.supp ∪ cl.2.biUnion 𝓜.csupp

/-- **The issued request product with auxiliary degrees** (`packets.md:27`, "Expanding and
averaging cancels the probabilities for precisely the simultaneous sets selected at each step";
`packets.md:110`, the correction `−ξ̄_a`; its auxiliary degree is its padded length): the product
over the issued clusters `c = (R, F)` of `1 + w_rec(R) ∏_{a ∈ F}(−ξ̄_a e^{|pad a|}) ∏_{s ∈ supp c} W_s`. -/
noncomputable def Qiss (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (W : Fin (t + 1) → ℂ)
    (ξ' : 𝓜.Name → ℂ) : RPol :=
  ∏ cl ∈ 𝓜.issued w ρ η, (1 + 𝓜.wrec w ρ η cl.1 *
    (∏ a ∈ cl.2, (-(MvPolynomial.C ((starRingEnd ℂ) (ξ' a))) *
      MvPolynomial.X 5 ^ (𝓜.pad a).card)) *
    ∏ s ∈ 𝓜.clSupp cl, MvPolynomial.C (W s))

/-- **The placement data fed to Lemma PD** (`AHPacket.PlacementSystem.packet_decomposition`), at the
path `(w, ρ)` and Φ's hidden data `η`, at `e = 1`: Φ's term set, and the readout's request
average `Q` (the issued product) and schedule product `S` (`∏_{a retained}(1 + X_a/p_m)`, the
reverse-trial average of `S·D`, readout.md:114). -/
noncomputable def toPD (ξ : ℝ) (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) :
    PlacementData RPol where
  Piece := 𝓜.Piece
  Name := 𝓜.Name
  Site := Fin (t + 1)
  supp := 𝓜.supp
  pad := 𝓜.pad
  csupp := 𝓜.csupp
  valid := 𝓜.valid w ρ η
  wrec := fun R => setE1 (𝓜.wrec w ρ η R)
  xImp := fun n => setE1 (𝓜.xImp w ρ η n)
  forbids := 𝓜.forbids w ρ η
  permForb := 𝓜.permForb w ρ η
  Pl := 𝓜.Pl
  split := 𝓜.split
  wPl := fun 𝔭 => setE1 (𝓜.wPl w ρ η 𝔭)
  PValid := 𝓜.PValid w ρ η
  m := 𝓜.mξ
  WK := 𝓜.WK
  Wp := 𝓜.Wp
  Wv := 𝓜.Wv
  Q := fun W ξ' => setE1 (𝓜.Qiss w ρ η W ξ')
  Sched := Fin (t + 1) → Draw H
  schedLaw := fun s => ∏ τ, drawLaw ξ H (s τ)
  S := fun s ξ' => ∏ a ∈ retained s, (1 + MvPolynomial.C (((pm ξ a.len : ℝ) : ℂ))⁻¹ *
    ∑ n ∈ 𝓜.namesOf a, setE1 (𝓜.xImp w ρ η n) * (1 + MvPolynomial.C (ξ' n)))

/-- **`[κ] Φ^let`** (W-L §4.1; `combination.md:9`, "For the final function on the letter space
condition them on the actual letters"): the conditional average over the priorities of the Taylor
coefficient `[u^α z^k v^β] Φ`. -/
noncomputable def phiLet (w : Word d t) (α : ℕ × ℕ × ℕ) (k β : ℕ) : ℂ :=
  ∑ ρ, (postW Qd w ρ : ℂ) * taylorCoef β (𝓜.Φv w ρ α k)

/-- **`Φ(u, z, v)`** at the path `(w, ρ)`: `∑_{α, k} u^α z^k [u^α z^k]Φ(v)`. -/
noncomputable def phiAt (w : Word d t) (ρ : Fin t → Fin m) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  ∑ α ∈ boxU 𝓜.degU, ∑ k ∈ range (𝓜.degZ + 1),
    u 0 ^ α.1 * u 1 ^ α.2.1 * u 2 ^ α.2.2 * z ^ k * 𝓜.Φv w ρ α k v

/-- The request count `∑_q B^{-q} I_q` of (R10) at one path (letters and priorities) and hidden
data: the successful separator-free requests of length `1 ≤ q ≤ Qlen` over all departures and
request trials. -/
noncomputable def reqCount (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid) (h : 𝓜.Hd) : ℝ := by
  classical
  exact ∑ j : Fin t, ∑ i : Fin (4 + 4), ∑ x ∈ univ.filter (fun x : ReqLab Qlen d =>
    1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ 𝓜.succ w ρ η h j i (List.ofFn x.2)),
      1 / (B : ℝ) ^ (x.1 : ℕ)

end RDModel

/-! ## 4. The constants of the named inputs (quantified before the instance, P16) -/

/-- The constants of the named source inputs, fixed before the graph. -/
structure RDConst where
  /-- (B25): `u`-radius `ρ`, `z`-radius `e^ν`, tube radius, constant (`combination.md:9–17`) -/
  ρu : ℝ
  ν : ℝ
  rv : ℝ
  CB : ℝ
  /-- LENGTH block constant (`readout.md:31`), AUX ratio (`packets.md:27`), request-length ratio
  (`packets.md:15`), deterministic-read margin (`readout.md:5`, local addressing) -/
  Clen : ℕ
  Caux : ℕ
  Creq : ℕ
  Cball : ℕ
  /-- forecast bounds (`readout.md:45`, "It is bounded by a constant"; `:72`, "These quantities
  are bounded") -/
  Wmax : ℝ
  Bmax : ℝ
  /-- the readout polydisc radii as functions of the request base `B` (`readout.md:7`, "Keep the
  three original variables on circles of a sufficiently small common radius `t₀`" — the radius `ru`
  of the original variables, v1 review H4; `packets.md:29`, "substitute that shift times a constant
  `ρ < (BC₂)^{-1}` for `z`") and the record-scalar exponent as a function of `B` and the auxiliary
  cap ratio (`packets.md:29`, "the norm of the resulting scalar, including the coefficient
  extraction, is bounded by `exp(C'L)2^N`") -/
  ru : ℕ → ℝ
  rz : ℕ → ℝ
  rvv : ℕ → ℝ
  re : ℕ → ℝ
  CQs : ℕ → ℝ → ℝ
  /-- (R18): the constant `C_ε` at the static loss `ε` for which the model is built (v1, review H1:
  the loss is quantified before the constants, `readout.md:104`, "Take the block and geometric
  constants for these losses") -/
  Cε : ℝ
  /-- (R19): rate and constant at `b₀` -/
  c19 : ℝ → ℝ
  C19 : ℝ → ℝ
  /-- (B26) for `∑_j R⁰_j`: rate and constant -/
  c26 : ℝ
  C26 : ℝ
  /-- (R10): threshold `B₀(c₀)` and constant `C(c₀, B)` -/
  B10 : ℝ → ℕ
  C10 : ℝ → ℕ → ℝ

/-- The side conditions on the constants. -/
def RDConst.Ok (K : RDConst) : Prop :=
  0 < K.ρu ∧ 0 < K.ν ∧ 0 < K.rv ∧ 0 ≤ K.CB ∧ 0 ≤ K.Wmax ∧ 0 ≤ K.Bmax ∧
    (∀ B, 0 < K.ru B ∧ 0 < K.rz B ∧ K.rz B ≤ 1 ∧ 0 < K.rvv B ∧ 0 < K.re B) ∧
    (∀ B C, 0 ≤ K.CQs B C) ∧ 0 ≤ K.Cε ∧
    (∀ b₀, 0 < b₀ → 0 < K.c19 b₀ ∧ 0 ≤ K.C19 b₀) ∧ 0 < K.c26 ∧ 0 ≤ K.C26 ∧
    (∀ c₀ B, 0 ≤ K.C10 c₀ B)

/-! ## 5. The named inputs (`RDHyps`) -/

/-- The placement laws (L1)–(L4) and (L6) of Lemma PD (`AHPacket.PlacementLaws` without (L5), (L7),
which RD5 derives from CERT, the request expansion, the trial means and the schedule identity),
plus `W`-weights nonnegative (the `W`-law is a probability law, `packets.md:46`). -/
structure PlacementLawsCore {A : Type*} [CommRing A] [Algebra ℂ A] (𝒟 : PlacementData A) :
    Prop where
  supp_nonempty : ∀ r, (𝒟.supp r).Nonempty
  csupp_nonempty : ∀ a, (𝒟.csupp a).Nonempty
  wrec_empty : 𝒟.wrec ∅ = 1
  wrec_union : ∀ R₁ R₂, 𝒟.SuppDisjoint R₁ R₂ → 𝒟.wrec (R₁ ∪ R₂) = 𝒟.wrec R₁ * 𝒟.wrec R₂
  wPl_split : ∀ 𝔭, 𝒟.wPl 𝔭 = 𝒟.wrec (𝒟.split 𝔭).1 * ∏ a ∈ (𝒟.split 𝔭).2, 𝒟.xImp a
  valid_empty : 𝒟.valid ∅
  valid_union : ∀ R₁ R₂, 𝒟.SuppDisjoint R₁ R₂ → (𝒟.valid (R₁ ∪ R₂) ↔ 𝒟.valid R₁ ∧ 𝒟.valid R₂)
  pvalid_iff : ∀ 𝔭, 𝒟.PValid 𝔭 ↔ 𝒟.valid (𝒟.split 𝔭).1 ∧ 𝒟.PadDisjoint (𝒟.split 𝔭).2 ∧
    ∀ a ∈ (𝒟.split 𝔭).2, ¬ 𝒟.Forb (𝒟.split 𝔭).1 a
  split_bijective : Function.Bijective 𝒟.split
  forbids_meets : ∀ r a, 𝒟.forbids r a → ¬ Disjoint (𝒟.csupp a) (𝒟.supp r)
  m_ge : 2 ≤ 𝒟.m
  Wp_nonneg : ∀ k, 0 ≤ 𝒟.Wp k
  Wp_sum : ∑ k, 𝒟.Wp k = 1
  W_mean : ∑ k, (𝒟.Wp k : ℂ) * 𝒟.Wv k = 1
  W_mom : ∀ b, 2 ≤ b → b ≤ Fintype.card (Finset 𝒟.Piece × Finset 𝒟.Name) →
    ∑ k, (𝒟.Wp k : ℂ) * 𝒟.Wv k ^ b = 0

section Hyps

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}

open Classical in
/-- **The named source inputs of M2 at one instance** (`AHM2-design.md` §4 is the ledger; every
field quotes its source).  `𝓜` is the abstract Φ/readout model, `K` the constants, `ε` the static
loss of (R18) for which the model is built (v1, review H1), `ξ` the schedule parameter, `Ccap` the
auxiliary cap ratio (cap `= ⌈Ccap L⌉`), `(Dp, rb, bexp)` the damping, `n, s, T` the size, precision
and mask threshold, `R` the window of `𝒞`. -/
structure RDHyps (hd : 2 ≤ d) {P : DirectedProblem V d} {Qd : Quadrature d m}
    {t H Qlen r₁ : ℕ} {κ c : ℚ} {B : ℕ} (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (K : RDConst)
    (ε ξ Ccap : ℝ) (Dp : V → ℝ) (rb bexp n : ℕ) (s T : ℝ) (R : ℕ) : Prop where
  /-- **(B25) identity, K-ID** (`combination.md:12`: "`Φ(u,1,1) = M_T c_* U 𝒞(u)` on live letters";
  in the weakest form the consumer uses, after conditional averaging over the priorities, G8 §1):
  for every `α`, on live letters, `∑_k [u^α z^k]Φ^let(v = 1) = coefFn α`. -/
  kid : ∀ (α : ℕ × ℕ × ℕ) (w : Word d t), P.live w →
    ∑ ρ, (postW Qd w ρ : ℂ) * ∑ k ∈ range (𝓜.degZ + 1), 𝓜.Φv w ρ α k 1 =
      ((coefFn P Qd R Dp rb bexp n T α t w : ℝ) : ℂ)
  /-- **(B25) bound, K-BD** (`combination.md:14–17`: "`sup_{|u|≤ρ, |z|≤e^ν, v∈𝒟} ‖Φ(u,z,v)‖_{2,live}
  ≤ C(2n+2)^C e^{CT}`"), in the letter-space norm after conditional averaging (the smaller of the
  two norms of W-L §4.1, so not stronger than the source). -/
  kbd : ∀ u : Fin 3 → ℂ, (∀ i, ‖u i‖ ≤ K.ρu) → ∀ z : ℂ, ‖z‖ ≤ Real.exp K.ν →
    ∀ v ∈ InterpLog.tube K.rv,
      ∑ w : Word d t, liveMass (P.toTree hd) w * ‖∑ ρ, (postW Qd w ρ : ℂ) * 𝓜.phiAt w ρ u z v‖ ^ 2 ≤
        (K.CB * (2 * (n : ℝ) + 2) ^ K.CB * Real.exp (K.CB * T)) ^ 2
  /-- **Φ is holomorphic in `v` on a neighbourhood of the tube** (`combination.md:9`; D6). -/
  hol : IsOpen 𝓜.dom ∧ InterpLog.tube K.rv ⊆ 𝓜.dom ∧
    ∀ w ρ α k, DifferentiableOn ℂ (𝓜.Φv w ρ α k) 𝓜.dom
  /-- **Φ is a polynomial in `(u, z)`** (`combination.md:3–9`: a finite sum for a fixed graph). -/
  deg : ∀ w ρ (α : ℕ × ℕ × ℕ) k, α ∉ boxU 𝓜.degU ∨ 𝓜.degZ < k → 𝓜.Φv w ρ α k = 0
  /-- **RD4 (a): Φ in placement form** (`combination.md:9`, "Denote the resulting average by
  `Φ(u,z,v)`, including the exterior factor `M_T c_* U`"; W-D §2.3; G8 S7), at the degrees kept by
  the readout (`packets.md:83`, "Fix the cutoffs on the cost `z`, on the three original degrees and
  on the Taylor order at `v=0`, all at most `H`"; `readout.md:7`, "Exclude individual terms whose
  own cost … exceeds `H`. This does not change any retained coefficient"): on live letters, the
  Taylor coefficients of `Φ` of orders `≤ H` are `M_T c_* U` times the `η`-average of the
  coefficients of the valid-placement sum. -/
  phidef : ∀ (w : Word d t), P.live w → ∀ ρ (α : ℕ × ℕ × ℕ) (k β : ℕ),
    α.1 + α.2.1 + α.2.2 ≤ H → k ≤ H → β ≤ H →
    Integrable (fun η => coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭)) 𝓜.μΦ ∧
    taylorCoef β (𝓜.Φv w ρ α k) =
      ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
        ∫ η, coefRet α k β (∑ 𝔭 ∈ univ.filter (𝓜.PValid w ρ η), 𝓜.wPl w ρ η 𝔭) ∂𝓜.μΦ
  /-- **RD4 (b): the placement laws (L1)–(L4), (L6)** (W-D §2.3, the hypotheses of Lemma PD). -/
  rd4 : ∀ w ρ η, PlacementLawsCore (𝓜.toPD ξ w ρ η)
  /-- **RD4 (c): names and scheduled intervals** (`readout.md:11, 108`; `packets.md:110`): a name of
  length `≤ H` is attached to its scheduled interval, whose times are its padded support; class `S`
  names have the last offset; the kind matches the class; a `D` pivot is a real departure
  (`readout.md:72, 100`: the slot `J_j` is chosen there); longer names have padded length `> H`. -/
  names : ∀ n, (∀ a, 𝓜.nIv n = some a →
      𝓜.pad n = univ.filter (fun τ : Fin (t + 1) => (τ : ℕ) ∈ a.times) ∧
      (a.cls = false → a.off + 1 = a.len) ∧
      (a.cls = true ↔ ∃ x, 𝓜.nKind n = NKind.D x) ∧
      (a.cls = true → ((procTime a : Fin (t + 1)) : ℕ) < t)) ∧
    (𝓜.nIv n = none → H < (𝓜.pad n).card)
  /-- **RD4 (d): the weight of an implicit name factors into its static coefficient and its
  terminal forecast** (`readout.md:33`, "omitting terminal forecast factors"; `readout.md:72, 100`,
  "The other multipliers for slot `x` … `w_j = ∑_x (1 − d 1{J_j=x}) B_{jx} ĉ_{ax}`"). -/
  xsplit : ∀ w ρ η n,
    (∀ x, 𝓜.nKind n = NKind.D x → ∀ a, 𝓜.nIv n = some a →
      𝓜.xImp w ρ η n = MvPolynomial.C ((1 - (d : ℂ) *
        (if slotChron w (procTime a) = some x then 1 else 0)) * 𝓜.Bsl w (procTime a) x) *
        𝓜.coef w ρ η n) ∧
    ((𝓜.nKind n = NKind.O ∨ 𝓜.nKind n = NKind.P) →
      𝓜.xImp w ρ η n = MvPolynomial.C (𝓜.fore w n) * 𝓜.coef w ρ η n)
  /-- **RD4 (e): the request expansion** (`packets.md:15–29`, "Expanding and averaging cancels the
  probabilities for precisely the simultaneous sets selected at each step. We keep auxiliary
  degrees up to `C H`"): on live letters, the average of the request product over the `8` request
  strings drawn independently with the law `reqLabLaw` at every departure is the issued product
  truncated at auxiliary degree `cap`; every issued cluster is a candidate cluster of Lemma PD. -/
  reqexp : ∀ (w : Word d t), P.live w → ∀ ρ η (h : 𝓜.Hd),
    (∑ x : Fin t → Fin (4 + 4) → ReqLab Qlen d,
        (((∏ j, ∏ i, (reqLabLaw d B Qlen (x j i) : ℝ)) : ℝ) : ℂ) • 𝓜.Qb w ρ η h x =
      truncE (cutL Ccap n s) (𝓜.Qiss w ρ η (𝓜.Wof h) (𝓜.ξof h))) ∧
    𝓜.issued w ρ η ⊆ (𝓜.toPD ξ w ρ η).candidates
  /-- **CERT / exhaustiveness** (`packets.md:102`, "These are exhaustive"; `packets.md:44`, "Require
  the record to have a certificate satisfying (R10)"; G8 N2, simplification M-17): every candidate
  cluster with a nonzero weight is issued. -/
  cert : ∀ w ρ η, ∀ cl ∈ (𝓜.toPD ξ w ρ η).candidates,
    setE1 (𝓜.wrec w ρ η cl.1) ≠ 0 → cl ∈ 𝓜.issued w ρ η
  /-- **AUX: auxiliary degrees and costs** (`combination.md:7`, "Use one power of `z` for … each time
  of a paid span"; `packets.md:27`, auxiliary lengths `O(q)` at cost `q`; V3 R5; A-c 1g, corrections
  carry `z⁰u⁰`): every monomial of a recorded weight has auxiliary degree at most `C_aux` times its
  `z`-degree; implicit weights have no auxiliary degree and `z`-degree at least the padded length.
  (v1, review H3: the v0 field `auxPl` on placement weights was removed; `wPl` enters only through
  `coefRet`, which sets `e = 1`, and through `setE1` in `toPD`.) -/
  aux : ∀ w ρ η,
    (∀ R μ, μ ∈ (𝓜.wrec w ρ η R).support → μ 5 ≤ K.Caux * μ 3) ∧
    (∀ n μ, μ ∈ (𝓜.xImp w ρ η n).support → μ 5 = 0 ∧ (𝓜.pad n).card ≤ μ 3)
  /-- **(R18)** (`readout.md:33–37`: "For fixed `k,l,G` the total variation of coefficients,
  omitting terminal forecast factors and before dividing by (R16), is bounded for arbitrarily small
  `ε > 0` by `(C_ε t₀)^k e^{ε(m+l+G)} θ^l d^{-G}`, `θ < d^{-1/2}`"; `θ = thetaW d`, the formal (W3)
  rate): at the coefficient level (`u`-homogeneous of degree `k`, so `t₀^k` is the value on the
  `t₀`-circle), per interval and class (per slot for `D`).  v1 (review H1): at the one loss `ε`
  for which the model is built (`readout.md:104`, "Make the static loss of (U5) … sufficiently small
  … Take the block and geometric constants for these losses"), with the number `C_ε = K.Cε`. -/
  r18 : ∀ w ρ η (a : SchedInterval (t + 1) H) (k l G : ℕ) (kd : Option (Fin d)),
    ∑ n ∈ (𝓜.namesOf a).filter (fun n => 𝓜.nShape n = (k, l, G) ∧
        (match kd with
          | none => 𝓜.nKind n = NKind.O ∨ 𝓜.nKind n = NKind.P
          | some x => 𝓜.nKind n = NKind.D x)),
      l1Norm (𝓜.coef w ρ η n) ≤
      K.Cε ^ k * Real.exp (ε * ((a.len : ℝ) + l + G)) * thetaW d ^ l * ((d : ℝ) ^ G)⁻¹
  /-- **(R18), homogeneity**: a name of shape `(k, l, G)` has static coefficient of `u`-degree `k`
  ("If `k` is the summed original degree"), without `v` or auxiliary degree (implicit intervals use
  "only static forecasts, unaltered by that deformation", `readout.md:7`). -/
  r18hom : ∀ w ρ η n μ, μ ∈ (𝓜.coef w ρ η n).support →
    uDeg μ = (𝓜.nShape n).1 ∧ μ 4 = 0 ∧ μ 5 = 0
  /-- **LENGTH** (`readout.md:29–31`: "`k ≥ 1, 0 ≤ G ≤ m, m ≤ G + l + Ck`"; R-G1, ℓ₀ = 1); for a
  `D`-name the preceding stretch ends at the pivot (`readout.md:72, 83`: "The preceding stretch ends
  at `j`", "`∑_{1≤G≤j−s}`"). -/
  length : ∀ n a, 𝓜.nIv n = some a →
    1 ≤ (𝓜.nShape n).1 ∧ (𝓜.nShape n).2.2 ≤ a.len ∧
      a.len ≤ (𝓜.nShape n).2.2 + (𝓜.nShape n).2.1 + K.Clen * (𝓜.nShape n).1 ∧
      (∀ x, 𝓜.nKind n = NKind.D x → (𝓜.nShape n).2.2 ≤ a.off)
  /-- **Forecast envelopes** (`readout.md:45`, "Let `W_{s,m}` be the maximum absolute static side
  forecast used for possible subintervals and offsets of this interval starting at `s` … It is
  bounded by a constant"; `:72`, "These quantities are bounded"; (R20): `W` for `P`, `W²` for `O`). -/
  fore : ∀ w n a, 𝓜.nIv n = some a →
    (𝓜.nKind n = NKind.P → ‖𝓜.fore w n‖ ≤ 𝓜.Wenv w a.start a.len) ∧
    (𝓜.nKind n = NKind.O → ‖𝓜.fore w n‖ ≤ 𝓜.Wenv w a.start a.len ^ 2)
  envBd : ∀ w s' m', 0 ≤ 𝓜.Wenv w s' m' ∧ 𝓜.Wenv w s' m' ≤ K.Wmax
  bslBd : ∀ w j x, ‖𝓜.Bsl w j x‖ ≤ K.Bmax
  /-- **Locality and predictability** (`readout.md:57`, "Conditional on the bare path, the schedule
  and all hidden data except for the priority draws in the interval"; `:72`, "All static terminal
  slot values `B_{jx}` … are known up to arrival there … They use just the `G` steps leading to `j`
  and the incoming information there"; V3 §6 (ii); P1): the forecasts and slot values depend on
  the bare slot path only (before the pivot for `B`); a class-S coefficient depends on the letters
  and priorities only through the slots and the departures inside its interval; a class-D coefficient
  only through the departures before its pivot. -/
  locl : ∀ w w' (ρ ρ' : Fin t → Fin m) η,
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ n, 𝓜.fore w n = 𝓜.fore w' n) ∧
    ((∀ τ : ℕ, slotChron w τ = slotChron w' τ) → ∀ s' m', 𝓜.Wenv w s' m' = 𝓜.Wenv w' s' m') ∧
    (∀ j, (∀ τ : ℕ, τ < j → slotChron w τ = slotChron w' τ) → ∀ x, 𝓜.Bsl w j x = 𝓜.Bsl w' j x) ∧
    (∀ n a, 𝓜.nIv n = some a → a.cls = false → (∀ τ : ℕ, slotChron w τ = slotChron w' τ) →
      (∀ k : Fin t, (k : ℕ) ∈ a.times → letterAt w k = letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.coef w ρ η n = 𝓜.coef w' ρ' η n) ∧
    (∀ n a, 𝓜.nIv n = some a → a.cls = true →
      (∀ k : Fin t, (k : ℕ) < procTime a → letterAt w k = letterAt w' k ∧
        ρ (Fin.rev k) = ρ' (Fin.rev k)) →
      𝓜.coef w ρ η n = 𝓜.coef w' ρ' η n)
  /-- **PCENT: the priority words are centred** (`readout.md:62`, "The linear term for `P` is zero
  because of its nonempty centered priority product. All other multipliers, including the phase for
  its numerical name, are independent of those priorities"; `pivots.md:138`; P1: under the bare
  slot law with raw orders averaged): averaging a `P`-name's coefficient over the raw orders and
  priorities of the departures in its interval, with the slots fixed (kernel `d · genLaw`), gives
  zero. -/
  pcent : ∀ n a, 𝓜.nIv n = some a → 𝓜.nKind n = NKind.P →
    ∀ (w : Word d t) (ρ : Fin t → Fin m) (η : 𝓜.ΦHid),
    ∑ w' : Word d t, ∑ ρ' : Fin t → Fin m,
      (if (∀ τ : ℕ, slotChron w τ = slotChron w' τ) ∧
          (∀ k : Fin t, (k : ℕ) ∉ a.times → letterAt w k = letterAt w' k ∧
            ρ (Fin.rev k) = ρ' (Fin.rev k))
        then ((∏ k ∈ univ.filter (fun k : Fin t => (k : ℕ) ∈ a.times),
          (d : ℝ) * genLaw Qd (letterAt w' k) (ρ' (Fin.rev k)) : ℝ) : ℂ) else 0) •
        𝓜.coef w' ρ' η n = 0
  /-- **(R19)** (`readout.md:45–48`: "For every `b₀ > 0`, `∑_{s,m} e^{−b₀m} W_{s,m}²` has the
  estimate of (B26) on the mask"; (B26), `combination.md:23–26`: `E[1_𝒮 M_T exp(cℰ)] ≤
  C(2n+2)^C e^{CT}`, at a small rate, P5). -/
  r19 : ∀ b₀, 0 < b₀ →
    bareE P Qd n T t (fun w _ => Real.exp (K.c19 b₀ * ∑ s' ∈ range (t + 1), ∑ m' ∈ Icc 1 (t + 1),
      Real.exp (-(b₀ * m')) * 𝓜.Wenv w s' m' ^ 2)) ≤
      K.C19 b₀ * (2 * (n : ℝ) + 2) ^ K.C19 b₀ * Real.exp (K.C19 b₀ * T)
  /-- **(B26) for `∑_j R⁰_j`** (`readout.md:72`, "Put `R_j⁰ = ∑_x |B_{jx}|²` … `∑_j R_j⁰` satisfies
  (B26) by (N17) and the static price of dummies and empty cuts"). -/
  b26 : bareE P Qd n T t (fun w _ => Real.exp (K.c26 * ∑ j ∈ range (t + 1), ∑ x : Fin d,
      ‖𝓜.Bsl w j x‖ ^ 2)) ≤ K.C26 * (2 * (n : ℝ) + 2) ^ K.C26 * Real.exp (K.C26 * T)
  /-- **(R10)** (`packets.md:7–13`: "Let `I_q` count all successful requests of length `q` over
  **all** the departures of the actual path, including their strings. For sufficiently large `B`,
  `E[1_𝒮 M_T exp(c₀ ∑_{q≥1} B^{-q} I_q)] ≤ exp(C(L+T))`. Here `c₀` can be prescribed first"),
  integrating Φ's and the readout's hidden data (and the priorities, which the success predicates
  may read, v1 review H2); integrability is part of the statement. -/
  r10 : ∀ c₀, 0 < c₀ → K.B10 c₀ ≤ B →
    Integrable (fun η => bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
      Real.exp (c₀ * 𝓜.reqCount w ρ η h))) 𝓜.μΦ ∧
    ∫ η, bareE P Qd n T t (fun w ρ => ∑ h : 𝓜.Hd, 𝓜.hLaw ξ h *
      Real.exp (c₀ * 𝓜.reqCount w ρ η h)) ∂𝓜.μΦ ≤
      Real.exp (K.C10 c₀ B * (scaleL n s + T))
  /-- **A hit is a successful request** (`packets.md:15`, "call it a hit if all success predicates
  hold"; the form needed by `AHHit.reqHit_mass_le`): a hit at a departure has, at some request
  trial, a nonempty successful first request piece. -/
  hitsucc : ∀ w ρ η h j x, 𝓜.hitb w ρ η h j x → ∃ i, firstPiece (List.ofFn (x i).2) ≠ [] ∧
    𝓜.succ w ρ η h j i (firstPiece (List.ofFn (x i).2))
  /-- **Realization of `S` and `D` on the readout table** (`readout.md:43`, "This supplies all labels
  on the padded interval"; `:131`, "The factors are read **after seeing the outcome** of the public
  tuple at that time"; `pivots.md:144`, the hidden priority table): on live letters and supported
  draws, the pathwise products of the local factors are the values of `S` and `D` at the hit lengths
  of the reverse trials and the priorities `Hh ∘ depKey`. -/
  realSD : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yS η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.Sb ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D)) ∧
      pathScalar P (readTable P H κ c B Qlen r₁) (𝓜.yD η Hh h y) t w D =
        MvPolynomial.aeval y (𝓜.Db ξ w (fun j => Hh (depKey P w j)) η h
          (revHits P H κ c B Qlen r₁ w D))
  /-- **Realization of `Q` by contractions with a hit counter** (`packets.md:27–29`: "On a hit add a
  selected transition of norm at most `C₂^q` times `B^q z^q` … the norm of the resulting scalar …
  is bounded by `exp(C'L)2^N`. … divide the entire transition by two on each hit"): on live letters,
  supported draws and labels of positive conditional weight, the scaled labelled product is `Qb` at
  the drawn strings, and the labelled hits are the hits `hitb`. -/
  realQ : ∀ η (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ),
    y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ w : Word d t, P.live w →
    ∀ D ∈ jointSupp P (readTable P H κ c B Qlen r₁) t w,
    ∀ x : Fin t → (readLabKernel P H κ c B Qlen r₁).Lab,
      (∀ j, labStepW P (readLabKernel P H κ c B Qlen r₁) (stepHist t w j).2 (w j) (D j) (x j) ≠ 0) →
      (𝓜.scaleQ : ℂ) * inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t w D x 𝓜.uQ) =
        MvPolynomial.aeval y (𝓜.Qb w (fun j => Hh (depKey P w j)) η h x) ∧
      labHitCount P (𝓜.hitQ η Hh h) t w D x =
        (univ.filter fun j => 𝓜.hitb w (fun j => Hh (depKey P w j)) η h j (x j)).card
  /-- **The other readout hidden laws are probability laws** (register phases, …; `packets.md:70`). -/
  oth : (∀ o, 0 ≤ 𝓜.othLaw o) ∧ ∑ o, 𝓜.othLaw o = 1
  /-- **The truncated auxiliary shift** (`packets.md:29`, "Use a shift truncated at `CH` for the
  auxiliary degree"): the pathwise request product has auxiliary degree at most the cap. -/
  qdeg : ∀ w ρ η (h : 𝓜.Hd) x μ, μ ∈ (𝓜.Qb w ρ η h x).support → μ 5 ≤ cutL Ccap n s
  /-- **Norms of the record transitions — an ANALYTIC D7 input** (v1, review H4; `packets.md:27–29`:
  "On a hit add a selected transition of norm at most `C₂^q` times `B^q z^q` … Use a shift truncated
  at `CH` for the auxiliary degree and substitute that shift times a constant `ρ<(BC₂)^{-1}` for
  `z`. The other counting shifts have norm one. … Before truncating the number of hits the norm of
  the resulting scalar, including the coefficient extraction, is bounded by `exp(C'L)2^N` … divide
  the entire transition by two on each hit"; it rests on (R12) and the record-scalar bounds): after
  the halving on hits the labelled transitions have norm `≤ 2` on hits and `≤ 1` otherwise, on the
  readout polydisc whose original-variable radius is the model constant `K.ru B` (`readout.md:7`:
  "a sufficiently small common radius `t₀`"), and the scale is `e^{O(L)}`. -/
  normQ : ‖𝓜.uQ‖ ≤ 1 ∧ ‖𝓜.vQ‖ ≤ 1 ∧ 0 ≤ 𝓜.scaleQ ∧
    𝓜.scaleQ ≤ Real.exp (K.CQs B Ccap * scaleL n s) ∧
    ∀ η Hh h y, y ∈ polyDisc (K.ru B) (K.rz B) (K.rvv B) (K.re B) → ∀ t' p c' ℓ x o,
      ‖𝓜.MQ η Hh h y t' p c' ℓ x o‖ ≤ if 𝓜.hitQ η Hh h t' p c' ℓ x o then 2 else 1
  /-- **Measurability in Φ's hidden data** (implicit in the source's expectations): the scalar
  values the readout integrates are measurable functions of `η`. -/
  meas : (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (hits : Fin (t + 1) → Fin (H + 1))
      (y : Fin 6 → ℂ),
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Sb ξ w ρ η h hits)) ∧
      Measurable (fun η => MvPolynomial.aeval y (𝓜.Db ξ w ρ η h hits))) ∧
    (∀ (w : Word d t) (ρ : Fin t → Fin m) (h : 𝓜.Hd) (x : Fin t → Fin (4 + 4) → ReqLab Qlen d)
      (y : Fin 6 → ℂ), Measurable (fun η => MvPolynomial.aeval y (𝓜.Qb w ρ η h x))) ∧
    (∀ w ρ (h : 𝓜.Hd) j x, MeasurableSet {η | 𝓜.hitb w ρ η h j x}) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ) t' p c' ℓ o, Measurable (fun η => 𝓜.yS η Hh h y t' p c' ℓ o) ∧
      Measurable (fun η => 𝓜.yD η Hh h y t' p c' ℓ o)) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (y : Fin 6 → ℂ) (w : Word d t) D x,
      Measurable (fun η => inner ℂ 𝓜.vQ (labJointProd P (𝓜.MQ η Hh h y) t w D x 𝓜.uQ))) ∧
    (∀ (Hh : V × MoveType V d → Fin m) (h : 𝓜.Hd) (w : Word d t) D x (M : ℕ),
      MeasurableSet {η | labHitCount P (𝓜.hitQ η Hh h) t w D x ≤ M})

end Hyps

end CritFPTAS.AH
