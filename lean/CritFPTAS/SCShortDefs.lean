import CritFPTAS.ProbeG9Core
import CritFPTAS.Probe2LAYOUTCore
import CritFPTAS.SCPhi2Const
import CritFPTAS.SCPhi2Filter
import CritFPTAS.d6phi2Defs
import CritFPTAS.SCPhi3Geom
import CritFPTAS.SCAnMVHol
import CritFPTAS.snanFinal
import CritFPTAS.SCAngSSM
import CritFPTAS.SCZ12
import CritFPTAS.SCProjDefs
import CritFPTAS.SCGeomDefs
import CritFPTAS.SCLevelsStmts
import Mathlib.Analysis.Fourier.Inversion

/-!
# SC-SHORTENING: definitions, interfaces, and target statements (`SCShortDefs`, sorry-free)

Obligation `scshort` = DAG node `SC-SHORTENING` (`proof/shortening.md:1–162`, variant S only).
Design log: `formalization/reports/SCSHORT-design.md`. This module contains only fixed definitions
(P16), upstream interface `Prop`s (LOCAL_WORKFLOW §4c), and `Prop`-valued target shapes.

## Reused (exact names)
* Root: `ProbeG9.{ParamOK, RootSteps, SiteSteps, CZ, lemma_SL, theorem_I4, theorem_I4_param,
  g9_affine, g9_nat, g9_shifted}`, `Probe2Layout.{PTree, Blast, PieceKind, SiteLayout, BufFacts,
  PadFacts, lamK, la, K9, siteSteps_of_layout, blast_consumers, pad_stop, succ_upper_of_la}`,
  `SC.Phi.{PhiConst2, Filter.IsWalk, Filter.FGeom, Filter.FGeom2, Filter.FGeom.FG9s,
  Filter.FGeom.I4At, Layout2.layoutT0, Layout2.inheritLayout, K4.k4case2, K4.chainPath,
  Geo3.aMinus, Geo3.aPlus, Geo3.capHi, Geo3.capFi, Geo3.rhoN4, Geo3.ballLv}`,
  `SCAn.MVHol.{mvTaylor, mvhol_taylor, mvhol_block_coeffs, mvhol_hasFPowerSeriesOnBall}`,
  `SCAng.{sandI, IsCritOccTree, fwd, fwdV}`, `SC.Z12.{z12B, z12Ceps, phaseProd, expect, z12}`,
  `SCGen.Diagram`, `SC.Hrel.IsArm`, `SCPathCount.pcN1a`.
* Upstream sorry-free Defs/Stmts: `SC.Proj.*` (`SCProjDefs`), `SCGeom.{dneg, gammaG1, Jcap, armT,
  armsTo}` (`SCGeomDefs`), `SCLevels.{IsBackbone, zN5, capCntP, LVN5Stmt}` (`SCLevelsStmts`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset MeasureTheory
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj
open CritFPTAS.SC.Phi.Filter (IsWalk FGeom)

/-! ## 1. Tree positions, join-cancellation, witnesses, `(Z1)` weights, stopped roots -/

section RuleZ1

variable {n : ℕ}

/-- All positions (interior nodes and leaves) of a slot tree (`shortening.md:7`). -/
def allPos (T : PTree n) : Finset (Pos n) := nodes T ∪ leaves T

/-- Positions in `T` at or below `p` (`shortening.md:11`, "`w` below `v`", including equality). -/
def subPos (T : PTree n) (p : Pos n) : Finset (Pos n) :=
  (allPos T).filter (fun q => p <+: q)

/-- Regular block roots in the pre-shortening layout of `T⁰` (`shortening.md:13`). -/
def regRootsT0 (L b : ℕ) (T0 : PTree n) : Finset (Pos n) :=
  (((SC.Phi.Layout2.layoutT0 L b T0).filter (fun x => x.2 == PieceKind.regular)).map Prod.fst).toFinset

/-- All piece roots in the pre-shortening layout of `T⁰` (`projection.md:19`). -/
def pieceRootsT0 (L b : ℕ) (T0 : PTree n) : Finset (Pos n) :=
  ((SC.Phi.Layout2.layoutT0 L b T0).map Prod.fst).toFinset

/-- Number of distinct tree edges `e_v(A)` in the downward paths from `v` to `qs` (`shortening.md:76`). -/
def unionLenFrom (v : Pos n) (qs : List (Pos n)) : ℕ :=
  unionLen (qs.map (fun q => q.drop v.length))

/-- Vertex list `[u, lab [], …, lab p]` of the tree arm from pivot `u` to position `p` (`shortening.md:7`). -/
def armOf {V : Type*} (u : V) (lab : Pos n → Option V) (p : Pos n) : Option (List V) :=
  let pref := (List.range (p.length + 1)).map (fun k => lab (p.take k))
  match pref.mapM id with
  | some vs => some (u :: vs)
  | none => none

/-- The backbone segment from `v i` to `v o` (`geometry.md:14`). -/
def bbSeg {V : Type*} (v : ℕ → V) (i o : ℕ) : List V :=
  if i ≤ o then (List.range (o - i + 1)).map (fun k => v (i + k))
  else (List.range (i - o + 1)).map (fun k => v (i - k))

/-- Cancel immediate reversals at the join of `ar = A.reverse` and `κ` (`geometry.md:14`). -/
def cancelJoinAux {V : Type*} [DecidableEq V] : List V → List V → ℕ × List V
  | x :: x' :: ar, y :: y' :: kr =>
      if x = y ∧ x' = y' then
        let res := cancelJoinAux (x' :: ar) (y' :: kr)
        (res.1 + 1, res.2)
      else (0, (x :: x' :: ar).reverse ++ (y' :: kr))
  | ar, _ :: kr => (0, ar.reverse ++ kr)
  | ar, [] => (0, ar.reverse)

/-- Cancelled pair count `j` and reduced walk of `A` followed by `κ` (`geometry.md:14`, `shortening.md:7`). -/
def cancelJoin {V : Type*} [DecidableEq V] (A κ : List V) : ℕ × List V :=
  cancelJoinAux A.reverse κ

/-- A canonical shortest-path map on `G` (`geometry.md:14`, "append a canonical shortest route"). -/
def IsGeoMap {V : Type*} (G : SimpleGraph V) (geo : V → V → List V) : Prop :=
  ∀ x y : V, G.Reachable x y →
    IsWalk G (geo x y) ∧ (geo x y).head? = some x ∧ (geo x y).getLast? = some y ∧
    (((geo x y).length - 1 : ℕ) : ℕ∞) = G.edist x y ∧ (geo x y).Nodup

/-- Nonnatural proximity witness on a simple arm `A` from `v i` to `v o` (`geometry.md:14`, `shortening.md:7`). -/
def IsNonNatArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V)
    (geo : V → V → List V) (δ : ℝ) (C0 : ℕ) (i o : ℕ) (A : List V) : Prop :=
  o ≠ i ∧ IsWalk G A ∧ A.Nodup ∧ A.head? = some (v i) ∧ 2 ≤ A.length ∧
    (1 ≤ i → A[1]? ≠ some (v (i - 1))) ∧
    ∃ (w : V) (dg : ℕ), A.getLast? = some w ∧ G.edist w (v o) = (dg : ℕ∞) ∧
      (dg : ℝ) ≤ δ * ((A.length - 1 : ℕ) : ℝ) + (C0 : ℝ) ∧
      (cancelJoin A (geo w (v o))).2 ≠ bbSeg v i o

/-- Arms of length `r` from pivot `i` forming a `(G2)` witness to `o` (`geometry.md:14`). -/
def witArms {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℕ → V) (geo : V → V → List V) (δ : ℝ) (C0 i o r : ℕ) : Finset (List V) := by
  classical
  exact (Walks.pl G (v i) (v i)).filter (fun _ => False) ∪
    (univ.biUnion fun w : V => (Walks.pl G (v i) w).filter
      (fun A => A.length = r + 1 ∧ IsNonNatArm G v geo δ C0 i o A))

/-- The `(G2)` witness mass `K^{(r)}_{io}` on `T'_r` (`geometry.md:14–16`). -/
def witMassK {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℕ → V) (N d Cm Cdisp C0 : ℕ) (geo : V → V → List V) (δ : ℝ) (i o r : ℕ) : ℝ := by
  classical
  exact if i ≤ N ∧ o ≤ N ∧ 1 ≤ r ∧
      (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i then
    ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ)
  else 0

/-- Child-slot uniqueness of a tree realization ("accounted for once by child slots",
`projection.md:12`). -/
def RealizeInj {V : Type} (G : SimpleGraph V) (u : V) {n : ℕ} {T : PTree n}
    (R : Realize G u T) : Prop :=
  ∀ γ ∈ nodes T, ∀ i j : Fin (n + 1), ∀ w : V,
    R.lab (γ ++ [i]) = some w → R.lab (γ ++ [j]) = some w → i = j

/-- Witness predicate on positions of a realized tree `T0` at `C0 = 0` (`shortening.md:7`). -/
def IsWitness {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V)
    (geo : V → V → List V) (δ : ℝ) (i : ℕ) {T0 : PTree n} (R : Realize G (v i) T0)
    (w : Pos n) (o : ℕ) : Prop :=
  w ∈ allPos T0 ∧ ∃ A, armOf (v i) R.lab w = some A ∧ IsNonNatArm G v geo δ 0 i o A

/-- The shortening weight `W_v` of `(Z1)` (`shortening.md:9–11`), with `D_* = d^{3 B_last + 3}`. -/
def z1W (d Blast : ℕ) (lam : ℝ) (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (isWit : Pos n → ℕ → Prop) (v : Pos n) : ℝ := by
  classical
  exact ((d : ℝ) ^ (3 * Blast + 3)) *
    ∑ w ∈ subPos T0 v, ∑ o ∈ Ostar,
      if isWit w o then
        (mult o : ℝ) * (d : ℝ) ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ))
      else 0

/-- A regular root `v` is reached if every strict ancestor regular root passed (`shortening.md:13`). -/
def isReached (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n) : Prop :=
  v ∈ regRootsT0 L b T0 ∧ ∀ u ∈ regRootsT0 L b T0, u <+: v → u ≠ v → W u < θ u

/-- First stopped regular roots `𝒮` (`shortening.md:13`). -/
def stopSet (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) : Finset (Pos n) := by
  classical
  exact (regRootsT0 L b T0).filter (fun v => isReached L b T0 W θ v ∧ θ v ≤ W v)

/-- Boolean stop indicator of `𝒮` feeding `SC.Proj.shortAt` (`shortening.md:13`). -/
def stoppedFn (L b : ℕ) (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n) : Bool := by
  classical
  exact decide (v ∈ stopSet L b T0 W θ)

/-- Threshold-independent candidate stops `𝒮_{1/2} = {v reg root : W_v ≥ 1/2}` (`shortening.md:111`). -/
def halfSet (L b : ℕ) (T0 : PTree n) (W : Pos n → ℝ) : Finset (Pos n) := by
  classical
  exact (regRootsT0 L b T0).filter (fun v => (1 / 2 : ℝ) ≤ W v)

/-- Threshold validity: `θ v ∈ [1/2, 1]` (`shortening.md:13`). -/
def ThOK (θ : Pos n → ℝ) : Prop := ∀ v, (1 / 2 : ℝ) ≤ θ v ∧ θ v ≤ 1

/-- Ordinary-pivot multiplicity validity: `1 ≤ mult o ≤ 2` (`shortening.md:3`). -/
def MultOK (Ostar : Finset ℕ) (mult : ℕ → ℕ) : Prop := ∀ o ∈ Ostar, 1 ≤ mult o ∧ mult o ≤ 2

/-- Existence of a witness among all backbone pivots `0..N` (`shortening.md:161`). -/
def hasAllPathWitness (T0 : PTree n) (N : ℕ) (isWit : Pos n → ℕ → Prop) : Prop :=
  ∃ w ∈ allPos T0, ∃ o ∈ range (N + 1), isWit w o

/-- Number of leading vertices of `A` matching the forward backbone starting at `j`. -/
def initNatRunAux {V : Type*} [DecidableEq V] (v : ℕ → V) : ℕ → List V → ℕ
  | _, [] => 0
  | j, x :: xs => if x = v j then 1 + initNatRunAux v (j + 1) xs else 0

/-- Initial natural run length (in edges) of an arm `A` along the forward backbone from `v i`
(`shortening.md:32–34`). -/
def initNatRun {V : Type*} [DecidableEq V] (v : ℕ → V) (i : ℕ) (A : List V) : ℕ :=
  initNatRunAux v i A - 1

end RuleZ1

/-! ## 2. Complex interpolation `(Z4)` and complex coefficients (`shortening.md` §2–§2.1) -/

section InterpZ4

variable {n : ℕ}

/-- Fuel-bounded `(Z4)` recursion `f_v(w)` on block roots (`shortening.md:40–43`). -/
def z4fAux (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) (w : ℂ) : ℕ → Pos n → ℂ
  | 0, v => (tf (actT b T0 stopped st) σ ov v : ℂ)
  | fuel + 1, v =>
      match ov with
      | some (a, pa) =>
          if v = a then (pa : ℂ)
          else if isRegOf L b T0 stopped v = true then
            let f0v : ℂ := (tf (promAt T0 st) σ ov v : ℂ)
            f0v + w * (fullV (𝕜 := ℂ) L
              (fun s => z4fAux L b T0 stopped st ov σ w fuel (v ++ s)) - f0v)
          else (tf (actT b T0 stopped st) σ ov v : ℂ)
      | none =>
          if isRegOf L b T0 stopped v = true then
            let f0v : ℂ := (tf (promAt T0 st) σ none v : ℂ)
            f0v + w * (fullV (𝕜 := ℂ) L
              (fun s => z4fAux L b T0 stopped st none σ w fuel (v ++ s)) - f0v)
          else (tf (actT b T0 stopped st) σ none v : ℂ)

/-- The `(Z4)` complex prediction `f_v(w)` at full fuel `T0.mx + 1` (`shortening.md:40–43`). -/
def z4f (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) (w : ℂ) (v : Pos n) : ℂ :=
  z4fAux L b T0 stopped st ov σ w (T0.mx + 1) v

/-- Complex block transfer `A_s(w)` at regular root `r` using `(Z4)` inputs (`shortening.md:43`). -/
def z4bA (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (r s : Pos n) : ℂ :=
  if parS σu σ r then 0
  else blkA (𝕜 := ℂ) L (fun γ => z4f L b T0 stopped st ov σ w (r ++ γ)) (fun γ => σ (r ++ γ)) s

/-- Complex interior coefficient `c_γ(w)` at regular root `r` using `(Z4)` inputs (`shortening.md:43`). -/
def z4bC (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (r γ : Pos n) : ℂ :=
  if parS σu σ r then 0
  else blkC (𝕜 := ℂ) L (fun γ' => z4f L b T0 stopped st ov σ w (r ++ γ'))
    (fun γ' => σ (r ++ γ')) γ

/-- Complex route coefficient along the actual shortened tree, with fuel (`shortening.md:43`). -/
def z4expC (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) : ℕ → Pos n → Pos n → ℂ
  | 0, _, _ => 0
  | f + 1, r, z =>
      if r <+: z then
        if isRegOf L b T0 stopped r = true then
          if z.length < r.length + L then
            z4bC L b T0 stopped st ov σu σ w r (z.drop r.length)
          else if ov.map Prod.fst = some (z.take (r.length + L)) then 0
          else z4bA L b T0 stopped st ov σu σ w r ((z.take (r.length + L)).drop r.length) *
            z4expC L b T0 stopped st ov σu σ w f (z.take (r.length + L)) z
        else (lC (actT b T0 stopped st) σu σ r (z.drop r.length) : ℂ)
      else 0

/-- Complex `(K3)`/`(K4)` route coefficient `C_z(w)` (`shortening.md:43, 66`). -/
def z4C (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) : ℂ :=
  if z ∈ nodes (actT b T0 stopped st) then
    z4expC L b T0 stopped st ov σu σ w (z.length + 1) [] z
  else 0

/-- Complex transfer product `Q_a(w)` along regular blocks from `r` to `a`, with fuel (`shortening.md:43`). -/
def z4expQ (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) : ℕ → Pos n → Pos n → ℂ
  | 0, _, _ => 0
  | f + 1, r, a =>
      if r = a then 1
      else if r <+: a ∧ isRegOf L b T0 stopped r = true ∧ r.length + L ≤ a.length then
        z4bA L b T0 stopped st ov σu σ w r ((a.take (r.length + L)).drop r.length) *
          z4expQ L b T0 stopped st ov σu σ w f (a.take (r.length + L)) a
      else 0

/-- Complex transfer product `Q_a(w)` from the slot root (`shortening.md:43, 70`). -/
def z4Q (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (a : Pos n) : ℂ :=
  z4expQ L b T0 stopped st ov σu σ w (a.length + 1) [] a

/-- Complex short coefficient `K_Γ(g, w)` (`g = none` for `∞`, `some g₀` for finite stop, `shortening.md:66`). -/
def z4K (L b Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) : ℂ :=
  match g with
  | none => z4C L b T0 stopped st none σu σ w z
  | some g0 =>
      match SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => stopped p = true) with
      | .a => 0
      | .b => z4C L b T0 stopped st none σu σ w z
      | .d => z4C L b T0 stopped st none σu σ w z
      | .c => z4C L b T0 stopped st (some (k4a L Bbuf ω g0 J, pN n)) σu σ w z

/-- Complex `(K4)` stopped scalar `U(g, w)` (`shortening.md:70`). -/
def z4U (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) : ℂ :=
  match SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | .a => (z4f L b T0 stopped st none σ w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σ [] : ℂ))
  | .b => 0
  | .d => 0
  | .c =>
      let a := k4a L Bbuf ω g J
      (z4f L b T0 stopped st none σ w [] -
        z4f L b T0 stopped st (some (a, pN n)) σ w []) * ((1 - bv σu : ℝ) : ℂ) +
      z4Q L b T0 stopped st (some (a, pN n)) σu σ w a * (yT (pN n) σu σ a : ℂ)

/-- Pre-shortening short coefficient `K^0_Γ(g)` (`stopped = false`, cast to `ℂ`, `shortening.md:67`). -/
def z4KOrig (L b Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) : ℂ :=
  match g with
  | none => (k3C L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) none σu σ z : ℂ)
  | some g0 =>
      (k4C L b Bbuf ω g0 T0 J (fun _ => False) (promAt T0 st)
        (isRegOf L b T0 (fun _ => false)) σu σ z : ℂ)

/-- Pre-shortening stopped scalar `U^0(g)` (`stopped = false`, cast to `ℂ`, `shortening.md:67`). -/
def z4UOrig (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) : ℂ :=
  (k4U L b Bbuf ω g T0 J (fun _ => False) (promAt T0 st)
    (isRegOf L b T0 (fun _ => false)) σu σ : ℂ)

/-- Switch difference `Δ_Γ(g, w) = K_Γ(g, w) − K_Γ(∞, w)` (`shortening.md:66`). -/
def z4Delta (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) : ℂ :=
  z4K L b Bbuf ω (some g) T0 J stopped st σu σ w z -
    z4K L b Bbuf ω none T0 J stopped st σu σ w z

/-- Pre-shortening switch difference `Δ^0_Γ(g)` (`shortening.md:66`). -/
def z4DeltaOrig (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) : ℂ :=
  z4KOrig L b Bbuf ω (some g) T0 J st σu σ z - z4KOrig L b Bbuf ω none T0 J st σu σ z

/-- Shortening change `D_O K_Γ(g, w) = K_Γ(g, w) − K^0_Γ(g)` (`shortening.md:67`). -/
def z4DO_K (L b Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) : ℂ :=
  z4K L b Bbuf ω g T0 J stopped st σu σ w z - z4KOrig L b Bbuf ω g T0 J st σu σ z

/-- Shortening change of a switch difference `D_O Δ_Γ(g, w)` (`shortening.md:105`). -/
def z4DO_Delta (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) : ℂ :=
  z4Delta L b Bbuf ω g T0 J stopped st σu σ w z - z4DeltaOrig L b Bbuf ω g T0 J st σu σ z

/-- Shortening change of the stopped scalar `D_O U(g, w)` (`shortening.md:72, 105`). -/
def z4DO_U (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) : ℂ :=
  z4U L b Bbuf ω g T0 J stopped st σu σ w - z4UOrig L b Bbuf ω g T0 J st σu σ

/-- Shortening change of the scalar forecast `D_O t_x(w)` (`shortening.md:72, 105`). -/
def z4DO_f (L b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) (σ : Pos n → Bool) (w : ℂ) : ℂ :=
  z4f L b T0 stopped st none σ w [] - (tf (promAt T0 st) σ none [] : ℂ)

/-- Terminal status difference `∇_q F = F(st[q←1]) − F(st[q←0])` (`shortening.md:75`). -/
def nablaQ (F : (Pos n → Bool) → ℂ) (st : Pos n → Bool) (q : Pos n) : ℂ :=
  F (Function.update st q true) - F (Function.update st q false)

/-- The prescribed switch route endpoint `P_g` (`k4a` in the switch case, `shortening.md:66`). -/
def switchRoute (L Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)) : Pos n :=
  k4a L Bbuf ω g J

/-- Effective route-union length `|Γ ∪ P_g|` (`shortening.md:66, 70`). -/
def switchUnionLen (L Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)) (Γ : List (Pos n)) : ℕ :=
  unionLen (switchRoute L Bbuf ω g J :: Γ)

end InterpZ4

/-! ## 3. Section 3 difference-sum objects (`shortening.md:103–130`) -/

section SumsZ8Z11

/-- The four label kinds summed in `(Z8)`–`(Z10)` (`shortening.md:105`). -/
inductive ShortLabel (n : ℕ) : Type
  | unswitched (z : Pos n) (q : Option (Pos n))
  | switchDiff (z : Pos n) (q : Option (Pos n)) (g : ℕ)
  | stoppedLink (g : ℕ)
  | forecast
  deriving DecidableEq

namespace ShortLabel

variable {n : ℕ}

/-- Trajectory route list `Γ` of a label (empty for `stoppedLink` and `forecast`, `shortening.md:66`). -/
def routes : ShortLabel n → List (Pos n)
  | .unswitched z none => [z]
  | .unswitched z (some q) => [z, q]
  | .switchDiff z none _ => [z]
  | .switchDiff z (some q) _ => [z, q]
  | .stoppedLink _ => []
  | .forecast => []

/-- Route edge count `m₀ = |Γ|` (`shortening.md:66`). -/
def m0 (ℓ : ShortLabel n) : ℕ := unionLen ℓ.routes

/-- Distance cost `g` (zero for unswitched and forecast, `shortening.md:105`). -/
def gDist : ShortLabel n → ℕ
  | .unswitched _ _ => 0
  | .switchDiff _ _ g => g
  | .stoppedLink g => g
  | .forecast => 0

/-- Effective length `m` of `(Z10)` (`shortening.md:119`). -/
def mEff (L Bbuf : ℕ) (ω : ℝ) (J : ℕ → Fin (n + 1)) : ShortLabel n → ℕ
  | .unswitched z none => unionLen [z]
  | .unswitched z (some q) => unionLen [z, q]
  | .switchDiff z none g => switchUnionLen L Bbuf ω g J [z]
  | .switchDiff z (some q) g => switchUnionLen L Bbuf ω g J [z, q]
  | .stoppedLink g => (switchRoute L Bbuf ω g J).length
  | .forecast => 0

end ShortLabel

/-- The weighted label sum of `(Z8)` (`shortening.md:106`). -/
def z8Sum {α : Type*} (c : ℝ) (labs : Finset α) (m0 g : α → ℕ) (Dsup : α → ℝ) : ℝ :=
  ∑ ℓ ∈ labs, Real.exp (c * ((m0 ℓ : ℝ) + g ℓ)) * Dsup ℓ

/-- The single-row `L¹ + L²` sum of `(Z9)` (`shortening.md:114–117`). -/
def z9RowSum {α : Type*} (d : ℕ) (c' : ℝ) (R : ℕ) (labs : Finset α) (m0 g : α → ℕ)
    (Dsup : α → ℝ) : ℝ :=
  ∑ ℓ ∈ labs, Real.exp (c' * ((R : ℝ) + m0 ℓ + g ℓ)) *
    (Dsup ℓ + (d : ℝ) ^ (m0 ℓ) * (Dsup ℓ) ^ 2)

/-- Positive diagram sum with a changed vertex `v` in `(Z11)` (`shortening.md:126`). -/
def z11DiagSum {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    (D : SCGen.Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (v : ι) (Dsup : Λ → ℝ) : ℝ :=
  ∑ x, Dsup x * (D.pin v x).massOn ℓ₀ T

/-- Positive diagram sum with a changed preceding stopped link at an injective shift (`shortening.md:128`). -/
def z11LinkSum {ι Λ I J : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype I] [DecidableEq I] (D : SCGen.Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (v : ι)
    (piv : Λ → I) (shift : I → J) (Dlink : J → ℝ) : ℝ :=
  ∑ i, Dlink (shift i) *
    ∑ x ∈ univ.filter (fun x => piv x = i), D.μ v x * (D.pin v x).massOn ℓ₀ T

end SumsZ8Z11

/-! ## 4. Section 4 Taylor contours and threshold Fourier representation (`shortening.md:132–162`) -/

section Section4

/-- Canonical bijection between depth-`L` shell words and `Fin ((n + 1) ^ L)`. -/
def shellEquiv (n L : ℕ) : ShellIx n L ≃ Fin ((n + 1) ^ L) :=
  Fintype.equivFinOfCardEq (by simp [ShellIx])

/-- The depth-`L` block update `fullV` on `ℂ^{(n+1)^L}` (`shortening.md:136`). -/
def psiBlock (n L : ℕ) (x : Fin ((n + 1) ^ L) → ℂ) : ℂ :=
  fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => x (shellEquiv n L s)))

/-- Ordered forest contour of recursive continued-regular `(Z4)` calls (`shortening.md:136`). -/
inductive TContour (N : ℕ) : Type
  | reg (mask : Finset (Fin N)) (children : List (Fin N × TContour N)) : TContour N

mutual
/-- Total Taylor order spent by a contour: each call spends `1` plus children (`shortening.md:136`). -/
def TContour.order {N : ℕ} : TContour N → ℕ
  | .reg _ cs => 1 + TContour.orderList cs

/-- Sum of Taylor orders across a child list (`shortening.md:136`). -/
def TContour.orderList {N : ℕ} : List (Fin N × TContour N) → ℕ
  | [] => 0
  | (_, c) :: cs => c.order + TContour.orderList cs
end

mutual
/-- Total number of block nodes (hence recursive calls) in a contour (`shortening.md:136`). -/
def TContour.nodeCount {N : ℕ} : TContour N → ℕ
  | .reg _ cs => 1 + TContour.nodeCountList cs

/-- Sum of node counts across a child list (`shortening.md:136`). -/
def TContour.nodeCountList {N : ℕ} : List (Fin N × TContour N) → ℕ
  | [] => 0
  | (_, c) :: cs => c.nodeCount + TContour.nodeCountList cs
end

mutual
/-- Every recursive child index belongs to the node's continued-child `mask` (`shortening.md:136`). -/
def TContour.wellFormed {N : ℕ} : TContour N → Prop
  | .reg mask cs => TContour.wellFormedList mask cs

/-- List helper for `TContour.wellFormed`. -/
def TContour.wellFormedList {N : ℕ} (mask : Finset (Fin N)) : List (Fin N × TContour N) → Prop
  | [] => True
  | (j, c) :: cs => j ∈ mask ∧ c.wellFormed ∧ TContour.wellFormedList mask cs
end

/-- Total threshold tests in a contour (at most `N` shell children per node, `shortening.md:134`). -/
def TContour.testCount {N : ℕ} (c : TContour N) : ℕ := N * c.nodeCount

/-- Known constant base input vector at node `v` for continued-child mask `mask` (`shortening.md:136`). -/
def contourBaseVal {n : ℕ} (L b : ℕ) (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) (v : Pos n) (mask : Finset (Fin ((n + 1) ^ L)))
    (j : Fin ((n + 1) ^ L)) : ℂ :=
  let u := v ++ ((shellEquiv n L).symm j).1
  match ov with
  | some (a, pa) =>
      if u = a then (pa : ℂ)
      else if j ∈ mask ∨ u ∉ regRootsT0 L b T0 then (tf (promAt T0 st) σ ov u : ℂ)
      else (tf (actT b T0 (fun p => decide (p = u)) st) σ ov u : ℂ)
  | none =>
      if j ∈ mask ∨ u ∉ regRootsT0 L b T0 then (tf (promAt T0 st) σ none u : ℂ)
      else (tf (actT b T0 (fun p => decide (p = u)) st) σ none u : ℂ)

mutual
/-- Formula value of a contour at `v`, independent of `stopped` (`shortening.md:136`). -/
def TContour.val {n : ℕ} (L b : ℕ) (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) : Pos n → TContour ((n + 1) ^ L) → ℂ
  | v, .reg mask [] =>
      psiBlock n L (contourBaseVal L b T0 st ov σ v mask) - (tf (promAt T0 st) σ ov v : ℂ)
  | v, .reg mask (hd :: tl) =>
      let cs := hd :: tl
      SCAn.MVHol.mvTaylor (psiBlock n L) (contourBaseVal L b T0 st ov σ v mask) cs.length
        (fun a => Pi.single (cs.get a).1 (1 : ℂ)) *
      TContour.valList L b T0 st ov σ v cs

/-- Product of child contour values (`shortening.md:136`). -/
def TContour.valList {n : ℕ} (L b : ℕ) (T0 : PTree n) (st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (v : Pos n) :
    List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)) → ℂ
  | [] => 1
  | (j, c) :: cs =>
      c.val L b T0 st ov σ (v ++ ((shellEquiv n L).symm j).1) *
        TContour.valList L b T0 st ov σ v cs
end

mutual
/-- Admissibility of a contour on `T⁰` (every visited node is a non-overridden regular root of `T⁰`,
independent of `stopped`, `shortening.md:136`). -/
def TContour.admT0 {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) :
    Pos n → TContour ((n + 1) ^ L) → Prop
  | v, .reg _ cs =>
      v ∈ regRootsT0 L b T0 ∧ ov.map Prod.fst ≠ some v ∧
      TContour.admT0List L b T0 ov v cs

/-- List helper for `TContour.admT0`. -/
def TContour.admT0List {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) (v : Pos n) :
    List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)) → Prop
  | [] => True
  | (j, c) :: cs =>
      c.admT0 L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∧
        TContour.admT0List L b T0 ov v cs
end

mutual
/-- Consistency of a contour's shell masks with the actual stop indicator `stopped` (`shortening.md:138`). -/
def TContour.consistent {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) : Pos n → TContour ((n + 1) ^ L) → Prop
  | v, .reg mask cs =>
      isRegOf L b T0 stopped v = true ∧ ov.map Prod.fst ≠ some v ∧
      (∀ j : Fin ((n + 1) ^ L),
        let u := v ++ ((shellEquiv n L).symm j).1
        j ∈ mask ↔ (isRegOf L b T0 stopped u = true ∧ ov.map Prod.fst ≠ some u)) ∧
      TContour.consistentList L b T0 stopped ov v cs

/-- List helper for `TContour.consistent`. -/
def TContour.consistentList {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (v : Pos n) :
    List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)) → Prop
  | [] => True
  | (j, c) :: cs =>
      c.consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm j).1) ∧
        TContour.consistentList L b T0 stopped ov v cs
end

mutual
/-- Tested regular roots required to pass (`W u < θ u`) by a contour (`shortening.md:138–140`). -/
def TContour.reqPass {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) :
    Pos n → TContour ((n + 1) ^ L) → Finset (Pos n)
  | v, .reg mask cs =>
      (mask.image (fun j => v ++ ((shellEquiv n L).symm j).1)).filter
        (fun u => u ∈ regRootsT0 L b T0 ∧ ov.map Prod.fst ≠ some u) ∪
      TContour.reqPassList L b T0 ov v cs

/-- List helper for `TContour.reqPass`. -/
def TContour.reqPassList {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) (v : Pos n) :
    List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)) → Finset (Pos n)
  | [] => ∅
  | (j, c) :: cs =>
      c.reqPass L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∪
        TContour.reqPassList L b T0 ov v cs
end

mutual
/-- Tested regular roots required to stop (`W u ≥ θ u`) by a contour (`shortening.md:138–140`). -/
def TContour.reqFail {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) :
    Pos n → TContour ((n + 1) ^ L) → Finset (Pos n)
  | v, .reg mask cs =>
      ((univ \ mask).image (fun j => v ++ ((shellEquiv n L).symm j).1)).filter
        (fun u => u ∈ regRootsT0 L b T0 ∧ ov.map Prod.fst ≠ some u) ∪
      TContour.reqFailList L b T0 ov v cs

/-- List helper for `TContour.reqFail`. -/
def TContour.reqFailList {n : ℕ} (L b : ℕ) (T0 : PTree n) (ov : Option (Pos n × ℝ)) (v : Pos n) :
    List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)) → Finset (Pos n)
  | [] => ∅
  | (j, c) :: cs =>
      c.reqFail L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∪
        TContour.reqFailList L b T0 ov v cs
end

/-- Smooth threshold density conditions (matches `PhiConst2.Ok`, `shortening.md:13, 140`). -/
def ThDensOK (ρ : ℝ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k ρ) ∧ (∀ x, 0 ≤ ρ x) ∧
    (∀ x, ρ x ≠ 0 → (1 / 2 : ℝ) ≤ x ∧ x ≤ 1) ∧
    ∫ x in Set.Icc (1 / 2 : ℝ) 1, ρ x = 1

/-- Threshold CDF `F(x) = ∫_{-∞}^x ρ(t) dt` (`shortening.md:140`). -/
def thCDF (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Set.Iic x, ρ t

/-- Threshold tail `1 - F(x)` (`shortening.md:140`). -/
def thTail (ρ : ℝ → ℝ) (x : ℝ) : ℝ := 1 - thCDF ρ x

end Section4

/-! ## 5. Upstream interfaces (`LOCAL_WORKFLOW §4c`) -/

section Interfaces

/-- **INTERFACE-PENDING: `(G2)`** (SC-GEOMETRY, `proof/geometry.md:14–22`; deferred in
`SCGEOM-design.md:297` until SC-SHORTENING witness objects are frozen). -/
def G2Iface (d Cm Cdisp C0 : ℕ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
      ∀ (geo : V → V → List V), IsGeoMap G geo →
      (∀ r : ℕ, 1 ≤ r →
        ∑ i ∈ range (N + 1), ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
          C * (1 + (r : ℝ)) ^ C * (d : ℝ) ^ (δ * r) * SCLevels.zN5 G d (SCLevels.bbList v N)) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ o ∈ range (N + 1),
        ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
          C * (d : ℝ) ^ (-((SCGeom.gammaG1 Cm - δ) * r))) ∧
      (∀ Rmax : ℕ,
        ∑ i ∈ range (N + 1),
          (∑ r ∈ Icc 1 Rmax, Real.exp (κ * r) *
            ∑ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r) ^ 2 ≤
          C * SCLevels.zN5 G d (SCLevels.bbList v N))

/-- **INTERFACE (frozen upstream `scgeom`)**: `SCGeom.g5_root` (`SCGeomNodes.lean:245`, frozen
sha256 `d65833f6b80f1773eaa81f65736c8257d4c78e639d83e12d808ad0eb4ef368cd`), verbatim at `Type`. -/
def IfG5Root : Prop :=
  ∀ {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    {γ L Cf Csf Cpc : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCsf : 0 ≤ Csf)
    (hCpc : 0 ≤ Cpc) (D : SCGen.Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z) (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * SCGeom.dneg L (γ * m x))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * SCGeom.dneg L (γ / 2 * B)),
    ∑ ℓ, D.μ R ℓ * ((D.pin R ℓ).massOn ℓ₀ T) ^ 2 ≤
      Cf ^ (2 * T.card) * Csf * Cpc * Z * SCGeom.dneg L (γ / 2 * (∑ x ∈ T, m x - m R))

/-- **INTERFACE (frozen upstream `scgeom`)**: `SCGeom.g5_chain` (`SCGeomNodes.lean:280`, frozen
sha256 `d65833f6b80f1773eaa81f65736c8257d4c78e639d83e12d808ad0eb4ef368cd`), verbatim at `Type`. -/
def IfG5Chain : Prop :=
  ∀ {ι Λ P I : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    {γ c₁ L Cf Cb Cpc Csf Cq7 : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (D : SCGen.Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * SCGeom.dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * SCGeom.dneg L (γ * t j))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * SCGeom.dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * SCGeom.dneg L (c₁ * (m R + B)) * Z)
    (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ))
    (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * SCGeom.dneg L (γ * m (u (Fin.last n))))
    (hÃb : ∀ x, ∑ p, Ã x p * SCGeom.dneg L (t (Fin.last n)) ≤ Cb),
    ∑ x, D.μ (u 0) x * ((D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      (Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        SCGeom.dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x)

/-- **INTERFACE (frozen upstream `scgeom`)**: `SCGeom.g5_second_chain` (`SCGeomNodes.lean:388`,
frozen sha256 `d65833f6b80f1773eaa81f65736c8257d4c78e639d83e12d808ad0eb4ef368cd`), verbatim at `Type`. -/
def IfG5SecondChain : Prop :=
  ∀ {ι Λ P I J : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
    [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {γ c₁ L Cf Cb Cpc Csf Cq7 Cpiv : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hc₁ : 0 < c₁) (hc₁γ : c₁ ≤ γ / 2) (hL : 0 ≤ L)
    (hCf : 1 ≤ Cf) (hCb : 1 ≤ Cb) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf) (hCq7 : 0 ≤ Cq7)
    (hCpiv : 0 ≤ Cpiv)
    (D : SCGen.Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ x ∈ T, D.Periodic x → x ∈ C)
    (hR : R ∈ C) (m : ι → ℝ) (hm : ∀ x, 0 ≤ m x) (B Z : ℝ) (hBdef : B = ∑ x ∈ C.erase R, m x)
    (hZ : 0 ≤ Z)
    (n : ℕ) (u : Fin (n + 1) → ι) (hu_inj : Function.Injective u) (huT : ∀ j, u j ∈ T)
    (huC : ∀ j, u j ∉ C) (hstep : ∀ j : Fin n, D.π (u j.castSucc) = u j.succ)
    (hlast : D.π (u (Fin.last n)) = R)
    (t : Fin (n + 1) → ℝ) (ht : ∀ j, 0 ≤ t j)
    (aoff : ι → ℝ) (haoff : ∀ x ∈ T \ C, D.FwdBd x (aoff x))
    (haoffr : ∀ x ∈ T \ C, aoff x ≤ Cf * SCGeom.dneg L (γ * m x))
    (hbwd : ∀ j y, ∑ ℓ, D.A (u j) y ℓ * D.μ (D.π (u j)) ℓ ≤ Cb * SCGeom.dneg L (γ * t j))
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * SCGeom.dneg L (γ / 2 * B))
    (pivR : Λ → I)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * SCGeom.dneg L (c₁ * (m R + B)) * Z)
    (pref : Λ → P) (piv : P → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (Ã : Λ → P → ℝ) (hÃ0 : ∀ x p, 0 ≤ Ã x p)
    (hrel : ∀ x ℓ, D.A (u (Fin.last n)) x ℓ ≤ Ã x (pref ℓ))
    (hÃa : ∀ p, ∑ x, D.μ (u (Fin.last n)) x * Ã x p ≤ Cf * SCGeom.dneg L (γ * m (u (Fin.last n))))
    (hÃb : ∀ x, ∑ p, Ã x p * SCGeom.dneg L (t (Fin.last n)) ≤ Cb)
    (pivv : Λ → J) (hpivv : ∀ i, ∑ x ∈ univ.filter (fun x => pivv x = i), D.μ (u 0) x ≤ Cpiv),
    ∑ i, (∑ x ∈ univ.filter (fun x => pivv x = i),
        D.μ (u 0) x * (D.pin (u 0) x).massOn ℓ₀ T) ^ 2 ≤
      Cpiv * ((Cf ^ 2 * Cb) ^ T.card * (Csf * Cpc + Cq7) * Z *
        SCGeom.dneg L (γ * c₁ / 2 * ∑ x ∈ T, m x))

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.k1_holo` (`SCProjNodes.lean:146`, sha256
`6319aec2141deef464f4a21e9569f68be50a7576af106318568511fdbf1c635f`), verbatim. -/
def IfK1Holo (n : ℕ) : Prop :=
  ∀ α : ℝ, α < 1 → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
    (∀ (τ : Pos n → Bool) (s : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s)
        (Metric.ball (neut n L) r) ∧
      (∀ x ∈ Metric.ball (neut n L) r, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n (α * L)) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
        ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z)
        (Metric.ball (neut n L) r) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
        ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z) x‖ ≤ M) ∧
    (DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
        (Metric.ball (neut n L) r) ∧
      ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
        ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M) ∧
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ y ∈ SCAng.sandI (n + 1) b,
      ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.k1_ofReal` (`SCProjNodes.lean:169`, sha256
`6319aec2…`), verbatim. -/
def IfK1OfReal (n : ℕ) : Prop :=
  ∀ (h : ℕ) (t : Pos n → ℝ),
    fullV (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) = (fullV (𝕜 := ℝ) h t : ℂ) ∧
    (∀ (τ : Pos n → Bool) (s : Pos n),
      blkA (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ s = (blkA (𝕜 := ℝ) h t τ s : ℂ)) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      blkC (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) σ z = (blkC (𝕜 := ℝ) h t σ z : ℂ))

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.k6` (`SCProjNodes.lean:626`, sha256
`6319aec2…`), verbatim. -/
def IfK6 (n : ℕ) : Prop :=
  ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
    ∃ C : ℝ, 0 ≤ C ∧ K6All n α L b C

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.k5` (`SCProjNodes.lean:451`, sha256
`6319aec2…`), verbatim. -/
def IfK5 (n : ℕ) : Prop :=
  ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
    ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 → ∀ (g : ℕ) (T0 : PTree n) (stopped : Pos n → Bool),
      StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (J : ℕ → Fin (n + 1)) (σu : Bool)
      (σ : Pos n → Bool),
      |k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
          (isRegOf L b T0 stopped) σu σ| ≤
        CK5 n L Bbuf * dpow n (α * (1 - ω) * g)

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.layout_pieces_ok` (`SCProjNodes.lean:233`,
sha256 `6319aec2…`), verbatim. -/
def IfLayoutPiecesOK (n : ℕ) : Prop :=
  ∀ {L b : ℕ}, 1 ≤ L → 2 ≤ b → ∀ (T0 : PTree n) (stopped : Pos n → Bool),
    StopOK L b T0 stopped → ∀ st : Pos n → Bool,
    PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped)

/-- **INTERFACE (skeleton-final `scproj`)**: `SC.Proj.k4c_reach` (`SCProjNodes.lean:242`, sha256
`6319aec2…`), verbatim. -/
def IfK4cReach (n : ℕ) : Prop :=
  ∀ {L b Bbuf : ℕ}, 1 ≤ L → ∀ {ω : ℝ} {g : ℕ} {T0 : PTree n} {J : ℕ → Fin (n + 1)}
    {stopped : Pos n → Bool},
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
    Reach L (isRegOf L b T0 stopped) (k4a L Bbuf ω g J)

/-- **INTERFACE (skeleton-final `sclevels`)**: `SCLevels.LVN5Stmt` (`SCLevelsStmts.lean:87`, sha256
`101ce954937edbbb38a14e3be896b0cd22b22df249f25adf79e95341d4d88337`), verbatim by abbreviation. -/
abbrev LVN5Iface (d : ℕ) : Prop := SCLevels.LVN5Stmt d

end Interfaces

/-! ## 6. Concrete geometric input bundle for `SC-SHORTENING.I4` (`G9-VERDICT` §2, §7 P3) -/

/-- The geometric data of one reached root `y ≠ []` on a realized genuine tree (`G9-VERDICT` S1–S3). -/
structure ReachedRootGeom {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V)
    (geo : V → V → List V) {n : ℕ} (L b B Bbuf : ℕ) (δ ω : ℝ) (i o : ℕ)
    (T0 : PTree n) (R : Realize G (v i) T0) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (θ : Pos n → ℝ) (lam : ℝ) (y : Pos n) (wy : V) (g : ℕ) (offBackbone : Prop) : Prop where
  /-- `o` is a tested ordinary pivot distinct from `i` (`shortening.md:3`). -/
  ho_mem : o ∈ Ostar
  ho_ne : o ≠ i
  /-- `y` is a reached non-root regular root, with passed parent regular root `v'` at distance `L`. -/
  hy_mem : y ∈ allPos T0
  hy_ne : y ≠ []
  hpar : ∃ v' ∈ regRootsT0 L b T0, v' <+: y ∧ y.length - v'.length = L ∧
    z1W (n + 1) B lam T0 Ostar mult (IsWitness G v geo δ i R) v' < θ v'
  /-- The tree arm from `v i` to `y` (ending at `wy`) is a simple forward arm satisfying `(D4*)`/`(K4)`. -/
  harm : ∃ arm : List V,
    armOf (v i) R.lab y = some arm ∧ IsWalk G arm ∧ arm.Nodup ∧
    arm.head? = some (v i) ∧ arm.length = y.length + 2 ∧
    (1 ≤ i → arm[1]? ≠ some (v (i - 1))) ∧ arm.getLast? = some wy ∧
    G.Reachable wy (v o) ∧
    (offBackbone → arm[1]? ≠ some (v (i + 1)) ∧ (1 ≤ i → arm[1]? ≠ some (v (i - 1)))) ∧
    (¬ offBackbone → i < o → g ≤ o - i) ∧
    (¬ offBackbone → (initNatRun v i arm : ℝ) + (4 * Bbuf + 4 : ℝ) ≤ (1 - ω) * g)

/-- The geometric data of one site `s` on a genuine retained trajectory (`G9-VERDICT` S4). -/
structure GenuineSiteGeom {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V)
    (geo : V → V → List V) {n : ℕ} (L b B Bbuf : ℕ) (δ ω : ℝ) (i o : ℕ)
    (T0 : PTree n) (R : Realize G (v i) T0) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (θ : Pos n → ℝ) (lam : ℝ) (s : Pos n) (ws : V) (g : ℕ) (offBackbone : Prop) : Prop where
  /-- Piece root `y` of `s` within `B + 1` steps, satisfying the graph triangle inequality and
  either `y = []` or `ReachedRootGeom`. -/
  hpiece : ∃ (y : Pos n) (wy : V),
    y <+: s ∧ s.length - y.length ≤ B + 1 ∧ R.lab s = some ws ∧ R.lab y = some wy ∧
    G.Reachable ws (v o) ∧ G.Reachable wy (v o) ∧
    G.edist wy (v o) ≤ G.edist ws (v o) + ((s.length - y.length : ℕ) : ℕ∞) ∧
    (y = [] ∨ ReachedRootGeom G v geo L b B Bbuf δ ω i o T0 R Ostar mult θ lam y wy g offBackbone)

/-- Every stopped position is a regular root of `T⁰` (allows stopping at `[]` as well as `StopOK`). -/
def StopRootsOK {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool) : Prop :=
  ∀ r, stopped r = true → (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0

/-- Valid `(K4)` override for `(Z4)`–`(Z7)`: either `none`, or `some (a, 1/d)` at a reached shell. -/
def OvOK {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool) (ov : Option (Pos n × ℝ)) :
    Prop :=
  ∀ a pa, ov = some (a, pa) → pa = pN n ∧ Reach L (isRegOf L b T0 stopped) a

/-- Position `v` is not strictly below an active `(K4)` override `a`. -/
def NotBelowOv {n : ℕ} (ov : Option (Pos n × ℝ)) (v : Pos n) : Prop :=
  ∀ a pa, ov = some (a, pa) → ¬ (a <+: v ∧ a ≠ v)

/-! ## 7. Target statement abbreviations (`Prop`s for consumers) -/

/-- Target shape for `(Z2)` (`shortening.md:15–22`; consumed by `SC-STOPS` `Z2Iface`, `(Z9)`, `(Z10)`). -/
def Z2Stmt (n Cm Cp Cdisp Blast : ℕ) : Prop :=
  2 ≤ n + 1 → 1 ≤ Cm → 1 ≤ Cp → G2Iface (n + 1) Cm Cdisp 0 →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (lam a : ℝ), 0 < lam → lam < 1 → 0 < a →
      lam * Real.log (n + 1 : ℕ) + 2 * a * (Cp : ℝ) < κ →
      lam * Real.log (n + 1 : ℕ) + 2 * a * (Cp : ℝ) <
        (SCGeom.gammaG1 Cm - δ) * Real.log (n + 1 : ℕ) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
          ∀ (geo : V → V → List V), IsGeoMap G geo →
          ∃ bstar : ℕ → ℝ, (∀ i, 0 ≤ bstar i) ∧
            (∑ i ∈ range (N + 1), bstar i ^ 2 ≤
              C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) ∧
            ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ), Ostar ⊆ range (N + 1) → MultOK Ostar mult →
            ∀ (T0 : ℕ → PTree n) (Rlab : ∀ i, Realize G (v i) (T0 i)) (rho : ℕ → ℕ),
              (∀ i ≤ N, RealizeInj G (v i) (Rlab i)) →
              (∀ i ≤ N, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i),
                ((w.length + 1 - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i), w.length ≤ rho i) →
              (∀ i ≤ N, Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                  bstar i) ∧
              ∑ i ∈ range (N + 1), Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                  C * (Ostar.card : ℝ)

/-- Target shape for `(Z3)` (`shortening.md:24–28, 111`). -/
def Z3Stmt (n : ℕ) : Prop :=
  ∀ (Blast L b : ℕ) (lam : ℝ), 0 < lam → lam < 1 → 2 ≤ n + 1 →
    ∀ (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop)
      (θ : Pos n → ℝ), ThOK θ → MultOK Ostar mult →
      let W := z1W (n + 1) Blast lam T0 Ostar mult isWit
      let S := stopSet L b T0 W θ
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → ¬ (y₁ <+: y₂)) ∧
      (∀ v : Pos n,
        ∑ y ∈ S.filter (fun y => v <+: y),
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2 * W v) ∧
      (∀ v ∈ S,
        ∑ y ∈ S.filter (fun y => v <+: y),
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) = 1) ∧
      (∀ v ∈ regRootsT0 L b T0, W v < θ v →
        ∑ y ∈ S.filter (fun y => v <+: y),
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤ 2) ∧
      (∀ (v : Pos n) (R : ℕ),
        ∑ y ∈ (halfSet L b T0 W).filter (fun y => v <+: y ∧ y.length - v.length ≤ R),
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - v.length : ℕ) : ℝ)) ≤
          2 * (1 + (R : ℝ)) * W v)

/-- Target shape for `SC-SHORTENING.I4` (`shortening.md:30–34`; `G9-VERDICT` §7 P3). -/
def I4Stmt (n : ℕ) : Prop :=
  ∀ (L b B Bbuf : ℕ) (δ ω lam : ℝ), 2 ≤ n + 1 → 1 ≤ L → Blast L b ≤ B →
    ProbeG9.ParamOK δ ω → 0 < lam → lam < 1 →
    ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V) (geo : V → V → List V),
      IsGeoMap G geo → ∀ (i o : ℕ) (T0 : PTree n) (R : Realize G (v i) T0)
      (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : Pos n → ℝ),
      ThOK θ → MultOK Ostar mult →
      ∀ (s : Pos n) (ws : V) (g : ℕ) (offBackbone : Prop),
        GenuineSiteGeom G v geo L b B Bbuf δ ω i o T0 R Ostar mult θ lam s ws g offBackbone →
        ∀ (ds : ℕ), G.edist ws (v o) = (ds : ℕ∞) →
          δ * ((s.length + 1 : ℕ) : ℝ) - ProbeG9.CZ δ (B + 1) ≤ (ds : ℝ)

/-- Target shape for `(G9)` slope-form discharge (`shortening.md:34`, `SCGeomShape:179`, `FG9s`). -/
def G9SlopeStmt (n : ℕ) : Prop :=
  ∀ (K : SC.Phi.PhiConst2), K.Ok → 2 ≤ n + 1 →
    ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V) (geo : V → V → List V),
      IsGeoMap G geo → ∀ (i o : ℕ) (T0 : PTree n) (R : Realize G (v i) T0)
      (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : Pos n → ℝ),
      ThOK θ → MultOK Ostar mult →
      ∀ (s : Pos n) (ws : V) (g m : ℕ) (offBackbone : Prop),
        GenuineSiteGeom G v geo K.Lblk K.bblk K.Blast K.Bbuf K.deltaZ1 K.omegaK4 i o T0 R Ostar
          mult θ lam s ws g offBackbone →
        (∃ ds : ℕ, G.edist ws (v o) = (ds : ℕ∞) ∧ ds ≤ m + K.Dc) →
        K.deltaZ1 * ((s.length + 1 : ℕ) : ℝ) ≤ (m : ℝ) + K.Dc + K.CZ ∧
        SC.Phi.Filter.FGeom.FG9s K.S9 K.K9 m (s.length + 1) ∧
        ((s.length + 1 : ℕ) : ℝ) ≤ (K.S9 : ℝ) * ((m : ℝ) + (K.K9 : ℝ))

/-- Target shape for `(Z4)` at `w = 1` (`shortening.md:40–44`; consumed by `K-ID`). -/
def Z4AtOneStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1OfReal n → IfLayoutPiecesOK n → IfK4cReach n →
  ∀ (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool)
    (J : ℕ → Fin (n + 1)) (σu : Bool) (σ : Pos n → Bool),
    1 ≤ L → 2 ≤ b → StopRootsOK L b T0 stopped →
    (∀ (ov : Option (Pos n × ℝ)), OvOK L b T0 stopped ov →
      ∀ v, NotBelowOv ov v →
        z4f L b T0 stopped st ov σ 1 v = (tf (actT b T0 stopped st) σ ov v : ℂ)) ∧
    (∀ (ov : Option (Pos n × ℝ)), OvOK L b T0 stopped ov → ∀ z,
      z4C L b T0 stopped st ov σu σ 1 z =
        (k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) ov σu σ z : ℂ)) ∧
    z4U L b Bbuf ω g T0 J stopped st σu σ 1 =
      (k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
        (isRegOf L b T0 stopped) σu σ : ℂ)

/-- Target shape for `(Z5)` on the disk `|w| < 1 + τ`, first estimate only (R-10 / G6 S1,
`shortening.md:46–61`). -/
def Z5DiskStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (lam σ : ℝ), 0 < σ → σ < 1 → σ ≤ 4 * lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ r : ℝ, 0 < r ∧ ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ : ℝ, 0 < τ ∧
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
              OvOK L b T0 stopped ov →
              (∀ v, NotBelowOv ov v →
                DifferentiableOn ℂ (fun w => z4f L b T0 stopped st ov σs w v)
                  (Metric.ball 0 (1 + τ))) ∧
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
                (∀ v ∈ regRootsT0 L b T0,
                  isReached L b T0 W θ v → NotBelowOv ov v →
                  ‖z4f L b T0 stopped st ov σs w v - (tf (promAt T0 st) σs ov v : ℂ)‖ ≤
                    |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                      ∑ y ∈ S.filter (fun y => v <+: y),
                        dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ))) ∧
                (∀ v ∈ regRootsT0 L b T0,
                  isReached L b T0 W θ v → W v < θ v → NotBelowOv ov v →
                  (∀ a pa, ov = some (a, pa) → v ≠ a) →
                  ∀ s ∈ leaves (full L : PTree n),
                    ‖z4f L b T0 stopped st ov σs w (v ++ s) - ((pN n : ℝ) : ℂ)‖ < r / 2)

/-- Target shape for `(Z7)` mixed differences (`shortening.md:75–87`). -/
def Z7Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (lam σ : ℝ), 0 < σ → σ < 1 → σ ≤ 4 * lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
              OvOK L b T0 stopped ov →
              ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → NotBelowOv ov v → v <+: q →
                ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v) st q‖ +
                  ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
                    C * dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ)) ∧
                ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
                    (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
                  C * ∑ y ∈ S.filter (fun y => v <+: y),
                    dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ))

/-- Target shape for `(Z6)` shortened coefficient bounds (`shortening.md:63–101`). -/
def Z6Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfK6 n → IfLayoutPiecesOK n → IfK4cReach n →
  ∀ (lam ε : ℝ), 0 < ε → ε < 1 → 0 < lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 →
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool),
              TFeas T0 σu σs →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              (∀ (g : Option ℕ) (z : Pos n),
                ‖z4K L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤
                  C * dpow n ((1 - ε) * (unionLen [z] : ℝ)) ∧
                ‖z4DO_K L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) ∧
              (∀ (g : ℕ) (z : Pos n),
                ‖z4Delta L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤
                  C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z] : ℝ)) ∧
                ‖z4U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
                  C * dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) ∧
                ‖z4DO_U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))) ∧
              (∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
                (∀ (g : Option ℕ) (z : Pos n),
                  ‖nablaQ (fun st' => z4K L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
                    C * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) ∧
                  ‖nablaQ (fun st' => z4DO_K L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
                    C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) ∧
                (∀ (g : ℕ) (z : Pos n),
                  ‖nablaQ (fun st' => z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
                    C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z, q] : ℝ)))) ∧
              ‖z4DO_f L b T0 stopped st σs w‖ ≤
                C * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))

/-- Target shape for large-`g` vanishing of switch terms (`shortening.md:107`). -/
def SwitchVanishStmt (n : ℕ) : Prop :=
  ∀ (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (R : ℕ) (J : ℕ → Fin (n + 1))
    (stopped st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool) (w : ℂ) (z : Pos n),
    (∀ p ∈ allPos T0, p.length ≤ R) →
    R < la L (lamK ω g Bbuf) →
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b ∧
    SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun _ => False) = .b ∧
    z4Delta L b Bbuf ω g T0 J stopped st σu σs w z = 0 ∧
    z4DO_Delta L b Bbuf ω g T0 J stopped st σu σs w z = 0 ∧
    z4U L b Bbuf ω g T0 J stopped st σu σs w = 0 ∧
    z4DO_U L b Bbuf ω g T0 J stopped st σu σs w = 0

/-- Target shape for `(Z8)` single-slot difference sum (`shortening.md:105–112`). -/
def Z8Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 →
  ∀ (lam η : ℝ) (Cg : ℕ), 0 < lam → lam < 1 → 0 < η → 1 ≤ Cg →
    ∃ ε c Cη : ℝ, 0 < ε ∧ ε < lam ∧ 0 < c ∧ 0 ≤ Cη ∧
      ∀ (Blast L b : ℕ) (T0 : PTree n) (R : ℕ),
        (∀ p ∈ allPos T0, p.length ≤ R) →
        ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop),
          MultOK Ostar mult →
          let W := z1W (n + 1) Blast lam T0 Ostar mult isWit
          ∀ (labs : Finset (ShortLabel n)) (Dsup : ShortLabel n → ℝ) (Cz : ℝ),
            0 ≤ Cz →
            (∀ ℓ ∈ labs, (∀ z ∈ ℓ.routes, z ∈ allPos T0) ∧ ℓ.gDist ≤ Cg * (1 + R)) →
            (∀ ℓ ∈ labs, 0 ≤ Dsup ℓ ∧
              Dsup ℓ ≤ Cz * ∑ y ∈ (halfSet L b T0 W).filter (fun y => y.length ≤ R),
                dpow n ((1 - ε) * (unionLen (y :: ℓ.routes) : ℝ))) →
            z8Sum c labs ShortLabel.m0 ShortLabel.gDist Dsup ≤
              Cη * Cz * Real.exp (η * (R : ℝ)) * W []

/-- Target shape for `(Z9)` summed `L¹ + L²` bound (`shortening.md:113–118`). -/
def Z9Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 →
  ∀ (a c8 C2 C6 C8 : ℝ), 0 < a → 0 < c8 → 0 ≤ C2 → 0 ≤ C6 → 0 ≤ C8 →
    ∀ (ε : ℝ), 0 < ε → 2 * ε * Real.log (n + 1 : ℕ) ≤ a / 4 →
    ∃ c' C : ℝ, 0 < c' ∧ 0 ≤ C ∧
      ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] (I : Finset ι)
        (R : ι → ℕ) (Wx bstar : ι → ℝ) (Ocard : ℝ),
        0 ≤ Ocard →
        (∀ i ∈ I, 0 ≤ Wx i ∧ Real.exp (a * (R i : ℝ)) * Wx i ≤ bstar i) →
        ∑ i ∈ I, Real.exp (a * (R i : ℝ)) * Wx i ≤ C2 * Ocard →
        ∀ (labs : ι → Finset α) (m0 g : ι → α → ℕ) (Dsup : ι → α → ℝ),
          (∀ i ∈ I, ∀ ℓ ∈ labs i, 0 ≤ Dsup i ℓ ∧ m0 i ℓ ≤ 2 * R i ∧
            Dsup i ℓ ≤ C6 * dpow n ((1 - ε) * (m0 i ℓ : ℝ))) →
          (∀ i ∈ I, z8Sum c8 (labs i) (m0 i) (g i) (Dsup i) ≤
            C8 * Real.exp ((a / 4) * (R i : ℝ)) * Wx i) →
          (∀ i ∈ I, z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤ C * bstar i) ∧
          ∑ i ∈ I, z9RowSum (n + 1) c' (R i) (labs i) (m0 i) (g i) (Dsup i) ≤ C * Ocard

/-- Target shape for `(Z10)` individual bound, scalar forecast, and `1 + b*` product (`shortening.md:119–124`). -/
def Z10Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 →
  ∀ (a D1 τ1 C6 C8 : ℝ), 0 < a → 4 * (Real.log (n + 1 : ℕ) + 1) / a < D1 →
    0 < τ1 → 0 ≤ C6 → 0 ≤ C8 →
    ∀ (ε : ℝ), 0 < ε → ε * Real.log (n + 1 : ℕ) ≤ τ1 / 2 →
    ∃ τ2 C : ℝ, 0 < τ2 ∧ 0 ≤ C ∧
      (∀ (R m : ℕ) (Dval Wx bstar : ℝ),
        0 ≤ Dval → 0 ≤ Wx → Real.exp (a * (R : ℝ)) * Wx ≤ bstar →
        Dval ≤ C6 * dpow n ((1 - ε) * (m : ℝ)) →
        Dval ≤ C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx →
        Real.exp (τ2 * (R : ℝ)) * Dval ≤
          C * dpow n (m : ℝ) * Real.exp (τ1 * (m : ℝ)) *
            (if (R : ℝ) ≤ D1 * (m : ℝ) then 1 else bstar)) ∧
      (∀ (R : ℕ) (Dval Wx bstar : ℝ),
        0 ≤ Dval → 0 ≤ Wx → Real.exp (a * (R : ℝ)) * Wx ≤ bstar →
        Dval ≤ C8 * Real.exp ((a / 4) * (R : ℝ)) * Wx →
        Real.exp (τ2 * (R : ℝ)) * Dval ≤ C * bstar) ∧
      (∀ ν : ℝ, 0 < ν → ∃ Cν : ℝ, 1 ≤ Cν ∧
        ∀ {ι : Type} (S : Finset ι) (b : ι → ℝ), (∀ i ∈ S, 0 ≤ b i) →
          ∏ i ∈ S, (1 + b i) ≤ Cν ^ S.card * Real.exp (ν * ∑ i ∈ S, b i ^ 2))

/-- Target shape for `(Z11)` changed directional components (`shortening.md:125–130`). -/
def Z11Stmt (n : ℕ) : Prop :=
  2 ≤ n + 1 →
  ∀ (c' cG5 C5 C9 : ℝ) (Cp : ℕ), 0 < c' → 0 < cG5 → 0 ≤ C5 → 0 ≤ C9 →
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
        (D : SCGen.Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (v : ι) (mv g : ℕ) (M Z Ocard : ℝ)
        (Dsup : Λ → ℝ),
        (mv : ℝ) ≤ M → 0 ≤ Z → 0 ≤ Ocard → (∀ x, 0 ≤ Dsup x) →
        (∀ x, 0 ≤ (D.pin v x).massOn ℓ₀ T) →
        (∀ x, D.μ v x = ((n + 1 : ℕ) : ℝ)⁻¹ ^ mv) →
        (∑ x, D.μ v x * ((D.pin v x).massOn ℓ₀ T) ^ 2 ≤
          C5 * (1 + (mv : ℝ)) ^ Cp * SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * (M - mv)) * Z) →
        (∑ x, Real.exp (c' * ((mv : ℝ) + g)) * ((n + 1 : ℕ) : ℝ) ^ mv * Dsup x ^ 2 ≤
          C9 * Ocard) →
        z11DiagSum D ℓ₀ T v Dsup ≤
          C * Real.exp (-(min (c' / 4) (cG5 * Real.log (n + 1 : ℕ) / 2)) * (M + g)) *
            Real.sqrt (Z * Ocard)) ∧
      (∀ {ι Λ I J : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
        [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
        (D : SCGen.Diagram ι Λ) (ℓ₀ : Λ) (T : Finset ι) (v : ι) (piv : Λ → I)
        (shift : I → J) (hsh : Function.Injective shift) (g : ℕ) (M Z Ocard : ℝ)
        (Dlink : J → ℝ),
        0 ≤ Z → 0 ≤ Ocard → (∀ j, 0 ≤ Dlink j) →
        (∀ i, 0 ≤ ∑ x ∈ univ.filter (fun x => piv x = i), D.μ v x * (D.pin v x).massOn ℓ₀ T) →
        (∑ i, (∑ x ∈ univ.filter (fun x => piv x = i),
            D.μ v x * (D.pin v x).massOn ℓ₀ T) ^ 2 ≤
          C5 * SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 * M) * Z) →
        (∑ j, Real.exp (c' * (g : ℝ)) * Dlink j ^ 2 ≤ C9 * Ocard) →
        z11LinkSum D ℓ₀ T v piv shift Dlink ≤
          Real.sqrt (C5 * C9) * Real.exp (-(c' / 2) * g) *
            SCGeom.dneg (Real.log (n + 1 : ℕ)) (cG5 / 2 * M) * Real.sqrt (Z * Ocard))

open Classical in
/-- Target shape for §4 Taylor contour expansion (`shortening.md:134–138`; consumed by `RD4`). -/
def S4TaylorStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (lam σ : ℝ), 0 < σ → σ < 1 → σ ≤ 4 * lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ C : ℝ, 1 ≤ C ∧
          ∀ (k : ℕ), 1 ≤ k →
            ∃ (I : Finset (TContour ((n + 1) ^ L))),
              (∀ c, c ∈ I ↔ c.wellFormed ∧ c.order = k) ∧
              (∀ c ∈ I, c.nodeCount = k ∧ c.testCount = ((n + 1) ^ L) * k) ∧
              (I.card : ℝ) ≤ Real.exp (C * (k : ℝ)) ∧
              ∀ (T0 : PTree n), Balanced 4 T0 →
              ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
                ThOK θ → MultOK Ostar mult →
                let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
                let stopped := stoppedFn L b T0 W θ
                ∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
                  OvOK L b T0 stopped ov →
                  ∀ v : Pos n, NotBelowOv ov v →
                    (∀ c ∈ I, ((c.reqPass L b T0 ov v ∪ c.reqFail L b T0 ov v).card : ℕ) ≤
                      ((n + 1) ^ L) * k) ∧
                    ((k.factorial : ℂ)⁻¹ *
                      iteratedDeriv k (fun w => z4f L b T0 stopped st ov σs w v -
                        (tf (promAt T0 st) σs ov v : ℂ)) 0 =
                      ∑ c ∈ I.filter (fun c => c.admT0 L b T0 ov v),
                        if c.consistent L b T0 stopped ov v then
                          c.val L b T0 st ov σs v else 0) ∧
                    (∑ c ∈ I.filter (fun c => c.admT0 L b T0 ov v),
                      ‖c.val L b T0 st ov σs v‖ ≤ Real.exp (C * (k : ℝ)))

/-- Target shape for §4 Fourier phase representation of threshold products (`shortening.md:140–142`). -/
def S4FourierStmt : Prop :=
  ∀ (ρ : ℝ → ℝ), ThDensOK ρ →
    ∃ (CF : ℝ) (gHat : ℝ → ℂ), 1 ≤ CF ∧ Integrable gHat ∧
      (∫ ξ : ℝ, ‖gHat ξ‖) ≤ CF ∧
      (∀ x : ℝ, 0 ≤ x →
        (thTail ρ x : ℂ) = ∫ ξ : ℝ, gHat ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * x)) ∧
      ∀ {ι : Type} [DecidableEq ι] (Spass Sfail : Finset ι)
        (Ostar : Finset ℕ) (coef : ι → ℕ → ℝ),
        Disjoint Spass Sfail →
        (∀ j ∈ Spass ∪ Sfail, ∀ o ∈ Ostar, 0 ≤ coef j o) →
        (∏ j ∈ Spass, (thTail ρ (∑ o ∈ Ostar, coef j o) : ℂ)) *
          (∏ j ∈ Sfail, (thCDF ρ (∑ o ∈ Ostar, coef j o) : ℂ)) =
          ∑ T ∈ Sfail.powerset, (-1 : ℂ) ^ T.card *
            ∏ j ∈ Spass ∪ T,
              ∫ ξ : ℝ, gHat ξ *
                ∏ o ∈ Ostar, Complex.exp (2 * Real.pi * Complex.I * ξ * coef j o)

open Classical in
/-- Target shape for §4 all-path witness gate and candidate count (`shortening.md:161–162`). -/
def S4AllPathStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1OfReal n → IfLayoutPiecesOK n → LVN5Iface (n + 1) →
  (∀ (L b : ℕ) (T0 : PTree n) (N : ℕ) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
      (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ) (Blast : ℕ) (lam : ℝ),
      1 ≤ L → 2 ≤ b → Ostar ⊆ range (N + 1) → ThOK θ → ¬ hasAllPathWitness T0 N isWit →
      let W := z1W (n + 1) Blast lam T0 Ostar mult isWit
      let stopped := stoppedFn L b T0 W θ
      stopSet L b T0 W θ = ∅ ∧
      (∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
        OvOK L b T0 stopped ov → ∀ (w : ℂ) (v : Pos n), NotBelowOv ov v →
          z4f L b T0 stopped st ov σs w v = (tf (promAt T0 st) σs ov v : ℂ))) ∧
  (∃ C1 C2 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
      ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (R : ℕ),
        (((range (N + 1)).filter (fun i =>
            ∃ A : List V, A.length ≤ R + 2 ∧ ∃ o ∈ range (N + 1),
              IsNonNatArm G v geo δ 0 i o A)).card : ℝ) ≤
          C1 * Real.exp (C2 * (1 + (R : ℝ))) * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) ∧
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (z : V) (rad : ℕ),
      ((univ.filter (fun u : V => G.edist z u ≤ rad)).card : ℝ) ≤
        (((n + 1) + 1 : ℕ) : ℝ) ^ (rad + 1))

/-! ## 8. Intermediate node statement abbreviations (for parallel provers) -/

/-- Node statement for `cancel_join` (`geometry.md:14`, `shortening.md:7, 32`). -/
def CancelJoinStmt : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (A κ : List V) (u w z : V),
    IsWalk G A → A.Nodup → A.head? = some u → A.getLast? = some w →
    IsWalk G κ → κ.Nodup → κ.head? = some w → κ.getLast? = some z →
    let res := cancelJoin A κ
    res.1 ≤ A.length - 1 ∧
    res.1 ≤ κ.length - 1 ∧
    res.2.length + 2 * res.1 = A.length + κ.length - 1 ∧
    IsWalk G res.2 ∧
    res.2.head? = some u ∧
    res.2.getLast? = some z ∧
    (∀ k, k + res.1 < A.length → res.2[k]? = A[k]?) ∧
    (∀ x ∈ res.2, x ∈ A ∨ x ∈ κ) ∧
    (∀ k, k + 2 < res.2.length → res.2[k]? ≠ res.2[k + 2]?)

/-- Node statement for `witness_cap` (`geometry.md:22`, `shortening.md:17, 161`). -/
def WitnessCapStmt : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
    ∀ (geo : V → V → List V), IsGeoMap G geo →
    ∀ (δ : ℝ) (C0 i o r : ℕ) (A : List V),
      0 < δ → δ ≤ 1 → i ≤ N → o ≤ N → 1 ≤ r → A.length = r + 1 →
      IsNonNatArm G v geo δ C0 i o A →
      SC.Phi.Geo3.aPlus G v N i ≤ ((2 * r + C0 + 1 : ℕ) : ℕ∞) ∧
      ∀ (Cp : ℕ), 1 ≤ Cp →
        SC.Phi.Geo3.capFi G v Cp N i ≤ ((Cp * (2 * r + C0 + 2) : ℕ) : ℕ∞)

/-- Node statement for `z2_row` (`shortening.md:15–22`, row `L²` bound via `b*`). -/
def Z2RowStmt (n Cm Cp Cdisp Blast : ℕ) : Prop :=
  2 ≤ n + 1 → 1 ≤ Cm → 1 ≤ Cp → G2Iface (n + 1) Cm Cdisp 0 → WitnessCapStmt →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ κ : ℝ, 0 < κ ∧
    ∀ (lam a : ℝ), 0 < lam → lam < 1 → 0 < a →
      lam * Real.log (n + 1 : ℕ) + 2 * a * (Cp : ℝ) < κ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
          ∀ (geo : V → V → List V), IsGeoMap G geo →
          ∃ bstar : ℕ → ℝ, (∀ i, 0 ≤ bstar i) ∧
            (∑ i ∈ range (N + 1), bstar i ^ 2 ≤
              C * SCLevels.zN5 G (n + 1) (SCLevels.bbList v N)) ∧
            ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ), Ostar ⊆ range (N + 1) → MultOK Ostar mult →
            ∀ (T0 : ℕ → PTree n) (Rlab : ∀ i, Realize G (v i) (T0 i)) (rho : ℕ → ℕ),
              (∀ i ≤ N, RealizeInj G (v i) (Rlab i)) →
              (∀ i ≤ N, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i),
                ((w.length + 1 - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) →
              (∀ i ≤ N, ∀ w ∈ allPos (T0 i), w.length ≤ rho i) →
              ∀ i ≤ N, Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
                z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                  bstar i

/-- Node statement for `z2_col` (`shortening.md:15–22`, column `L¹` bound `≤ C |O_*|`). -/
def Z2ColStmt (n Cm Cp Cdisp Blast : ℕ) : Prop :=
  2 ≤ n + 1 → 1 ≤ Cm → 1 ≤ Cp → G2Iface (n + 1) Cm Cdisp 0 → WitnessCapStmt →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ (lam a : ℝ), 0 < lam → lam < 1 → 0 < a →
      lam * Real.log (n + 1 : ℕ) + 2 * a * (Cp : ℝ) <
        (SCGeom.gammaG1 Cm - δ) * Real.log (n + 1 : ℕ) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
          ∀ (geo : V → V → List V), IsGeoMap G geo →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ), Ostar ⊆ range (N + 1) → MultOK Ostar mult →
          ∀ (T0 : ℕ → PTree n) (Rlab : ∀ i, Realize G (v i) (T0 i)) (rho : ℕ → ℕ),
            (∀ i ≤ N, RealizeInj G (v i) (Rlab i)) →
            (∀ i ≤ N, (rho i : ℕ∞) ≤ SC.Phi.Geo3.capFi G v Cp N i) →
            (∀ i ≤ N, ∀ w ∈ allPos (T0 i),
              ((w.length + 1 - Cdisp : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) →
            (∀ i ≤ N, ∀ w ∈ allPos (T0 i), w.length ≤ rho i) →
            ∑ i ∈ range (N + 1), Real.exp (a * ((1 + rho i : ℕ) : ℝ)) *
              z1W (n + 1) Blast lam (T0 i) Ostar mult (IsWitness G v geo δ i (Rlab i)) [] ≤
                C * (Ostar.card : ℝ)

/-- Node statement for `z1_wit_free` (`shortening.md:32`, `G9-VERDICT` S1). -/
def Z1WitFreeStmt (n : ℕ) : Prop :=
  ∀ (L b B Bbuf : ℕ) (δ ω lam : ℝ), 2 ≤ n + 1 → 1 ≤ L → Blast L b ≤ B →
    0 < lam → lam < 1 →
    ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V) (geo : V → V → List V),
      ∀ (i o : ℕ) (T0 : PTree n) (R : Realize G (v i) T0)
      (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : Pos n → ℝ),
      ThOK θ → MultOK Ostar mult →
      ∀ (y : Pos n) (wy : V) (g : ℕ) (offBackbone : Prop),
        ReachedRootGeom G v geo L b B Bbuf δ ω i o T0 R Ostar mult θ lam y wy g offBackbone →
        ∀ (arm : List V),
          armOf (v i) R.lab y = some arm → IsWalk G arm → arm.Nodup →
          arm.head? = some (v i) → arm.length = y.length + 2 →
          (1 ≤ i → arm[1]? ≠ some (v (i - 1))) → arm.getLast? = some wy →
          ∀ (dy : ℕ), G.edist wy (v o) = (dy : ℕ∞) →
            (dy : ℝ) ≤ δ * ((y.length + 1 : ℕ) : ℝ) →
            (cancelJoin arm (geo wy (v o))).2 = bbSeg v i o

/-- Node statement for `nat_walk_root` (`shortening.md:32–34`, `G9-VERDICT` S2–S3). -/
def NatWalkRootStmt (n : ℕ) : Prop :=
  ∀ (L b B Bbuf : ℕ) (δ ω lam : ℝ), 2 ≤ n + 1 → 1 ≤ L → Blast L b ≤ B →
    0 < lam → lam < 1 →
    ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (v : ℕ → V) (geo : V → V → List V),
      IsGeoMap G geo → ∀ (i o : ℕ) (T0 : PTree n) (R : Realize G (v i) T0)
      (Ostar : Finset ℕ) (mult : ℕ → ℕ) (θ : Pos n → ℝ),
      ThOK θ → MultOK Ostar mult →
      ∀ (y : Pos n) (wy : V) (g : ℕ) (offBackbone : Prop),
        ReachedRootGeom G v geo L b B Bbuf δ ω i o T0 R Ostar mult θ lam y wy g offBackbone →
        ∀ (dy : ℕ), G.edist wy (v o) = (dy : ℕ∞) →
          ∃ (natural : Prop) (j N lag : ℕ),
            ProbeG9.RootSteps δ ω ((4 * Bbuf + 4 : ℕ) : ℝ) (y.length + 1) dy
              natural offBackbone j N lag g

/-- Node statement for `z4_no_stop` (`shortening.md:40, 161`, unshortened invariance in `w`). -/
def Z4NoStopStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (L b : ℕ) (T0 : PTree n) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
    1 ≤ L → 2 ≤ b → OvOK L b T0 (fun _ => false) ov →
    ∀ (w : ℂ) (v : Pos n), NotBelowOv ov v →
      z4f L b T0 (fun _ => false) st ov σs w v = (tf (promAt T0 st) σs ov v : ℂ)

/-- Node statement for `psi_deriv_neut` (`shortening.md:47, 50`, polydisc Lipschitz bound). -/
def PsiDerivNeutStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → ∀ (σ : ℝ), 0 < σ →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ r₀ : ℝ, 0 < r₀ →
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
        DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
          (Metric.ball (neut n L) r₁) ∧
        ∀ x ∈ Metric.ball (neut n L) r₁, ∀ y ∈ Metric.ball (neut n L) r₁,
          ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
            dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖

/-- Node statement for `z7_first` (`shortening.md:75–81`, first line of `(Z7)`). -/
def Z7FirstStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (lam σ : ℝ), 0 < σ → σ < 1 → σ ≤ 4 * lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            ∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
              OvOK L b T0 stopped ov →
              ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → NotBelowOv ov v → v <+: q →
                ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v) st q‖ +
                  ‖nablaQ (fun st' => (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
                    C * dpow n ((1 - σ) * (unionLenFrom v [q] : ℝ))

/-- Node statement for `z7_second` (`shortening.md:81–87`, second line of `(Z7)`). -/
def Z7SecondStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n →
  ∀ (lam σ : ℝ), 0 < σ → σ < 1 → σ ≤ 4 * lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (st : Pos n → Bool) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ)),
              OvOK L b T0 stopped ov →
              ∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → NotBelowOv ov v → v <+: q →
                ‖nablaQ (fun st' => z4f L b T0 stopped st' ov σs w v -
                    (tf (promAt T0 st') σs ov v : ℂ)) st q‖ ≤
                  C * ∑ y ∈ S.filter (fun y => v <+: y),
                    dpow n ((1 - σ) * (unionLenFrom v [q, y] : ℝ))

/-- Node statement for `z6_unswitched` (`shortening.md:65–73, 89–94`, unswitched `(Z6)`). -/
def Z6UnswitchedStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfK6 n → IfLayoutPiecesOK n →
  ∀ (lam ε : ℝ), 0 < ε → ε < 1 → 0 < lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 →
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool),
              TFeas T0 σu σs →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              (∀ z : Pos n,
                ‖z4K L b Bbuf ω none T0 J stopped st σu σs w z‖ ≤
                  C * dpow n ((1 - ε) * (unionLen [z] : ℝ)) ∧
                ‖z4DO_K L b Bbuf ω none T0 J stopped st σu σs w z‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ))) ∧
              (∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) → ∀ z : Pos n,
                ‖nablaQ (fun st' => z4K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ ≤
                  C * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) ∧
                ‖nablaQ (fun st' => z4DO_K L b Bbuf ω none T0 J stopped st' σu σs w z) st q‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ))) ∧
              ‖z4DO_f L b T0 stopped st σs w‖ ≤
                C * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))

/-- Node statement for `z6_switch_diff` (`shortening.md:66, 95–101`, switched `(Z6)`). -/
def Z6SwitchDiffStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfK6 n → IfLayoutPiecesOK n → IfK4cReach n →
  ∀ (lam ε : ℝ), 0 < ε → ε < 1 → 0 < lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 →
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool),
              TFeas T0 σu σs →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              (∀ (g : ℕ) (z : Pos n),
                ‖z4K L b Bbuf ω (some g) T0 J stopped st σu σs w z‖ ≤
                  C * dpow n ((1 - ε) * (unionLen [z] : ℝ)) ∧
                ‖z4DO_K L b Bbuf ω (some g) T0 J stopped st σu σs w z‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, y] : ℝ)) ∧
                ‖z4Delta L b Bbuf ω g T0 J stopped st σu σs w z‖ ≤
                  C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z] : ℝ))) ∧
              (∀ (q : Pos n), q ∈ leaves (shortAt b T0 stopped) → ∀ (g : ℕ) (z : Pos n),
                ‖nablaQ (fun st' => z4K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) st q‖ ≤
                  C * dpow n ((1 - ε) * (unionLen [z, q] : ℝ)) ∧
                ‖nablaQ (fun st' => z4DO_K L b Bbuf ω (some g) T0 J stopped st' σu σs w z) st q‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (unionLen [z, q, y] : ℝ)) ∧
                ‖nablaQ (fun st' => z4Delta L b Bbuf ω g T0 J stopped st' σu σs w z) st q‖ ≤
                  C * dpow n ((1 - ε) * (switchUnionLen L Bbuf ω g J [z, q] : ℝ)))

/-- Node statement for `z6_u_forecast` (`shortening.md:70–73, 98–101`, `U` and `D_O U`). -/
def Z6UForecastStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 → IfK1Holo n → IfK1OfReal n → IfLayoutPiecesOK n → IfK4cReach n →
  ∀ (lam ε : ℝ), 0 < ε → ε < 1 → 0 < lam → lam < 1 →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
        ∃ τ C : ℝ, 0 < τ ∧ 0 ≤ C ∧
          ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 →
          ∀ (T0 : PTree n), Balanced 4 T0 →
          ∀ (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ),
            ThOK θ → MultOK Ostar mult →
            let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
            let stopped := stoppedFn L b T0 W θ
            let S := stopSet L b T0 W θ
            ∀ (J : ℕ → Fin (n + 1)) (st : Pos n → Bool) (σu : Bool) (σs : Pos n → Bool),
              TFeas T0 σu σs →
              ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
              ∀ g : ℕ,
                ‖z4U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
                  C * dpow n ((1 - ε) * ((switchRoute L Bbuf ω g J).length : ℝ)) ∧
                ‖z4DO_U L b Bbuf ω g T0 J stopped st σu σs w‖ ≤
                  C * ∑ y ∈ S, dpow n ((1 - ε) * (y.length : ℝ))

/-- Node statement for `tree_ext_sum` (`shortening.md:108–110`, tree extension counting). -/
def TreeExtSumStmt (n : ℕ) : Prop :=
  2 ≤ n + 1 →
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∀ (T0 : PTree n) (R : ℕ), (∀ p ∈ allPos T0, p.length ≤ R) →
      ∀ (y : Pos n), y.length ≤ R →
        (∑ z ∈ allPos T0, dpow n ((1 - ε) * (unionLen [y, z] : ℝ)) ≤
          ((R + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ (ε * (R : ℝ)) *
            dpow n ((1 - ε) * (y.length : ℝ))) ∧
        (∑ z ∈ allPos T0, ∑ q ∈ allPos T0,
          dpow n ((1 - ε) * (unionLen [y, z, q] : ℝ)) ≤
          2 * ((R + 1 : ℕ) : ℝ) ^ 4 * ((n + 1 : ℕ) : ℝ) ^ (2 * ε * (R : ℝ)) *
            dpow n ((1 - ε) * (y.length : ℝ)))

open Classical in
/-- Node statement for `s4_contour_count` (`shortening.md:136–138`, contour enumeration). -/
def S4ContourCountStmt : Prop :=
  ∀ (N k : ℕ), 1 ≤ N → 1 ≤ k →
    ∃ (I : Finset (TContour N)),
      (∀ c, c ∈ I ↔ c.wellFormed ∧ c.order = k) ∧
      (∀ c ∈ I, c.nodeCount = k ∧ c.testCount = N * k) ∧
      (I.card : ℝ) ≤ (4 * (2 : ℝ) ^ N * (N : ℝ)) ^ k

/-- Node statement for `s4_fourier_tail` (`shortening.md:140–142`, Fourier inversion on `1 - F`). -/
def S4FourierTailStmt : Prop :=
  ∀ (ρ : ℝ → ℝ), ThDensOK ρ →
    ∃ (CF : ℝ) (gHat : ℝ → ℂ), 1 ≤ CF ∧ Integrable gHat ∧
      (∫ ξ : ℝ, ‖gHat ξ‖) ≤ CF ∧
      ∀ x : ℝ, 0 ≤ x →
        (thTail ρ x : ℂ) = ∫ ξ : ℝ, gHat ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * x)

open Classical in
/-- Node statement for `graph_ball_card` (`shortening.md:162`, bounded-degree ball cardinality). -/
def GraphBallCardStmt (n : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u ≤ (n + 1) + 1) → ∀ (z : V) (rad : ℕ),
      ((univ.filter (fun u : V => G.edist z u ≤ rad)).card : ℝ) ≤
        (((n + 1) + 1 : ℕ) : ℝ) ^ (rad + 1)

end CritFPTAS.SCShort
