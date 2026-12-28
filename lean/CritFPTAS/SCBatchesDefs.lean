import CritFPTAS.SCCutsPreDefs
import CritFPTAS.SCLargeDefs
import CritFPTAS.SCTransportBDefs
import CritFPTAS.SCHeatDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# SC-BATCHES (obligation `scbatches`): definitions (sorry-free)

Spin-core cluster **SC-BATCHES** (`reports/simplify/phase0/CORRECTED-DAG.md` row `SC-BATCHES`):
`proof/batches.md` (J1)–(J11), which proves (P12) of `proof/cuts.md` §3.1 "in the two laws
simultaneously" (batches.md:3). Design log: `formalization/reports/SCBATCHES-design.md`.
This module holds **only fixed definitions** (P16); the frozen statements are the `Prop`s of
`SCBatchesStmts.lean`.

## The construction (batches.md §§1–5), as fixed definitions

* **Constants** (§1): `Hc c₀ = 1/(10c₀)`, `Bc c₀ K = ⌈11K/c₀⌉ + 10`, the block-length set
  `lenSet` (even integers in `[5R/c₀, 10R/c₀]`), the depth set `depSet = [2R, 3R]`, the finite
  parameter space `parSet` of `K` block lengths and the batch depths, with its uniform average
  `avgPar` ("Take `K` independent lengths uniform on the even integers in `[5R/c₀,10R/c₀]` … At a
  batch start choose independently a common depth `T` uniform in `[2R,3R]`").
* **Batches** (§1): `batches R θ` is the list of batches (block, start step, length `≤ R`, depth,
  last-in-block flag): "Split each block into consecutive batches of `R` steps except possibly a
  shorter final batch."
* **Routes** (§1): a route prefix is a simple vertex list `u = [x, v₁, …, v_t]` avoiding the initial
  predecessor `a₀` (`rtPre`), with nominal weight `d^{-t}` ("At each step of the route choose a
  uniform forward slot"; on a successful batch the forward tree is full and injective, so the
  successful continuations are exactly the simple ones). `vtx`, `prd`: the vertex and predecessor
  at step `s`.
* **Batch trees** (§1): `fwdSet p v D` (the forward vertices from the dart `p → v` at depth `< D`),
  `retInt` (the retained incoming tree: "after the `l` steps keep the earlier spine and all its
  unused side branches with their shells, dropping the descendants of the chosen endpoint"),
  `bInt` (incoming tree ∪ forward tree to depth `T`), `finInt` (the final forward ball of depth
  `R`). The batch law `π` is the conditional law given all exterior spins (`piB`).
* **Checks** (§1, (J1)): `chkJ1`, `chkPre`, `chkFwd`, `chkAt`, `chkFin`; liveness `liveAt`,
  `okBef`, `liveBlk`.
* **The exact recursion** (§2, (J3)): `kidsF`, `pst` (`p*_w`: posterior occupancy given the
  exterior and `σ_z = 0`), `mStep` (`m`), `eStep` (`e_z = s − m`), `dAStep` (`dA_v`, the
  normalized step factor); `stepF = −dA` along a route; `partP`, `blkW` (`W` of (J6)), `Jm`
  (`J_h = ∏_{i<h}(W_i − 1)`), `multB` (the current multiplier at a batch start).
* **The reference evolution** (§3, (J7)): `Fd` (`𝓕`), `aNextD`, `T0D` (the transfer on `Fin d`),
  `alphaJ`, `betaJ`, `Hm` ((J9)); on routes: `gRef`, `aRef`, `bRef`, `T0Ref`, `sharpH`, `cStep`
  ((J10)).
* **(H1) providers** (§5): a provider `P : HBProv d` maps a heat tree of slot words and a bounded
  linear root/neighbour observable to coefficients, exactly the data of `SCHeat.heat_H1`;
  `HBValid` is the conclusion of `heat_H1` for `P`. The batch trees are realized as heat trees of
  slot words by a slot labelling (`slotStep`, `wlab`, `ipath`, `pword`, `freeS`, `occW`, `obsW`),
  and `hbField` is the resulting graph coefficient field.
* **The coefficients** (§§2, 5): `coefBat` (start difference and the end differences through the
  `d_w` coefficients `dW`, `dRoot` of (J11)), `coefFin` (the last forward ball), `rowCoefPar`,
  `rowCoef` (bounded `R < R₀` discarded: "Discard bounded `R` at cost `CΣ_AV`"), the remainder
  `Lrow = Y − Σ_γ c_γ D_{z(γ)}` of (P12).
* **The terminals** (§4): `termFail`, `termRes`, `termOne`, `termFin`.
* **Path cost** `zBat = zL + zTB2` (the costs of (L1) and (Q6)).

Reused (exact names): `SCCutsPre.condE`, `occB`, `sRow`, `Yrow`, `Vc`, `rx`, `bPlus`, `bDart`,
`cutCharge`, `LamOK` (`SCCutsPreDefs`); `SCLarge.fwdPaths`, `SCLarge.fwdOcc`, `SCLarge.zL`
(`SCLargeDefs`); `SCTransportB.zTB2` (`SCTransportBDefs`); `SCTransport.scIdx`, `Hset`, `setA`;
`SCProb.hcMu`, `SCProb.hbRes`; `Walks.pfrom`, `Walks.SlotLabel`; `SCHeat.HeatTree`, `Cfg`, `linObs`,
`hcE`, `hD`, `level`; `CritFPTAS.lamc`, `CritFPTAS.cycleSum`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCBatches

/-! ## Constants and the route parameters (batches.md §1) -/

/-- `H = 1/(10c₀)` (batches.md:32 "take `c₀` sufficiently small once and for all, `H=1/(10c₀)`"). -/
def Hc (c0 : ℝ) : ℝ := 1 / (10 * c0)

/-- `B = 11K/c₀ + 10` (batches.md:14 "total length at most `BR`, `B=11K/c₀+10`"). -/
def Bc (c0 : ℝ) (K : ℕ) : ℕ := ⌈11 * (K : ℝ) / c0⌉₊ + 10

/-- An upper bound for the number of batches in one block (`⌈ℓ/R⌉ ≤ ⌈10/c₀⌉`). -/
def nbMax (c0 : ℝ) : ℕ := ⌈10 / c0⌉₊ + 1

/-- Block lengths: "uniform on the even integers in `[5R/c₀,10R/c₀]`" (batches.md:14). -/
def lenSet (c0 : ℝ) (R : ℕ) : Finset ℕ :=
  (Icc ⌈5 * (R : ℝ) / c0⌉₊ ⌊10 * (R : ℝ) / c0⌋₊).filter Even

/-- Batch depths: "a common depth `T` uniform in `[2R,3R]`" (batches.md:14). -/
def depSet (R : ℕ) : Finset ℕ := Icc (2 * R) (3 * R)

/-- Route parameters `θ = (ℓ, T)`: `K` block lengths and a depth for every (block, batch) slot. -/
abbrev RPar (K NB : ℕ) : Type := (Fin K → ℕ) × (Fin K → Fin NB → ℕ)

/-- The finite parameter space (independent uniform lengths and depths). -/
def parSet (c0 : ℝ) (K R : ℕ) : Finset (RPar K (nbMax c0)) :=
  Fintype.piFinset (fun _ : Fin K => lenSet c0 R) ×ˢ
    Fintype.piFinset (fun _ : Fin K => Fintype.piFinset (fun _ : Fin (nbMax c0) => depSet R))

/-- The uniform average over the route parameters. -/
def avgPar (c0 : ℝ) (K R : ℕ) (F : RPar K (nbMax c0) → ℝ) : ℝ :=
  ((parSet c0 K R).card : ℝ)⁻¹ * ∑ θ ∈ parSet c0 K R, F θ

/-- A batch: its block, its first step, its length (`≤ R`), its depth `T`, and whether it is the
last batch of its block. -/
structure Bat where
  blk : ℕ
  start : ℕ
  len : ℕ
  dep : ℕ
  lastInBlk : Bool

/-- The start step `τ_h = Σ_{h'<h} ℓ_{h'}` of block `h`. -/
def blkStart {K NB : ℕ} (θ : RPar K NB) (h : ℕ) : ℕ :=
  ∑ h' : Fin K, if (h' : ℕ) < h then θ.1 h' else 0

/-- The total route length `L = Σ_h ℓ_h`. -/
def totLen {K NB : ℕ} (θ : RPar K NB) : ℕ := blkStart θ K

/-- The number of batches of a block of length `ℓ` (`⌈ℓ/R⌉`). -/
def nbIn (R ℓ : ℕ) : ℕ := (ℓ + R - 1) / R

/-- The depth of batch `b` of block `h`. -/
def depAt {K NB : ℕ} (θ : RPar K NB) (R : ℕ) (h : Fin K) (b : ℕ) : ℕ :=
  if hb : b < NB then θ.2 h ⟨b, hb⟩ else 2 * R

/-- **The batches** (batches.md:14): "Call the resulting consecutive intervals blocks. Split each
block into consecutive batches of `R` steps except possibly a shorter final batch." -/
def batches {K NB : ℕ} (R : ℕ) (θ : RPar K NB) : List Bat :=
  (List.finRange K).flatMap (fun h => (List.range (nbIn R (θ.1 h))).map (fun b =>
    ⟨h, blkStart θ h + b * R, min R (θ.1 h - b * R), depAt θ R h b,
      decide (b + 1 = nbIn R (θ.1 h))⟩))

/-- The number of batches. -/
def nBat {K NB : ℕ} (R : ℕ) (θ : RPar K NB) : ℕ := (batches R θ).length

/-- Batch number `k` (the default is an empty batch at the end of the route). -/
def batAt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (k : ℕ) : Bat :=
  (batches R θ).getD k ⟨K, totLen θ, 0, R, true⟩

/-- The batch containing step `s`. -/
def batOf {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (s : ℕ) : ℕ :=
  ((batches R θ).filter (fun B => decide (B.start ≤ s))).length - 1

/-! ## Routes and batch trees (batches.md §1) -/

section graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **Route prefixes**: simple vertex lists `[x, v₁, …, v_t]` from `x` with `t` steps, avoiding the
initial predecessor `a₀` ("At each step of the route choose a uniform forward slot"). -/
def rtPre (a₀ x : V) (t : ℕ) : Finset (List V) :=
  (Walks.pfrom G x).filter (fun u => u.length = t + 1 ∧ a₀ ∉ u)

/-- The continuations of the prefix `u` by `j` more steps. -/
def extSet (a₀ x : V) (u : List V) (j : ℕ) : Finset (List V) :=
  (rtPre G a₀ x (u.length - 1 + j)).filter (fun u' => u <+: u')

/-- The vertex at step `s` (`u[0] = x`). -/
def vtx (x : V) (u : List V) (s : ℕ) : V := u.getD s x

/-- The predecessor at step `s` (the initial predecessor `a₀` at `s = 0`). -/
def prd (a₀ : V) (u : List V) (s : ℕ) : V := if s = 0 then a₀ else u.getD (s - 1) a₀

/-- The forward neighbours of `z` from the dart `p → z`. -/
def kidsF (p z : V) : Finset V := (G.neighborFinset z).erase p

/-- **The forward vertices** at depth `< D` from the dart `p → v` (depth `0` is `v`): the ends of
the forward simple paths `[p, v, v₁, …, v_j]`, `j < D`. -/
def fwdSet (p v : V) (D : ℕ) : Finset V :=
  (range D).biUnion (fun j => (SCLarge.fwdPaths G p v j).image (fun q => q.getLastD p))

/-- **The retained incoming tree at batch `k`** (batches.md:14): "On a successful batch of length
`l`, use the forward tree to depth `T`, then after the `l` steps keep the earlier spine and all its
unused side branches with their shells, dropping the descendants of the chosen endpoint. At the
next batch the retained tree, including its fixed boundary, is used on the incoming side." -/
def retInt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ) : Finset V :=
  (range k).biUnion (fun k' =>
    fwdSet G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (batAt R θ k').dep \
      fwdSet G (prd a₀ u ((batAt R θ k').start + (batAt R θ k').len))
        (vtx x u ((batAt R θ k').start + (batAt R θ k').len))
        ((batAt R θ k').dep - (batAt R θ k').len))

/-- **The interior of batch tree `k`**: the retained incoming tree and the forward tree to the
batch depth `T` (the initial predecessor is a fixed pin, never interior). -/
def bInt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ) : Finset V :=
  retInt G R θ a₀ x u k ∪
    fwdSet G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) (batAt R θ k).dep

/-- **The last forward ball** (batches.md:14): "At the very end we use one more forward ball of
depth `R`." -/
def finInt {K NB : ℕ} (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) : Finset V :=
  fwdSet G (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) R

end graph

/-! ## Laws and the exact recursion (batches.md §2) -/

section law

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The batch law** `π` (batches.md:40 "Fix a successful batch and all exterior spins, and use
`π` for the conditional tree law including the incoming tree"): conditioning on every spin
outside the interior `I`. -/
def piB (μ : (V → Bool) → ℝ) (I : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE μ (univ \ I) f σ

/-- **`p*_w`** (batches.md:40 "`p_w^*` for the posterior occupancy on the branch to `w` when `z` is
vacant"; "`p_a^*` the incoming prediction with `z` vacant, allowing the pin value"): the
occupancy of `w` given the exterior of `I` and `σ_z = 0`. -/
def pst (μ : (V → Bool) → ℝ) (I : Finset V) (z w : V) (σ : V → Bool) : ℝ :=
  SCCutsPre.condE μ (insert z (univ \ I)) (SCCutsPre.occB w) (Function.update σ z false)

/-- **`m = (1−s)λ_z∏_w q_w`** (batches.md:42), `s = s_{az}`, `q_w = 1 − s_{zw}` over the forward
children. -/
def mStep (lam : V → ℝ) (p z : V) : ℝ :=
  (1 - SCCutsPre.sRow (SCProb.hcMu G lam) p z) * lam z *
    ∏ w ∈ kidsF G p z, (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z w)

/-- **`e_z = s − m`** (batches.md:42), the residual of (J3). -/
def eStep (lam : V → ℝ) (p z : V) : ℝ :=
  SCCutsPre.sRow (SCProb.hcMu G lam) p z - mStep G lam p z

/-- **The normalized step factor `dA_v`** (batches.md:42):
`A_v = m(1−p_a^*)/q_v ∫_0^1 ∏_{w≠v, forward}(1+t(s_w−p_w^*)/q_w) dt`, times `d`. -/
def dAStep (lam : V → ℝ) (I : Finset V) (p z v : V) (σ : V → Bool) : ℝ :=
  (d : ℝ) * (mStep G lam p z * (1 - pst (SCProb.hcMu G lam) I z p σ) /
      (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z v) *
    ∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G p z).erase v,
      (1 + t * ((SCCutsPre.sRow (SCProb.hcMu G lam) z w - pst (SCProb.hcMu G lam) I z w σ) /
        (1 - SCCutsPre.sRow (SCProb.hcMu G lam) z w))))

variable {K NB : ℕ}

/-- **The signed normalized factor `−dA` at step `s` of the route `u`**, computed in the batch tree
of the batch containing `s` (batches.md:64 "`a_u=(−1)^l∏A_v` over the chosen steps"). -/
def stepF (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ)
    (σ : V → Bool) : ℝ :=
  -dAStep G d lam (bInt G R θ a₀ x u (batOf R θ s)) (prd a₀ u s) (vtx x u s) (vtx x u (s + 1)) σ

/-- The signed partial product over the steps `[t₀, t)`. -/
def partP (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (t₀ t : ℕ)
    (σ : V → Bool) : ℝ :=
  ∏ s ∈ Ico t₀ t, stepF G d lam R θ a₀ x u s σ

/-- **`W_h`** (batches.md:70 "Write `W` for the product of normalized step factors `dA_v` in one
block. Its length is even"). -/
def blkW (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (h : ℕ)
    (σ : V → Bool) : ℝ :=
  partP G d lam R θ a₀ x u (blkStart θ h) (blkStart θ (h + 1)) σ

/-- **`J_h = ∏_{i<h}(W_i − 1)`** (batches.md:73, (J6)). -/
def Jm (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (h : ℕ)
    (σ : V → Bool) : ℝ :=
  ∏ h' ∈ range h, (blkW G d lam R θ a₀ x u h' σ - 1)

/-- **The multiplier at the start of batch `k`** (batches.md:75 "within block `h` the current
multiplier in the nominal average is `J_h` times the signed partial product of normalized
transfers"). -/
def multB (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ)
    (σ : V → Bool) : ℝ :=
  Jm G d lam R θ a₀ x u (batAt R θ k).blk σ *
    partP G d lam R θ a₀ x u (blkStart θ (batAt R θ k).blk) (batAt R θ k).start σ

end law

/-! ## The checks (batches.md §1, (J1)) -/

section checks

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The horizon `⌈d^R⌉ + 20R + 20` of (J1). -/
def jHor (R : ℕ) : ℕ := ⌈(d : ℝ) ^ R⌉₊ + 20 * R + 20

/-- **(J1)** (batches.md:22): "`V(v)≤d^{−3HR/2}`, `b^+_{par(v),v}(⌈d^R⌉+20R+20)≤d^{−1000R}`."
"Use the initial version of the directed test at the initial row" (`init`: `b⁺` with the
predecessor in the history, `SCCutsPre.bPlus`; later darts use `SCCutsPre.bDart`). -/
def chkJ1 (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (init : Bool) (p v : V) : Prop :=
  SCCutsPre.Vc G d W v ≤ (d : ℝ) ^ (-(3 * Hc c0 * (R : ℝ) / 2)) ∧
    (if init then SCCutsPre.bPlus G d O p v (jHor d R) else SCCutsPre.bDart G d O p v (jHor d R)) ≤
      ((d : ℝ)⁻¹) ^ (1000 * R)

/-- **The prefix check** (batches.md:20 "The prefix is simple and has not met any obstruction of
(P6)"): simplicity is built into `rtPre`; no vertex after the start lies in `O`. -/
def chkPre (O : Finset V) (u : List V) (t : ℕ) : Prop := ∀ y ∈ (u.take (t + 1)).tail, y ∉ O

/-- **The forward-tree check** (batches.md:24): "The entire forward tree through depth `3R` must
be full and injective and meet neither the incoming tree nor its boundary except at the new root.
It uses no changed or missing sites, with the stated exception for the starting root. Only edges
incident to strict interiors matter." `Inc` is the incoming tree with the initial pin. -/
def chkFwd (O Inc : Finset V) (p v : V) (D : ℕ) : Prop :=
  (∀ j < D, ∀ q ∈ SCLarge.fwdPaths G p v j, G.degree (q.getLastD p) = d + 1) ∧
    (∀ j ≤ D, ∀ j' ≤ D, ∀ q ∈ SCLarge.fwdPaths G p v j, ∀ q' ∈ SCLarge.fwdPaths G p v j',
      q.getLastD p = q'.getLastD p → q = q') ∧
    ∀ j, 1 ≤ j → j ≤ D → ∀ q ∈ SCLarge.fwdPaths G p v j,
      q.getLastD p ∉ O ∧ q.getLastD p ∉ Inc ∧ ∀ y ∈ Inc, ¬ G.Adj (q.getLastD p) y

variable {K NB : ℕ}

/-- **The checks at the start of batch `k`** (batches.md:18 "Check the following at each batch start
`v`, including the last ball, before choosing any steps of that batch"). -/
def chkAt (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V)
    (k : ℕ) : Prop :=
  chkPre O u (batAt R θ k).start ∧
    chkJ1 G d c0 W O R (decide ((batAt R θ k).start = 0)) (prd a₀ u (batAt R θ k).start)
      (vtx x u (batAt R θ k).start) ∧
    chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k)) (prd a₀ u (batAt R θ k).start)
      (vtx x u (batAt R θ k).start) (3 * R)

/-- **The checks at the last ball.** -/
def chkFin (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V)
    (u : List V) : Prop :=
  chkPre O u (totLen θ) ∧
    chkJ1 G d c0 W O R (decide (totLen θ = 0)) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) ∧
    chkFwd G d O (insert a₀ (retInt G R θ a₀ x u (nBat R θ))) (prd a₀ u (totLen θ))
      (vtx x u (totLen θ)) (3 * R)

/-- All checks up to and including batch `k` passed. -/
def liveAt (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V)
    (k : ℕ) : Prop :=
  ∀ k' ≤ k, chkAt G d c0 W O R θ a₀ x u k'

/-- All checks before batch `k` passed. -/
def okBef (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V)
    (k : ℕ) : Prop :=
  ∀ k' < k, chkAt G d c0 W O R θ a₀ x u k'

/-- All checks of the batches of the blocks `≤ h` passed. -/
def liveBlk (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V)
    (h : ℕ) : Prop :=
  ∀ k < nBat R θ, (batAt R θ k).blk ≤ h → chkAt G d c0 W O R θ a₀ x u k

end checks

/-! ## The reference evolution (batches.md §3, (J7)–(J10)) -/

section ref

variable (d : ℕ)

/-- **`𝓕(z₁,…,z_d) = (1−∏(1+z_i))/(d−1+∏(1+z_i))`** (batches.md:84). -/
def Fd (z : Fin d → ℝ) : ℝ := (1 - ∏ i, (1 + z i)) / ((d : ℝ) - 1 + ∏ i, (1 + z i))

/-- **`a'_v = 𝓕(a,(g_w)_{w≠v})`** (batches.md:86): the slot of the chosen child carries `a`. -/
def aNextD (a : ℝ) (g : Fin d → ℝ) (v : Fin d) : ℝ := Fd d (Function.update g v a)

/-- **`T_v^0 = (1+a)∫_0^1∏_{w≠v}(1+t g_w)dt`** (batches.md:86). -/
def T0D (a : ℝ) (g : Fin d → ℝ) (v : Fin d) : ℝ :=
  (1 + a) * ∫ t in (0 : ℝ)..1, ∏ w ∈ univ.erase v, (1 + t * g w)

/-- `α = (1+p)^{-1}`, `p = 1/d` (batches.md:99). -/
def alphaJ : ℝ := (1 + (d : ℝ)⁻¹)⁻¹

/-- `β = (1−p)α/2 − (d−1)/4` (batches.md:99). -/
def betaJ : ℝ := (1 - (d : ℝ)⁻¹) * alphaJ d / 2 - ((d : ℝ) - 1) / 4

/-- **`H_m(a,b) = 1 + m(αa + βb)`** (batches.md:99). -/
def Hm (m a b : ℝ) : ℝ := 1 + m * (alphaJ d * a + betaJ d * b)

/-- The truncation `z^# = |z| 1{|z| ≥ h}` (batches.md:137). -/
def sharpH (h z : ℝ) : ℝ := if h ≤ |z| then |z| else 0

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {K NB : ℕ}

/-- **`g_w = (p − p_w^*)/q`** of the reference evolution (batches.md:82): "For a step at offset `j`
within a batch, let `g_w=(p−p_w^*)/q` from these forward words at depth `T−j−1` below child `w`",
with the critical forward prediction `SCLarge.fwdOcc` (shell spins read from `σ`). -/
def gRef (R : ℕ) (θ : RPar K NB) (x : V) (u : List V) (s : ℕ) (w : V) (σ : V → Bool) : ℝ :=
  ((d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ
      ((batAt R θ (batOf R θ s)).dep - (s - (batAt R θ (batOf R θ s)).start) - 1) (vtx x u s) w) /
    (1 - (d : ℝ)⁻¹)

/-- The product `∏(1+z)` over a finite family of forward children. -/
def prodOne (S : Finset V) (z : V → ℝ) : ℝ := ∏ w ∈ S, (1 + z w)

/-- **The incoming reference message `a`** (batches.md:86 "Use an incoming message `a` starting at
zero and carried through all batch changes. On choosing `v` the updates … `a'_v=𝓕(a,(g_w)_{w≠v})`"),
along the route `u`. -/
def aRef (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (σ : V → Bool) : ℕ → ℝ
  | 0 => 0
  | s + 1 =>
      (1 - (1 + aRef R θ a₀ x u σ s) *
          prodOne ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)))
            (fun w => gRef d G R θ x u s w σ)) /
        ((d : ℝ) - 1 + (1 + aRef R θ a₀ x u σ s) *
          prodOne ((kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)))
            (fun w => gRef d G R θ x u s w σ))

/-- **`b = 𝓕((g_w)_w)`** (batches.md:84), the normalized forward prediction at the current root. -/
def bRef (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ) (σ : V → Bool) : ℝ :=
  (1 - prodOne (kidsF G (prd a₀ u s) (vtx x u s)) (fun w => gRef d G R θ x u s w σ)) /
    ((d : ℝ) - 1 + prodOne (kidsF G (prd a₀ u s) (vtx x u s)) (fun w => gRef d G R θ x u s w σ))

/-- **The reference transfer `T_v^0`** at step `s` of the route `u` (batches.md:86). -/
def T0Ref (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ) (σ : V → Bool) : ℝ :=
  (1 + aRef d G R θ a₀ x u σ s) *
    ∫ t in (0 : ℝ)..1, ∏ w ∈ (kidsF G (prd a₀ u s) (vtx x u s)).erase (vtx x u (s + 1)),
      (1 + t * gRef d G R θ x u s w σ)

/-- **`C_j = (b_j^#)² + Σ_w (g_{j,w}^#)²`** (batches.md:137), at step `s`. -/
def cStep (h : ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (s : ℕ) (σ : V → Bool) : ℝ :=
  sharpH h (bRef d G R θ a₀ x u s σ) ^ 2 +
    ∑ w ∈ kidsF G (prd a₀ u s) (vtx x u s), sharpH h (gRef d G R θ x u s w σ) ^ 2

end ref

/-! ## (H1) providers and their graph realization (batches.md §5) -/

/-- Slot words over `Fin (d+1)` (the alphabet of the heat trees). -/
abbrev Wd (d : ℕ) : Type := List (Fin (d + 1))

/-- **An (H1) provider**: for a heat tree `(S, λ)` of slot words and a bounded linear root and
neighbour observable `a₀σ_o + Σ_i w_iσ_{[i]}`, coefficients `c z J` (`J` the configuration without
`z`), exactly the data produced by `SCHeat.heat_H1`. -/
abbrev HBProv (d : ℕ) : Type :=
  Finset (Wd d) → (Wd d → ℝ) → ℝ → (Fin (d + 1) → ℝ) → Wd d → Finset (Wd d) → ℝ

/-- **A valid provider at exponent `b` with level constant `C`**: the conclusion of
`SCHeat.heat_H1` (heat.md (H1): "`σ_o−μσ_o=Σ_zc_zD_z`, `c_z` omits `σ_z`,
`Σ_{|z|=k}d^{−k}|d^kc_z|^b≤C` at every assignment … for a bounded linear combination of these
observables") for the coefficients `P S λ a₀ w`. -/
def HBValid (d : ℕ) (lamLo b C : ℝ) (P : HBProv d) : Prop :=
  ∀ (S : Finset (Wd d)) (lam : Wd d → ℝ), SCHeat.HeatTree d lamLo S lam →
    ∀ (a0 : ℝ) (w : Fin (d + 1) → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
      (∀ I : SCHeat.Cfg S, SCHeat.linObs a0 w I.1 - SCHeat.hcE S lam (SCHeat.linObs a0 w) =
        ∑ z ∈ S, P S lam a0 w z (I.1.erase z) * SCHeat.hD lam z I.1) ∧
      (∀ (I : SCHeat.Cfg S) (k : ℕ), ∑ z ∈ SCHeat.level S k,
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * P S lam a0 w z (I.1.erase z)| ^ b ≤ C)

section real

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

open Classical in
/-- Following the slot `i` from `y` (the unique neighbour with that slot; `y` itself if none). -/
def slotStep (sl : Walks.SlotLabel G d) (y : V) (i : Fin (d + 1)) : V :=
  if h : ∃ u, G.Adj y u ∧ sl.slot y u = i then Classical.choose h else y

/-- The vertex reached from `r` by a slot word. -/
def wlab (sl : Walks.SlotLabel G d) (r : V) (z : Wd d) : V := z.foldl (slotStep G d sl) r

/-- The simple paths from `r` inside the region `I`. -/
def ipath (I : Finset V) (r : V) : Finset (List V) :=
  (Walks.pfrom G r).filter (fun γ => ∀ y ∈ γ, y ∈ I)

/-- The slot word of a vertex list. -/
def pword (sl : Walks.SlotLabel G d) (γ : List V) : Wd d :=
  (γ.zip γ.tail).map (fun e => sl.slot e.1 e.2)

/-- **The free sites of the heat tree of the region `(I, r)` under the exterior assignment `σ`**
(heat.md §4 "At every interior node meeting pins replace its activity by zero if a pin is
occupied"; SC-HEAT's deletion convention): the slot words of the interior paths whose end has
positive activity and no occupied exterior neighbour. -/
def freeS (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V) (σ : V → Bool) :
    Finset (Wd d) :=
  ((ipath G I r).filter (fun γ => 0 < lam (γ.getLastD r) ∧
    ∀ y, G.Adj (γ.getLastD r) y → y ∉ I → σ y = false)).image (pword G d sl)

/-- The occupied free sites under `σ`. -/
def occW (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V) (σ : V → Bool) :
    Finset (Wd d) :=
  (freeS G d sl lam I r σ).filter (fun z => σ (wlab G d sl r z) = true)

/-- The slot weights of a root/neighbour observable `Σ_y w_y σ_y` (`y` neighbours of `r`). -/
def obsW (sl : Walks.SlotLabel G d) (r : V) (wv : V → ℝ) : Fin (d + 1) → ℝ :=
  fun i => ∑ y ∈ (G.neighborFinset r).filter (fun y => sl.slot r y = i), wv y

/-- **The graph coefficient field of a provider on the region `(I, r)`** for the observable
`a₀σ_r + Σ_y w_yσ_y`: the provider's coefficient at the word of `ζ`, on the heat tree of free
sites under the exterior assignment, evaluated at the configuration without `ζ`. -/
def hbField (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (I : Finset V) (r : V)
    (a0 : ℝ) (wv : V → ℝ) (σ : V → Bool) (ζ : V) : ℝ :=
  ∑ z ∈ (freeS G d sl lam I r σ).filter (fun z => wlab G d sl r z = ζ),
    P (freeS G d sl lam I r σ) (fun z' => lam (wlab G d sl r z')) a0 (obsW G d sl r wv) z
      ((occW G d sl lam I r σ).erase z)

/-- **Lifting a vertex field to the simple paths from `x` inside a region** (cuts.md:124 "`γ`
ranges over simple paths"; inside a tree region each vertex has exactly one such path). -/
def liftG (I : Finset V) (x : V) (f : V → ℝ) (γ : List V) : ℝ :=
  if γ ∈ Walks.pfrom G x ∧ ∀ y ∈ γ, y ∈ I then f (γ.getLastD x) else 0

end real

/-! ## The coefficients (batches.md §§2, 5) -/

section coef

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {K NB : ℕ}

/-- **The coefficient of `Z_{v_i}` in `Y_{u'} − πY_{u'}`** (batches.md:180, the second line of the
display used "up to but excluding the batch root"): for the endpoint `u'` of a batch of length `l`
started at step `t`, `1` at `i = l` and `(s_{v_{l−1}v_l} − p^*_{v_l})∏_{i<m<l}(−p^*_{v_m})` for
`1 ≤ i < l`; `i = 0` gives the coefficient of the kept centered root spin (with the sign of the
display, `−(s − p^*_{v_l})∏_{0<m<l}(−p^*_{v_m})`). -/
def zCoef (lam : V → ℝ) (I : Finset V) (a₀ x : V) (u' : List V) (t l i : ℕ) (σ : V → Bool) : ℝ :=
  if i = l then 1 else
    (if i = 0 then -1 else 1) *
      (SCCutsPre.sRow (SCProb.hcMu G lam) (vtx x u' (t + l - 1)) (vtx x u' (t + l)) -
        pst (SCProb.hcMu G lam) I (vtx x u' (t + l - 1)) (vtx x u' (t + l)) σ) *
      ∏ m ∈ Ioo i l, (-pst (SCProb.hcMu G lam) I (vtx x u' (t + m - 1)) (vtx x u' (t + m)) σ)

/-- The signed endpoint coefficient `−d^{-l}·M_k·∏(−dA)` of `Y_{u'} − πY_{u'}` in (J5). -/
def cEnd (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u u' : List V) (k : ℕ)
    (σ : V → Bool) : ℝ :=
  -(((d : ℝ)⁻¹) ^ (batAt R θ k).len) * multB G d lam R θ a₀ x u k σ *
    partP G d lam R θ a₀ x u' (batAt R θ k).start ((batAt R θ k).start + (batAt R θ k).len) σ

/-- **The coefficients `d_w` of (J11)** (batches.md:182): for a forward vertex `w` at depth `i ≥ 1`
from the root of batch `k` (given by the route `w` to it), the sum over the endpoints below it. -/
def dW (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u w : List V) (k : ℕ)
    (σ : V → Bool) : ℝ :=
  ∑ u' ∈ (extSet G a₀ x u (batAt R θ k).len).filter (fun u' => w <+: u'),
    cEnd G d lam R θ a₀ x u u' k σ *
      zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' (batAt R θ k).start (batAt R θ k).len
        (w.length - 1 - (batAt R θ k).start) σ

/-- The coefficient `d_{root}` of the kept centered root spin. -/
def dRoot (lam : V → ℝ) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (u : List V) (k : ℕ)
    (σ : V → Bool) : ℝ :=
  ∑ u' ∈ extSet G a₀ x u (batAt R θ k).len,
    cEnd G d lam R θ a₀ x u u' k σ *
      zCoef G lam (bInt G R θ a₀ x u k) a₀ x u' (batAt R θ k).start (batAt R θ k).len 0 σ

/-- **The heat-bath coefficient field of a live batch** (batches.md:174–186): the start difference
`Y − πY = −[(σ_v + sσ_p) − π(σ_v + sσ_p)]` by (H1) on the batch tree (observable halved to have
total weight `≤ 1`), the descendant differences `Z_w = −(1−σ_{par(w)})(σ_w − π^{(w)}σ_w)` by (H1)
on the subtree of `w` with the parent fixed vacant ("multiplying the coefficients by the parent
vacancy indicator"), and the kept root difference by (H1) on the batch. -/
def fieldBat (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (u : List V) (k : ℕ) (σ : V → Bool) (ζ : V) : ℝ :=
  -(multB G d lam R θ a₀ x u k σ) * 2 *
      hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) (1 / 2)
        (fun y => if y = prd a₀ u (batAt R θ k).start then
          SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start) / 2 else 0) σ ζ +
    (∑ i ∈ Icc 1 (batAt R θ k).len, ∑ w ∈ extSet G a₀ x u i,
      dW G d lam R θ a₀ x u w k σ *
        (-(1 - SCCutsPre.occB (vtx x w ((batAt R θ k).start + i - 1)) σ)) *
        hbField G d sl P lam
          (fwdSet G (vtx x w ((batAt R θ k).start + i - 1)) (vtx x w ((batAt R θ k).start + i))
            ((batAt R θ k).dep - i))
          (vtx x w ((batAt R θ k).start + i)) 1 (fun _ => 0) σ ζ) +
    dRoot G d lam R θ a₀ x u k σ *
      hbField G d sl P lam (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) 1 (fun _ => 0) σ ζ

/-- **The heat-bath coefficient field of the last forward ball** (batches.md:75 "After all blocks
apply (H1) on the last forward ball, with predecessor fixed"): `−J_{K+1}(σ_z − π_fσ_z)`. -/
def fieldFin (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (u : List V) (σ : V → Bool) (ζ : V) : ℝ :=
  -(Jm G d lam R θ a₀ x u K σ) *
    hbField G d sl P lam (finInt G R θ a₀ x u) (vtx x u (totLen θ)) 1 (fun _ => 0) σ ζ

open Classical in
/-- **The coefficient of `D_{z(γ)}` for one choice of route parameters**: the nominal sum over the
live batch starts and the live last ball, each field lifted to the simple paths from `x` through
the batch tree (resp. the route and the last ball). -/
def rowCoefPar (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ)
    (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) (γ : List V) (σ : V → Bool) : ℝ :=
  (∑ k ∈ range (nBat R θ), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
      (if liveAt G d c0 W O R θ a₀ x u k then
        liftG G (bInt G R θ a₀ x u k) x (fieldBat G d sl P lam R θ a₀ x u k σ) γ else 0)) +
  ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
    (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
      liftG G (u.toFinset ∪ finInt G R θ a₀ x u) x (fieldFin G d sl P lam R θ a₀ x u σ) γ else 0)

/-- **The auxiliary scale `R(x)`** (transport §2): `R(x) = 2^{scIdx}`, "`max{1, dyadic lower
rounding of c₀log_d(1/V(x))}`", with `V = SCCutsPre.Vc G d W`. -/
def Rsc (c0 : ℝ) (W : V → ℝ) (x : V) : ℕ := 2 ^ SCTransport.scIdx d c0 (SCCutsPre.Vc G d W x)

/-- **The batches coefficients `c_{iγ}` of (P12)** for the row `(a₀, x)`: the average over the route
parameters at the scale `R = R(x)`, and zero for bounded `R < R₀` (batches.md:5 "Discard bounded
`R` at cost `CΣ_AV`"). -/
def rowCoef (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (c0 : ℝ) (K R0 : ℕ)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (γ : List V) (σ : V → Bool) : ℝ :=
  if Rsc G d c0 W x < R0 then 0 else
    avgPar c0 K (Rsc G d c0 W x) (fun θ =>
      rowCoefPar G d sl P lam c0 W O (Rsc G d c0 W x) θ a₀ x γ σ)

/-- **The remainder `L_i` of (P12)**: `L_i = Y_i − Σ_γ c_{iγ}D_{z(γ)}`, `D` the heat-bath residual of
the law (cuts.md:124 "`Y_i=L_i+Σ_{γ:x_i→z}c_{iγ}D_z` … `D_z` denotes the heat-bath difference for the
law being used"). -/
def Lrow (sl : Walks.SlotLabel G d) (P : HBProv d) (lam : V → ℝ) (c0 : ℝ) (K R0 : ℕ)
    (W : V → ℝ) (O : Finset V) (a₀ x : V) (σ : V → Bool) : ℝ :=
  SCCutsPre.Yrow (SCProb.hcMu G lam) a₀ x σ -
    ∑ γ ∈ Walks.pfrom G x, rowCoef G d sl P lam c0 K R0 W O a₀ x γ σ *
      SCProb.hbRes (SCProb.hcMu G lam) (γ.getLastD x) σ

end coef

/-! ## The terminals (batches.md §§2, 4) -/

section terms

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {K NB : ℕ}

open Classical in
/-- **Failed checks** (batches.md:26 "If a check fails keep the current `Y` with its multiplier and
stop"): at a batch start and at the last ball. -/
def termFail (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) : ℝ :=
  (∑ k ∈ range (nBat R θ), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
      (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then
        multB G d lam R θ a₀ x u k σ *
          SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (batAt R θ k).start)
            (vtx x u (batAt R θ k).start) σ else 0)) +
  ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
    (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ ¬ chkFin G d c0 W O R θ a₀ x u then
      Jm G d lam R θ a₀ x u K σ *
        SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) σ else 0)

open Classical in
/-- **The residual terminals `𝓔`** (batches.md:66 "`𝓔` is the sum of the residual terms of (J3) times
the preceding signed products in this batch. We put `𝓔` into the terminal"). -/
def termRes (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) : ℝ :=
  ∑ k ∈ range (nBat R θ), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
      (if liveAt G d c0 W O R θ a₀ x u k then
        ∑ j ∈ range (batAt R θ k).len, ∑ u'' ∈ extSet G a₀ x u j, ((d : ℝ)⁻¹) ^ j *
          (multB G d lam R θ a₀ x u k σ *
            partP G d lam R θ a₀ x u'' (batAt R θ k).start ((batAt R θ k).start + j) σ *
            eStep G lam (prd a₀ u'' ((batAt R θ k).start + j)) (vtx x u'' ((batAt R θ k).start + j)) *
            piB (SCProb.hcMu G lam) (bInt G R θ a₀ x u k)
              (fun τ => 1 - SCCutsPre.occB (prd a₀ u'' ((batAt R θ k).start + j)) τ -
                SCCutsPre.occB (vtx x u'' ((batAt R θ k).start + j)) τ) σ)
      else 0)

open Classical in
/-- **The terminals with factor one** (batches.md:73 "The term with 1 times `Y` is a terminal and the
second continues to the next block"): `J_h·Y` at the end of every block `h` all of whose batches
passed their checks. -/
def termOne (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) : ℝ :=
  ∑ h ∈ range K, ∑ u ∈ rtPre G a₀ x (blkStart θ (h + 1)), ((d : ℝ)⁻¹) ^ (blkStart θ (h + 1)) *
    (if liveBlk G d c0 W O R θ a₀ x u h then
      Jm G d lam R θ a₀ x u h σ *
        SCCutsPre.Yrow (SCProb.hcMu G lam) (prd a₀ u (blkStart θ (h + 1)))
          (vtx x u (blkStart θ (h + 1))) σ else 0)

open Classical in
/-- **The final forward projection** (batches.md:75 "The remaining term is
`J_{K+1}(1−σ_a)(s_{az}−p_z^*)`"), `p_z^*` the prediction of the last ball with `a` vacant. -/
def termFin (lam : V → ℝ) (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB)
    (a₀ x : V) (σ : V → Bool) : ℝ :=
  ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
    (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ chkFin G d c0 W O R θ a₀ x u then
      Jm G d lam R θ a₀ x u K σ * (1 - SCCutsPre.occB (prd a₀ u (totLen θ)) σ) *
        (SCCutsPre.sRow (SCProb.hcMu G lam) (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) -
          pst (SCProb.hcMu G lam) (finInt G R θ a₀ x u) (prd a₀ u (totLen θ))
            (vtx x u (totLen θ)) σ) else 0)

open Classical in
/-- **The nominal probability of a failed check** (batches.md:28, (J2)): the nominal mass of the
prefixes reaching a batch start (or the last ball) through successful batches and failing a check
there. -/
def failMass (c0 : ℝ) (W : V → ℝ) (O : Finset V) (R : ℕ) (θ : RPar K NB) (a₀ x : V) : ℝ :=
  (∑ k ∈ range (nBat R θ), ∑ u ∈ rtPre G a₀ x (batAt R θ k).start,
    ((d : ℝ)⁻¹) ^ (batAt R θ k).start *
      (if okBef G d c0 W O R θ a₀ x u k ∧ ¬ chkAt G d c0 W O R θ a₀ x u k then 1 else 0)) +
  ∑ u ∈ rtPre G a₀ x (totLen θ), ((d : ℝ)⁻¹) ^ (totLen θ) *
    (if okBef G d c0 W O R θ a₀ x u (nBat R θ) ∧ ¬ chkFin G d c0 W O R θ a₀ x u then 1 else 0)

/-- **The cost of (P12)**: `B = Z + ‖W‖₁` with the path cost `Z = zL + zTB2` of (L1) and (Q6)
(cuts.md:117 "Write `B=Z+‖W‖_1` with `Z` allowed to increase by fixed path costs"); the extra
charge of `V₀` is `SCCutsPre.cutCharge`. -/
def zBat (Kth c0 : ℝ) (Cj : ℕ) (Pth : List V) : ℝ :=
  SCLarge.zL G d Kth (SCCutsPre.cutCharge G d) Pth +
    SCTransportB.zTB2 G d Kth c0 Cj (SCCutsPre.cutCharge G d) Pth

end terms

end CritFPTAS.SCBatches
