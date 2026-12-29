import CritFPTAS.SCTransportDefs
import CritFPTAS.SCPathCountDefs
import CritFPTAS.SCForestDefs
import CritFPTAS.SCProbDefs
import CritFPTAS.SCProbDV
import CritFPTAS.SCClockHC
import CritFPTAS.ScaleLocal
import CritFPTAS.WalksT2SubDefs

/-!
# CUTS-PRE (obligation `sccutspre`): definitions (sorry-free)

Spin-core cluster **CUTS-PRE** (`reports/simplify/phase0/CORRECTED-DAG.md` §2.4, split NEW-1 of
SC-CUTS at (P12)/(P13)): `proof/cuts.md` §§1–2, (P9)–(P11) and the generic (P14), (P15) of §3.2.
Design log: `formalization/reports/SCCUTSPRE-design.md`. This module holds **only fixed
definitions** (P16): the frozen statements that use them are the `Prop`s of `SCCutsPreStmts.lean`.
Version v1 (statement review, 2026-12-23): `RowsOK` takes the balance constant `Kb`; the cycle-mark
definitions of the `cut_orig` split are new (design log §13).

## Source objects and their Lean names (`cuts.md`, sha256 `8ab23aeb…`)

* **The charge of `V₀`** (cuts.md:34, "Include this function, `D, m, e, 1/n` in the inputs of `V₀` in
  (Q4)'s construction"): `cutCharge G d x = Σ_{j≥1} (1+j)^{-6} b_j(x) + D(x) + m(x)` with
  `b_j = Walks.failProb`, `D = cycleSum`, `m = SCGen.degDefect`; `e` and `1/n` are already inside
  `SCTransport.V0`. `V0c = V₀`, `Vc W = V` (transport §2 with `W ≥ 0`), `rx W x = r_x = ⌈log_d 1/V(x)⌉`.
* **Cuts** (cuts.md:3, "A cut from `x` is a tree of distinct interior vertices with depth measured
  from `x`, all other incidences stopping on boundary leaves. Every real route is geodesic in the
  ambient graph. Each boundary label has at most `Δ` occurrences and no interior occurrence. Add a
  formal vacant leaf at every missing slot. For a forward cut at `x` the edge to its predecessor is
  excluded at depth zero. A tree is balanced if at every interior vertex the longest remaining leaf
  distance is at most a fixed constant times the shortest."): a `Cut V d` is a pinned tree of slot
  words over `Fin (d+1)` (the frame of `SCHeat.PinTree`), with interior words `S`, real boundary
  leaves `P` and a realization `lab`; `IsCut G d x pre T` is the tree/incidence condition (law
  graph `G`, excluded predecessor `pre`), `IsGeod Gm x T` the geodesic condition in the ambient
  graph `Gm`, `missing` the formal vacant leaves (slots minus used slots: `d+1` at the root of a full
  cut, `d` elsewhere), `leafMass` the squared leaf mass `Σ_{leaf} d^{-2|γ|}` counting all leaf
  occurrences, `DepthLe`, `IsBal` (balance over **all** leaves, vacant ones included),
  `IsAdmCut` = (P1) (balance constant `K`, `4` for the constructed cuts), `UniqGeod` (Lemma IND of `LAYOUT-VERDICT.md` §1.3: unique geodesics to the
  interior), `fwdPart`, `IsShortening`, `CutEq`, `LeafProfile` (the per-level leaf profile used by
  (P9): "At depth `k = n_i − j` the leaf mass of a row is at most `C d^{-j}`").
* **Full balls** (cuts.md:39): `FullBall G d x l`.
* **Laws** (cuts.md §1): configurations `σ : V → Bool`, laws `μ : (V → Bool) → ℝ`
  (`SCProb.hcMu G lam`; the critical law `muC`), `condE μ B f σ = E_μ[f | σ_B]`,
  `sRow μ a x = s_{ax} = μσ_x/(1−μσ_a)`, `Yrow = Y_i = s_{ax}(1−σ_a) − σ_x`, `bdry T = B_i`,
  `Mcut`/`Mrow` (`M_i = E_μ[Y_i | σ_{B_i}]`), `Frow` (`F_i = s_{ax} − μ[σ_x | σ_a = 0, σ_{B_i}]`),
  `flipDiff μ f z σ = Δ_z f(σ)` ("Set the gradients to zero at infeasible flips"), `rowObs` (a
  bounded linear root/neighbour observable, the frame of (H12)), `LamOK`, `LamExt`.
* **Directed branches** (cuts.md §2.2): `bPlus G d O a z J = b^+_{az}(J)` (missing slots, repeats
  with the predecessor in the initial history, visits to `O` after the start), `bDart` (value one at
  a head in `O`), `survivors` (the prefixes of (P6)).
* **Exterior stops** (cuts.md §2.1): `exRoots = X`, `pivots`, `bExt = b_x^+` (value one for
  multiply attached roots), `crowdSet = S` (endpoints of crowded chords, `SCForest.Crowded`),
  `hitMass` (first-hit paths to `S`), `Wext = W` of (P5), `p5Cost` (the explicit cost functional of
  the proof of (P5)).
* **Cycle marks** (cuts.md:41–45; v1): `IsNRWalk` (nonreversing walks as vertex lists),
  `IsCycList` (simple cycles as vertex lists), `IsMarkPre G x p` (`p` is a marked prefix of a stem
  followed by an arc), `markMass` (the squared mass of the marked simple prefixes).
* **Scales** (cuts.md §3): `dyScale n = R`, `Retained K A R x` (`t_x ≤ 1/R`, i.e. `x ∉ H_{1/R}`),
  `nbMaxR` (the restricted maximal function of (P10)), `P12Form` (the level power and length bound
  of (P12), the only form (P15) uses).

Reused (exact names): `SCTransport.V0`, `Vfun`, `rIdx`, `setA`, `Hset`, `nbMat` (`SCTransportDefs`);
`SCPathCount.pcN1a` (`SCPathCountDefs`); `SCForest.chords`, `Crowded`, `crowdW` (`SCForestDefs`);
`SCProb.hcMu` (`SCProbDefs`); `Walks.failProb`, `Walks.pfrom`, `Walks.greenLen`, `Walks.exG`;
`CritFPTAS.cycleSum`, `SCGen.degDefect`, `CritFPTAS.lamc`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre

/-! ## The charge, `V₀`, `V`, `r_x` -/

section charge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **The extra charge of `V₀` for the cuts** (cuts.md:34): "the probability `b_j(x)` of a first
failure through step `j` is at most `C Σ_{l<j} G_l(D+m)(x)` … Thus `Σ_{j≥1}(1+j)^{-6} b_j` is charged
by `G G_l ≤ C(1+l)G`. Include this function, `D, m, e, 1/n` in the inputs of `V₀` in (Q4)'s
construction." (`b_0 = 0`, so the `j = 0` term vanishes.) -/
def cutCharge (x : V) : ℝ :=
  (∑' j : ℕ, ((1 + (j : ℝ)) ^ 6)⁻¹ * Walks.failProb G d j x) + cycleSum G d x +
    SCGen.degDefect G d x

/-- `V₀` of the cuts: transport's `V₀` with the extra charge `cutCharge`. -/
def V0c (x : V) : ℝ := SCTransport.V0 G d (cutCharge G d) x

/-- `V = min(1, V₀ + 𝒮W)` of the cuts, for a nonnegative `W` chosen for the path. -/
def Vc (W : V → ℝ) (x : V) : ℝ := SCTransport.Vfun G d (cutCharge G d) W x

/-- `r_x = ⌈log_d(1/V(x))⌉` (cuts.md:62, transport §2). -/
def rx (W : V → ℝ) (x : V) : ℕ := SCTransport.rIdx d (Vc G d W x)

end charge

/-! ## Cuts (cuts.md:3, (P1)) -/

/-- **A cut presentation**: a pinned tree of slot words over `Fin (d+1)` (root `[]`, depth = word
length), interior words `S`, real boundary leaves `P`, and the realization `lab` of words as graph
vertices (the frame of `SCHeat.PinTree`, with labels `lab : List α → Z`, `Z = V`). -/
structure Cut (V : Type*) (d : ℕ) where
  /-- interior words -/
  S : Finset (List (Fin (d + 1)))
  /-- real boundary leaves (terminal incidences) -/
  P : Finset (List (Fin (d + 1)))
  /-- realization of words as graph vertices -/
  lab : List (Fin (d + 1)) → V

section cut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **A cut from `x`** in the law graph `G` (cuts.md:3): "a tree of distinct interior vertices with
depth measured from `x`, all other incidences stopping on boundary leaves … Each boundary label has
… no interior occurrence … For a forward cut at `x` the edge to its predecessor is excluded at depth
zero." `pre = none` is a full cut; `pre = some a` a forward cut (the excluded predecessor `a`, which
is never interior). Leaf multiplicity `≤ d+1` follows (distinct parents, all neighbours of the
label). -/
structure IsCut (x : V) (pre : Option V) (T : Cut V d) : Prop where
  root_mem : ([] : List (Fin (d + 1))) ∈ T.S
  root_lab : T.lab [] = x
  disj : Disjoint T.S T.P
  par_mem : ∀ γ ∈ T.S ∪ T.P, γ ≠ [] → γ.dropLast ∈ T.S
  adj : ∀ γ ∈ T.S ∪ T.P, γ ≠ [] → G.Adj (T.lab γ.dropLast) (T.lab γ)
  inj : Set.InjOn T.lab (T.S : Set (List (Fin (d + 1))))
  bdry_out : ∀ γ ∈ T.P, ∀ γ' ∈ T.S, T.lab γ ≠ T.lab γ'
  kids_inj : ∀ (γ : List (Fin (d + 1))) (i j : Fin (d + 1)), γ ++ [i] ∈ T.S ∪ T.P →
    γ ++ [j] ∈ T.S ∪ T.P → T.lab (γ ++ [i]) = T.lab (γ ++ [j]) → i = j
  complete : ∀ γ ∈ T.S, ∀ z : V, G.Adj (T.lab γ) z →
    (γ ≠ [] ∧ z = T.lab γ.dropLast) ∨ (γ = [] ∧ pre = some z) ∨
      ∃ i, γ ++ [i] ∈ T.S ∪ T.P ∧ T.lab (γ ++ [i]) = z
  no_back : ∀ (γ : List (Fin (d + 1))) (i : Fin (d + 1)), γ ++ [i] ∈ T.S ∪ T.P →
    (γ ≠ [] → T.lab (γ ++ [i]) ≠ T.lab γ.dropLast) ∧ (γ = [] → pre ≠ some (T.lab [i]))
  pre_out : ∀ a, pre = some a → ∀ γ ∈ T.S, T.lab γ ≠ a

/-- "Every real route is geodesic in the ambient graph" (cuts.md:3): `dist_{Gm}(x, lab γ) = |γ|` for
interior words and real boundary leaves. The ambient graph is `G` for (P2) and `H = G − P` for (P3). -/
def IsGeod (Gm : SimpleGraph V) (x : V) (T : Cut V d) : Prop :=
  ∀ γ ∈ T.S ∪ T.P, Gm.dist x (T.lab γ) = γ.length

/-- The route of a word: the realized vertices of its prefixes, root first. -/
def route (T : Cut V d) (γ : List (Fin (d + 1))) : List V := γ.inits.map T.lab

/-- **Lemma IND** (`LAYOUT-VERDICT.md` §1.3, `cuts.md:41`: "assume the path to a current interior
point `v` is its unique geodesic … Thus the induction continues on all interior vertices"): every
simple path in `Gm` from `x` to an interior vertex, of the depth of that vertex, is its tree route. -/
def UniqGeod (Gm : SimpleGraph V) [DecidableRel Gm.Adj] (x : V) (T : Cut V d) : Prop :=
  ∀ γ ∈ T.S, ∀ l ∈ Walks.pfrom Gm x, l.getLast? = some (T.lab γ) → l.length = γ.length + 1 →
    l = route d T γ

/-- Number of used slots (interior children and real boundary leaves) below the word `γ`. -/
def kidCount (T : Cut V d) (γ : List (Fin (d + 1))) : ℕ :=
  (univ.filter (fun i : Fin (d + 1) => γ ++ [i] ∈ T.S ∪ T.P)).card

/-- Number of slots of an interior word: `d+1` at the root of a full cut, `d` otherwise (the parent
edge, or the excluded predecessor at the root of a forward cut, takes one of the `d+1`). -/
def slotCount (pre : Option V) (γ : List (Fin (d + 1))) : ℕ :=
  if γ = [] ∧ pre = none then d + 1 else d

/-- **Formal vacant leaves** below an interior word ("Add a formal vacant leaf at every missing
slot"): slots minus used slots. -/
def missing (pre : Option V) (T : Cut V d) (γ : List (Fin (d + 1))) : ℕ :=
  slotCount d pre γ - kidCount d T γ

/-- **Squared leaf mass, counting all leaf occurrences** ((P1): `Σ_{γ leaf} d^{-2|γ|}`): real
boundary leaves at depth `|γ|`, and `missing` vacant leaves at depth `|γ|+1` below each interior
word. -/
def leafMass (pre : Option V) (T : Cut V d) : ℝ :=
  (∑ γ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * γ.length)) +
    ∑ γ ∈ T.S, (missing d pre T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1))

/-- **Maximal leaf depth at most `m`** ((P1): `max_{γ leaf}|γ| ≤ n_i + C`), vacant leaves included. -/
def DepthLe (pre : Option V) (T : Cut V d) (m : ℕ) : Prop :=
  (∀ γ ∈ T.P, γ.length ≤ m) ∧ (∀ γ ∈ T.S, 0 < missing d pre T γ → γ.length + 1 ≤ m)

/-- The remaining leaf distances below `v` (real and vacant leaves). -/
def relDepths (pre : Option V) (T : Cut V d) (v : List (Fin (d + 1))) : Finset ℕ :=
  (T.P.filter (fun γ => v <+: γ)).image (fun γ => γ.length - v.length) ∪
    (T.S.filter (fun γ => v <+: γ ∧ 0 < missing d pre T γ)).image
      (fun γ => γ.length + 1 - v.length)

/-- **Balance** (cuts.md:3): "at every interior vertex the longest remaining leaf distance is at most a
fixed constant times the shortest", counting every leaf. -/
def IsBal (pre : Option V) (K : ℕ) (T : Cut V d) : Prop :=
  ∀ v ∈ T.S, ∀ a ∈ relDepths d pre T v, ∀ b ∈ relDepths d pre T v, a ≤ K * b

/-- **(P1): an admissible cut** for a row from `x` with parameters `n_i`, `V_i` (cuts.md:12–15): "Use
a balanced cut `T_i` at this root such that, counting all leaf occurrences,
`max_{γ leaf}|γ| ≤ n_i + C`, `Σ_{γ leaf} d^{-2|γ|} ≤ C V_i`." Balance constant `4` (cuts.md:47, the
marks at `4ρ(v)`; `LAYOUT-VERDICT.md` L1 `K_bal = 4`) for the constructed cuts; the balance
constant `K` is a parameter because a completed forward specification (cuts.md:22) is balanced at
the root only up to a constant fixed after `C`. `Gm` is the ambient graph of the geodesic
condition. -/
structure IsAdmCut (Gm : SimpleGraph V) (K C : ℕ) (x : V) (pre : Option V) (n : ℕ) (Vi : ℝ)
    (T : Cut V d) : Prop where
  cut : IsCut G d x pre T
  geod : IsGeod d Gm x T
  bal : IsBal d pre K T
  depth : DepthLe d pre T (n + C)
  mass : leafMass d pre T ≤ (C : ℝ) * Vi

/-- The weighted leaf count at depth `k`: `Σ_{γ leaf, |γ| = k} d^{-k}`. -/
def levelMass (pre : Option V) (T : Cut V d) (k : ℕ) : ℝ :=
  (((T.P.filter (fun γ => γ.length = k)).card : ℝ) +
    ∑ γ ∈ T.S.filter (fun γ => γ.length + 1 = k), (missing d pre T γ : ℝ)) * ((d : ℝ)⁻¹) ^ k

/-- **The leaf profile of (P9)** (cuts.md:107 "At depth `k = n_i − j` the leaf mass of a row is at most
`C d^{-j}` by (P1), with `j ≥ −O(1)`"; cuts.md:111 "The same proof applies when all the leaves are at
one common depth in the group comparable to `R`"): depths `≤ n + C₀` and
`Σ_{|γ| = k} d^{-k} ≤ C₀ d^{k−n}` at every level. (P1) cuts with `n = n_i` and full regular balls of
radius `n` both have it. -/
def LeafProfile (pre : Option V) (T : Cut V d) (C₀ n : ℕ) : Prop :=
  DepthLe d pre T (n + C₀) ∧
    ∀ k : ℕ, levelMass d pre T k ≤ (C₀ : ℝ) * (d : ℝ) ^ ((k : ℤ) - (n : ℤ))

/-- The forward part of a full cut at the predecessor `a`: the words not passing through a root slot
labelled `a`. -/
def fwdPart (T : Cut V d) (a : V) : Cut V d where
  S := T.S.filter (fun γ => ∀ k : Fin (d + 1), [k] <+: γ → T.lab [k] ≠ a)
  P := T.P.filter (fun γ => ∀ k : Fin (d + 1), [k] <+: γ → T.lab [k] ≠ a)
  lab := T.lab

/-- `T'` is a shortening of `T` (cuts.md:22): it keeps a subtree of the interior, every leaf of `T'`
is a word of `T`, with the same realization. -/
def IsShortening (T' T : Cut V d) : Prop :=
  T'.S ⊆ T.S ∧ T'.P ⊆ T.S ∪ T.P ∧ ∀ γ ∈ T'.S ∪ T'.P, T'.lab γ = T.lab γ

/-- Equality of cut presentations up to the realization outside the used words. -/
def CutEq (T T' : Cut V d) : Prop :=
  T.S = T'.S ∧ T.P = T'.P ∧ ∀ γ ∈ T.S ∪ T.P, T.lab γ = T'.lab γ

/-- The boundary labels `B_i = lab(P)` of a cut. -/
def bdry (T : Cut V d) : Finset V := T.P.image T.lab

/-- **A full tree ball to depth `l` at `x`** (cuts.md:39 "the graph has a full tree ball of radius
`h/5` at `x` … Throughout, a full tree ball to depth `l` needs only the edges out of strict interior
vertices"): every vertex at depth `< l` along a simple path from `x` has full degree `d+1`, and
simple paths from `x` of length `≤ l` are determined by their endpoints (so the depth-`l` ball is a
tree using only the edges out of its strict interior). -/
def FullBall (x : V) (l : ℕ) : Prop :=
  (∀ γ ∈ Walks.pfrom G x, γ.length ≤ l → G.degree (γ.getLastD x) = d + 1) ∧
    ∀ γ ∈ Walks.pfrom G x, ∀ γ' ∈ Walks.pfrom G x, γ.length ≤ l + 1 → γ'.length ≤ l + 1 →
      γ.getLastD x = γ'.getLastD x → γ = γ'

end cut

/-! ## Laws, conditional expectations, rows (cuts.md §1) -/

section law

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The spin `σ_z ∈ {0,1}`. -/
def occB (z : V) (σ : V → Bool) : ℝ := if σ z then 1 else 0

/-- `E_μ f`. -/
def Ex (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) : ℝ := ∑ σ, μ σ * f σ

/-- **`E_μ[f | σ_B]`** at the assignment `σ` (`0/0 = 0` on null fibres). -/
def condE (μ : (V → Bool) → ℝ) (B : Finset V) (f : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0) /
    (∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0)

/-- **`Δ_z f(σ)`**, the single-site change, set to zero at infeasible flips (cuts.md:95 "Set the
gradients to zero at infeasible flips and evaluate them all at the same assignment"). -/
def flipDiff (μ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ) (z : V) (σ : V → Bool) : ℝ :=
  if 0 < μ (Function.update σ z true) ∧ 0 < μ (Function.update σ z false) then
    f (Function.update σ z true) - f (Function.update σ z false)
  else 0

/-- `s_{ax} = μσ_x/(1 − μσ_a)` (cuts.md:9). -/
def sRow (μ : (V → Bool) → ℝ) (a x : V) : ℝ := Ex μ (occB x) / (1 - Ex μ (occB a))

/-- `Y_i = s_{ax}(1 − σ_a) − σ_x` (cuts.md:10). -/
def Yrow (μ : (V → Bool) → ℝ) (a x : V) (σ : V → Bool) : ℝ :=
  sRow μ a x * (1 - occB a σ) - occB x σ

/-- The projection of an observable on a cut: `E_μ[Y | σ_{B}]`, `B` the boundary labels. -/
def Mcut {d : ℕ} (μ : (V → Bool) → ℝ) (T : Cut V d) (Y : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  condE μ (bdry d T) Y σ

/-- **`M_i = E_μ[Y_i | σ_{B_i}]` on the full cut** (cuts.md:17). -/
def Mrow {d : ℕ} (μ : (V → Bool) → ℝ) (a x : V) (T : Cut V d) (σ : V → Bool) : ℝ :=
  Mcut μ T (Yrow μ a x) σ

/-- **`F_i = s_{ax} − μ[σ_x | σ_a = 0, σ_{B_i}]`** (cuts.md:17; "The latter needs just the forward
part"). -/
def Frow {d : ℕ} (μ : (V → Bool) → ℝ) (a x : V) (T : Cut V d) (σ : V → Bool) : ℝ :=
  sRow μ a x - condE μ (insert a (bdry d T)) (occB x) (Function.update σ a false)

/-- **A bounded linear root/neighbour observable** on a cut (heat.md (H1)/(H12): "the root or
neighbor predictions … a bounded linear combination of these observables"): `c₀ + a₀σ_x +
Σ_k w_k σ_{lab [k]}`, `x = lab []`. `Y_i` of (P2) (`a₀ = −1`, `w = −s_{ax}` at the slot of `a`) and
`πσ_x − σ_x` of (P3) are instances. -/
def rowObs {d : ℕ} (T : Cut V d) (c0 a0 : ℝ) (w : Fin (d + 1) → ℝ) (σ : V → Bool) : ℝ :=
  c0 + a0 * occB (T.lab []) σ + ∑ k, w k * occB (T.lab [k]) σ

/-- The critical law `μ` on `G` (all activities `λ_c`; cuts.md:7 "the critical law `μ` on the
original graph"). -/
def muC (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : (V → Bool) → ℝ :=
  SCProb.hcMu G (fun _ => lamc d)

/-- Activities in `{0} ∪ [λ₋, λ_c]` (cuts.md:24). -/
def LamOK (d : ℕ) (lamLo : ℝ) (lam : V → ℝ) : Prop :=
  ∀ v, lam v = 0 ∨ (lamLo ≤ lam v ∧ lam v ≤ lamc d)

/-- **The two ends of a feasible flip have comparable mass** (cuts.md:138 "Orient each feasible flip
starting at the higher `g`, whose tilted mass dominates the other endpoint up to a constant by the
fixed positive activity bounds"): ratio at least `cr` in both directions. For a hard-core law with
activities in `{0} ∪ [λ₋, λ_c]` one may take `cr = min(λ₋, 1/λ_c)`. -/
def FlipRatio (cr : ℝ) (μ : (V → Bool) → ℝ) : Prop :=
  ∀ (σ : V → Bool) (z : V), 0 < μ (Function.update σ z true) → 0 < μ (Function.update σ z false) →
    cr * μ (Function.update σ z false) ≤ μ (Function.update σ z true) ∧
      cr * μ (Function.update σ z true) ≤ μ (Function.update σ z false)

end law

/-! ## Directed branches (cuts.md §2.2) and the exterior (cuts.md §2.1) -/

section branch

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- **`b^+_{az}(J)`** (cuts.md:52, :66): the probability by time `J` of a missing slot, a repeat (the
predecessor `a` counted in the initial history) or a visit to `O` after the start, for the bare
nonreversing walk from the dart `a → z` (`d` forward slots, each taken with probability `1/d`). The
survivors are the simple paths `z = v₀, …, v_J` avoiding `a` with `v₁, …, v_J ∉ O`. -/
def bPlus (O : Finset V) (a z : V) (J : ℕ) : ℝ :=
  1 - ∑ _l ∈ (Walks.pfrom G z).filter
      (fun l => l.length = J + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O), ((d : ℝ)⁻¹) ^ J

/-- `b^+` at a later dart (cuts.md:66): "with the same rules at its new head, including a visit to
`P ∪ X` as an obstruction only in (P3), there giving value one when the new head already lies in
`P ∪ X`." -/
def bDart (O : Finset V) (a z : V) (J : ℕ) : ℝ := if z ∈ O then 1 else bPlus G d O a z J

/-- The prefixes of (P6) (cuts.md:67–71): real nonreversing prefixes from the dart `a → x`, simple,
avoiding `a`, of length `j`, with "no obstruction before the end". -/
def survivors (O : Finset V) (a x : V) (j : ℕ) : Finset (List V) :=
  (Walks.pfrom G x).filter
    (fun l => l.length = j + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail.dropLast, v ∉ O)

/-- `X = N(P) ∖ P` (cuts.md:24). -/
def exRoots (P : List V) : Finset V := SCTransport.setA G P \ P.toFinset

/-- The pivots incident to an exterior root. -/
def pivots (P : List V) (x : V) : Finset V := P.toFinset.filter (fun a => G.Adj x a)

/-- **`b_x^+(J)` of the exterior experiment** (cuts.md:52): "start a bare walk with a chosen incident
pivot as predecessor, counting it in the history. Write `b_x^+(J)` for the probability by time `J`
of a missing slot, repeat or visit to `P ∪ X` after the start. Give it value one for multiply
attached roots." (For a singly attached root the sum has one term.) -/
def bExt (P : List V) (x : V) (J : ℕ) : ℝ :=
  if 2 ≤ (pivots G P x).card then 1
  else ∑ a ∈ pivots G P x, bPlus G d (P.toFinset ∪ exRoots G P) a x J

open Classical in
/-- **The crowded set `S`** (cuts.md:24): "Take a breadth-first forest in `H` from `X` and let `S`
consist of both endpoints of every nonforest edge having a **different** nonforest edge within a
sufficiently large fixed distance" (`L`). Chords and crowding are those of SC-FOREST. -/
def crowdSet (H : SimpleGraph V) (X : Finset V) (par : V → Option V) (L : ℕ) : Finset V :=
  univ.filter (fun v => ∃ e ∈ SCForest.chords H X par, SCForest.Crowded H X par L e ∧ v ∈ e)

/-- The first-hit mass `Σ_{γ : x → S simple in H, first hit at the end} d^{-2|γ|}` (cuts.md:55),
including the empty path when `x ∈ S`. -/
def hitMass (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (x : V) : ℝ :=
  ∑ γ ∈ (Walks.pfrom H x).filter (fun γ => γ.getLastD x ∈ S ∧ ∀ v ∈ γ.dropLast, v ∉ S),
    ((d : ℝ)⁻¹) ^ (2 * (γ.length - 1))

/-- **`W` of (P5)** (cuts.md:52–56): supported on `X`,
`W(x) = Σ_{J≥1}(1+J)^{-6} b_x^+(J) + Σ_{γ: x→S simple in H, first hit at the end} d^{-2|γ|}`,
`H = G − P`. -/
def Wext (P : List V) (par : V → Option V) (L : ℕ) (x : V) : ℝ :=
  if x ∈ exRoots G P then
    (∑' J : ℕ, ((2 + (J : ℝ)) ^ 6)⁻¹ * bExt G d P x (J + 1)) +
      hitMass d (Walks.exG G P.toFinset)
        (crowdSet (Walks.exG G P.toFinset) (exRoots G P) par L) x
  else 0

/-- **The exterior law** (cuts.md:24): "the Gibbs law `π` on `H`, with arbitrary root activities in
`{0} ∪ [λ₋, λ_c]` on `X`, unchanged critical activities elsewhere"; written on `G` with activity
zero on `P` (the law on `H = G − P`). -/
def LamExt (P : List V) (lamLo : ℝ) (lam : V → ℝ) : Prop :=
  (∀ v ∈ P.toFinset, lam v = 0) ∧
    (∀ v ∈ exRoots G P, lam v = 0 ∨ (lamLo ≤ lam v ∧ lam v ≤ lamc d)) ∧
    ∀ v, v ∉ P.toFinset → v ∉ exRoots G P → lam v = lamc d

end branch

/-! ## Cycle marks of the original tree (cuts.md:41–45; v1, the split of [CUT-ORIG]) -/

section marks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- A **nonreversing walk** as a vertex list: consecutive vertices adjacent, no immediate return
(`s_{k+2} ≠ s_k`). -/
def IsNRWalk (s : List V) : Prop :=
  s.IsChain G.Adj ∧ ∀ (k : ℕ) (hk : k + 2 < s.length), s[k + 2] ≠ s[k]

/-- A **simple cycle** of length `g = |c| ≥ 3` as a vertex list `[c₀, …, c_{g−1}]`: distinct vertices,
consecutive ones adjacent, closing edge `c_{g−1} ∼ c₀`. Every rotation and reversal of a cycle list is
again one, so `c.take (h + 1)` ranges over all arcs of length `h` of all cycles, in both
directions. -/
def IsCycList (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ c.IsChain G.Adj ∧
    ∀ a b : V, c.head? = some a → c.getLast? = some b → G.Adj b a

/-- **A cycle mark** (cuts.md:41): "take each cycle of length `g`, `H_0=⌊g/2⌋`, each arc of length
`1≤h≤H_0` on it and a nonreversing stem from the root of length `l≥b=8(H_0−h)` leading to that arc,
with nonreversing concatenation. Mark the prefix at depth `j=l+h−⌊(l−b)/4⌋`." The vertex list `p`
is the depth-`j` prefix (`j + 1` vertices) of `s ++ [c₁, …, c_h]`, where the stem `s` runs from `x` to
`c₀` with `l = |s| − 1` edges, `c` is a cycle list of length `g`, and the whole concatenation is a
nonreversing walk (so the stem is nonreversing and the concatenation does not reverse). -/
def IsMarkPre (x : V) (p : List V) : Prop :=
  ∃ (s c : List V) (h : ℕ), s.head? = some x ∧ IsCycList G c ∧ s.getLast? = c.head? ∧
    1 ≤ h ∧ h ≤ c.length / 2 ∧ 8 * (c.length / 2 - h) ≤ s.length - 1 ∧
    IsNRWalk G (s ++ (c.take (h + 1)).tail) ∧
    p = (s ++ (c.take (h + 1)).tail).take
      (s.length - 1 + h - (s.length - 1 - 8 * (c.length / 2 - h)) / 4 + 1)

open Classical in
/-- **The squared mass of the cycle marks** (cuts.md:45: "For marks use
`d^{-2j}≤d d^{-3l/2-g}d^{-2(H_0-h)}`. Summing over arcs, cycles and nonreversing stems gives at most
`CΣ_l d^{-l/2}G_lD(x)` up to a constant"): `Σ_p d^{-2(|p|-1)}` over the simple paths `p` from `x`
(`Walks.pfrom`) that are marked prefixes. Each prefix is counted once; the source sums over all
witnesses `(stem, cycle, arc)`, which is at least this. -/
def markMass (x : V) : ℝ :=
  ∑ p ∈ (Walks.pfrom G x).filter (fun p => IsMarkPre G x p), ((d : ℝ)⁻¹) ^ (2 * (p.length - 1))

end marks

/-- **The explicit cost functional of the proof of (P5)** (cuts.md:58–60): the pair-path count
`pcN1a` ("the bounded multiplicities and monotone (191) [= (N1a)] give a total over pivots bounded by
`C(1+J)^3 Z` for the routes"), the charge sum `Σ_A cutCharge` ("For the failure part one uses
`Σ_{J≥1}(1+J)^{-6} b_{J+2}` directly, a charged function"), and the crowded-chord sums of
SC-FOREST at distances `L + k` with discount `d^{-k}` ("(F1) bounds the weighted sum of initial
segments by `C(1+k)Z`"; "A remaining length `k` after crossing costs at most `C d^{-k}`"). -/
def p5Cost {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (P : List V) (par : V → Option V) (L : ℕ) : ℝ :=
  SCPathCount.pcN1a d V G P + ∑ a ∈ SCTransport.setA G P, cutCharge G d a +
    ∑ k ∈ range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ k *
      SCForest.crowdW (Walks.exG G P.toFinset) (exRoots G P) d par (L + k)

/-! ## Scales, the maximal function, the (P12) form (cuts.md §3) -/

section scales

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- The dyadic group scale `R` of a depth `n` (`R ≤ n < 2R`; `R = 1` for `n = 0`). -/
def dyScale (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

/-- **`t_x ≤ 1/R`** (cuts.md:89 "retain `t_{x_i} ≤ 1/R`"): `x ∉ H_{1/R} = {x ∈ A : R_{1/R}1_A(x) > K}`
(transport §1; the retained sources of R-7). -/
def Retained (K : ℝ) (A : Finset V) (R : ℕ) (x : V) : Prop :=
  x ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A

/-- **(P11)** (cuts.md:117): the row is comparable, `r_{x_i} ≥ δ n_i`. -/
def Comparable (δ : ℝ) (W : V → ℝ) (x : V) (n : ℕ) : Prop := δ * (n : ℝ) ≤ (rx G d W x : ℝ)

/-- **The restricted maximal function of (P10)**: `max_{c₁R ≤ j ≤ C₁R} N_j|f|(x)`. -/
def nbMaxR (f : V → ℝ) (c₁ C₁ : ℝ) (R : ℕ) (x : V) : ℝ :=
  ⨆ j : ↥(Icc ⌈c₁ * R⌉₊ ⌊C₁ * R⌋₊), Matrix.mulVec (SCTransport.nbMat G d (j : ℕ)) (fun y => |f y|) x

/-- **The level power and length bound of (P12)** (cuts.md:124–125), the only form (P15) uses
(cuts.md:140 "for any set of coefficients `C_{iγ}` with the level power and length bound in (P12)"):
coefficients on simple paths `γ` from `x_i` (vertex lists, root first, `z(γ)` the last vertex), of
length `|γ| ≤ C_l r_i`, with `sup_k Σ_{|γ|=k} d^{-k}|d^k C_{iγ}|^b ≤ C_c`. -/
def P12Form {ι : Type*} (b Cc : ℝ) (Cl : ℕ) (x : ι → V) (r : ι → ℕ) (c : ι → List V → ℝ) :
    Prop :=
  ∀ i, (∀ γ, c i γ ≠ 0 → γ ∈ Walks.pfrom G (x i) ∧ γ.length ≤ Cl * r i + 1) ∧
    ∀ k : ℕ, ∑ γ ∈ (Walks.pfrom G (x i)).filter (fun γ => γ.length = k + 1),
      ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c i γ| ^ b ≤ Cc

end scales

/-! ## Row families for (P8), (P9) -/

/-- **A family of rows with their cuts and observables** (cuts.md:7 "directed rows `i = (a,x)`,
`x ∈ A`, with bounded multiplicity"; the cuts `T_i`, depths `n_i`, and the bounded linear
observable `Y_i = rowObs (T i) (c0 i) (a0 i) (w i)`). -/
structure RowFam (V : Type*) (d : ℕ) (ι : Type*) where
  /-- the root `x_i` -/
  x : ι → V
  /-- the excluded predecessor (`none`: full cut) -/
  pre : ι → Option V
  /-- the cut `T_i` -/
  T : ι → Cut V d
  /-- the depth parameter `n_i` -/
  n : ι → ℕ
  /-- constant part of the observable -/
  c0 : ι → ℝ
  /-- coefficient of the root spin -/
  a0 : ι → ℝ
  /-- coefficients of the depth-one spins -/
  w : ι → Fin (d + 1) → ℝ

section rowfam

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The hypotheses of (P9) on a row family**: each `T_i` is a balanced cut (balance constant `Kb`;
v1, statement review 2026-12-23: the completed full cuts of `cut_complete` are balanced only with a
constant `K(C₀)`, cuts.md:22) with the leaf profile `(C₀, n_i)` (`LeafProfile`), rooted in `A`, with
bounded multiplicity `mult`; the observable is bounded (`|a₀| + Σ|w| ≤ 2`) and reads only the root
and interior depth-one spins; the interior activities lie in `[λ₋, λ_c]` (so the cut is a
`SCHeat.PinTree`), and an excluded predecessor is always vacant (activity `0`: the pivot of (P3)). -/
structure RowsOK (lamLo : ℝ) (lam : V → ℝ) (A : Finset V) (Kb C₀ mult : ℕ) (F : RowFam V d ι) :
    Prop where
  cut : ∀ i, IsCut G d (F.x i) (F.pre i) (F.T i)
  bal : ∀ i, IsBal d (F.pre i) Kb (F.T i)
  prof : ∀ i, LeafProfile d (F.pre i) (F.T i) C₀ (F.n i)
  root_mem : ∀ i, F.x i ∈ A
  mult_le : ∀ z, (univ.filter (fun i => F.x i = z)).card ≤ mult
  obs_le : ∀ i, |F.a0 i| + ∑ k, |F.w i k| ≤ 2
  obs_int : ∀ i k, F.w i k ≠ 0 → [k] ∈ (F.T i).S
  lam_int : ∀ i, ∀ γ ∈ (F.T i).S, lamLo ≤ lam ((F.T i).lab γ) ∧ lam ((F.T i).lab γ) ≤ lamc d
  pre_vac : ∀ i b, F.pre i = some b → lam b = 0

/-- The retained group at scale `R` (cuts.md:89): `R ≤ n_i < 2R` and `t_{x_i} ≤ 1/R`. -/
def grp (K : ℝ) (A : Finset V) (F : RowFam V d ι) (R : ℕ) : Finset ι :=
  univ.filter (fun i => R ≤ F.n i ∧ F.n i < 2 * R ∧
    F.x i ∉ SCTransport.Hset G d K (1 / (R : ℝ)) A)

/-- **`Γ_{iy} = |Δ_y M_i|`** at the assignment `σ` (cuts.md:92), for the law `μ`. -/
def Gam (μ : (V → Bool) → ℝ) (F : RowFam V d ι) (i : ι) (y : V) (σ : V → Bool) : ℝ :=
  |flipDiff μ (Mcut μ (F.T i) (rowObs (F.T i) (F.c0 i) (F.a0 i) (F.w i))) y σ|

end rowfam

end CritFPTAS.SCCutsPre
