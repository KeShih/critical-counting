import CritFPTAS.SCProjK5Chain
import CritFPTAS.SCProjBridge
import CritFPTAS.SCPhi2Filter
import CritFPTAS.SCHeatDefs
import CritFPTAS.SCAnPoisson
import CritFPTAS.SCWordsLocal
import CritFPTAS.SCCubeCalc
import CritFPTAS.SCCubeDefsDet
import Mathlib.Data.Fintype.Vector

/-!
# SC-PROJECTION, definitions (sorry-free): `proof/projection.md` (K1)–(K10)

Obligation `scproj` (spin-core cluster **SC-PROJECTION**). Design log:
`formalization/reports/SCPROJ-design.md`. This module holds **only fixed definitions** (P16 rule 2:
every coefficient is a fixed Lean definition, never an existential) and a few proved facts about
them. The frozen statements are in `SCProjNodes.lean`.

## The model (`projection.md` §1)

* **Forward trees** are uniform slot trees `PTree n` with `d = n+1` child slots (root `[]` = the
  slot root `x`; the issuing pivot `u` is external, with spin `σu`). Nodes are the strict interior,
  leaves are pins (genuine terminals, missing slots and occurrences of `u` alike: "Children at the
  frontier are called pins … missing slots given fixed vacant values … An occurrence of `u` at the
  frontier is evaluated as a fixed vacancy"). Positions are root-first words `List (Fin (n+1))`.
* **Spins** are `σ : Pos n → Bool` on positions and `σu : Bool`; only tree positions are read.
  `trD` is the source `D_z = σ_z − λ_c/(1+λ_c)∏_{w∼z}V_w` with the tree neighbours of `z` (parent
  and the `d` child slots; "all neighbors except the parent are accounted for once by child slots").
* **Forward values** `tv T σ` are the critical recursion from the pin spins (reused
  `Probe2Layout`-bridge `occ`, promoted as `SC.Proj.Bridge.occ`): "At pins use the assigned spin.
  Even on a repeated pin this is an exact recursion".
* **Blocks** (§1.1): the complete tree of height `h` (`PTree.full h`), shell = its leaves at depth
  `h`. The (K2) transfer `blkA` is the explicit product of (K2) factors (K5-VERDICT §8 item 1:
  "State the (K2) product form as the *definition* of `A_s`"), over any `RCLike 𝕜` (ℝ for the real
  identity, ℂ for the polydisc). The interior coefficient `blkC` is the **Poisson coefficient** of
  the block remainder (`projection.md` §1.1: "Expand it as a sum of single-site centered residuals by
  inverting the sum of `I−P_z` on the conditional mean-zero space as in (W4)"), via the root's fixed
  solver `SCAn.Poisson.poissonSolve` (POISSON-INV, M-14). Last pieces: `lastC`, the same with the
  true pins and no output transfers.
* **Expansion** (§1.2): `expC` concatenates the block identities along the route to `z` through the
  regular piece roots `isReg`; an optional **override** `(a, p)` terminates the expansion at the
  shell site `a` with shell value `p` (the artificial shell of (K4)). `k3C` is (K3)'s `C_z`
  (override `none`) and (K4)'s `Ĉ_z` (override `some (a, p)`), zero off the interior and on `I[a]`.
  `expQ` is the transfer product `Q_a`.
* **Layout** (LAYOUT L2/L4/L5): the regular roots of the actual tree are those of the inherited
  layout of `T⁰` (root `Phi.Layout2.layoutT0`, `Phi.Layout2.inheritLayout`); shortening is the functional
  `shortAt` (stopped roots replaced by the full piece of depth `b+1`, `shortening.md:13`), and the
  incidence promotions are the functional `promAt` (`projection.md:104`).
* **(K4)**: the case list is the root's ONE list `Phi.K4.k4case2` (d6phi2, LAYOUT L6); `k4U` is `U`.

## Reused (exact names)

`Probe2Layout.{PTree, PTree.sub, PTree.mn, PTree.full, PTree.cap, PieceKind, la, lamK}`,
`Phi.Layout2.{layoutT0, inheritLayout}`, `K4.{k4case2, K4Case, chainPath}` (root);
`SC.Proj.Bridge.occ`, `SC.Proj.Bridge.val` (promoted `Probe2LAYOUTBridge`);
`SCHeat.treeG` (root); `SCAn.Poisson.{hcΩ, hcWt, hcAgree, gExt, poissonSolve}` (root);
`SC.Words.yInc` (SC-WORDS frozen `SCWordsLocal`, sha256 `720fef68…`); `SCCube.{unitCube, PhaseLaw,
rhoAvg, k10Sum, Bmat}` (root); `CritFPTAS.lamc`.
-/

noncomputable section

namespace CritFPTAS.SC.Proj

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson

variable {n : ℕ}

/-- Positions in a slot tree with `n+1` slots: root-first words. -/
abbrev Pos (n : ℕ) : Type := List (Fin (n + 1))

/-! ## 1. Tree positions, cuts, promotions, shortening -/

/-- The interior positions (nodes) of a slot tree. -/
def nodes : PTree n → Finset (Pos n)
  | leaf => ∅
  | node c => insert [] (univ.biUnion fun i => (nodes (c i)).image (List.cons i))

/-- The pin positions (leaves) of a slot tree. -/
def leaves : PTree n → Finset (Pos n)
  | leaf => {[]}
  | node c => univ.biUnion fun i => (leaves (c i)).image (List.cons i)

/-- `true` at a leaf. -/
def isLeaf : PTree n → Bool
  | leaf => true
  | node _ => false

/-- **Cut at a position**: replace the subtree at `a` by a leaf (a promoted cut, or the artificial
shell of (K4) whose value is supplied separately). No effect if `a` is not in the tree. -/
def cutAt : PTree n → Pos n → PTree n
  | _, [] => leaf
  | leaf, _ :: _ => leaf
  | node c, i :: p => node (fun j => if j = i then cutAt (c j) p else c j)

/-- **Promotions with a status table** (`projection.md:104`: "For each real terminal occurrence
`(v,a)`, promote the cut to `a` … A higher stop supersedes any stops below it"): the status of a
pin is read at its position; a node with a promoted leaf child is cut, top-down. -/
def promAt : PTree n → (Pos n → Bool) → PTree n
  | leaf, _ => leaf
  | node c, st =>
    if ∃ i, isLeaf (c i) = true ∧ st [i] = true then leaf
    else node (fun i => promAt (c i) (fun δ => st (i :: δ)))

/-- **Shortening** (`shortening.md:13`: "At the first block roots with `W_v` at least the
threshold, replace the remaining subtree by the full piece with pins `b+1` steps below the root"):
the first stopped positions are replaced by `cap (b+1)`. -/
def shortAt (b : ℕ) : PTree n → (Pos n → Bool) → PTree n
  | leaf, _ => leaf
  | node c, st =>
    if st [] then cap (b + 1) (node c)
    else node (fun i => shortAt b (c i) (fun δ => st (i :: δ)))

/-! ## 2. Spins, residuals, innovations -/

/-- `1` for `true`, `0` for `false`. -/
def bv (b : Bool) : ℝ := if b then 1 else 0

/-- The spin at a position. -/
def sp (σ : Pos n → Bool) (γ : Pos n) : ℝ := bv (σ γ)

/-- The spin of the tree parent; the issuing pivot `u` at the root. -/
def parS (σu : Bool) (σ : Pos n → Bool) (γ : Pos n) : Bool :=
  if γ = [] then σu else σ γ.dropLast

/-- `β = λ_c/(1+λ_c)`. -/
def betaC (n : ℕ) : ℝ := lamc (n + 1) / (1 + lamc (n + 1))

/-- **The single-site residual** `D_z = σ_z − λ_c/(1+λ_c) ∏_{w∼z} V_w` (`projection.md:7`), with the
tree neighbours of `z`: its parent (`u` at the root) and its `d` child slots. -/
def trD (σu : Bool) (σ : Pos n → Bool) (z : Pos n) : ℝ :=
  sp σ z - betaC n * (1 - bv (parS σu σ z)) * ∏ i : Fin (n + 1), (1 - sp σ (z ++ [i]))

/-- **The shell innovation** `Y^t_{par(γ),γ} = t V_{par(γ)} − σ_γ` (`projection.md:27`). -/
def yT (t : ℝ) (σu : Bool) (σ : Pos n → Bool) (γ : Pos n) : ℝ :=
  t * (1 - bv (parS σu σ γ)) - sp σ γ

/-- `p = 1/d`. -/
def pN (n : ℕ) : ℝ := 1 / ((n + 1 : ℕ) : ℝ)

/-- **The incidence** `Y_{u,x} = p V_u − σ_x` (`projection.md:7`), as SC-WORDS' `yInc`. -/
def yUX (σu : Bool) (σ : Pos n → Bool) : ℝ := SC.Words.yInc (n + 1) (bv σu) (sp σ [])

/-- **Feasibility on the tree**: no two adjacent occupied positions (the incoming parent included).
A pulled-back hard-core configuration of the graph is feasible (tree edges are graph edges). -/
def TFeas (T : PTree n) (σu : Bool) (σ : Pos n → Bool) : Prop :=
  (σu = true → σ [] = false) ∧ ∀ γ ∈ nodes T, ∀ i : Fin (n + 1), σ γ = true → σ (γ ++ [i]) = false

/-! ## 3. Forward values -/

/-- **The forward occupancy** `t_γ` on the actual tree, from the pin spins (`projection.md:15`). -/
def tv (T : PTree n) (σ : Pos n → Bool) : Pos n → ℝ := Bridge.occ T (sp σ)

/-- **The recalculated (hatted) forward values** with the artificial shell value `pa` at `a`
(`projection.md:70`: "Compute a new expansion with `t_a = p` … Recalculate all probabilities and
coefficients above `a`, denoting them by hats"). -/
def tvO (T : PTree n) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) : Pos n → ℝ :=
  Bridge.occ (cutAt T a) (fun δ => if δ = a then pa else sp σ δ)

/-- Forward values with an optional override. -/
def tf (T : PTree n) (σ : Pos n → Bool) : Option (Pos n × ℝ) → Pos n → ℝ
  | none => tv T σ
  | some (a, pa) => tvO T σ a pa

/-! ## 4. One block (over `𝕜`): the (K2) transfer and the Poisson coefficients -/

section Block

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `1`/`0` in `𝕜`. -/
def bK (b : Bool) : 𝕜 := if b then 1 else 0

/-- The critical forward update `Ψ(q) = λ_c∏(1−q_i)/(1+λ_c∏(1−q_i))` over `𝕜` (`projection.md:17`). -/
def psiK (q : Fin (n + 1) → 𝕜) : 𝕜 :=
  ((lamc (n + 1) : ℝ) : 𝕜) * (∏ i, (1 - q i)) / (1 + ((lamc (n + 1) : ℝ) : 𝕜) * ∏ i, (1 - q i))

/-- The value at the root of the complete tree of height `h` with values `x` at depth `h` (the
`L`-level forward update of the block, read at the shell). -/
def fullV : ℕ → (Pos n → 𝕜) → 𝕜
  | 0, x => x []
  | h + 1, x => psiK (fun i => fullV h (fun δ => x (i :: δ)))

/-- `H_k(τ^k) = E_0[1−σ_k | τ^k]/q_k` for the branch `k` (height `h`) of a block of height `h+1`
(`projection.md:31`): the pinned posterior is the recursion with the shell spins as pins. -/
def hK (h : ℕ) (t : Pos n → 𝕜) (τ : Pos n → Bool) (k : Fin (n + 1)) : 𝕜 :=
  (1 - fullV h (fun δ => bK (τ (k :: δ)))) / (1 - fullV h (fun δ => t (k :: δ)))

/-- **The (K2) factor** for the shell site `s` in branch `j` of a block of height `h+1`
(`projection.md:42`): `−(t_v q_v/q_j) ∏_{k<j}H_k(τ^k) / (q_v + t_v ∏_k H_k((τ^{s←1})^k))`. -/
def k2F (h : ℕ) (t : Pos n → 𝕜) (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n) : 𝕜 :=
  -(fullV (h + 1) t * (1 - fullV (h + 1) t) / (1 - fullV h (fun δ => t (j :: δ)))) *
    (∏ k ∈ univ.filter (· < j), hK h t τ k) /
    ((1 - fullV (h + 1) t) + fullV (h + 1) t * ∏ k, hK h t (Function.update τ s true) k)

/-- **The block transfer `A_s`** (the (K2) product form; `projection.md:29–42`: "For a depth-zero
tree take the transfer one … the required coefficient at `s` in branch `j` is the child's coefficient
multiplied by (K2)"). Shell probabilities `t` and shell spins `τ` are read at depth `h`; zero off the
shell. Incoming parent vacant (the factor `V` is applied by the user, `bA`). -/
def blkA : ℕ → (Pos n → 𝕜) → (Pos n → Bool) → Pos n → 𝕜
  | 0, _, _, s => if s = [] then 1 else 0
  | _ + 1, _, _, [] => 0
  | h + 1, t, τ, j :: s' =>
      k2F h t τ j (j :: s') * blkA h (fun δ => t (j :: δ)) (fun δ => τ (j :: δ)) s'

/-- The tree graph on positions (reused `SCHeat.treeG`). -/
abbrev tG (n : ℕ) : SimpleGraph (Pos n) := SCHeat.treeG (Fin (n + 1))

/-- The free interior sites of the complete block of height `h` given the shell spins `τ`
(interior sites with an occupied shell child are forced vacant: the pin encoding of
`SCAn.Poisson.hcΩ`, "an occupied pin deletes its neighbours"). -/
def blkFree (h : ℕ) (τ : Pos n → Bool) : Finset (Pos n) :=
  (nodes (full h : PTree n)).filter fun γ =>
    ∀ i : Fin (n + 1), ¬ (γ ++ [i] ∈ leaves (full h : PTree n) ∧ τ (γ ++ [i]) = true)

/-- The block spin assignment from the shell spins `τ` and an interior occupied set `I`. -/
def blkSpin (h : ℕ) (τ : Pos n → Bool) (I : Finset (Pos n)) (γ : Pos n) : Bool :=
  if γ ∈ leaves (full h : PTree n) then τ γ else decide (γ ∈ I)

/-- **The block remainder** `Y^t_{u,v} − Σ_s A_s Y^t_{par(s),s}` at a vacant incoming parent, as a
function of the interior configuration (`projection.md:44`: "At each fixed shell assignment the
remaining difference has mean zero under the actual conditional interior law"). -/
def blkW (h : ℕ) (t : Pos n → 𝕜) (τ : Pos n → Bool) (I : Finset (Pos n)) : 𝕜 :=
  (fullV h t - bK (blkSpin h τ I [])) -
    ∑ s ∈ leaves (full h : PTree n),
      blkA h t τ s * (t s * (1 - bK (parS false (blkSpin h τ I) s)) - bK (τ s))

/-- **The Poisson coefficient** `c_z = g(z←1) − g(z←0)`, `g = poissonSolve W` (root POISSON-INV,
`SCAn.Poisson.hc_poisson_expansion`): it omits `σ_z`. -/
def poisC {S : Finset (Pos n)} (W : hcΩ (tG n) S → 𝕜) (I : Finset (Pos n)) (z : Pos n) : 𝕜 :=
  gExt (tG n) (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W)
      (insert z (I.erase z)) -
    gExt (tG n) (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W)
      (I.erase z)

/-- The interior occupied set of a block assignment. -/
def blkOcc (h : ℕ) (σ : Pos n → Bool) : Finset (Pos n) :=
  (nodes (full h : PTree n)).filter fun γ => σ γ = true

/-- **The block interior coefficient `c_z`** (`projection.md:27, 44`), for the block assignment `σ`
(interior and shell), shell probabilities `t`, incoming parent vacant. -/
def blkC (h : ℕ) (t : Pos n → 𝕜) (σ : Pos n → Bool) (z : Pos n) : 𝕜 :=
  poisC (S := blkFree h σ) (fun I => blkW h t σ I.1) (blkOcc h σ) z

end Block

/-! ## 5. Last pieces -/

/-- The free interior sites of a last piece `s` with pin spins `pin`. -/
def lastFree (s : PTree n) (pin : Pos n → Bool) : Finset (Pos n) :=
  (nodes s).filter fun γ => ∀ i : Fin (n + 1), ¬ (γ ++ [i] ∈ leaves s ∧ pin (γ ++ [i]) = true)

/-- The spin assignment of a last piece from its pins and an interior occupied set. -/
def lastSpin (s : PTree n) (pin : Pos n → Bool) (I : Finset (Pos n)) (γ : Pos n) : Bool :=
  if γ ∈ leaves s then pin γ else decide (γ ∈ I)

/-- The last-piece remainder `t_v − σ_v` at a vacant incoming parent ("In a last piece use the
interior calculation directly with the true pins and no output transfers"). -/
def lastW (s : PTree n) (pin : Pos n → Bool) (I : Finset (Pos n)) : ℝ :=
  Bridge.val s (sp pin) - bv (lastSpin s pin I [])

/-- **The last-piece coefficient** (Poisson coefficient of `lastW`). -/
def lastC (s : PTree n) (σ : Pos n → Bool) (z : Pos n) : ℝ :=
  poisC (S := lastFree s σ) (fun I => (lastW s σ I.1 : ℝ)) ((nodes s).filter fun γ => σ γ = true) z

/-! ## 6. The expansion along the tree: (K3) and the hatted (K4) -/

/-- The block transfer at the regular root `r` of the actual tree (zero at an occupied incoming
parent: "At an occupied incoming parent use zero for all coefficients"). -/
def bA (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool)
    (r s : Pos n) : ℝ :=
  if parS σu σ r then 0
  else blkA (𝕜 := ℝ) L (fun γ => tf T σ ov (r ++ γ)) (fun γ => σ (r ++ γ)) s

/-- The block interior coefficient at the regular root `r`. -/
def bC (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool)
    (r γ : Pos n) : ℝ :=
  if parS σu σ r then 0
  else blkC (𝕜 := ℝ) L (fun γ' => tf T σ ov (r ++ γ')) (fun γ' => σ (r ++ γ')) γ

/-- The last-piece coefficient at the last root `r`. -/
def lC (T : PTree n) (σu : Bool) (σ : Pos n → Bool) (r γ : Pos n) : ℝ :=
  if parS σu σ r then 0
  else
    match T.sub r with
    | some s => lastC s (fun δ => σ (r ++ δ)) γ
    | none => 0

/-- **The route coefficient** (`projection.md:50`: "Write `C_z` for the product along the route to
`z` with its final interior coefficient"), from the piece root `r`, with fuel. With an override
`(a, p)` the expansion stops at the shell site `a` (`z ∈ I[a]` gets `0`). -/
def expC (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) : ℕ → Pos n → Pos n → ℝ
  | 0, _, _ => 0
  | f + 1, r, z =>
    if r <+: z then
      if isReg r = true then
        if z.length < r.length + L then bC L T ov σu σ r (z.drop r.length)
        else if ov.map Prod.fst = some (z.take (r.length + L)) then 0
        else bA L T ov σu σ r ((z.take (r.length + L)).drop r.length) *
          expC L T isReg ov σu σ f (z.take (r.length + L)) z
      else lC T σu σ r (z.drop r.length)
    else 0

/-- **(K3)'s `C_z`** (override `none`) and **(K4)'s `Ĉ_z`** (override `some (a, p)`): zero off the
interior of the actual tree ("zero for any omitted site"). -/
def k3C (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n) : ℝ :=
  if z ∈ nodes T then expC L T isReg ov σu σ (z.length + 1) [] z else 0

/-- **The transfer product `Q_a`** along the regular blocks from `r` to `a`, with fuel. -/
def expQ (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) : ℕ → Pos n → Pos n → ℝ
  | 0, _, _ => 0
  | f + 1, r, a =>
    if r = a then 1
    else if r <+: a ∧ isReg r = true ∧ r.length + L ≤ a.length then
      bA L T ov σu σ r ((a.take (r.length + L)).drop r.length) *
        expQ L T isReg ov σu σ f (a.take (r.length + L)) a
    else 0

/-- `Q_a` from the slot root. -/
def k3Q (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (a : Pos n) : ℝ :=
  expQ L T isReg ov σu σ (a.length + 1) [] a

/-! ## 7. Layout glue (LAYOUT L2/L4/L5/L6) -/

/-- **The regular roots of the actual tree**: those of the layout of `T⁰` inherited after the stops
(LAYOUT L2: "A shortened or promoted tree inherits the layout of T⁰ … and is never re-laid out"). -/
def isRegOf (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool) (r : Pos n) : Bool :=
  decide ((r, PieceKind.regular) ∈ Phi.Layout2.inheritLayout (Phi.Layout2.layoutT0 L b T0) stopped)

/-- **Piece well-formedness on the actual tree**: every regular root has a complete block of depth
`L` whose shell sites have all their children interior (so shell probabilities lie in `(0,1)`). -/
def PiecesOK (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) : Prop :=
  ∀ r, isReg r = true → ∃ s, T.sub r = some s ∧ L + 2 ≤ s.mn

/-- **Admissible stops** (`shortening.md:13`: shortening is applied "at each regular block root",
"Blocks before such a stop can retain their original layout"): every stopped position is a regular
root of the layout of `T⁰`, at depth at least `L`. -/
def StopOK (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool) : Prop :=
  ∀ r, stopped r = true → L ≤ r.length ∧ (r, PieceKind.regular) ∈ Phi.Layout2.layoutT0 L b T0

/-- **`a` is reached from the root through regular blocks** (`projection.md:70`: "Otherwise the
successor chain reaches `a` through regular blocks"). -/
def Reach (L : ℕ) (isReg : Pos n → Bool) (a : Pos n) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ a.length = m * L ∧ ∀ k < m, isReg (a.take (k * L)) = true

/-! ## 8. (K4), (K5) -/

/-- The last block boundary `a` on the natural forward path (`projection.md:68`). -/
def k4a (L Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)) : Pos n :=
  Phi.K4.chainPath J (la L (lamK ω g Bbuf))

/-- **`U` of (K4)** (`projection.md:68–75`), by the root's ONE case list `Phi.K4.k4case2` (LAYOUT L6):
(a) bounded gap, `U = Y_{u,x} − (p−t_x)V_u = t_xV_u − σ_x`; (b), (d) `U = 0`; (c) the switch,
`U = (t_x − t̂_x)V_u + Q_a(pV_{par(a)} − σ_a)` with the hatted transfers. -/
def k4U (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped : Pos n → Prop) (T : PTree n) (isReg : Pos n → Bool) (σu : Bool)
    (σ : Pos n → Bool) : ℝ :=
  match Phi.K4.k4case2 L b Bbuf ω g T0 J stopped with
  | .a => yT (tv T σ []) σu σ []
  | .b => 0
  | .d => 0
  | .c =>
      (tv T σ [] - tvO T σ (k4a L Bbuf ω g J) (pN n) []) * (1 - bv σu) +
        k3Q L T isReg (some (k4a L Bbuf ω g J, pN n)) σu σ (k4a L Bbuf ω g J) *
          yT (pN n) σu σ (k4a L Bbuf ω g J)

/-- **The coefficients of (K4)**: none in case (a); (K3)'s in (b), (d); the hatted `Ĉ_z` in (c). -/
def k4C (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1))
    (stopped : Pos n → Prop) (T : PTree n) (isReg : Pos n → Bool) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n) : ℝ :=
  match Phi.K4.k4case2 L b Bbuf ω g T0 J stopped with
  | .a => 0
  | .b => k3C L T isReg none σu σ z
  | .d => k3C L T isReg none σu σ z
  | .c => k3C L T isReg (some (k4a L Bbuf ω g J, pN n)) σu σ z

/-- **The (K5) constant** `C_α = 2 d^{L+4B+5}` (K5-VERDICT §2.3, §6; PARAMS-SC 47d `B.Calpha`),
`B = B_buf` the (K4) buffer. -/
def CK5 (n L Bbuf : ℕ) : ℝ := 2 * ((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5)

/-! ## 9. (K6): routes counted by distinct tree edges -/

/-- The edges of the route from the root to `z`, each named by its lower endpoint. -/
def routeE (z : Pos n) : Finset (Pos n) := (Finset.range z.length).image fun k => z.take (k + 1)

/-- `|Γ|` for a union of routes: the number of distinct tree edges (`projection.md:83`: "With `|·|`
counting distinct tree edges"). -/
def unionLen (zs : List (Pos n)) : ℕ := (zs.foldr (fun z acc => routeE z ∪ acc) ∅).card

/-! ## 10. (K1) on the polydisc: shell coordinates -/

/-- Shell coordinates of a block of height `L`: words of length `L`. -/
abbrev ShellIx (n L : ℕ) : Type := List.Vector (Fin (n + 1)) L

/-- Shell values as a function on positions (zero off the shell). -/
def extV {𝕜 : Type*} [Zero 𝕜] {L : ℕ} (x : ShellIx n L → 𝕜) (γ : Pos n) : 𝕜 :=
  if h : γ.length = L then x ⟨γ, h⟩ else 0

/-- The neutral vector of shell probabilities `(1/d, …, 1/d)`. -/
def neut (n L : ℕ) : ShellIx n L → ℂ := fun _ => ((pN n : ℝ) : ℂ)

/-! ## 11. (K9) rows -/

/-- **The (K9) slot coefficients** (`projection.md:134`): `1` on the single slot of a side row;
`1 − d𝟙_{J_i=x}` on the `d` forward slots of a directional row. -/
def rowA (dir : Bool) (J x : Fin (n + 1)) (side : Fin (n + 1)) : ℝ :=
  if dir then 1 - ((n + 1 : ℕ) : ℝ) * (if J = x then 1 else 0) else (if x = side then 1 else 0)

/-! ## 12. (K10): the frozen interface statement -/

open MeasureTheory in
/-- **The (K10) statement** of `CritFPTAS.SCCube.k10` (workstream `sncube`, file
`SCCubeDet.lean`, frozen sha256 `3a60562deb7147babc17caa329fc169bc3023fe4b5da802cbf97ad734811aa3b`),
copied verbatim at `Type` (interface-first, LOCAL_WORKFLOW §4c): `C²` fields vanishing on their own
faces, a finite phase law with moments up to `|I|`. -/
def K10Iface : Prop :=
  ∀ {Q ι : Type} [Fintype Q] [DecidableEq Q] [DecidableEq ι] (I : Finset ι) (Y : ι → ℂ)
    (V : ι → Q → (Q → ℝ) → ℂ), (∀ i q, ContDiff ℝ 2 (V i q)) →
    (∀ i q u, u ∈ SCCube.unitCube Q → (u q = 0 ∨ u q = 1) → V i q u = 0) →
    ∀ {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ), SCCube.PhaseLaw K I.card p W →
    ∏ i ∈ I, Y i =
      ∫ u in SCCube.unitCube Q, SCCube.rhoAvg p W
        (fun ρ => SCCube.k10Sum I Y (fun i q e => SCCube.Bmat V i q e u) ρ)

/-! ## 13. Declared arguments: the route neighbourhood (`projection.md:50`, §4) -/

/-- The positions of the complete block of height `L` (interior and shell). -/
def blockPos (n L : ℕ) : Finset (Pos n) := nodes (full L : PTree n) ∪ leaves (full L : PTree n)

/-- **The route neighbourhood** from the piece root `r` to `z`, with fuel: the incoming parent of
each piece root, the positions of each regular block on the route and of the final piece
(`projection.md:50`: "Apart from the pins of the tree, its spin arguments are inside a fixed block
neighborhood of that route including the incoming parent"). -/
def expNb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) : ℕ → Pos n → Pos n → Finset (Pos n)
  | 0, _, _ => ∅
  | f + 1, r, z =>
    if r <+: z then
      insert r.dropLast <|
        if isReg r = true then
          (blockPos n L).image (r ++ ·) ∪
            (if z.length < r.length + L then ∅ else expNb L T isReg f (z.take (r.length + L)) z)
        else
          match T.sub r with
          | some s => (nodes s ∪ leaves s).image (r ++ ·)
          | none => ∅
    else ∅

/-- The declared spin arguments of `C_z` besides `σu` and the pins of the tree. -/
def k3Nb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (z : Pos n) : Finset (Pos n) :=
  expNb L T isReg (z.length + 1) [] z

/-! ## 14. Statement definitions for (K1)-REAL Lemma T and (K6) (Props; no content hidden) -/

/-- **Lemma T** (K5-VERDICT §2.2, §8 item 1; `projection.md:29`: "`|A_s| ≤ d^{-αL}`"), at real shell
probabilities in the sandwich interval `I_b`, with the guard `∀α<1 ∃L₀ ∃b₀ ∀L≥L₀ ∀b≥b₀`. -/
def LemmaTStmt (n : ℕ) : Prop :=
  ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 1 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
    ∀ t : Pos n → ℝ, (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) b) →
      ∀ (τ : Pos n → Bool) (s : Pos n),
        |blkA (𝕜 := ℝ) L t τ s| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α * (L : ℝ)))

/-- The coordinate perturbation `t + δ e_s`. -/
def bump (t : Pos n → ℝ) (s : Pos n) (δ : ℝ) : Pos n → ℝ := t + δ • Pi.single s (1 : ℝ)

/-- The mixed second difference of `f` in the shell inputs `s₁, s₂`. -/
def sd2 (f : (Pos n → ℝ) → ℝ) (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ) : ℝ :=
  f (bump (bump t s₁ δ₁) s₂ δ₂) - f (bump t s₁ δ₁) - f (bump t s₂ δ₂) + f t

/-- **The (K6) mixed-second-derivative block bound** (named step; PROBE3-SYNTHESIS §2.8, §4.3;
`projection.md:89`: "It first joins the two routes in their branching block or in an ancestor, where
one second derivative is bounded by a block constant"): for each block height `L` one constant `M`
bounds the first and mixed second differences of every block coefficient (`A_s`, `c_z`, the
`L`-level forward update) at real shell probabilities in `I_1 = [0, β]` (the four corners in `I_1`;
the sandwich intervals are nested, so this covers every `I_b`). -/
def MixedBlock (n : ℕ) : Prop :=
  ∀ L : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ),
    (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) 1 ∧
      bump t s₁ δ₁ s ∈ SCAng.sandI (n + 1) 1 ∧ bump t s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1 ∧
      bump (bump t s₁ δ₁) s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1) →
    (∀ (τ : Pos n → Bool) (s : Pos n),
      |sd2 (fun x => blkA (𝕜 := ℝ) L x τ s) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |blkA (𝕜 := ℝ) L (bump t s₁ δ₁) τ s - blkA (𝕜 := ℝ) L t τ s| ≤ M * |δ₁|) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      |sd2 (fun x => blkC (𝕜 := ℝ) L x σ z) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |blkC (𝕜 := ℝ) L (bump t s₁ δ₁) σ z - blkC (𝕜 := ℝ) L t σ z| ≤ M * |δ₁|) ∧
    (|sd2 (fun x => fullV (𝕜 := ℝ) L x) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
      |fullV (𝕜 := ℝ) L (bump t s₁ δ₁) - fullV (𝕜 := ℝ) L t| ≤ M * |δ₁|)

/-- The actual tree: `T⁰` shortened at `stopped`, then promoted with the status table `st`. -/
def actT (b : ℕ) (T0 : PTree n) (stopped st : Pos n → Bool) : PTree n :=
  promAt (shortAt b T0 stopped) st

/-- `d^{-x}`. -/
def dpow (n : ℕ) (x : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-x)

/-- **(K6), first bound** at fixed `α, L, b, C` (`projection.md:83`: `|K| ≤ C_α d^{−α|Γ|}`, `Γ` the
route from `x` to `z`; "the first bound always"). -/
def K6First (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced 4 T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool), TFeas (actT b T0 stopped st) σu σ →
      ∀ z : Pos n,
        |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z| ≤
          C * dpow n (α * z.length)

/-- **(K6), one terminal status change** (`projection.md:81`: "If testing one change of a terminal
status from retained to promoted, add the route to this terminal occurrence to `Γ` and take the
**difference** of the two values before bounding"): the terminal `e` (a pin of the shortened tree)
is switched to promoted. -/
def K6Term (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced 4 T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (e : Pos n),
      e ∈ leaves (shortAt b T0 stopped) →
      TFeas (actT b T0 stopped st) σu σ →
      TFeas (actT b T0 stopped (Function.update st e true)) σu σ →
      ∀ z : Pos n,
        |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z -
            k3C L (actT b T0 stopped (Function.update st e true)) (isRegOf L b T0 stopped) none σu σ z| ≤
          C * dpow n (α * unionLen [z, e])

/-- **(K6), the switch case** (`projection.md:83–84`): `|K̂| ≤ C d^{−α|Γ|}`, `|K̂ − K| ≤
C d^{−α|Γ ∪ [x,a]|}` "in the switch case" (`K̂` from (K4) with deleted terms set to zero). -/
def K6Switch (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced 4 T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool), TFeas (actT b T0 stopped st) σu σ →
      ∀ (Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)),
        Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        ∀ z : Pos n,
          |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z| ≤ C * dpow n (α * z.length) ∧
          |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped)
              (some (k4a L Bbuf ω g J, pN n)) σu σ z -
            k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z| ≤
            C * dpow n (α * unionLen [z, k4a L Bbuf ω g J])

/-- **(K6), switch and terminal change together** (`projection.md:83`: "`|K|+|K̂| ≤ C_α d^{−α|Γ|}`,
`|K̂−K| ≤ C_α d^{−α|Γ∪[x,a]|}`" with `K` "its indicated difference"). -/
def K6SwitchTerm (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  ∀ T0 : PTree n, Balanced 4 T0 → ∀ stopped : Pos n → Bool, StopOK L b T0 stopped →
    ∀ (st : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool) (e : Pos n),
      e ∈ leaves (shortAt b T0 stopped) →
      TFeas (actT b T0 stopped st) σu σ →
      TFeas (actT b T0 stopped (Function.update st e true)) σu σ →
      ∀ (Bbuf : ℕ) (ω : ℝ) (g : ℕ) (J : ℕ → Fin (n + 1)),
        Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        ∀ z : Pos n,
          let ov := some (k4a L Bbuf ω g J, pN n)
          let isReg := isRegOf L b T0 stopped
          let T := actT b T0 stopped st
          let T' := actT b T0 stopped (Function.update st e true)
          |k3C L T isReg ov σu σ z - k3C L T' isReg ov σu σ z| ≤
              C * dpow n (α * unionLen [z, e]) ∧
          |(k3C L T isReg ov σu σ z - k3C L T' isReg ov σu σ z) -
              (k3C L T isReg none σu σ z - k3C L T' isReg none σu σ z)| ≤
              C * dpow n (α * unionLen [z, e, k4a L Bbuf ω g J])

/-- **(K6), all parts at common constants.** -/
def K6All (n : ℕ) (α : ℝ) (L b : ℕ) (C : ℝ) : Prop :=
  K6First n α L b C ∧ K6Term n α L b C ∧ K6Switch n α L b C ∧ K6SwitchTerm n α L b C

/-! ## 15. Realization in the law graph (REALIZE-LAYOUT, graph side) -/

/-- **A forward tree realized in the law graph** `G` from the issuing pivot `u`
(`projection.md:12`): interior positions carry vertices; a pin carries a vertex or is a fixed vacancy
(`none`: a missing slot, or an occurrence of `u`); tree edges are graph edges; every graph neighbour
of an interior vertex is its tree parent (`u` at the root), `u` itself, or a child-slot label ("At
each interior site all neighbors except the parent are accounted for once by child slots"). -/
structure Realize {V : Type} (G : SimpleGraph V) (u : V) (T : PTree n) where
  /-- vertex labels of positions (`none` = fixed vacancy) -/
  lab : Pos n → Option V
  /-- interior positions carry vertices -/
  node_some : ∀ γ ∈ nodes T, (lab γ).isSome
  /-- the slot root is a neighbour of `u` -/
  root_adj : ∀ x, lab [] = some x → G.Adj u x
  /-- tree edges are graph edges -/
  adj : ∀ γ ∈ nodes T, ∀ (i : Fin (n + 1)) (v w : V), lab γ = some v → lab (γ ++ [i]) = some w →
    G.Adj v w
  /-- the neighbours of an interior vertex are accounted for -/
  complete : ∀ γ ∈ nodes T, ∀ v w : V, lab γ = some v → G.Adj v w →
    w = u ∨ (γ ≠ [] ∧ lab γ.dropLast = some w) ∨ ∃ i, lab (γ ++ [i]) = some w

/-- **The pulled-back spins** of a graph configuration `ω` (fixed vacancies read `0`). -/
def pullS {V : Type} [DecidableEq V] (lab : Pos n → Option V) (ω : Finset V) (γ : Pos n) : Bool :=
  match lab γ with
  | some w => decide (w ∈ ω)
  | none => false

/-- The extension of a status table on the pins `E` to all positions. -/
def extSt {E : Finset (Pos n)} (st : ↥E → Bool) (γ : Pos n) : Bool :=
  if h : γ ∈ E then st ⟨γ, h⟩ else false

/-! ## 16. Proved facts about the complete block -/

/-- The nodes of the complete tree of height `h` are the words of length `< h`. -/
theorem mem_nodes_full : ∀ (h : ℕ) (γ : Pos n), γ ∈ nodes (full h : PTree n) ↔ γ.length < h
  | 0, γ => by simp [full, nodes]
  | h + 1, [] => by simp [full, nodes]
  | h + 1, i :: γ => by
      simp only [full, nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, δ, hδ, rfl, rfl⟩
        have := (mem_nodes_full h δ).1 hδ; omega
      · intro hl
        exact ⟨i, γ, (mem_nodes_full h γ).2 (by omega), rfl, rfl⟩

/-- The leaves of the complete tree of height `h` are the words of length `h`. -/
theorem mem_leaves_full : ∀ (h : ℕ) (γ : Pos n), γ ∈ leaves (full h : PTree n) ↔ γ.length = h
  | 0, γ => by cases γ <;> simp [full, leaves]
  | h + 1, [] => by simp [full, leaves]
  | h + 1, i :: γ => by
      simp only [full, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, δ, hδ, rfl, rfl⟩
        have := (mem_leaves_full h δ).1 hδ; omega
      · intro hl
        exact ⟨i, γ, (mem_leaves_full h γ).2 (by omega), rfl, rfl⟩

end CritFPTAS.SC.Proj
