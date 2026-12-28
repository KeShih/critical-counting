import CritFPTAS.SpecV3Defs
import CritFPTAS.KLADefs
import CritFPTAS.KEnumDefs
import CritFPTAS.CITNDefs
import CritFPTAS.LinOracleTRep

/-!
# COMP-C: the computable compression procedure (pure definitions, sorry-free)

Obligation `compc`; design log `formalization/reports/COMPC-design.md`.  Source:
`reports/simplify/COMPUTABLE-SIMPLIFIED.md` §1.4 and §3 Step 7; `reports/simplify/computable/compress.md`
§4.0–§4.7 (procedure, MIX-Q, COV-EVAL, shift, SEL-HS, blocks, rounding), with the precision record
of §1.1(A) replacing the verification loop of §4.8.

Every definition here is computable and uses no `Classical`; the only proof is the `mem_iff` field
of `suppAppend`.

* `CompressProcS` — the procedure type with an explicit support enumeration (decision D-P1).
* `mixQ` — MIX-Q: the mixture merged into one rational product, weights `sqrtLo |c_i|`.
* `selHS` — SEL-HS: trace-drop column selection with an HS stopping test (fuel-bounded).
* `cutStep`, `cutsQ` — the sequential cuts: covariance of the partially projected product from a
  CIT object on the doubled table (`kronQ`, `kronV`, `dblMat`), symmetrized, rounded and shifted,
  then SEL-HS; cut `s` uses the projections of the cuts `< s` (input side).
* `blkB`, `coreG`, `outFA` — the block layout (`u` and `v` folded into the first and the last
  block), `sqrtLo` normalization, shrink-and-round and the LDLᵀ `ContrCert`.
* `compressWith cit kc` — the procedure for a given CIT procedure; `compressQS p` uses
  `CITN.citN p` and the compression exponent `p.kc`.
-/

namespace CritFPTAS.CompC

open CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN
open Matrix

variable {d : ℕ}

/-! ## The procedure type (decision D-P1) -/

/-- **A compression procedure with an explicit support enumeration** (GAPS D-P1: computable
procedure families take the table together with `sE : SuppEnum 𝔗`); otherwise `CompressProcT`. -/
abbrev CompressProcS (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → (𝔗 : PublicTable V d) →
    SuppEnum 𝔗 → ℕ → MixRepT V d → ℚ → MixRepT V d

/-- The support enumeration of a concatenated table (the lists of both tables, side by side). -/
def suppAppend {V : Type*} [DecidableEq V] {𝔗₁ 𝔗₂ : PublicTable V d} (s₁ : SuppEnum 𝔗₁)
    (s₂ : SuppEnum 𝔗₂) : SuppEnum (𝔗₁.append 𝔗₂) where
  L := Fin.append s₁.L s₂.L
  mem_iff := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · intro t p c ℓ T
      rw [Fin.append_left, PublicTable.append_supp_castAdd]
      exact s₁.mem_iff i t p c ℓ T
    · intro t p c ℓ T
      rw [Fin.append_right, PublicTable.append_supp_natAdd]
      exact s₂.mem_iff j t p c ℓ T

/-! ## Parameters (compress.md §4.0, with the precision exponent `kc`) -/

/-- `c₀ = max 1 ⌈1/η⌉`; the working accuracy is `1/c₀ ≤ min η 1`. -/
def c0 (η : ℚ) : ℕ := max 1 ⌈η⁻¹⌉₊

/-- `X = 4(n + t + 2)c₀`. -/
def bigX (n t : ℕ) (η : ℚ) : ℕ := 4 * (n + t + 2) * c0 η

/-- The CUTSQ threshold `γ = 1/(2X^{6kc+4})` (IntegT5Real.lean:12 parameter choice). -/
def gam (kc X : ℕ) : ℚ := 1 / (2 * (X : ℚ) ^ (6 * kc + 4))

/-- The SEL-HS threshold `θ = γ⁴/4` (compress.md §4.3, HS-triangle route). -/
def theta (kc X : ℕ) : ℚ := gam kc X ^ 4 / 4

/-- The SEL-HS fuel `288 X^{24kc+16} + 1 > 2T₀²/θ` with `T₀ = 3/2`. -/
def fuel (kc X : ℕ) : ℕ := 288 * X ^ (24 * kc + 16) + 1

/-- The HS budget of the shifted covariance, `η₁ = γ²/(4(r+1))`. -/
def eta1 (kc X r : ℕ) : ℚ := gam kc X ^ 2 / (4 * ((r : ℚ) + 1))

/-- The covariance rounding grid `32(r+1)²X^{12kc+8} ≥ 2r/η₁`. -/
def nCov (kc X r : ℕ) : ℕ := 32 * (r + 1) ^ 2 * X ^ (12 * kc + 8)

/-- The SEL-HS column grid `8(r+1)(8 + 1152X^{24kc+16})` (`√r/N ≤ min(1/8, θ/(8T₀²))`). -/
def nSel (kc X r : ℕ) : ℕ := 8 * (r + 1) * (8 + 1152 * X ^ (24 * kc + 16))

/-- The MIX-Q tolerance `1/(8c₀(len+1))`. -/
def tauMix (η : ℚ) (len : ℕ) : ℚ := 1 / (8 * (c0 η : ℚ) * ((len : ℚ) + 1))

/-- The shrink `κ₀ = 1/(16(t+1)c₀)`. -/
def kap0 (t : ℕ) (η : ℚ) : ℚ := 1 / (16 * ((t : ℚ) + 1) * (c0 η : ℚ))

/-- The normalization tolerance `κ₀/(8(D_s+1)(r+1))` of a block of `D_s` columns. -/
def tolB (t : ℕ) (η : ℚ) (Ds r : ℕ) : ℚ := kap0 t η / (8 * ((Ds : ℚ) + 1) * ((r : ℚ) + 1))

/-- The output grid `128(t+1)c₀(D+1) ≥ 8D/κ₀`. -/
def nOut (t : ℕ) (η : ℚ) (D : ℕ) : ℕ := 128 * (t + 1) * c0 η * (D + 1)

/-! ## MIX-Q (compress.md §4.1) -/

/-- A rational product: width, endpoints, key matrices. -/
structure RProd (V : Type*) (d : ℕ) where
  /-- width -/
  r : ℕ
  /-- start vector -/
  u : Fin r → ℚ
  /-- readout vector -/
  v : Fin r → ℚ
  /-- key matrices -/
  A : TKey V d → Matrix (Fin r) (Fin r) ℚ

/-- The sign used by MIX-Q (`1` for `c ≥ 0`, `−1` otherwise). -/
def sgnQ (c : ℚ) : ℚ := if 0 ≤ c then 1 else -1

/-- **MIX-Q** (compress.md §4.1): `u = ⊕ a_i u_i`, `v = ⊕ σ_i a_i v_i`, `A κ = ⊕ A_i(κ)` with
`a_i = sqrtLo(|c_i|, τ)`, indexed by `finSigmaFinEquiv`. -/
def mixQ {V : Type*} [DecidableEq V] (m : MixRepT V d) (τ : ℚ) : RProd V d :=
  ⟨∑ i, (m.comp i).r,
    LOT.reV finSigmaFinEquiv fun y => sqrtLo |m.coef y.1| τ * (m.comp y.1).u y.2,
    LOT.reV finSigmaFinEquiv fun y => sgnQ (m.coef y.1) * sqrtLo |m.coef y.1| τ * (m.comp y.1).v y.2,
    fun κ => LOT.reM finSigmaFinEquiv (Matrix.blockDiagonal' fun i => (m.comp i).mat κ)⟩

/-! ## SEL-HS (compress.md §4.4) -/

section Sel

variable {r : ℕ}

/-- `tr(A²) = Σ_{ij} A_ij A_ji`. -/
def trSq (A : Matrix (Fin r) (Fin r) ℚ) : ℚ := ∑ i, ∑ j, A i j * A j i

/-- Column `k`. -/
def colOf (A : Matrix (Fin r) (Fin r) ℚ) (k : Fin r) : Fin r → ℚ := fun i => A i k

/-- The Rayleigh quotient `cᵀAc/cᵀc` (`0` for `c = 0`). -/
def rayQ (A : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ) : ℚ := (c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ c)

/-- The Rayleigh-maximal nonzero column (least index on ties; `none` if `A = 0`). -/
def bestCol (A : Matrix (Fin r) (Fin r) ℚ) : Option (Fin r) :=
  (List.finRange r).foldl (fun acc k =>
    if colOf A k ⬝ᵥ colOf A k = 0 then acc else
      match acc with
      | none => some k
      | some k' => if rayQ A (colOf A k') < rayQ A (colOf A k) then some k else some k') none

/-- `‖c‖_∞`. -/
def supNorm (c : Fin r → ℚ) : ℚ := (List.finRange r).foldl (fun m i => max m |c i|) 0

/-- The grid rounding `⌊N x⌋/N` (entrywise). -/
def gridRound (N : ℕ) (x : Fin r → ℚ) : Fin r → ℚ := fun i => (⌊(N : ℚ) * x i⌋ : ℚ) / N

/-- A materialized copy of a square matrix (same entries). -/
def matA (A : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ := arrMat r (mkArr A)

/-- A materialized copy of a vector (same entries). -/
def vecA (x : Fin r → ℚ) : Fin r → ℚ := fun i => vget (mkVec x) i.val

/-- **One SEL-HS step** (compress.md §4.4): with `A = QC'Q`, stop if `tr(A²) ≤ θ`; else pick the
Rayleigh-maximal column `c`, round `x = c/‖c‖_∞` to the grid `1/N` and return `b = Q x̃`
(`none` also if `b = 0`). -/
def selStep (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ) (Q : Matrix (Fin r) (Fin r) ℚ) :
    Option (Fin r → ℚ) :=
  let A := matA (Q * C * Q)
  if trSq A ≤ θ then none else
    match bestCol A with
    | none => none
    | some k =>
      let c := colOf A k
      let b := vecA (Q *ᵥ gridRound N ((supNorm c)⁻¹ • c))
      if b ⬝ᵥ b = 0 then none else some b

/-- **SEL-HS with fuel**: the final `Q` and the kept vectors, by rank-one updates
`Q ← Q − bbᵀ/(bᵀb)` (`projRankOne`). -/
def selHS (C : Matrix (Fin r) (Fin r) ℚ) (θ : ℚ) (N : ℕ) :
    ℕ → Matrix (Fin r) (Fin r) ℚ → List (Fin r → ℚ) → Matrix (Fin r) (Fin r) ℚ × List (Fin r → ℚ)
  | 0, Q, bs => (Q, bs)
  | f + 1, Q, bs =>
    match selStep C θ N Q with
    | none => (Q, bs)
    | some b => selHS C θ N f (matA (projRankOne Q b)) (bs ++ [b])

end Sel

/-! ## The cuts (compress.md §4.2–§4.4, sequential from the input side) -/

/-- The data of one cut: the complement projection `Q_s` and the kept vectors. -/
structure CutQ (r : ℕ) where
  /-- `Q_s = 1 − Π_s` -/
  Q : Matrix (Fin r) (Fin r) ℚ
  /-- the kept vectors (an orthogonal basis of the range of `Π_s`) -/
  bs : List (Fin r → ℚ)

/-- The empty cut (`Q = 1`, nothing kept). -/
def CutQ.none (r : ℕ) : CutQ r := ⟨1, []⟩

/-- The projection at cut `j` from a list of cuts `1, 2, …`: `1` at `j = 0` (no projection at the
root, `u` is kept exactly), `1 − Q_j` at a listed cut, `0` beyond the list. -/
def projAtQ {r : ℕ} (cs : List (CutQ r)) (j : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  if j = 0 then 1 else 1 - (cs.getD (j - 1) (CutQ.none r)).Q

/-- The partially projected key matrix `A κ Π_{κ.1}`. -/
def projMat {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (κ : TKey V d) :
    Matrix (Fin f.r) (Fin f.r) ℚ :=
  f.A κ * projAtQ cs κ.1

/-- The Kronecker matrix `(A ⊗ B)_{(p,q),(p',q')} = A_{pp'} B_{qq'}` on `Fin (r·r)`. -/
def kronQ {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin (r * r)) (Fin (r * r)) ℚ :=
  fun x y => A (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
    B (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2

/-- The Kronecker vector `(y ⊗ z)_{(p,q)} = y_p z_q`. -/
def kronV {r : ℕ} (y z : Fin r → ℚ) : Fin (r * r) → ℚ :=
  fun x => y (finProdFinEquiv.symm x).1 * z (finProdFinEquiv.symm x).2

/-- The key with its report list cut to the first `k` reports. -/
def keyTake {V : Type*} (k : ℕ) (κ : TKey V d) : TKey V d :=
  (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, κ.2.2.2.2.take k)

/-- The key with its first `k` reports dropped. -/
def keyDrop {V : Type*} (k : ℕ) (κ : TKey V d) : TKey V d :=
  (κ.1, κ.2.1, κ.2.2.1, κ.2.2.2.1, κ.2.2.2.2.drop k)

/-- **The doubled data's key matrices** (compress.md §4.2, `jops 𝔗.k s AR (ratOp ∘ A^{(s)})` in
Kronecker form): the second copy's matrix on the outer index, the first copy's on the inner index
(identity from layer `s` on). -/
def dblMat {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (k s : ℕ) (κ : TKey V d) :
    Matrix (Fin (f.r * f.r)) (Fin (f.r * f.r)) ℚ :=
  kronQ (projMat f cs (keyDrop k κ)) (if κ.1 < s then projMat f cs (keyTake k κ) else 1)

/-- The Kronecker unit vector `e_a ⊗ e_b`. -/
def kronUnit {r : ℕ} (a b : Fin r) : Fin (r * r) → ℚ :=
  fun x => if x = finProdFinEquiv (a, b) then 1 else 0

/-- The symmetrized rounding `⌊N (C_ab + C_ba)/2⌋/N`. -/
def symRound {r : ℕ} (N : ℕ) (C : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  fun a b => (⌊(N : ℚ) * ((C a b + C b a) / 2)⌋ : ℚ) / N

/-- The CIT accuracy used at a cut: `η₁/2`. -/
def etaC (kc X r : ℕ) : ℚ := eta1 kc X r / 2

/-- The covariance estimate of cut `s` (compress.md §4.2, Steps 1–3: "`C̃_s[a,b] := o.valT s M₂ u₂
(e_a ⊗ e_b)`"): the rational value `valQ` (K-EVAL) of the CIT object on the doubled table at the
doubled data with start `u ⊗ u` and terminal `e_a ⊗ e_b`. -/
def covQ (cit : CITN.CITProc d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ)
    (ηc : ℚ) : Matrix (Fin f.r) (Fin f.r) ℚ :=
  let o := cit V P (𝔗.append 𝔗) (suppAppend sE sE) s ηc
  fun a b => valQ o s (fun i => dblMat f cs 𝔗.k s (o.ent.get i).1) (kronV f.u f.u) (kronUnit a b)

/-- The shifted covariance `C' = sym(round C̃) + η₁ I` (compress.md §4.3). -/
def shiftQ {r : ℕ} (N : ℕ) (η₁ : ℚ) (C : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  let S := matA (symRound N C)
  fun a b => S a b + if a = b then η₁ else 0

/-- **One cut** (compress.md §4.0 step 2b): the covariance at cut `s` of the product projected at
the earlier cuts `cs`, shifted, then SEL-HS at the threshold `θ`. -/
def cutStep (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d)
    (cs : List (CutQ f.r)) (s : ℕ) : CutQ f.r :=
  let C' := shiftQ (nCov kc X f.r) (eta1 kc X f.r) (covQ cit P 𝔗 sE f cs s (etaC kc X f.r))
  let res := selHS C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []
  ⟨res.1, res.2⟩

/-- **The cuts `1, …, j`**, each computed from the previous ones. -/
def cutsQ (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d) :
    ℕ → List (CutQ f.r)
  | 0 => []
  | j + 1 =>
    let cs := cutsQ cit kc P 𝔗 sE X f j
    cs ++ [cutStep cit kc P 𝔗 sE X f cs (j + 1)]

/-! ## The block layout and the output (compress.md §4.6–§4.7) -/

/-- Block dimensions for the level `t`: `1` at the first block (`u` folded in) and at the last
block (`v` folded in), the number of kept vectors at a cut `1 ≤ s < t`. -/
def blkDim {r : ℕ} (cs : List (CutQ r)) (t : ℕ) (s : Fin (t + 1)) : ℕ :=
  if s.val = 0 ∨ s.val = t then 1 else (cs.getD (s.val - 1) (CutQ.none r)).bs.length

/-- The (approximate) basis of block `s`: the column `u` at `s = 0`, the column `v` at `s = t`,
and the kept vectors scaled by `ℓ_i = sqrtLo(1/‖b_i‖², tol)` otherwise. -/
def blkB {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (s : Fin (t + 1)) :
    Matrix (Fin f.r) (Fin (blkDim cs t s)) ℚ :=
  fun a i =>
    if s.val = 0 then f.u a else if s.val = t then f.v a else
      let bs := (cs.getD (s.val - 1) (CutQ.none f.r)).bs
      let b := bs.getD i.val 0
      sqrtLo (1 / (b ⬝ᵥ b)) (tolB t η bs.length f.r) * b a

/-- The block index type. -/
abbrev BIdx {r : ℕ} (cs : List (CutQ r)) (t : ℕ) : Type := Σ s : Fin (t + 1), Fin (blkDim cs t s)

/-- **The block core of a key** of time `j < t`: `B_{j+1}ᵀ A_κ B_j` in block `(j+1, j)`, zero
elsewhere. -/
def coreG {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    Matrix (BIdx cs t) (BIdx cs t) ℚ :=
  fun x y =>
    if y.1.val = κ.1 ∧ x.1.val = κ.1 + 1 then
      ∑ a, ∑ b, blkB f cs t η x.1 a x.2 * f.A κ a b * blkB f cs t η y.1 b y.2
    else 0

/-- The total width `D = Σ_s D_s`. -/
def widthD {r : ℕ} (cs : List (CutQ r)) (t : ℕ) : ℕ := ∑ s, blkDim cs t s

/-- The reindexed, shrunk and rounded core `⌊N(1−κ₀)G⌋/N` on `Fin D`. -/
def roundG {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    Matrix (Fin (widthD cs t)) (Fin (widthD cs t)) ℚ :=
  shrinkRound (kap0 t η) (nOut t η (widthD cs t))
    (LOT.reM finSigmaFinEquiv (coreG f cs t η κ))

/-- **The output matrix, certificate factor and weights of a key** (compress.md §4.7 with the
review's LDLᵀ `ContrCert`): the rounded core with the certificate of `contrCertOfLDL` if it
exists, else `(0, 1, 1)`; `(0, 1, 1)` for keys of time `≥ t`. -/
def outEnt {V : Type*} (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) (κ : TKey V d) :
    Matrix (Fin (widthD cs t)) (Fin (widthD cs t)) ℚ × Matrix (Fin (widthD cs t))
      (Fin (widthD cs t)) ℚ × (Fin (widthD cs t) → ℚ) :=
  if κ.1 < t then
    let F := matA (roundG f cs t η κ)
    match contrCertOfLDL F with
    | some (L, D) => (F, L, D)
    | none => (0, 1, fun _ => 1)
  else (0, 1, fun _ => 1)

/-- The unit vector of the first coordinate of block `s` (reindexed to `Fin D`; `0` if there is no
such coordinate). -/
def blkUnit {r : ℕ} (cs : List (CutQ r)) (t : ℕ) (s : ℕ) : Fin (widthD cs t) → ℚ :=
  if h : s < t + 1 then
    if h' : 0 < blkDim cs t ⟨s, h⟩ then
      fun x => if x.val = (finSigmaFinEquiv (⟨⟨s, h⟩, ⟨0, h'⟩⟩ : BIdx cs t)).val then 1 else 0
    else fun _ => 0
  else fun _ => 0

/-- The output key list: the deduplicated canonical effective keys of each layer `j < t`
(`KEnum.effKeysAtList`, slot-BFS darts with `n = |V|`). -/
def outKeys {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (t : ℕ) : List (TKey V d) :=
  (List.range t).flatMap fun j => (effKeysAtList P (Fintype.card V) sE j).dedup

/-- The key-list objective (cores unused) carrying the output keys for `LOT.repOfKeys`. -/
def keyObj {V : Type*} (ks : List (TKey V d)) : ObjRepT V d :=
  ⟨0, ks.map fun κ => (κ, 0), Fin.elim0, Fin.elim0⟩

/-- **The output product for `t ≥ 1`**: one certified entry per output key, endpoints the unit
vectors of the first and the last block. -/
def outRep {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) {𝔗 : PublicTable V d}
    (sE : SuppEnum 𝔗) (f : RProd V d) (cs : List (CutQ f.r)) (t : ℕ) (η : ℚ) : CPRepT V d :=
  LOT.repOfKeys (keyObj (outKeys P sE t)) (widthD cs t)
    (fun κ => (outEnt f cs t η κ).1) (fun κ => (outEnt f cs t η κ).2.1)
    (fun κ => (outEnt f cs t η κ).2.2) (blkUnit cs t 0) (blkUnit cs t t)

/-- The scalar output for `t = 0`: `⟨v, u⟩` shrunk, rounded and clamped to `[−1, 1]`. -/
def rootVal {V : Type*} (f : RProd V d) (η : ℚ) : ℚ :=
  max (-1) (min 1
    ((⌊(1 - kap0 0 η) * (∑ a, f.v a * f.u a) * (nOut 0 η 1 : ℚ)⌋ : ℚ) / (nOut 0 η 1 : ℚ)))

/-! ## The procedure -/

/-- **COMP-C for a given CIT procedure and compression exponent** (compress.md §4.0 with the
precision parameter of COMPUTABLE-SIMPLIFIED.md §1.1(A): no verification loop). -/
def compressWith (cit : CITN.CITProc d) (kc : ℕ) : CompressProcS d :=
  fun V _ _ P 𝔗 sE t m η =>
    let f := mixQ m (tauMix η m.len)
    if t = 0 then MixRepT.single 1 ⟨1, [], fun _ => rootVal f η, fun _ => 1⟩ else
      let X := bigX (Fintype.card V) t η
      let cs := cutsQ cit kc P 𝔗 sE X f (t - 1)
      MixRepT.single 1 (outRep P sE f cs t η)

/-- **The computable compression family** (COMPUTABLE-SIMPLIFIED.md §3 Step 7:
"`compressQ (p : Prec) : CompressProcT d`", here with the support enumeration of D-P1): CIT-N at
the precision `p`, compression exponent `p.kc`. -/
def compressQS (p : Prec) : CompressProcS d := compressWith (CITN.citN p) p.kc

end CritFPTAS.CompC
