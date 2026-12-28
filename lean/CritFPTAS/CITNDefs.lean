import CritFPTAS.EngAM
import CritFPTAS.klakitDefsLA
import CritFPTAS.klakitDefsEnum
import CritFPTAS.SpecV3Endpoint

/-!
# CIT-N: the computable contact-integration object for one public table (definitions)

Obligation `citn` (computable layer, Step 5); design log `formalization/reports/CITN-design.md`.
Source: `reports/simplify/COMPUTABLE-SIMPLIFIED.md` §1.3 and §3 Step 5;
`reports/simplify/computable/contact.md` §5 (CIT-N) with its review `contact.check.md`.

> **Method (CIT-N).** 1. **Engine A.** … 2. **Centre herding, replacing (I16).** Per-letter
> parallel herding of the Nyström centres … 3. **Nyström subspaces, replacing (I17) and SUB.**
> Kernel columns clipped at `J₀` (Lemma 6). The regularized inverse `UU* = Y(G̃ + δ²C⁻¹)⁻¹Y*`, by
> exact LDLᵀ and pivot square-root brackets (Lemmas 7–8). … 4. **One hybrid lemma** (Theorem 10)
> … Whitened cores are `Ĉ = D̂_j L_j⁻¹ Γ̃ L_{j−1}^{-T} D̂_{j−1}`. 5. **Core entries** are Engine-A
> integrals (Proposition 11) … 6. **Subspace data** (centres, `G̃`, `L`, `D̂`) depend only on
> (problem, cut).

Everything in this file is a computable definition (no `sorry`, no `noncomputable`, no
`Classical`).  It imports only sorry-free modules: the root (`SpecV3Endpoint`), ENGINE-A's
definitions (`EngADefs`, `EngAM`), K-LA's and K-ENUM's sorry-free definition/proved modules
(`klakitDefsLA`, `klakitDefsEnum`).

## The procedure (contact.md §5.1, with the corrections of contact.check.md P1–P5)

* `CITProc d` — problem, table **with a support enumeration** (decision D-P1, GAPS.md), horizon,
  accuracy ↦ a layered rational objective.  `citN (p : Prec) : CITProc d`.
* **Walk automaton** `cStep`: darts of the ordered deletion walk (`Process.step`): a move reads the
  slot `slots cur pred (π i)`, dies if it is missing or outside `S`, erases `cur` and the earlier
  slots (`earlierL`), and arrives at the slot vertex; the arrival is tested against the erased sets
  of the earlier moves by Engine A's pair factor.  Extra state: two counters capped at `J+1`
  (`|D(p) ∩ D_a|`, `|D(p) ∩ D_b|`) and a report tracker (Proposition 11; distinct addresses,
  review P5), and an optional unary avoidance of a fixed vertex (Proposition 11, "arrival
  avoidance").  `cInst` is the Engine-A instance; letters `Fin (nL d)` index `lettersQ d`.
* **Centre herding** (Theorem 5) `centres`: per-letter, per-dart herding of prefixes with the Gram
  `avoid(E ∪ E') · ĝ²` where `ĝ ≈ ⟨g_p, g_p'⟩/B²` is an Engine-A integral (`ghat`); greedy by
  `Walks.herd` (least-index ties).
* **Nyström cut data** `cutS`: `G̃` by Engine A (`gTil`, symmetrized), `G̃ + δ²C⁻¹ = L D Lᵀ` by
  `ldlQ`, `W = D̂ L⁻¹` with `D̂_i = sqrtLoRel (1/D_i) ρ` and `L⁻¹ = invQ L` (`whiten`).  Cut `0` is the
  root with `U₀ = [1]` (`cut0`).
* **Cores** (Proposition 11 + Theorem 10): `Γ̃` by Engine A (`gamT`), `Ĉ = round(clamp(W_{t+1} Γ̃
  W_tᵀ))`; the last layer uses "integration against one" (`Γ̃` row with `A = 1/B`).
* **Objective** `mkObj`: width `r = max(1, max_t m_t)`, one entry per (layer, deduplicated
  effective key), endpoints `f = e = e₀`.

## Parameters (contact.md §5.9, simplified; all inverse polynomial in `X`, exponents linear in
`kθ`, `kp`)

`X = 64 (n+2)² (h+1) (⌈1/η⌉+1)`, `θ = 1/(kθ+1)`, `J = (kθ+1)(4kp+kθ+9)(log₂X + 1)`, `B = (1+θ)^J`,
`δ = X^{-(2kp+4)}`, `ρ = 1/(6X^{kθ+kp+2})`, `ζ_G = δ²/(24 X^{kθ+kp+2})`, core budget `ζ = 1/X`,
`M_c = ⌈(8(h+1)(J+1)B⁴/δ²)²⌉ + 1`, `ζ_A = (δ²/(8(h+1)(J+1)B⁴))²/48`, `M_A1 = ⌈((h+1)/ζ_A)²⌉ + 1`,
`M_A2 = ⌈(B²(h+1)m/ζ_G)²⌉ + 1` (`m` centres), `M_A3 = ⌈(4 n_K w_{t+1} w_t B²(h+1)/ζ)²⌉ + 1`
(`n_K` keys, `w_t = Σ|W_t| + 1`), rounding grid `N = ⌈4 n_K r²/ζ⌉ + 1`.

## Judgment calls (recorded in the design report)

* Every Engine-A sample size is `≥ 1`; `G̃` is symmetrized; `ldlQ`'s negative branch (never taken,
  by Lemma 8) returns `W = 0`; a key whose step is dead or whose report is inconsistent gets
  `Γ̃ = 0` (its exact core is `0`).
* Matrices that are read repeatedly are **materialized as arrays** (`mkArr`, read by `aget`;
  `arrMat` turns an array into a matrix): every expensive computation sits in a definition whose
  value is data (an `Array`, a `List`, a structure), never in the body of a definition whose value
  is a function, so the compiled code never recomputes a table at each access (`#eval` on toy
  tables).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN

open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.HardCore.Sample (groupK)

/-! ## The procedure type (decision D-P1) -/

/-- **A CIT procedure** (contact integration on one public table, integration.md §4): problem,
table together with an enumeration of its supports (D-P1), horizon, accuracy ↦ a layered rational
objective. -/
abbrev CITProc (d : ℕ) : Type 1 :=
  (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d →
    (𝔗 : PublicTable V d) → SuppEnum 𝔗 → ℕ → ℚ → ObjRepT V d

/-! ## Letters and tabulation -/

/-- The number of letters (`= d!·d`, `length_lettersQ`). -/
def nL (d : ℕ) : ℕ := (lettersQ d).length

/-- The letter with index `ℓ` in the canonical letter list. -/
def letQ {d : ℕ} (ℓ : Fin (nL d)) : Letter d := (lettersQ d).get ℓ

/-- A materialized rectangular table (data). -/
def mkArr {m n : ℕ} (f : Fin m → Fin n → ℚ) : Array (Array ℚ) :=
  Array.ofFn fun i : Fin m => Array.ofFn fun k : Fin n => f i k

/-- Read a table (default `0`). -/
def aget (A : Array (Array ℚ)) (i k : ℕ) : ℚ := (A.getD i #[]).getD k 0

/-- A materialized vector (data). -/
def mkVec {m : ℕ} (f : Fin m → ℚ) : Array ℚ := Array.ofFn f

/-- Read a vector (default `0`). -/
def vget (A : Array ℚ) (i : ℕ) : ℚ := A.getD i 0

/-- The square matrix of a table. -/
def arrMat (m : ℕ) (A : Array (Array ℚ)) : Matrix (Fin m) (Fin m) ℚ := fun i k => aget A i.val k.val

/-! ## The walk automaton (Process.lean semantics) -/

/-- Automaton states of the walk: a dart `(pred, cur)` or dead. -/
inductive WSt (V : Type) where
  | dead : WSt V
  | dart : Option V → V → WSt V
  deriving DecidableEq

/-- `WSt V ≃ Option (Option V × V)`. -/
def WSt.equivOpt (V : Type) : WSt V ≃ Option (Option V × V) where
  toFun
    | .dead => none
    | .dart p c => some (p, c)
  invFun
    | none => .dead
    | some (p, c) => .dart p c
  left_inv := by intro s; cases s <;> rfl
  right_inv := by intro o; rcases o with _ | ⟨p, c⟩ <;> rfl

instance (V : Type) [Fintype V] : Fintype (WSt V) := Fintype.ofEquiv _ (WSt.equivOpt V).symm

/-- The dart of a state (`none` if dead). -/
def WSt.toDart {V : Type} : WSt V → Option (Option V × V)
  | .dead => none
  | .dart p c => some (p, c)

/-- A counter capped at `J + 1`. -/
def capInc {J : ℕ} (a : Fin (J + 2)) (b : Bool) : Fin (J + 2) :=
  if b then ⟨min (a.val + 1) (J + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ else a

/-- The counter / tracker / avoidance specification of an Engine-A instance (Proposition 11). -/
structure CSpec (V : Type) (d : ℕ) where
  /-- the counter cap: counters live in `Fin (J + 2)`, `J + 1` meaning "more than `J`" -/
  J : ℕ
  /-- the type set of the first counter -/
  Da : List (V × MoveType V d)
  /-- the type set of the second counter -/
  Db : List (V × MoveType V d)
  /-- the report tracker: distinct addresses with their required past type -/
  req : List (V × Option (MoveType V d))
  /-- a vertex that no erased set may contain (unary arrival avoidance) -/
  xa : Option V

/-- The automaton state: walk state, two capped counters, tracker count. -/
abbrev CSt (V : Type) (J K : ℕ) := WSt V × Fin (J + 2) × Fin (J + 2) × Fin (K + 2)

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The earlier slots of a move `ℓ = (π, i)` from the dart `(p, c)`: `slots c p (π j)` for
`j < i` (`DirectedProblem.earlier` as a list). -/
def earlierL (P : DirectedProblem V d) (p : Option V) (c : V) (ℓ : Letter d) : List V :=
  ((List.finRange d).filter fun j => decide (j < ℓ.2)).filterMap fun j => P.slots c p (ℓ.1 j)

/-- One step of the report tracker at a departure from `c` with move type `mt`: `(ok, count)`.
An address with required type `none` must never depart; an address with required `some τ` must
depart with type `τ` (then the count goes up). -/
def trkStep {K : ℕ} (req : List (V × Option (MoveType V d))) (c : V) (mt : MoveType V d)
    (t : Fin (K + 2)) : Bool × Fin (K + 2) :=
  match req.find? (fun x => decide (x.1 = c)) with
  | none => (true, t)
  | some (_, none) => (false, t)
  | some (_, some τ) => if τ = mt then (true, capInc t true) else (false, t)

/-- **One move of the automaton**: next state, arrival, erased set, unary weight (`0` on a dead
move, a tracker kill, or an erasure of the avoided vertex; else `1`). -/
def cStep (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) (u : CSt V cs.J K) (ℓ : Letter d) :
    CSt V cs.J K × Option V × List V × ℚ :=
  match u with
  | (.dead, a, b, t) => ((.dead, a, b, t), none, [], 0)
  | (.dart p c, a, b, t) =>
    match P.slots c p (ℓ.1 ℓ.2) with
    | none => ((.dead, a, b, t), none, [], 0)
    | some x =>
      if x ∈ P.S then
        let er : List V := c :: earlierL P p c ℓ
        let tr := trkStep (K := K) cs.req c (p, ℓ) t
        let av : Bool := match cs.xa with
          | none => true
          | some y => !decide (y ∈ er)
        ((.dart (some c) x, capInc a (decide ((c, (p, ℓ)) ∈ cs.Da)),
            capInc b (decide ((c, (p, ℓ)) ∈ cs.Db)), tr.2),
          some x, er, if tr.1 && av then 1 else 0)
      else ((.dead, a, b, t), none, [], 0)

/-- **The Engine-A instance** of a counter specification (horizon `s`, final weight `fin`). -/
def cInst (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ) (fin : CSt V cs.J K → ℚ) :
    Inst (CSt V cs.J K) V where
  L := nL d
  s := s
  next u ℓ := (cStep P cs K u (letQ ℓ)).1
  arr u ℓ := (cStep P cs K u (letQ ℓ)).2.1
  ers u ℓ := (cStep P cs K u (letQ ℓ)).2.2.1
  wt _ u ℓ := (cStep P cs K u (letQ ℓ)).2.2.2
  fin := fin

/-- The start record: the root dart, counters `0`, no erased vertex, weight and mass `1`. -/
def cStart (P : DirectedProblem V d) (J K : ℕ) : Rec (CSt V J K) V :=
  ⟨(.dart none P.root, 0, 0, 0), [], 1, 1⟩

/-- The plain walk specification (no counters, no tracker, no avoidance). -/
def wSpec : CSpec V d := ⟨0, [], [], [], none⟩

/-- The plain walk instance (used for the avoidance dynamic program). -/
def wInst (P : DirectedProblem V d) : Inst (CSt V 0 0) V :=
  cInst P wSpec 0 0 (fun _ => 0)

/-! ## Centre herding (contact.md Theorem 5) -/

/-- The final weight of the centre Gram integrand `φ(a,b)/B² = 1{a = b ≤ J}(1+θ)^{2a}/B²`. -/
def cgFin (θ B : ℚ) (J : ℕ) (u : CSt V J 0) : ℚ :=
  match u with
  | (.dart _ _, a, b, _) => if a = b ∧ a.val ≤ J then (1 + θ) ^ (2 * a.val) / B ^ 2 else 0
  | (.dead, _, _, _) => 0

/-- **The centre Gram estimate** `ĝ(p, p') ≈ ⟨g_p, g_{p'}⟩ / B²` (Theorem 5 (1)): an Engine-A
integral over the walks `q` of length `s` from the root, with counters against the explicit type
sets `D(p)`, `D(p')`. -/
def ghat (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (D D' : List (V × MoveType V d)) : ℚ :=
  engA (cInst P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J)) MA [cStart P J 0]

/-- A herding record: state (dart), erased set `E(p)`, type set `D(p)`, mass. -/
structure HRec (V : Type) (d : ℕ) where
  u : WSt V
  E : List V
  D : List (V × MoveType V d)
  m : ℚ

/-- The type of a departure from a state with a letter. -/
def hType (u : WSt V) (ℓ : Letter d) : List (V × MoveType V d) :=
  match u with
  | .dead => []
  | .dart p c => [(c, (p, ℓ))]

/-- The live extensions of a record by every letter (dead candidates dropped: Theorem 5 "dead
candidates dropped"); each gets mass `m / |L|`. -/
def hExtend (P : DirectedProblem V d) (c : HRec V d) : List (WSt V × HRec V d) :=
  (lettersQ d).flatMap fun ℓ =>
    let st := cStep P wSpec 0 (c.u, 0, 0, 0) ℓ
    if st.2.2.2 = 0 then [] else
      if hit st.2.1 c.E then [] else
        [(st.1.1, ⟨st.1.1, c.E ++ st.2.2.1, c.D ++ hType c.u ℓ, c.m / nL d⟩)]

/-- **Herding one pool** (Lemma 1 with the approximate Gram `Gr`): the `Mc` greedy choices for the
conditional law, each with mass `m_u / Mc`; equal choices stored once with their multiplicity. -/
def hPool (Gr : HRec V d → HRec V d → ℚ) (Mc : ℕ) : List (HRec V d) → List (HRec V d)
  | [] => []
  | c0 :: cs =>
    let mt : ℚ := ((c0 :: cs).map HRec.m).sum
    let wv : Fin (c0 :: cs).length → ℚ := fun i => ((c0 :: cs).getD i.val c0).m / mt
    let Ka : Array (Array ℚ) := Array.ofFn fun i : Fin (c0 :: cs).length =>
      Array.ofFn fun k : Fin (c0 :: cs).length =>
        Gr ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)
    let Km : Fin (c0 :: cs).length → Fin (c0 :: cs).length → ℚ := fun i k =>
      (Ka.getD i.val #[]).getD k.val 0
    let idx := CriticalCounting.Walks.herd Mc wv Km
    ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)).map fun i =>
      let c := (c0 :: cs).getD i.val c0
      ⟨c.u, c.E, c.D, (idx.count i : ℚ) * mt / Mc⟩

/-- **The centre Gram** at a pool of state `u`, continuation length `r` (Theorem 5 (1), normalized
by `B⁴`): `Pr_x[x avoids E(p) ∪ E(p')] · ĝ(p, p')²`. -/
def hGram (P : DirectedProblem V d) (θ B : ℚ) (J s MA r : ℕ) (u : WSt V) (c c' : HRec V d) : ℚ :=
  avoid (wInst P) (c.E ++ c'.E) (u, 0, 0, 0) r * ghat P θ B J s MA c.D c'.D ^ 2

/-- One cut of the centre herding (target cut `s`; prefix length `j → j + 1`). -/
def hStep (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc j : ℕ) (recs : List (HRec V d)) :
    List (HRec V d) :=
  (groupK (recs.flatMap (hExtend P))).flatMap fun g =>
    hPool (hGram P θ B J s MA (s - (j + 1)) g.1) Mc g.2

/-- The centre herding from cut `j` with `r` cuts remaining. -/
def hRun (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ) :
    ℕ → ℕ → List (HRec V d) → List (HRec V d)
  | _, 0, recs => recs
  | j, r + 1, recs => hRun P θ B J s MA Mc (j + 1) r (hStep P θ B J s MA Mc j recs)

/-- The root record. -/
def rootRec (P : DirectedProblem V d) : HRec V d := ⟨.dart none P.root, [], [], 1⟩

/-- **The herded centres at cut `s`** (Theorem 5): records `(dart, E, D, c_i)`. -/
def centres (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ) : List (HRec V d) :=
  hRun P θ B J s MA Mc 0 s [rootRec P]

/-! ## Nyström cut data (Lemmas 6–8) -/

/-- The final weight of the Gram integrand `K₀(q,W_i) K₀(q,W_k) / B²` (two counters, end-dart
match). -/
def ygFin (θ B : ℚ) (J : ℕ) (δi δk : Option (Option V × V)) (u : CSt V J 0) : ℚ :=
  match u with
  | (w, a, b, _) =>
    if w.toDart = δi ∧ δi = δk ∧ δi.isSome ∧ a.val ≤ J ∧ b.val ≤ J then
      (1 + θ) ^ (a.val + b.val) / B ^ 2 else 0

/-- **A Gram entry** `G̃[i,k] ≈ ⟨y_i, y_k⟩_{μ_s}` (Engine A, scaled back by `B²`). -/
def gEnt (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (c c' : HRec V d) : ℚ :=
  B ^ 2 * engA (cInst P ⟨J, c.D, c'.D, [], none⟩ 0 s (ygFin θ B J c.u.toDart c'.u.toDart)) MA
    [cStart P J 0]

/-- **The approximate Gram matrix** of the centres (symmetrized), materialized. -/
def gArr (P : DirectedProblem V d) (θ B : ℚ) (J s MA : ℕ) (cs : List (HRec V d)) :
    Array (Array ℚ) :=
  mkArr fun (i k : Fin cs.length) => if i ≤ k then gEnt P θ B J s MA (cs.get i) (cs.get k)
    else gEnt P θ B J s MA (cs.get k) (cs.get i)

/-- **Whitening** (Lemma 8): from `S = G̃ + δ²C⁻¹ = L·diag D·Lᵀ` (`ldlQ`), `W = D̂ L⁻¹` with
`D̂_k = sqrtLoRel (1/D_k) ρ` (so `(1−ρ) ≤ D̂_k² D_k ≤ 1`) and `L⁻¹ = invQ L`; `0` if `ldlQ` finds a
negative direction (never, by Lemma 8).  Materialized. -/
def whitenArr (m : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (ρ : ℚ) : Array (Array ℚ) :=
  match ldlQ m S with
  | .psd L D =>
    let Li := invQ m L
    mkArr fun (k i : Fin m) => (if 0 < D k then sqrtLoRel (1 / D k) ρ else 0) * Li k i
  | .neg _ => mkArr fun (_ _ : Fin m) => 0

/-- **Cut data**: the centres and the materialized whitening matrix `W` (the columns of
`U = Y Wᵀ`). -/
structure CutD (V : Type) (d : ℕ) where
  cs : List (HRec V d)
  Wa : Array (Array ℚ)

/-- The whitening matrix of cut data. -/
def CutD.W {V : Type} {d : ℕ} (cd : CutD V d) : Matrix (Fin cd.cs.length) (Fin cd.cs.length) ℚ :=
  arrMat cd.cs.length cd.Wa

/-- Cut `0`: the root, `U₀ = [1]`. -/
def cut0 (P : DirectedProblem V d) : CutD V d := ⟨[rootRec P], #[#[1]]⟩

/-! ## Parameters (contact.md §5.9, simplified) -/

/-- The polynomial scale `X = 64 (n+2)² (h+1) (⌈1/η⌉ + 1)`. -/
def Xb (n h : ℕ) (η : ℚ) : ℕ := 64 * (n + 2) ^ 2 * (h + 1) * (⌈η⁻¹⌉₊ + 1)

/-- `θ = 1/(kθ + 1)`. -/
def thQ (p : Prec) : ℚ := 1 / ((p.kθ : ℚ) + 1)

/-- The clipping level `J₀ = (kθ+1)(4kp+kθ+9)(log₂ X + 1)`. -/
def Jc (p : Prec) (X : ℕ) : ℕ := (p.kθ + 1) * (4 * p.kp + p.kθ + 9) * (Nat.log 2 X + 1)

/-- `B = (1+θ)^{J₀}`. -/
def Bc (p : Prec) (X : ℕ) : ℚ := (1 + thQ p) ^ Jc p X

/-- The regularization `δ = X^{-(2kp+4)}`. -/
def dlt (p : Prec) (X : ℕ) : ℚ := 1 / (X : ℚ) ^ (2 * p.kp + 4)

/-- The pivot tolerance `ρ = 1/(6 X^{kθ+kp+2})`. -/
def rho (p : Prec) (X : ℕ) : ℚ := 1 / (6 * (X : ℚ) ^ (p.kθ + p.kp + 2))

/-- The Gram tolerance `ζ_G = δ²/(24 X^{kθ+kp+2})`. -/
def zetaG (p : Prec) (X : ℕ) : ℚ := dlt p X ^ 2 / (24 * (X : ℚ) ^ (p.kθ + p.kp + 2))

/-- The core budget `ζ = 1/X`. -/
def zetaC (X : ℕ) : ℚ := 1 / (X : ℚ)

/-- The number of centres per pool `M_c = ⌈(8(h+1)(J+1)B⁴/δ²)²⌉ + 1`. -/
def Mcen (p : Prec) (X h : ℕ) : ℕ :=
  ⌈(8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4 / dlt p X ^ 2) ^ 2⌉₊ + 1

/-- The centre-Gram accuracy `ζ_A = (δ²/(8(h+1)(J+1)B⁴))²/48`. -/
def zetaA (p : Prec) (X h : ℕ) : ℚ :=
  (dlt p X ^ 2 / (8 * ((h : ℚ) + 1) * ((Jc p X : ℚ) + 1) * Bc p X ^ 4)) ^ 2 / 48

/-- The Engine-A sample size for the centre Gram, `M_A1 = ⌈((h+1)/ζ_A)²⌉ + 1`. -/
def MA1 (p : Prec) (X h : ℕ) : ℕ := ⌈(((h : ℚ) + 1) / zetaA p X h) ^ 2⌉₊ + 1

/-- **The parameter record** of one run (contact.md §5.9): every tolerance and sample size used
by the procedure.  `mkPar` is the choice from the precision record; the procedure `citNP` works
for any record (toy records make `#eval` feasible; Q7). -/
structure Par where
  /-- `θ` -/
  θ : ℚ
  /-- the clipping level `J₀` -/
  J : ℕ
  /-- `B = (1+θ)^{J₀}` -/
  B : ℚ
  /-- the regularization `δ` -/
  δ : ℚ
  /-- the pivot tolerance `ρ` -/
  ρ : ℚ
  /-- the Gram tolerance `ζ_G` -/
  ζG : ℚ
  /-- the core budget `ζ` -/
  ζ : ℚ
  /-- the herding size of the centres `M_c` -/
  Mc : ℕ
  /-- the Engine-A sample size of the centre Gram `M_A1` -/
  MA1 : ℕ
  /-- `h + 1` -/
  hh : ℚ

/-- The Engine-A sample size for the Gram of `m` centres, `⌈(B²(h+1)m/ζ_G)²⌉ + 1`. -/
def Par.MA2 (q : Par) (m : ℕ) : ℕ := ⌈(q.B ^ 2 * q.hh * (m : ℚ) / q.ζG) ^ 2⌉₊ + 1

/-- The Engine-A sample size for the cores, `⌈(4 n_K w_a w_b B²(h+1)/ζ)²⌉ + 1`. -/
def Par.MA3 (q : Par) (nK wa wb : ℚ) : ℕ := ⌈(4 * nK * wa * wb * q.B ^ 2 * q.hh / q.ζ) ^ 2⌉₊ + 1

/-- The rounding grid of the cores, `⌈4 n_K r²/ζ⌉ + 1`. -/
def Par.Nr (q : Par) (nK : ℚ) (r : ℕ) : ℕ := ⌈4 * nK * (r : ℚ) ^ 2 / q.ζ⌉₊ + 1

/-- **The parameter choice** from the precision record, the number of vertices `n`, the horizon
`h` and the accuracy `η` (contact.md §5.9, simplified; design report §4). -/
def mkPar (p : Prec) (n h : ℕ) (η : ℚ) : Par :=
  let X := Xb n h η
  ⟨thQ p, Jc p X, Bc p X, dlt p X, rho p X, zetaG p X, zetaC X, Mcen p X h, MA1 p X h,
    (h : ℚ) + 1⟩

/-- **The Nyström cut data at a cut `s ≥ 1`** (table-independent; contact.md §5.1 Stage 1). -/
def cutS (P : DirectedProblem V d) (q : Par) (s : ℕ) : CutD V d :=
  let cs := centres P q.θ q.B q.J q.MA1 q.Mc s
  let Ga := gArr P q.θ q.B q.J s (q.MA2 cs.length) cs
  let Sa := mkArr fun (i k : Fin cs.length) =>
    aget Ga i.val k.val + if i = k then q.δ ^ 2 / (cs.get i).m else 0
  ⟨cs, whitenArr cs.length (arrMat cs.length Sa) q.ρ⟩

/-- The cut data of cut `j` (`cut0` at `j = 0`). -/
def cutD (P : DirectedProblem V d) (q : Par) (j : ℕ) : CutD V d :=
  if j = 0 then cut0 P else cutS P q j

/-- The cut data of cuts `0, …, h−1`, computed once. -/
def citCuts (P : DirectedProblem V d) (q : Par) (h : ℕ) : Array (CutD V d) :=
  Array.ofFn fun j : Fin h => cutD P q j.val

/-- Read the cut data (default `cut0`). -/
def cutAt (P : DirectedProblem V d) (cu : Array (CutD V d)) (j : ℕ) : CutD V d :=
  cu.getD j (cut0 P)

/-- The width `r = max(1, max_{j<h} m_j)`. -/
def widthOf (P : DirectedProblem V d) (cu : Array (CutD V d)) (h : ℕ) : ℕ :=
  ((List.range h).map fun j => (cutAt P cu j).cs.length).foldr max 1

/-! ## Cores (Proposition 11, Theorem 10) -/

/-- Required past types of a key's report, as distinct addresses (`none` if the report is
inconsistent: one address with two different types; then the exact core is `0`). -/
def mkReq (l : List (V × Option (MoveType V d))) : Option (List (V × Option (MoveType V d))) :=
  let R := l.dedup
  if R.all (fun x => R.all (fun y => !(decide (x.1 = y.1)) || decide (x = y))) then some R
  else none

/-- The number of addresses with a required departure. -/
def nReq (R : List (V × Option (MoveType V d))) : ℕ := (R.filter fun x => x.2.isSome).length

/-- The normalized clipped column factor `1{N ≤ J}(1+θ)^N / B`. -/
def colF (θ B : ℚ) (J N : ℕ) : ℚ := if N ≤ J then (1 + θ) ^ N / B else 0

/-- **The final weight of a core integrand** (Proposition 11): end dart `(pred, cur)`, all
required departures seen, the row factor `A` (the cut-`t+1` column at `pℓ_κ`, with the
final-state increment of the step's own type; or `1/B` at the last layer: "integration against
one") and the column factor (the cut-`t` column at `p`). -/
def gamFin (θ B : ℚ) (J K : ℕ) (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
    (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
    (nR : ℕ) (u : CSt V J K) : ℚ :=
  match u with
  | (w, a, b, t) =>
    if w = .dart pred cur ∧ t.val = nR then
      (if last then 1 / B else
        if δa = some (some cur, y) then
          colF θ B J (a.val + if (cur, (pred, ℓ)) ∈ Da then 1 else 0) else 0) *
      (if δb = some (pred, cur) then colF θ B J b.val else 0)
    else 0

/-- **A core entry estimate** `Γ̃_{t+1,κ}[k', i']` for the layer `t` (cut `t → t+1`), key `κ`,
row centre `ca` (cut `t+1`; ignored at the last layer) and column centre `cb` (cut `t`):
`|L|⁻¹ · Π law(T_rep) · B² · engA(…)`, or `0` if the step of `κ` is dead or its report is
inconsistent. -/
def gamT (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ) (J MA t : ℕ) (last : Bool)
    (κ : TKey V d) (ca cb : HRec V d) : ℚ :=
  match P.slots κ.2.2.1 κ.2.1 (κ.2.2.2.1.1 κ.2.2.2.1.2) with
  | none => 0
  | some y =>
    if y ∈ P.S then
      match mkReq κ.2.2.2.2.flatten with
      | none => 0
      | some R =>
        (1 / (nL d : ℚ)) *
          (∏ i : Fin 𝔗.k, 𝔗.law i t κ.2.1 κ.2.2.1 κ.2.2.2.1
            ((κ.2.2.2.2.getD i.val []).map Prod.fst)) * B ^ 2 *
          engA (cInst P ⟨J, ca.D, cb.D, R, some y⟩ R.length t
              (gamFin θ B J R.length κ.2.1 κ.2.2.1 y κ.2.2.2.1 last ca.u.toDart ca.D cb.u.toDart
                (nReq R))) MA [cStart P J R.length]
    else 0

/-- Clamp to `[−2, 2]` and round down to the grid `1/N`. -/
def rndC (N : ℕ) (x : ℚ) : ℚ := ((⌊max (-2) (min 2 x) * N⌋ : ℤ) : ℚ) / (N : ℚ)

/-- The entrywise ℓ¹ mass `Σ|W| + 1` of a whitening matrix. -/
def wNorm (cd : CutD V d) : ℚ := ∑ k, ∑ i, |cd.W k i| + 1

/-- The deduplicated effective keys of layer `t` (K-ENUM, `n = |V|`). -/
def citKs [Fintype V] (P : DirectedProblem V d) {𝔗 : PublicTable V d} (sE : SuppEnum 𝔗)
    (t : ℕ) : List (TKey V d) :=
  (effKeysAtList P (Fintype.card V) sE t).dedup

/-- **The core table of layer `t` and key `κ`** (width `r`), materialized: rows index cut `t+1`
(only row `0` at the last layer), columns cut `t`; `round(clamp(W_{t+1} Γ̃ W_tᵀ))`, zero
padding. -/
def coreArr [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (q : Par) (h : ℕ) (cu : Array (CutD V d)) (r t : ℕ) (κ : TKey V d) : Array (Array ℚ) :=
  let last : Bool := decide (t + 1 = h)
  let ca := cutAt P cu (t + 1)
  let cb := cutAt P cu t
  let nK : ℚ := ((citKs P sE t).length : ℚ)
  let wa : ℚ := if last then 1 else wNorm ca
  let MA3 : ℕ := q.MA3 nK wa (wNorm cb)
  let N : ℕ := q.Nr nK r
  if last then
    let g := mkVec fun i' : Fin cb.cs.length =>
      gamT P 𝔗 q.θ q.B q.J MA3 t true κ (rootRec P) (cb.cs.get i')
    mkArr fun (k i : Fin r) =>
      if hi : i.val < cb.cs.length then
        (if k.val = 0 then rndC N (∑ i' : Fin cb.cs.length, vget g i'.val * cb.W ⟨i.val, hi⟩ i')
          else 0)
      else 0
  else
    let Ga := mkArr fun (a : Fin ca.cs.length) (b : Fin cb.cs.length) =>
      gamT P 𝔗 q.θ q.B q.J MA3 t false κ (ca.cs.get a) (cb.cs.get b)
    mkArr fun (k i : Fin r) =>
      if hk : k.val < ca.cs.length then
        if hi : i.val < cb.cs.length then
          rndC N (∑ k' : Fin ca.cs.length, ∑ i' : Fin cb.cs.length,
            ca.W ⟨k.val, hk⟩ k' * aget Ga k'.val i'.val * cb.W ⟨i.val, hi⟩ i')
        else 0
      else 0

/-- The core matrix of layer `t` and key `κ` (proof-facing; `citNP` passes the same function
`fun t κ => arrMat r (coreArr … t κ)`, so the table is computed once per entry). -/
def coreOf [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (q : Par) (h : ℕ) (cu : Array (CutD V d)) (r t : ℕ) (κ : TKey V d) :
    Matrix (Fin r) (Fin r) ℚ :=
  arrMat r (coreArr P 𝔗 sE q h cu r t κ)

/-! ## The objective and the procedure -/

/-- The first unit vector. -/
def e0 (r : ℕ) : Fin r → ℚ := fun p => if p.val = 0 then 1 else 0

/-- **The layered objective** of width `r` with one entry `(κ, core t κ)` per layer `t < h` and
key `κ ∈ ks t`, and endpoints `f = e = e₀`. -/
def mkObj (r h : ℕ) (ks : ℕ → List (TKey V d)) (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) :
    ObjRepT V d :=
  ⟨r, (List.range h).flatMap fun t => (ks t).map fun κ => (κ, core t κ), e0 r, e0 r⟩

/-- **CIT-N with an explicit parameter record** (any record; `citN` uses `mkPar`). -/
def citNP [Fintype V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (q : Par)
    (h : ℕ) : ObjRepT V d :=
  let cu := citCuts P q h
  let r := widthOf P cu h
  mkObj r h (citKs P sE) (fun t κ => arrMat r (coreArr P 𝔗 sE q h cu r t κ))

/-- **CIT-N** (contact.md §5; COMPUTABLE-SIMPLIFIED.md §3 Step 5: "`citN (p : Prec) : CITProc d`,
for general tables"). -/
def citN (p : Prec) : CITProc d := fun V _ _ P 𝔗 sE h η =>
  citNP P 𝔗 sE (mkPar p (Fintype.card V) h η) h

end CritFPTAS.CITN
