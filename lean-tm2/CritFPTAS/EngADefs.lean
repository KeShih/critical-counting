import CriticalCounting.Walks.Average
import CriticalCounting.Walks.Cost.HCBase
import CriticalCounting.Walks.HardCore.SampleList

/-!
# ENGINE-A: the live scalar integration engine (definitions; obligation `enga`)

Source: `reports/simplify/computable/contact.md` §5.2 (Theorem 2, per-state herding) and §5.3
("Engine A: live scalar integration", Corollary 3); `reports/simplify/COMPUTABLE-SIMPLIFIED.md`
§1.3 item 1, §2 rows K-HERD/K-ENGA, §3 Step 3.

> **Setting.** Raw letters are uniform on `L`. The automaton state is `u = (dart or dead, ξ)` …
> A departure from `u` with letter `ℓ` has … an erased set `ε(u,ℓ)` … an arrival `y(u,ℓ)` or none.
> `live(w) = Π_j c_j(u_j,ℓ_j) · Π_{i<j} 1{y_j ∉ ε_i}` … Weights: unary `a_j(u,ℓ) ∈ [−1,1]` and a
> final weight `f(u_s) ∈ [−1,1]`. Target: `T = Σ_w mass_s live(w) Π_j a_j f(u_s)`.
> **Corollary 3 (Engine A).** … `|T̂ − T| ≤ s/√M` with the **exact** Gram
> `⟨Φ_j(p),Φ_j(p')⟩ = w(p)w(p')·Pr_x[x avoids E(p) ∪ E(p')]` … the avoidance dynamic program.

Everything here is a computable definition (no `sorry`, no `noncomputable`).

## Encoding of the source objects

* `Inst U X`: automaton states `U`, sites `X` (vertices), letters `Fin L` (uniform law), horizon
  `s`, transitions `next`, arrivals `arr` (`none` = no arrival), erased sets `ers` (a list),
  unary weights `wt j u ℓ` (the liveness unaries `c_j` are folded into `wt`, as `0/1` factors),
  final weight `fin`.
* A start list of records `⟨u, E, w, m⟩` replaces the source's `𝓛_0 = {(∅, 1)}`: a weighted
  list of prefixes (state, accumulated erased set `E(p)`, internal weight `w(p)`, mass). The
  source's form is the one-element start list `[⟨u₀, E₀, 1, 1⟩]`; DAMP uses one record per
  neighbour (its first step has weight `1/(d+1)`, damp.md §4.3).
* `exInt I j r u E` is the exact integral over the `L^r` continuations of length `r` from state
  `u` at cut `j`, with every arrival tested against `E` and the erased sets of the earlier
  continuation steps (backward recursion; exponential time, used only as the specification).
  `target I start = Σ_start m · w · exInt I 0 s u E` is the source's `T`.
* `avoid I F u r` is the avoidance dynamic program (forward, rows merged by state):
  `Pr_x[no arrival of the raw length-r continuation from u lies in F]`.
* `engA I M start` is the procedure `PSH(M, Ĝ)` of §5.2 with the exact Gram of Corollary 3:
  extend every record by every letter (dropping candidates of weight `0`, as the source allows:
  "Candidates with `Φ_j = 0` … may be dropped"), group by state, herd every pool with
  `CriticalCounting.Walks.herd` (the computable greedy of Lemma 1.1, least-index ties), each
  chosen candidate getting mass `m_u / M`; equal choices are stored once with their multiplicity
  (the records `count · m_u / M`; this changes no sum). Output `Σ m · w · fin(u)`.

## Deviations (implementation choices inside the source's analysis)

* Pools are herded always (also when they have at most `M` candidates); the error bound is the
  same.
* Erased sets are lists (union = append); membership is what matters.
* The Gram table of a pool is tabulated once (`Array.ofFn`) so that `#eval` on toy instances is
  feasible; its entries are `gramE`, and `hK_tab` (EngANodes) identifies the two.
-/

namespace CritFPTAS.EngA

open CriticalCounting.Walks.HardCore.Sample (groupK)

/-- **An automaton instance with avoidance pair factors** (contact.md §5.3, "Setting"). -/
structure Inst (U X : Type) where
  /-- number of letters; the letter law is uniform on `Fin L` -/
  L : ℕ
  /-- horizon: the number of steps -/
  s : ℕ
  /-- the deterministic transitions -/
  next : U → Fin L → U
  /-- the arrival of a departure (`none`: no arrival) -/
  arr : U → Fin L → Option X
  /-- the erased set of a departure -/
  ers : U → Fin L → List X
  /-- the unary weight at cut `j` (it carries the liveness unaries `c_j`) -/
  wt : ℕ → U → Fin L → ℚ
  /-- the final weight -/
  fin : U → ℚ

/-- A record of the herded list at a cut: state `u`, accumulated erased set `E = E(p)`, internal
weight `w = w(p)`, mass `m`. -/
structure Rec (U X : Type) where
  u : U
  E : List X
  w : ℚ
  m : ℚ

/-- A candidate in the pool of one state. -/
structure Cand (X : Type) where
  E : List X
  w : ℚ
  m : ℚ

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-- The crossing test: does the arrival `a` lie in the erased set `E`? (No arrival never hits.) -/
def hit (a : Option X) (E : List X) : Bool :=
  match a with
  | none => false
  | some x => decide (x ∈ E)

/-- **The exact continuation integral** (the specification): the average over the `L^r` raw
continuations from state `u` at cut `j` of `Π (unary weights) · Π (avoidance of E and of the
earlier erased sets) · fin`. -/
def exInt (I : Inst U X) : ℕ → ℕ → U → List X → ℚ
  | _, 0, u, _ => I.fin u
  | j, r + 1, u, E =>
    (∑ ℓ : Fin I.L, (if hit (I.arr u ℓ) E then 0 else I.wt j u ℓ) *
        exInt I (j + 1) r (I.next u ℓ) (E ++ I.ers u ℓ)) / I.L

/-- **The target `T`** of Corollary 3 for a start list. -/
def target (I : Inst U X) (start : List (Rec U X)) : ℚ :=
  (start.map fun c => c.m * c.w * exInt I 0 I.s c.u c.E).sum

/-! ## The avoidance dynamic program (forward, merged by state) -/

/-- Merge equal states, adding their masses. -/
def mergeR (l : List (U × ℚ)) : List (U × ℚ) :=
  (groupK l).map fun g => (g.1, g.2.sum)

/-- The moves of one weighted state that do not hit `F`. -/
def avoidMove (I : Inst U X) (F : List X) (p : U × ℚ) : List (U × ℚ) :=
  (List.finRange I.L).flatMap fun ℓ =>
    if hit (I.arr p.1 ℓ) F then [] else [(I.next p.1 ℓ, p.2 / I.L)]

/-- One step of the avoidance dynamic program. -/
def avoidStep (I : Inst U X) (F : List X) (row : List (U × ℚ)) : List (U × ℚ) :=
  mergeR (row.flatMap (avoidMove I F))

/-- The (sparse, merged) law after `r` steps of the raw walk from `u` killed on hitting `F`. -/
def avoidRow (I : Inst U X) (F : List X) (u : U) : ℕ → List (U × ℚ)
  | 0 => [(u, 1)]
  | r + 1 => avoidStep I F (avoidRow I F u r)

/-- **The avoidance probability** `Pr_x[x avoids F]` over raw continuations of length `r`. -/
def avoid (I : Inst U X) (F : List X) (u : U) (r : ℕ) : ℚ :=
  ((avoidRow I F u r).map Prod.snd).sum

/-- **The exact Gram entry** of two candidates at state `u` with continuation length `r`:
`w w' · Pr_x[x avoids E ∪ E']` (Corollary 3). -/
def gramE (I : Inst U X) (u : U) (r : ℕ) (c c' : Cand X) : ℚ :=
  c.w * c'.w * avoid I (c.E ++ c'.E) u r

/-! ## The herding engine -/

/-- **Herding one pool** (Lemma 1 / Theorem 2 step 3 with `ζ = 0`): the `M` greedy choices for the
conditional law `m_c / m_u`, each with mass `m_u / M`; equal choices are stored once with their
multiplicity. Continuation length `r`. -/
def herdPool (I : Inst U X) (M r : ℕ) (u : U) : List (Cand X) → List (Rec U X)
  | [] => []
  | c0 :: cs =>
    let mt : ℚ := ((c0 :: cs).map Cand.m).sum
    let wv : Fin (c0 :: cs).length → ℚ := fun i => ((c0 :: cs).getD i.val c0).m / mt
    let Ka : Array (Array ℚ) := Array.ofFn fun i : Fin (c0 :: cs).length =>
      Array.ofFn fun k : Fin (c0 :: cs).length =>
        gramE I u r ((c0 :: cs).getD i.val c0) ((c0 :: cs).getD k.val c0)
    let K : Fin (c0 :: cs).length → Fin (c0 :: cs).length → ℚ := fun i k =>
      (Ka.getD i.val #[]).getD k.val 0
    let idx := CriticalCounting.Walks.herd M wv K
    ((List.finRange (c0 :: cs).length).filter fun i => decide (i ∈ idx)).map fun i =>
      ⟨u, ((c0 :: cs).getD i.val c0).E, ((c0 :: cs).getD i.val c0).w,
        (idx.count i : ℚ) * mt / M⟩

/-- The extensions of one record at cut `j` by every letter (candidates of weight `0` dropped). -/
def extend (I : Inst U X) (j : ℕ) (c : Rec U X) : List (U × Cand X) :=
  (List.finRange I.L).flatMap fun ℓ =>
    if hit (I.arr c.u ℓ) c.E then [] else
      if c.w * I.wt j c.u ℓ = 0 then [] else
        [(I.next c.u ℓ, ⟨c.E ++ I.ers c.u ℓ, c.w * I.wt j c.u ℓ, c.m / I.L⟩)]

/-- One cut of the engine: extend at cut `j`, group by state, herd every pool (continuation
length `r` after the step). -/
def step (I : Inst U X) (M j r : ℕ) (recs : List (Rec U X)) : List (Rec U X) :=
  (groupK (recs.flatMap (extend I j))).flatMap fun g => herdPool I M r g.1 g.2

/-- The engine from cut `j` with `r` steps remaining. -/
def runFrom (I : Inst U X) (M : ℕ) : ℕ → ℕ → List (Rec U X) → List (Rec U X)
  | _, 0, recs => recs
  | j, r + 1, recs => runFrom I M (j + 1) r (step I M j r recs)

/-- **Engine A** (`PSH(M, Ĝ)` with the exact avoidance Gram): `T̂ = Σ m · w · fin(u)` over the
records after `s` cuts. -/
def engA (I : Inst U X) (M : ℕ) (start : List (Rec U X)) : ℚ :=
  ((runFrom I M 0 I.s start).map fun c => c.m * c.w * I.fin c.u).sum

/-! ## Admissible instances -/

open CriticalCounting.Walks.Cost (OnGrid)

/-- **The admissible instances** (contact.md §5.3: weights in `[−1,1]`; a probability start law),
with a common grid `1/D` for every rational of the instance (needed only for the bit and time
bounds). -/
structure Inst.Valid (I : Inst U X) (D : ℕ) (start : List (Rec U X)) : Prop where
  L_pos : 0 < I.L
  D_pos : 0 < D
  wt_grid : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)
  fin_grid : ∀ u, OnGrid D 1 (I.fin u)
  start_w : ∀ c ∈ start, OnGrid D 1 c.w
  start_m : ∀ c ∈ start, OnGrid D 1 c.m ∧ 0 ≤ c.m
  mass_le : (start.map Rec.m).sum ≤ 1

/-- Lengths of the erased sets are at most `nE` (time bound only). -/
def ErsLE (I : Inst U X) (start : List (Rec U X)) (nE : ℕ) : Prop :=
  (∀ u ℓ, (I.ers u ℓ).length ≤ nE) ∧ ∀ c ∈ start, c.E.length ≤ nE

end CritFPTAS.EngA
