import CritFPTAS.MSADefs
import CritFPTAS.AHReadTable
import CritFPTAS.UADATAssemble

/-!
# MS-A TABLE-CONSTRUCT, part 1: definitions (obligation `msatab`; design log `reports/MSATAB-design.md`)

Source: `reports/MSA-design.md` §3.2 (TC-0 … TC-4, TABLE-M) and §5 item 7; GAPS.md 2026-12-25 ~19:55
item 6 (R6 for tables: `TabFamE` takes no vertex order, every computable order is derived from the
slots). Interface: `MSA.MSAKit.OK.tab_uadat` (`MSADefs.lean:437`).

This file contains **definitions and elementary proved facts only** (no `sorry`).

## TC-0: the computable tables (all orders from the slots)

* `portsC P p x` — the `G[S]`-ports at the dart `(p, x)`: the reverse dart `p` first (as
  `ContactAsm.dartRev`), then the slot contents in slot order, filtered by `∈ S`. At a *covered*
  dart (`CovCtx`, below) it lists `N_{G[S]}(x)` without repetition (slot cover, `Process.lean:33`).
* `decodeC` (port strings walked along darts), `reqTableC` (the universal request table with
  `decodeC` for `AH.decode`), `simplePathsC` (simple `G[S]`-paths from a dart, by slot-order
  extension), `revTableG`/`revTableC` (the (R17) table over a path family), `shiftTableC` (the
  shift with the canonical letter list `KEnum.lettersQ`), `readTableC`, `uadaTableC`, and the ball
  read `ContactAsm.ballReadQ` (reused).
* Support enumerations `seReq`, `seRev`, `seDummy`, `seShift`, `seReadBase`, `seRead`, `seUada`
  (D-P1; `ContactAsm.seAppend`, `ContactAsm.seBall` reused).
* `kOf tp n q` — the natural inner cutoff `k = X (⌈log₂ ⌈(2n+2)/q⌉⌉ + 1) + Cv`; the inner accuracy
  is `ŝ = (2n+2) e^{-k}`, so `scaleL n ŝ = k` and `cutL CH n ŝ = CH·k` for natural `CH` (TC-1, E6).
* **`tabQ : MSA.TabFamE d`** — the deliverable `kitQ.tabQ`: `uadaTableC` of `readTableC` at
  `H = CH·k`, `Q = CQ·k`, with its enumeration.

## Proof-only objects (noncomputable, never called by the algorithm)

* `tabQN` — the reference family: the same formula with the frozen `Finset.toList`-order tables
  `AH.readTable`, `uadaTable` (UA-DA-T's own tables). TC-3 is proved for it; TC-4 transfers.
* `CovCtx`, `TrialIso`, `CovIso` — agreement up to a trial bijection and per-tuple reordering at
  every covered context (a superset of the live contexts; needed so that the dummy and shift
  blocks, which read their base table at a *covered* successor context, compose).
* `ReadPar`, `ParamOK`, `CoefReadNat`, `V6CoefReadNatq`, `ApproxReadNat`, `UADATGaugeVQ` — the node
  predicates (see `MSATabNodes.lean`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSATab

open Finset
open CritFPTAS.AH (ReqLab reqLabLaw reqLabLaw_nonneg reqLabLaw_sum dummyTable dummyTarget)
open CritFPTAS.KEnum (SuppEnum lettersQ)
open CritFPTAS.ContactAsm (ballL ballReadQ seBall seAppend)
open CritFPTAS.MSA (TabParams)

/-! ## 1. Ports and the decode walk -/

section Ports

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The reverse port of the dart `(p, x)`: `[y]` if `p = some y` with `x, y ∈ S`, `x ∼ y`. -/
def revPort (P : DirectedProblem V d) (p : Option V) (x : V) : List V :=
  match p with
  | none => []
  | some y => if x ∈ P.S ∧ y ∈ P.S ∧ P.G.Adj x y then [y] else []

/-- The slot ports of the dart `(p, x)`: the slot contents in `S`, in slot order (`[]` if `x ∉ S`). -/
def slotPorts (P : DirectedProblem V d) (p : Option V) (x : V) : List V :=
  if x ∈ P.S then
    (List.finRange d).flatMap fun j =>
      match P.slots x p j with
      | none => []
      | some u => if u ∈ P.S then [u] else []
  else []

/-- **The ports of a dart** (R6: reverse dart first, then the slots filtered by `∈ S`). -/
def portsC (P : DirectedProblem V d) (p : Option V) (x : V) : List V :=
  revPort P p x ++ slotPorts P p x

/-- The decode walk along darts (`AH.decodeFrom`, `AHReqTable.lean:440`, with `portsC` at the
current dart for `portNbr`): the separator `d + 1` returns to the issuing dart `(p₀, u)`. -/
def decodeFromC (P : DirectedProblem V d) (u : V) (p₀ : Option V) :
    Option V → V → List (Fin (d + 2)) → List V
  | _, _, [] => []
  | q, x, j :: σ =>
    if (j : ℕ) = d + 1 then decodeFromC P u p₀ p₀ u σ
    else
      match (portsC P q x)[(j : ℕ)]? with
      | some y => y :: decodeFromC P u p₀ (some x) y σ
      | none => decodeFromC P u p₀ q x σ

/-- **Decoding a port string at the dart `(p, u)`** (`AH.decode` with dart ports). -/
def decodeC (P : DirectedProblem V d) (p : Option V) (u : V) (σ : List (Fin (d + 2))) : List V :=
  u :: decodeFromC P u p p u σ

end Ports

/-! ## 2. The computable request table -/

section Req

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- `AH.reqLabeled` (`AHReqTable.lean:609`) with `decodeC` at the departure dart. -/
def reqLabeledC (P : DirectedProblem V d) (B Q : ℕ) : AH.LabeledTable V d where
  k := 1
  Lab := ReqLab Q d
  law := fun _ _ _ _ _ x => reqLabLaw d B Q x
  addr := fun _ _ p u _ x => if (x.1 : ℕ) = 0 then [] else decodeC P p u (List.ofFn x.2)
  law_nonneg := fun _ _ _ _ _ x => reqLabLaw_nonneg d B Q x
  law_sum := fun _ _ _ _ _ => reqLabLaw_sum d B Q

/-- **The computable request table** (`AH.reqTable`, `AHReqTable.lean:619`, with dart ports). -/
def reqTableC (P : DirectedProblem V d) (B Q : ℕ) : PublicTable V d :=
  (reqLabeledC P B Q).toPublic

/-- All functions `Fin q → α` with values in `xs`, in lexicographic order. -/
def funsL {α : Type} (xs : List α) : (q : ℕ) → List (Fin q → α)
  | 0 => [fun i => Fin.elim0 i]
  | q + 1 => xs.flatMap fun a => (funsL xs q).map fun f => Fin.cons a f

theorem mem_funsL {α : Type} {xs : List α} (hxs : ∀ a, a ∈ xs) :
    ∀ (q : ℕ) (f : Fin q → α), f ∈ funsL xs q
  | 0, f => by
    simp only [funsL, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | q + 1, f => by
    simp only [funsL, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, hxs _, Fin.tail f, mem_funsL hxs q _, Fin.cons_self_tail f⟩

/-- All request labels (strings of length `≤ Q` over `Fin (d + 2)`). -/
def reqLabsL (Q d : ℕ) : List (ReqLab Q d) :=
  (List.finRange (Q + 1)).flatMap fun (q : Fin (Q + 1)) =>
    (funsL (List.finRange (d + 2)) (q : ℕ)).map fun f => (⟨q, f⟩ : ReqLab Q d)

theorem mem_reqLabsL {Q d : ℕ} (x : ReqLab Q d) : x ∈ reqLabsL Q d := by
  obtain ⟨q, f⟩ := x
  simp only [reqLabsL, List.mem_flatMap, List.mem_map]
  exact ⟨q, List.mem_finRange q, f, mem_funsL (fun a => List.mem_finRange a) _ f, rfl⟩

/-- The enumeration of the computable request table. -/
def seReq (P : DirectedProblem V d) (B Q : ℕ) : SuppEnum (reqTableC P B Q) :=
  ⟨fun _ _ p c _ => (reqLabsL Q d).map fun x =>
    if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2), by
    intro i t p c ℓ T
    show T ∈ (reqLabsL Q d).map (fun x : ReqLab Q d =>
        if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2)) ↔
      T ∈ Finset.univ.image (fun x : ReqLab Q d =>
        if (x.1 : ℕ) = 0 then [] else decodeC P p c (List.ofFn x.2))
    simp only [List.mem_map, Finset.mem_image]
    exact ⟨fun ⟨x, _, hx⟩ => ⟨x, Finset.mem_univ x, hx⟩,
      fun ⟨x, _, hx⟩ => ⟨x, mem_reqLabsL x, hx⟩⟩⟩

end Req

/-! ## 3. Simple paths from a dart and the (R17) table over a path family -/

section Paths

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- One extension round: every partial path (stored current-first) with its current dart is
extended by every port not yet on the path. -/
def pathStep (P : DirectedProblem V d) (L : List (List V × (Option V × V))) :
    List (List V × (Option V × V)) :=
  L.flatMap fun e => (portsC P e.2.1 e.2.2).flatMap fun y =>
    if y ∈ e.1 then [] else [(y :: e.1, (some e.2.2, y))]

/-- `b` extension rounds from the dart `(p, u)`. -/
def pathsIter (P : DirectedProblem V d) (p : Option V) (u : V) :
    ℕ → List (List V × (Option V × V))
  | 0 => [([u], (p, u))]
  | b + 1 => pathStep P (pathsIter P p u b)

/-- **The simple paths of `b` edges from the dart `(p, u)`**, `u` first. -/
def simplePathsC (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) : List (List V) :=
  (pathsIter P p u b).map fun e => e.1.reverse

theorem length_pathsIter (P : DirectedProblem V d) (p : Option V) (u : V) :
    ∀ (b : ℕ) (e : List V × (Option V × V)), e ∈ pathsIter P p u b → e.1.length = b + 1
  | 0, e, h => by
    simp only [pathsIter, List.mem_singleton] at h
    subst h
    rfl
  | b + 1, e, h => by
    simp only [pathsIter, pathStep, List.mem_flatMap] at h
    obtain ⟨e', he', y, -, hy⟩ := h
    split_ifs at hy with hm
    · simp at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      simp [length_pathsIter P p u b e' he']

theorem length_simplePathsC (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ)
    (L : List V) (h : L ∈ simplePathsC P p u b) : L.length = b + 1 := by
  simp only [simplePathsC, List.mem_map] at h
  obtain ⟨e, he, rfl⟩ := h
  rw [List.length_reverse]
  exact length_pathsIter P p u b e he

end Paths

section RevG

variable {V : Type} [DecidableEq V] (d : ℕ)
variable (paths : Option V → V → ℕ → Finset (List V))

/-- `AH.revMass` (`AHRevTable.lean:69`) over a path family (indexed by the departure dart). -/
def revMassG (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) : ℚ :=
  ∑ b ∈ Finset.Icc 1 H, ((paths p u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b)

/-- `AH.revSupp` over a path family. -/
def revSuppG (H : ℕ) (p : Option V) (u : V) : Finset (List V) :=
  insert [] ((Finset.Icc 1 H).biUnion (paths p u))

/-- `AH.revGuard` over a path family. -/
def revGuardG (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) : Prop :=
  0 ≤ c ∧ 0 ≤ κ ∧ revMassG d paths H κ c p u ≤ 1

instance (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) : Decidable (revGuardG d paths H κ c p u) := by
  unfold revGuardG; infer_instance

/-- `AH.revLaw` over a path family. -/
def revLawG (H : ℕ) (κ c : ℚ) (p : Option V) (u : V) (T : List V) : ℚ :=
  if revGuardG d paths H κ c p u then
    (if T = [] then 1 - revMassG d paths H κ c p u
      else if T ∈ revSuppG paths H p u then c * κ ^ (T.length - 1) / (d : ℚ) ^ (T.length - 1)
        else 0)
  else (if T = [] then 1 else 0)

variable {paths}

theorem nil_not_mem_biUnionG (hlen : ∀ p u b L, L ∈ paths p u b → L.length = b + 1) (H : ℕ)
    (p : Option V) (u : V) : ([] : List V) ∉ (Finset.Icc 1 H).biUnion (paths p u) := by
  intro h
  obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.1 h
  have := hlen p u b [] hb
  simp at this

theorem sum_biUnion_pathsG (hlen : ∀ p u b L, L ∈ paths p u b → L.length = b + 1) (H : ℕ)
    (p : Option V) (u : V) (f : List V → ℚ) :
    ∑ T ∈ (Finset.Icc 1 H).biUnion (paths p u), f T =
      ∑ b ∈ Finset.Icc 1 H, ∑ T ∈ paths p u b, f T := by
  rw [Finset.sum_biUnion]
  intro b₁ _ b₂ _ hne
  refine Finset.disjoint_left.2 fun T h₁ h₂ => hne ?_
  have e₁ := hlen p u b₁ T h₁
  have e₂ := hlen p u b₂ T h₂
  omega

/-- **The (R17) table over a path family** (`AH.revTable`, `AHRevTable.lean:112`, verbatim with
`simplePathsFrom P u` replaced by `paths p u`). -/
def revTableG (hlen : ∀ p u b L, L ∈ paths p u b → L.length = b + 1) (H : ℕ) (κ c : ℚ) :
    PublicTable V d where
  k := 1
  supp := fun _ _ p u _ => revSuppG paths H p u
  law := fun _ _ p u _ T => revLawG d paths H κ c p u T
  law_nonneg := by
    intro _ _ p u _ T
    unfold revLawG
    split_ifs with hg h1 h2
    · linarith [hg.2.2]
    · have := hg.1; have := hg.2.1; positivity
    · exact le_rfl
    · exact zero_le_one
    · exact le_rfl
  law_supp := by
    intro _ _ p u _ T hT
    have hne : T ≠ [] := fun h => hT (h ▸ Finset.mem_insert_self _ _)
    unfold revLawG
    simp [hne, hT]
  law_sum := by
    intro _ _ p u _
    show ∑ T ∈ revSuppG paths H p u, revLawG d paths H κ c p u T = 1
    unfold revSuppG
    rw [Finset.sum_insert (nil_not_mem_biUnionG hlen H p u)]
    have hnil : ∀ T ∈ (Finset.Icc 1 H).biUnion (paths p u), T ≠ [] :=
      fun T hT h => nil_not_mem_biUnionG hlen H p u (h ▸ hT)
    by_cases hg : revGuardG d paths H κ c p u
    · have h0 : revLawG d paths H κ c p u [] = 1 - revMassG d paths H κ c p u := by
        simp [revLawG, hg]
      rw [h0, sum_biUnion_pathsG hlen]
      have key : ∀ b ∈ Finset.Icc 1 H, ∑ T ∈ paths p u b, revLawG d paths H κ c p u T =
          ((paths p u b).card : ℚ) * (c * κ ^ b / (d : ℚ) ^ b) := by
        intro b hb
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hlen' := hlen p u b T hT
        have hne : T ≠ [] := by intro h; simp [h] at hlen'
        have hmem : T ∈ revSuppG paths H p u :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, hb, hT⟩)
        simp [revLawG, hg, hne, hmem, hlen']
      rw [Finset.sum_congr rfl key]
      unfold revMassG
      ring
    · have h0 : revLawG d paths H κ c p u [] = 1 := by simp [revLawG, hg]
      rw [h0, Finset.sum_eq_zero, add_zero]
      intro T hT
      simp [revLawG, hg, hnil T hT]

end RevG

section Rev

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The path family of the computable (R17) table. -/
def pathsC (P : DirectedProblem V d) (p : Option V) (u : V) (b : ℕ) : Finset (List V) :=
  (simplePathsC P p u b).toFinset

theorem pathsC_len (P : DirectedProblem V d) :
    ∀ p u b L, L ∈ pathsC P p u b → L.length = b + 1 :=
  fun p u b L h => length_simplePathsC P p u b L (List.mem_toFinset.1 h)

/-- **The computable (R17) table** (`AH.revTable` with the simple paths enumerated from the
departure dart). -/
def revTableC (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) : PublicTable V d :=
  revTableG d (pathsC_len P) H κ c

/-- The enumeration of the computable (R17) table. -/
def seRev (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) : SuppEnum (revTableC P H κ c) :=
  ⟨fun _ _ p u _ => [] :: (List.range' 1 H).flatMap (simplePathsC P p u), by
    intro i t p u ℓ T
    simp only [revTableC, revTableG, revSuppG, pathsC, List.mem_cons, List.mem_flatMap,
      List.mem_range', Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro (h | ⟨b, ⟨j, hj, rfl⟩, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨1 + j, ⟨by omega, by omega⟩, by simpa using hb⟩
    · rintro (h | ⟨b, ⟨hb1, hb2⟩, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨b, ⟨b - 1, by omega, by omega⟩, hb⟩⟩

end Rev

/-! ## 4. Dummy and shifted blocks -/

section Blocks

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The enumeration of a dummy block (`AH.dummyTable`, `AHDummy.lean:72`). -/
def seDummy (P : DirectedProblem V d) {𝔗 : PublicTable V d} (s : SuppEnum 𝔗) :
    SuppEnum (dummyTable P 𝔗) :=
  ⟨fun i t p c ℓ =>
    match dummyTarget P p c ℓ with
    | some x => s.L i (t + 1) (some c) x ℓ
    | none => [[]], by
    intro i t p c ℓ T
    rcases h : dummyTarget P p c ℓ with _ | x
    · simp [dummyTable, h]
    · simp only [dummyTable, h]
      exact s.mem_iff i _ _ _ _ T⟩

theorem lettersQ_length_nL (d : ℕ) : (lettersQ d).length = nL d := by
  rw [KEnum.length_lettersQ]
  simp [nL, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- **The canonical letter of a block index** (`KEnum.lettersQ`, computable; replaces
`letterOf`, `UADATShift.lean:42`). -/
def letterOfC (d : ℕ) (i : Fin (nL d)) : Letter d :=
  (lettersQ d).get (Fin.cast (lettersQ_length_nL d).symm i)

/-- **The computable shifted table** (`PublicTable.shiftTable`, `UADATShift.lean:76`, verbatim with
`letterOfC` for `letterOf`). -/
def shiftTableC (P : DirectedProblem V d) (𝔗 : PublicTable V d) : PublicTable V d where
  k := nL d * 𝔗.k
  supp i τ p c ℓ :=
    match P.shiftTarget p c ℓ with
    | some u => 𝔗.supp (finProdFinEquiv.symm i).2 (τ + 1) (some c) u
        (letterOfC d (finProdFinEquiv.symm i).1)
    | none => {[]}
  law i τ p c ℓ T :=
    match P.shiftTarget p c ℓ with
    | some u => 𝔗.law (finProdFinEquiv.symm i).2 (τ + 1) (some c) u
        (letterOfC d (finProdFinEquiv.symm i).1) T
    | none => if T = [] then 1 else 0
  law_nonneg := by
    intro i τ p c ℓ T
    split
    · exact 𝔗.law_nonneg _ _ _ _ _ _
    · split_ifs <;> norm_num
  law_supp := by
    intro i τ p c ℓ T hT
    split
    · rename_i u hu
      rw [hu] at hT
      exact 𝔗.law_supp _ _ _ _ _ _ hT
    · rename_i hu
      rw [hu] at hT
      simp only [Finset.mem_singleton] at hT
      simp [hT]
  law_sum := by
    intro i τ p c ℓ
    split
    · exact 𝔗.law_sum _ _ _ _ _
    · simp

/-- The enumeration of a computable shifted table. -/
def seShift (P : DirectedProblem V d) {𝔗 : PublicTable V d} (s : SuppEnum 𝔗) :
    SuppEnum (shiftTableC P 𝔗) :=
  ⟨fun i τ p c ℓ =>
    match P.shiftTarget p c ℓ with
    | some u => s.L (finProdFinEquiv.symm i).2 (τ + 1) (some c) u
        (letterOfC d (finProdFinEquiv.symm i).1)
    | none => [[]], by
    intro i τ p c ℓ T
    rcases h : P.shiftTarget p c ℓ with _ | u
    · simp [shiftTableC, h]
    · simp only [shiftTableC, h]
      exact s.mem_iff _ _ _ _ _ T⟩

end Blocks

/-! ## 5. The readout table, the UA-DA-T level tables, and `tabQ` -/

section Read

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- `AH.readBase` (`AHReadTable.lean:56`) with the computable blocks. -/
def readBaseC (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) : PublicTable V d :=
  (((((revTableC P H κ c).append (reqTableC P B Q)).append (reqTableC P B Q)).append
    (reqTableC P B Q)).append (reqTableC P B Q)).append (ballReadQ P r₁)

/-- **The computable readout table** (`AH.readTable`, `AHReadTable.lean:63`). -/
def readTableC (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) : PublicTable V d :=
  (readBaseC P H κ c B Q r₁).append (dummyTable P (readBaseC P H κ c B Q r₁))

def seReadBase (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    SuppEnum (readBaseC P H κ c B Q r₁) :=
  seAppend (seAppend (seAppend (seAppend (seAppend (seRev P H κ c) (seReq P B Q)) (seReq P B Q))
    (seReq P B Q)) (seReq P B Q)) (seBall P r₁)

def seRead (P : DirectedProblem V d) (H : ℕ) (κ c : ℚ) (B Q r₁ : ℕ) :
    SuppEnum (readTableC P H κ c B Q r₁) :=
  seAppend (seReadBase P H κ c B Q r₁) (seDummy P (seReadBase P H κ c B Q r₁))

/-- **The computable UA-DA-T level tables** (`uadaTable`, `UADATAssemble.lean:49`, with
`ballReadQ` and `shiftTableC`). -/
def uadaTableC (P : DirectedProblem V d) (𝔄 : ℕ → PublicTable V d) (R t : ℕ) : PublicTable V d :=
  ((𝔄 t).append (ballReadQ P (R + 1))).append
    ((((𝔄 (t + 1)).append (shiftTableC P (𝔄 (t + 1)))).append
      (ballReadQ P (R + 1))).append (ballReadQ P (R + 1)))

def seUada (P : DirectedProblem V d) {𝔄 : ℕ → PublicTable V d} (s : (t : ℕ) → SuppEnum (𝔄 t))
    (R t : ℕ) : SuppEnum (uadaTableC P 𝔄 R t) :=
  seAppend (seAppend (s t) (seBall P (R + 1)))
    (seAppend (seAppend (seAppend (s (t + 1)) (seShift P (s (t + 1)))) (seBall P (R + 1)))
      (seBall P (R + 1)))

end Read

/-- **The natural inner cutoff** (E6, TC-1): `k = X·(⌈log₂ ⌈(2n+2)/q⌉⌉ + 1) + Cv`. The inner
accuracy is `ŝ = (2n+2)e^{-k}`; TC-3 chooses `X, Cv` with `k ≥ log((2n+2)/uadaAcc)`. -/
def kOf (tp : TabParams) (n : ℕ) (q : ℚ) : ℕ :=
  tp.X * (Nat.clog 2 ⌈(2 * (n : ℚ) + 2) / q⌉₊ + 1) + tp.Cv

/-- The inner accuracy `ŝ = (2n+2) e^{-k}` (proof-only). -/
noncomputable def sHat (n k : ℕ) : ℝ := (2 * (n : ℝ) + 2) * Real.exp (-(k : ℝ))

section Fam

variable {d : ℕ}

/-- **`kitQ.tabQ`: the computable level tables with their enumerations** (TC-0). -/
def tabQ : MSA.TabFamE d := fun tp V _ _ P _ n q t =>
  ⟨uadaTableC P (fun _ => readTableC P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q)
      tp.r₁) tp.R t,
    seUada P (fun _ => seRead P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q) tp.r₁)
      tp.R t⟩

/-- A family of level tables at rational accuracy (no enumeration). -/
abbrev TabFamQ (d : ℕ) : Type 1 :=
  TabParams → (V : Type) → [Fintype V] → [DecidableEq V] → DirectedProblem V d → (V → ℚ) →
    ℕ → ℚ → ℕ → PublicTable V d

/-- **The reference family** (proof-only): the formula of `tabQ` with the frozen
`Finset.toList`-order tables `AH.readTable`, `uadaTable`. -/
noncomputable def tabQN : TabFamQ d := fun tp V _ _ P _ n q t =>
  uadaTable P (fun _ => AH.readTable P (tp.CH * kOf tp n q) tp.κ tp.c tp.B (tp.CQ * kOf tp n q)
    tp.r₁) tp.R t

/-- The tables of `tabQ` without their enumerations. -/
def tabQT : TabFamQ d := fun tp V _ _ P Dp n q t => (tabQ tp V P Dp n q t).tab

end Fam

/-! ## 6. Agreement on covered contexts (TC-4) -/

section Iso

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **A covered dart** `(p, c)`: `c ∈ S`; `p = none` only at the root; a predecessor `y` lies in
`S` and is adjacent to `c`. Every dart of a run is covered (TC-4a); the successor dart of a dummy
or shift block is covered. At a covered dart the slots and the reverse dart list `N_{G[S]}(c)`. -/
def CovCtx (P : DirectedProblem V d) (p : Option V) (c : V) : Prop :=
  c ∈ P.S ∧ (p = none → c = P.root) ∧ ∀ y, p = some y → y ∈ P.S ∧ P.G.Adj c y

/-- **One trial agrees up to reordering**: a bijection `f` from the support `s'` onto `s`, with
equal laws, sending every tuple to a permutation of itself. -/
def TrialIso (s s' : Finset (List V)) (law law' : List V → ℚ) : Prop :=
  ∃ f : List V → List V, Set.BijOn f (s' : Set (List V)) (s : Set (List V)) ∧
    ∀ T ∈ s', law' T = law (f T) ∧ (f T).Perm T

/-- **Two tables agree on covered contexts** up to a trial bijection and per-tuple reordering. -/
def CovIso (P : DirectedProblem V d) (𝔗 𝔗' : PublicTable V d) : Prop :=
  ∃ σ : Fin 𝔗'.k ≃ Fin 𝔗.k, ∀ (t : ℕ) (p : Option V) (c : V) (ℓ : Letter d), CovCtx P p c →
    ∀ i : Fin 𝔗'.k, TrialIso (𝔗.supp (σ i) t p c ℓ) (𝔗'.supp i t p c ℓ) (𝔗.law (σ i) t p c ℓ)
      (𝔗'.law i t p c ℓ)

end Iso

/-! ## 7. Node predicates -/

/-- The readout parameter conditions used by the resource clauses (`AH.readTable_res`). -/
def ReadPar (d : ℕ) (κ c : ℚ) (B : ℕ) (a : ℝ) : Prop :=
  (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < a ∧
    (κ : ℝ) * Real.exp a < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp a < B

/-- The readout parameters of `tp` with the (A2) exponent `a`. -/
def ParamOK (d : ℕ) (tp : TabParams) (a : ℝ) : Prop := ReadPar d tp.κ tp.c tp.B a

open AH in
/-- **`CoefReadOn … admCard` with natural cutoff constants** (`AHM2v2Defs.lean:70` verbatim, the
two constants `CH CQ : ℝ` replaced by naturals cast to `ℝ`). -/
def CoefReadNat (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) (R : ℕ) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
  ∀ (CT Cd D₀ : ℝ),
    ∃ (κ c : ℚ) (B : ℕ) (aA2 : ℝ) (CH CQ : ℕ) (r₁ : ℕ) (C₁ : ℝ),
      (0 < κ ∧ κ < 1) ∧ (0 < c ∧ c * ((d : ℚ) + 1) * κ ≤ (d : ℚ) * (1 - κ)) ∧ 0 < aA2 ∧
      (κ : ℝ) * Real.exp aA2 < 1 ∧ ((d : ℝ) + 2) ^ 2 * Real.exp aA2 < B ∧ 0 ≤ C₁ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → admCard (Fintype.card V) n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∀ T : ℝ, 0 ≤ T → T ≤ CT * scaleL n s →
        ∀ α : ℕ × ℕ × ℕ, ((α.1 + α.2.1 + α.2.2 : ℕ) : ℝ) ≤ Cd * scaleL n s →
          ∃ f : Fn d,
            InGaugeT P (readTable P (cutL (CH : ℝ) n s) κ c B (cutL (CQ : ℝ) n s) r₁)
              (gaugeExp C₁ n s) f ∧
            (P.toTree hd).levelNormSq (fun tt w =>
                f tt w - coefFn P Qd R (fun v => (Dp v : ℝ)) rb bexp n T α tt w) t ≤
              Real.exp (-D₀ * scaleL n s) ^ 2

open AH in
/-- The paired form (`V6CoefReadq`, `RQ1Defs.lean:348`, with `CoefReadNat`). -/
def V6CoefReadNatq (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (Qd : Quadrature d m) : Prop :=
  ∃ (cZ CZ : ℝ), 0 < cZ ∧ ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, V6Atq d Qd cZ CZ δ R ∧ CoefReadNat d hd Qd R

/-- **The approximation hypothesis with the readout table exposed** (`ApproxHypTq`,
`RQ1Defs.lean:93`, with `tab := AH.readTable P (cutL CH n s) κ c B (cutL CQ n s) r₁` at natural
`CH, CQ`, the parameter conditions `ReadPar` in place of the resource clauses). -/
def ApproxReadNat (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ rb₀ : ℕ, ∀ rb : ℕ, rb₀ ≤ rb → ∃ bexp₀ : ℕ, ∀ bexp : ℕ, bexp₀ ≤ bexp →
    ∃ (C a : ℝ) (κ c : ℚ) (B CH CQ r₁ : ℕ), 0 ≤ C ∧ ReadPar d κ c B a ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ)
        (n t : ℕ) (s : ℝ), 0 < s → s < 1 / 2 → P.S.card ≤ n → Fintype.card V ≤ n →
        P.DampSandwich (fun v => (Dp v : ℝ)) n →
        ∃ fa : Fn d,
          InGaugeT P (AH.readTable P (AH.cutL (CH : ℝ) n s) κ c B (AH.cutL (CQ : ℝ) n s) r₁)
            (gaugeExp C n s) fa ∧
          (P.toTree hd).levelNormSq
            (fun tt w => fa tt w -
              (P.toTree hd).exactA (P.dampStep (fun v => (Dp v : ℝ)) rb bexp) tt w) t ≤ s ^ 2

/-- **The gauge part of `UADATBodyVQ`** (`MSADefs.lean:369` without the clause `TableRes`) for a
family of tables at rational accuracies. -/
def UADATGaugeVQ {d : ℕ} (hd : 2 ≤ d) {r : ℕ} (tab : LocalTable d r) (Km C : ℝ) (F : TabFamQ d)
    (tp : TabParams) : Prop :=
  1 ≤ Km ∧ 0 ≤ C ∧
    (∀ (V : Type) [DecidableEq V] (P : DirectedProblem V d),
      MomentBound (P.toTree hd) Km (P.tableFactor tab)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (Dp : V → ℚ) (q : ℚ),
      0 < q → q < 1 / 2 → P.DampSandwich (fun v => (Dp v : ℝ)) (Fintype.card V) →
      ∃ av vv : Fn d, av 0 (hroot d) = 1 ∧
        InGaugeL P (fun t => F tp V P Dp (Fintype.card V) q t)
          (gaugeExp C (Fintype.card V) (q : ℝ)) av ∧
        InGaugeL P (fun t => F tp V P Dp (Fintype.card V) q t)
          (gaugeExp C (Fintype.card V) (q : ℝ)) vv ∧
        LevelApprox (P.toTree hd) (P.tableFactor tab) av vv (q : ℝ)

end CritFPTAS.MSATab
