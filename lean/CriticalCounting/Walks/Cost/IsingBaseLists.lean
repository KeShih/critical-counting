import CriticalCounting.Walks.Cost.IsingBase

/-!
# Walks/Cost/IsingBaseLists: mirrors of the list operations, values and weight witnesses

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1:

> … store an ordered list of signed darts. Its answer to `S` is `s e_a` for the first item
> `(a,s)` whose head belongs to `S`, or zero if there is none. … Keep only the first occurrence
> of each head. …
> 1. … To multiply any list by `r_a`, give mass `|r_a|` to the list with signs multiplied by
>    `sgn r_a` and the remaining mass to the empty list. Omit zero-mass choices.
> 2. … pair a list for `F_b` at level `h+1` with a list from the preceding iterate, using product
>    weights. Keep the first list up to but excluding the first arrival at `v`, or all of it if
>    absent. If that arrival is `(c,s)`, append the second list with its signs multiplied by `−s`
>    on a fraction `Q_cb` of the pair's mass. On the rest append nothing. Retain first
>    occurrences …
> 3. Mix the final lists for `U_ab` with weights `Q_ab`, putting leftover mass on the empty list.
>    Prepend `(a,+1)` even to that empty list, retain first occurrences and multiply by `r_a`.

and §2, last paragraph: "The only other mixture weights use a bounded number of the input
fractions and turn probabilities."

## Mirrors (each with a value theorem, under `o.Computes N`)

| mirror | pure function (`Walks/Ising/Lists.lean`) | value theorem |
| --- | --- | --- |
| `ansItemM o S L` | `ansItem N S L` (the answering item; `ans_eq_ansItem`) | `ansItemM_val` |
| `signLM σ L` | `signL σ L` | `signLM_val` |
| `retainAuxM`, `retainM` | `retainAux`, `retain` | `retainAuxM_val`, `retainM_val` |
| `cutAtM o v L` | `cutAt N v L` | `cutAtM_val` |
| `pruneM m` | `prune m` | `pruneM_val` |
| `massM m` | `mass m` | `massM_val` |
| `mulRM r m` | `mulR r m` | `mulRM_val` |
| `spliceOneM o (head a) a b W₂ m₂ p` | `spliceOne N a b W₂ m₂ p` (the pairing) | `spliceOneM_val` |
| `spliceM o a b m₁ m₂` | `splice N a b m₁ m₂` | `spliceM_val` |
| `dedupM eq ds` | `ds.dedup` | `dedupM_val` |
| `mixUBodyM o a UM b`, `mixUM o ds a UM` | `mixU N ds a (fun b => (UM b).val)` | `mixUBodyM_val`, `mixUM_val` |
| `assembleM o ds a UM` | `assemble N ds a (fun b => (UM b).val)` | `assembleM_val` |
| `topM o a` | `top N a` | `topM_val` |

`mixUM`/`assembleM` take the continuation mixtures as a **monadic** family `UM : D → TimeM (Mix D)`
(the table lane passes the mirrors of the iterates); `UM b` is run only for `Q_ab ≠ 0`, exactly as
the pure `mixU` evaluates `U b` only in that branch.

## Weight witnesses (the paper's "bounded number of input fractions and turn probabilities")

* `wit_mulR`: weights `(D, B)`, `r` with `(Dr, Br)` ⟹ every weight of `mulR r m` has
  `(D·Dr, (|m|+1)·B·(Dr+Br))`;
* `wit_splice`: weights of `m₁` with `(D₁, B₁)`, of `m₂` with `(D₂, B₂)`, every `Q_cb` with
  `(DQ, BQ)` ⟹ every weight of `splice N a b m₁ m₂` has `(D₁D₂DQ, B₁B₂(|m₂|+1)(DQ+BQ))`;
* `wit_mixU`, `wit_assemble`, `wit_top`;
* compression weights `1/M` have `(M, 1)` (`Wit.inv_nat`).

Lengths: `length_retainAux_le`, `length_cutAt_le`, `length_flat_splice_le` (`≤ |m₁|(|m₂|+1)`),
`length_mulR_le` (`≤ |m|+1`), `length_mixU_le`, and list-length bounds of the entries.

## Deviations

* `mulRM` computes `|r|`, `[0 ≤ r]` and the mass once; `assembleM` computes `mixU` once (the pure
  definition mentions it twice).  `ansItem` is the computable content of `ans` (which is
  real-valued); frozen sets are lists tested by scans.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {V D : Type} [DecidableEq V] [DecidableEq D]

/-! ## Mirrors -/

/-- The answering item of a list: the first item whose head lies in `S`. -/
def ansItem {𝕜 : Type*} (N : TurnNet V D 𝕜) (S : Finset V) : SList D → Option (D × Bool)
  | [] => none
  | (a, σ) :: L => if N.head a ∈ S then some (a, σ) else ansItem N S L

/-- Mirror of `ansItem` (the frozen set as a list). -/
def ansItemM (o : NetOps V D) (S : List V) : SList D → TimeM (Option (D × Bool))
  | [] => charge none 1
  | (a, σ) :: L => do
    let v ← o.head a
    let b ← memM o.eqV v S
    if b then charge (some (a, σ)) 1 else do
      let r ← ansItemM o S L
      charge r 1

/-- Mirror of `signL`. -/
def signLM (σ : Bool) (L : SList D) : TimeM (SList D) :=
  if σ then charge L 1 else charge (L.map fun p => (p.1, !p.2)) (L.length + 1)

/-- Mirror of `retainAux`. -/
def retainAuxM (o : NetOps V D) : List V → SList D → TimeM (SList D)
  | _, [] => charge [] 1
  | seen, (a, σ) :: L => do
    let v ← o.head a
    let b ← memM o.eqV v seen
    if b then do
      let r ← retainAuxM o seen L
      charge r 1
    else do
      let r ← retainAuxM o (v :: seen) L
      charge ((a, σ) :: r) 1

/-- Mirror of `retain`. -/
def retainM (o : NetOps V D) (L : SList D) : TimeM (SList D) := retainAuxM o [] L

/-- Mirror of `cutAt` (the cut vertex `v` given). -/
def cutAtM (o : NetOps V D) (v : V) : SList D → TimeM (SList D × Option (D × Bool))
  | [] => charge ([], none) 1
  | (c, σ) :: L => do
    let hc ← o.head c
    let e ← o.eqV hc v
    if e then charge ([], some (c, σ)) 1 else do
      let r ← cutAtM o v L
      charge ((c, σ) :: r.1, r.2) 1

/-- Mirror of `prune`. -/
def pruneM (m : Mix D) : TimeM (Mix D) :=
  filterL (fun p => do
    let z ← eqQ p.1 0
    pure (!z)) m

/-- Mirror of `mass`. -/
def massM (m : Mix D) : TimeM ℚ := sumL (fun p => pure p.1) m

/-- One entry of `mulR`: weight times `|r|`, signs multiplied. -/
def mulREntryM (ar : ℚ) (nn : Bool) (p : ℚ × SList D) : TimeM (ℚ × SList D) := do
  let w ← mulQ p.1 ar
  let L ← signLM nn p.2
  pure (w, L)

/-- Mirror of `mulR` (step 1). -/
def mulRM (r : ℚ) (m : Mix D) : TimeM (Mix D) := do
  let ar ← absQ r
  let nn ← leQ 0 r
  let ms ← massM m
  let om ← subQ 1 ar
  let w₀ ← mulQ ms om
  let rest ← mapL (mulREntryM ar nn) m
  pruneM ((w₀, []) :: rest)

/-- One retried pairing: product weight times `Q_cb`, second list appended with flipped signs. -/
def pairEntryM (w₁ q : ℚ) (pre : SList D) (σ : Bool) (q₂ : ℚ × SList D) :
    TimeM (ℚ × SList D) := do
  let w ← mulQ w₁ q₂.1
  let w₂ ← mulQ w q
  let L ← signLM (!σ) q₂.2
  charge (w₂, pre ++ L) (pre.length + 1)

/-- Retain first occurrences in one entry. -/
def retEntryM (o : NetOps V D) (p : ℚ × SList D) : TimeM (ℚ × SList D) := do
  let L ← retainM o p.2
  pure (p.1, L)

/-- Prepend `(a,+1)` and retain first occurrences in one entry. -/
def retConsM (o : NetOps V D) (a : D) (p : ℚ × SList D) : TimeM (ℚ × SList D) := do
  let L ← retainM o ((a, true) :: p.2)
  pure (p.1, L)

/-- Multiply the weight of one entry by `q`. -/
def scaleEntryM (q : ℚ) (p : ℚ × SList D) : TimeM (ℚ × SList D) := do
  let w ← mulQ q p.1
  pure (w, p.2)

/-- Mirror of `spliceOne` (the pairing of step 2), with `v = head a` precomputed. -/
def spliceOneM (o : NetOps V D) (v : V) (a b : D) (W₂ : ℚ) (m₂ : Mix D) (p : ℚ × SList D) :
    TimeM (Mix D) := do
  let cut ← cutAtM o v p.2
  match cut.2 with
  | some (c, σ) => do
    let e ← o.eqD c a
    if e then do
      let w ← mulQ p.1 W₂
      charge [(w, cut.1)] 1
    else do
      let q ← o.Q c b
      let w₀ ← mulQ p.1 W₂
      let oq ← subQ 1 q
      let w ← mulQ w₀ oq
      let rest ← mapL (pairEntryM p.1 q cut.1 σ) m₂
      charge ((w, cut.1) :: rest) 1
  | none => do
    let w ← mulQ p.1 W₂
    charge [(w, cut.1)] 1

/-- Mirror of `splice` (step 2, one iteration before compression). -/
def spliceM (o : NetOps V D) (a b : D) (m₁ m₂ : Mix D) : TimeM (Mix D) := do
  let v ← o.head a
  let W₂ ← massM m₂
  let parts ← mapL (spliceOneM o v a b W₂ m₂) m₁
  let flat ← charge parts.flatten ((parts.map List.length).sum + 1)
  let ret ← mapL (retEntryM o) flat
  pruneM ret

/-- Mirror of `List.dedup` with an equality oracle. -/
def dedupM (eq : D → D → TimeM Bool) : List D → TimeM (List D)
  | [] => charge [] 1
  | a :: l => do
    let r ← dedupM eq l
    let b ← memM eq a r
    charge (if b then r else a :: r) 1

/-- The body of `mixUM` for one departure `b`: nothing if `Q_ab = 0`, otherwise the
continuation mixture with weights multiplied by `Q_ab`. -/
def mixUBodyM (o : NetOps V D) (a : D) (UM : D → TimeM (Mix D)) (b : D) : TimeM (Mix D) := do
  let q ← o.Q a b
  let z ← eqQ q 0
  if z then charge [] 1 else do
    let u ← UM b
    mapL (scaleEntryM q) u

/-- Mirror of `mixU` with a monadic family of continuation mixtures. -/
def mixUM (o : NetOps V D) (ds : List D) (a : D) (UM : D → TimeM (Mix D)) : TimeM (Mix D) := do
  let dd ← dedupM o.eqD ds
  let parts ← mapL (mixUBodyM o a UM) dd
  charge parts.flatten ((parts.map List.length).sum + 1)

/-- Mirror of `assemble` (step 3). -/
def assembleM (o : NetOps V D) (ds : List D) (a : D) (UM : D → TimeM (Mix D)) :
    TimeM (Mix D) := do
  let mu ← mixUM o ds a UM
  let ms ← massM mu
  let w₀ ← subQ 1 ms
  let lst ← mapL (retConsM o a) ((w₀, []) :: mu)
  let r ← o.r a
  mulRM r lst

/-- Mirror of `top` (step 1). -/
def topM (o : NetOps V D) (a : D) : TimeM (Mix D) := do
  let r ← o.r a
  mulRM r [(1, [(a, true)])]

/-! ## Values -/

section Values

variable {o : NetOps V D} {N : TurnNet V D ℚ}

theorem ans_eq_ansItem {𝕜 : Type*} (N : TurnNet V D 𝕜) (S : Finset V) (L : SList D) :
    ans N L S = match ansItem N S L with
      | some (a, σ) => sgn σ • Pi.single a 1
      | none => 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    rw [ans_cons]
    simp only [ansItem]
    split_ifs
    · rfl
    · exact ih

theorem ansItemM_val (hN : o.Computes N) {S : List V} {Sf : Finset V}
    (hS : ∀ v, v ∈ S ↔ v ∈ Sf) (L : SList D) : (ansItemM o S L).val = ansItem N Sf L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [ansItemM, ansItem, val_bind, val_ite, val_charge, memM_val hN.eqV, hN.head,
      decide_eq_true_eq, hS, ih]

theorem signLM_val (σ : Bool) (L : SList D) : (signLM σ L).val = signL σ L := by
  cases σ <;> rfl

theorem retainAuxM_val (hN : o.Computes N) (seen : List V) (L : SList D) :
    (retainAuxM o seen L).val = retainAux N seen L := by
  induction L generalizing seen with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [retainAuxM, retainAux, val_bind, val_ite, val_charge, memM_val hN.eqV, hN.head,
      decide_eq_true_eq, ih]

theorem retainM_val (hN : o.Computes N) (L : SList D) : (retainM o L).val = retain N L :=
  retainAuxM_val hN [] L

theorem cutAtM_val (hN : o.Computes N) (v : V) (L : SList D) :
    (cutAtM o v L).val = cutAt N v L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨c, σ⟩ := p
    simp only [cutAtM, cutAt, val_bind, val_ite, val_charge, hN.eqV, hN.head, decide_eq_true_eq,
      ih]

@[simp] theorem mulREntryM_val (ar : ℚ) (nn : Bool) (p : ℚ × SList D) :
    (mulREntryM ar nn p).val = (p.1 * ar, signL nn p.2) := by
  simp only [mulREntryM, val_bind, mulQ_val, signLM_val, val_pure]

@[simp] theorem pairEntryM_val (w₁ q : ℚ) (pre : SList D) (σ : Bool) (q₂ : ℚ × SList D) :
    (pairEntryM w₁ q pre σ q₂).val = (w₁ * q₂.1 * q, pre ++ signL (!σ) q₂.2) := by
  simp only [pairEntryM, val_bind, mulQ_val, signLM_val, val_charge]

theorem retEntryM_val (hN : o.Computes N) (p : ℚ × SList D) :
    (retEntryM o p).val = (p.1, retain N p.2) := by
  simp only [retEntryM, val_bind, retainM_val hN, val_pure]

theorem retConsM_val (hN : o.Computes N) (a : D) (p : ℚ × SList D) :
    (retConsM o a p).val = (p.1, retain N ((a, true) :: p.2)) := by
  simp only [retConsM, val_bind, retainM_val hN, val_pure]

@[simp] theorem scaleEntryM_val (q : ℚ) (p : ℚ × SList D) :
    (scaleEntryM q p).val = (q * p.1, p.2) := by
  simp only [scaleEntryM, val_bind, mulQ_val, val_pure]

theorem pruneM_val (m : Mix D) : (pruneM m).val = prune m := by
  simp only [pruneM, filterL_val, val_bind, eqQ_val, val_pure, prune, decide_not]

theorem massM_val (m : Mix D) : (massM m).val = mass m := by
  simp only [massM, sumL_val, val_pure, mass]

theorem mulRM_val (r : ℚ) (m : Mix D) : (mulRM r m).val = mulR r m := by
  simp only [mulRM, val_bind, absQ_val, leQ_val, massM_val, subQ_val, mulQ_val, mapL_val,
    mulREntryM_val, pruneM_val, mulR]

theorem spliceOneM_val (hN : o.Computes N) (a b : D) (W₂ : ℚ) (m₂ : Mix D) (p : ℚ × SList D) :
    (spliceOneM o (N.head a) a b W₂ m₂ p).val = spliceOne N a b W₂ m₂ p := by
  unfold spliceOneM spliceOne
  simp only [val_bind]
  rw [cutAtM_val hN]
  rcases h : (cutAt N (N.head a) p.2).2 with _ | ⟨c, σ⟩
  · rfl
  · simp only [val_bind, val_ite, val_charge, hN.eqD, decide_eq_true_eq, mulQ_val, subQ_val,
      hN.Q, mapL_val, pairEntryM_val]

theorem spliceM_val (hN : o.Computes N) (a b : D) (m₁ m₂ : Mix D) :
    (spliceM o a b m₁ m₂).val = splice N a b m₁ m₂ := by
  simp only [spliceM, val_bind, hN.head, massM_val, mapL_val, spliceOneM_val hN, val_charge,
    retEntryM_val hN, pruneM_val, splice, List.flatMap_def]

theorem dedupM_val {eq : D → D → TimeM Bool} (heq : ∀ a b, (eq a b).val = decide (a = b))
    (l : List D) : (dedupM eq l).val = l.dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [dedupM, val_bind, val_charge, memM_val heq, ih, List.mem_dedup]
    by_cases h : a ∈ l
    · simp [h, List.dedup_cons_of_mem h]
    · simp [h, List.dedup_cons_of_notMem h]

theorem mixUBodyM_val (hN : o.Computes N) (a : D) (UM : D → TimeM (Mix D)) (b : D) :
    (mixUBodyM o a UM b).val =
      if N.Q a b = 0 then [] else (UM b).val.map fun p => (N.Q a b * p.1, p.2) := by
  simp only [mixUBodyM, val_bind, hN.Q, eqQ_val, val_ite, val_charge, mapL_val, scaleEntryM_val,
    decide_eq_true_eq]

theorem mixUM_val (hN : o.Computes N) (ds : List D) (a : D) (UM : D → TimeM (Mix D)) :
    (mixUM o ds a UM).val = mixU N ds a (fun b => (UM b).val) := by
  simp only [mixUM, val_bind, dedupM_val hN.eqD, mapL_val, val_charge, mixU, List.flatMap_def,
    mixUBodyM_val hN]

theorem assembleM_val (hN : o.Computes N) (ds : List D) (a : D) (UM : D → TimeM (Mix D)) :
    (assembleM o ds a UM).val = assemble N ds a (fun b => (UM b).val) := by
  simp only [assembleM, val_bind, mixUM_val hN, massM_val, subQ_val, mapL_val, retConsM_val hN,
    hN.r, mulRM_val, assemble, List.map_cons]

theorem topM_val (hN : o.Computes N) (a : D) : (topM o a).val = top N a := by
  simp only [topM, val_bind, hN.r, mulRM_val, top]

end Values

/-! ## Lengths -/

section Lengths

theorem length_retainAux_le {𝕜 : Type*} (N : TurnNet V D 𝕜) (seen : List V) (L : SList D) :
    (retainAux N seen L).length ≤ L.length := by
  induction L generalizing seen with
  | nil => simp [retainAux]
  | cons p L ih =>
    obtain ⟨a, σ⟩ := p
    simp only [retainAux]
    split_ifs
    · exact (ih seen).trans (by simp)
    · simpa using ih _

theorem length_cutAt_le {𝕜 : Type*} (N : TurnNet V D 𝕜) (v : V) (L : SList D) :
    (cutAt N v L).1.length ≤ L.length := by
  induction L with
  | nil => simp [cutAt]
  | cons p L ih =>
    obtain ⟨c, σ⟩ := p
    simp only [cutAt]
    split_ifs <;> simp [ih]

theorem length_signL (σ : Bool) (L : SList D) : (signL σ L).length = L.length := by
  cases σ <;> simp [signL]

theorem length_prune_le (m : Mix D) : (prune m).length ≤ m.length := List.length_filter_le _ _

theorem length_mulR_le (r : ℚ) (m : Mix D) : (mulR r m).length ≤ m.length + 1 := by
  unfold mulR
  refine (length_prune_le _).trans ?_
  simp

theorem length_spliceOne_le (N : TurnNet V D ℚ) (a b : D) (W₂ : ℚ) (m₂ : Mix D)
    (p : ℚ × SList D) : (spliceOne N a b W₂ m₂ p).length ≤ m₂.length + 1 := by
  unfold spliceOne
  rcases (cutAt N (N.head a) p.2).2 with _ | ⟨c, σ⟩
  · simp
  · simp only
    split_ifs <;> simp

theorem length_flat_splice_le (N : TurnNet V D ℚ) (a b : D) (W₂ : ℚ) (m₁ m₂ : Mix D) :
    (m₁.flatMap (spliceOne N a b W₂ m₂)).length ≤ m₁.length * (m₂.length + 1) := by
  rw [List.length_flatMap]
  exact sum_map_le_mul m₁ _ _ fun p _ => length_spliceOne_le N a b W₂ m₂ p

/-- Every list of a pairing has at most `ℓ₁ + ℓ₂` items. -/
theorem entry_length_spliceOne (N : TurnNet V D ℚ) (a b : D) (W₂ : ℚ) (m₂ : Mix D)
    (p : ℚ × SList D) {ℓ : ℕ} (h₁ : p.2.length ≤ ℓ) (h₂ : ∀ q ∈ m₂, q.2.length ≤ ℓ) :
    ∀ q ∈ spliceOne N a b W₂ m₂ p, q.2.length ≤ 2 * ℓ := by
  have hc := length_cutAt_le N (N.head a) p.2
  unfold spliceOne
  rcases (cutAt N (N.head a) p.2).2 with _ | ⟨c, σ⟩
  · intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp; omega
  · simp only
    split_ifs
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp; omega
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · simp; omega
      · obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq
        simp only [List.length_append, length_signL]
        have := h₂ q₂ hq₂
        omega

theorem length_mixU_le (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) {nU : ℕ}
    (hU : ∀ b, (U b).length ≤ nU) : (mixU N ds a U).length ≤ ds.length * nU := by
  unfold mixU
  rw [List.length_flatMap]
  refine (sum_map_le_mul _ _ nU fun b _ => ?_).trans
    (Nat.mul_le_mul_right _ (List.dedup_sublist ds).length_le)
  split_ifs
  · simp
  · simpa using hU b

end Lengths

/-! ## Weight witnesses -/

section Witnesses

theorem wit_one_sub {x : ℚ} {D B : ℕ} (h : Wit x D B) : Wit (1 - x) D (D + B) := by
  have h1 : Wit (1 : ℚ) D D := by simpa using Wit.one.scale h.pos
  exact h1.sub h

theorem wit_mass {m : Mix D} {Dm B : ℕ} (hD : 0 < Dm) (h : ∀ p ∈ m, Wit p.1 Dm B) :
    Wit (mass m) Dm (m.length * B) := by
  have := Wit.list_sum hD (l := m.map Prod.fst) (B := B) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact h p hp
  simpa [mass] using this

/-- **Weights of `mulR`.** -/
theorem wit_mulR {r : ℚ} {m : Mix D} {Dm B Dr Br : ℕ} (hm : ∀ p ∈ m, Wit p.1 Dm B)
    (hD : 0 < Dm) (hr : Wit r Dr Br) :
    ∀ p ∈ mulR r m, Wit p.1 (Dm * Dr) ((m.length + 1) * B * (Dr + Br)) := by
  intro p hp
  have hp := mem_prune hp
  rcases List.mem_cons.1 hp with rfl | hp
  · have := (wit_mass hD hm).mul (wit_one_sub hr.abs)
    exact this.mono (by nlinarith)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := (hm q hq).mul hr.abs
    refine this.mono ?_
    calc B * Br ≤ B * (Dr + Br) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ (m.length + 1) * (B * (Dr + Br)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = (m.length + 1) * B * (Dr + Br) := by ring

/-- **Weights of the pairings** (product weights and `Q` fractions), before retaining and
pruning. -/
theorem wit_flat_splice (N : TurnNet V D ℚ) (a b : D) {m₁ m₂ : Mix D} {D₁ B₁ D₂ B₂ DQ BQ : ℕ}
    (h₁ : ∀ p ∈ m₁, Wit p.1 D₁ B₁) (h₂ : ∀ q ∈ m₂, Wit q.1 D₂ B₂) (hD₂ : 0 < D₂)
    (hQ : ∀ c b, Wit (N.Q c b) DQ BQ) :
    ∀ p ∈ m₁.flatMap (spliceOne N a b (mass m₂) m₂),
      Wit p.1 (D₁ * D₂ * DQ) (B₁ * B₂ * (m₂.length + 1) * (DQ + BQ)) := by
  have hW := wit_mass hD₂ h₂
  have hDQ : 0 < DQ := (hQ a b).pos
  have key : ∀ u, u ≤ (m₂.length + 1) * (DQ + BQ) →
      B₁ * B₂ * u ≤ B₁ * B₂ * (m₂.length + 1) * (DQ + BQ) := fun u hu => by
    calc B₁ * B₂ * u ≤ B₁ * B₂ * ((m₂.length + 1) * (DQ + BQ)) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have kA : B₁ * (m₂.length * B₂) * DQ ≤ B₁ * B₂ * (m₂.length + 1) * (DQ + BQ) :=
    le_of_eq_of_le (by ring : B₁ * (m₂.length * B₂) * DQ = B₁ * B₂ * (m₂.length * DQ))
      (key (m₂.length * DQ) (Nat.mul_le_mul (by omega) (by omega)))
  have kB : B₁ * (m₂.length * B₂) * (DQ + BQ) ≤ B₁ * B₂ * (m₂.length + 1) * (DQ + BQ) :=
    le_of_eq_of_le
      (by ring : B₁ * (m₂.length * B₂) * (DQ + BQ) = B₁ * B₂ * (m₂.length * (DQ + BQ)))
      (key (m₂.length * (DQ + BQ)) (Nat.mul_le_mul (by omega) le_rfl))
  have kC : B₁ * B₂ * BQ ≤ B₁ * B₂ * (m₂.length + 1) * (DQ + BQ) :=
    key _ (le_trans (by omega : BQ ≤ DQ + BQ) (Nat.le_mul_of_pos_left _ (by omega)))
  intro p' hp'
  obtain ⟨p₁, hp₁, hp'⟩ := List.mem_flatMap.1 hp'
  have hw₁ := h₁ p₁ hp₁
  unfold spliceOne at hp'
  rcases ho : (cutAt N (N.head a) p₁.2).2 with _ | ⟨c, σ⟩
  · rw [ho] at hp'
    simp only [List.mem_singleton] at hp'
    rw [hp']
    exact ((hw₁.mul hW).scale hDQ).mono kA
  · rw [ho] at hp'
    simp only at hp'
    split_ifs at hp' with hca
    · simp only [List.mem_singleton] at hp'
      rw [hp']
      exact ((hw₁.mul hW).scale hDQ).mono kA
    · rcases List.mem_cons.1 hp' with rfl | hp'
      · exact ((hw₁.mul hW).mul (wit_one_sub (hQ c b))).mono kB
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
        exact ((hw₁.mul (h₂ q hq)).mul (hQ c b)).mono kC

/-- **Weights of the splice** (product weights and `Q` fractions). -/
theorem wit_splice (N : TurnNet V D ℚ) (a b : D) {m₁ m₂ : Mix D} {D₁ B₁ D₂ B₂ DQ BQ : ℕ}
    (h₁ : ∀ p ∈ m₁, Wit p.1 D₁ B₁) (h₂ : ∀ q ∈ m₂, Wit q.1 D₂ B₂) (hD₂ : 0 < D₂)
    (hQ : ∀ c b, Wit (N.Q c b) DQ BQ) :
    ∀ p ∈ splice N a b m₁ m₂, Wit p.1 (D₁ * D₂ * DQ) (B₁ * B₂ * (m₂.length + 1) * (DQ + BQ)) := by
  intro p hp
  have hp := mem_prune hp
  obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
  exact wit_flat_splice N a b h₁ h₂ hD₂ hQ p' hp'

/-- **Weights of the mixture of step 3** (`Q` fractions). -/
theorem wit_mixU (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) {DU BU DQ BQ : ℕ}
    (hU : ∀ b, ∀ p ∈ U b, Wit p.1 DU BU) (hQ : ∀ c b, Wit (N.Q c b) DQ BQ) :
    ∀ p ∈ mixU N ds a U, Wit p.1 (DQ * DU) (BQ * BU) := by
  intro p hp
  obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hp
  split_ifs at hb
  · simp at hb
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact (hQ a b).mul (hU b q hq)

/-- **Weights of step 3.** With `n = |mixU|`: the list mixture before `mulR` has the witness
`(DQ DU, DQ DU + n BQ BU)`, so the output has `(DQ DU Dr, (n+2)(DQ DU + n BQ BU)(Dr+Br))`. -/
theorem wit_assemble (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) {DU BU DQ BQ Dr Br : ℕ}
    (hU : ∀ b, ∀ p ∈ U b, Wit p.1 DU BU) (hDU : 0 < DU) (hQ : ∀ c b, Wit (N.Q c b) DQ BQ)
    (hr : Wit (N.r a) Dr Br) :
    ∀ p ∈ assemble N ds a U, Wit p.1 (DQ * DU * Dr)
      (((mixU N ds a U).length + 2) * (DQ * DU + (mixU N ds a U).length * (BQ * BU)) *
        (Dr + Br)) := by
  have hDQ : 0 < DQ := (hQ a a).pos
  have hmix := wit_mixU N ds a U hU hQ
  have hpos : 0 < DQ * DU := Nat.mul_pos hDQ hDU
  have hm : ∀ p ∈ ((1 - mass (mixU N ds a U), []) :: mixU N ds a U).map
      (fun p => (p.1, retain N ((a, true) :: p.2))),
      Wit p.1 (DQ * DU) (DQ * DU + (mixU N ds a U).length * (BQ * BU)) := by
    intro p hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
    rcases List.mem_cons.1 hp' with rfl | hp'
    · exact wit_one_sub (wit_mass hpos hmix)
    · have := hmix p' hp'
      refine this.mono ?_
      rcases Nat.eq_zero_or_pos (mixU N ds a U).length with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0] at hp'; simp at hp'
      · calc BQ * BU ≤ (mixU N ds a U).length * (BQ * BU) := Nat.le_mul_of_pos_left _ h0
          _ ≤ DQ * DU + (mixU N ds a U).length * (BQ * BU) := Nat.le_add_left _ _
  have := wit_mulR hm hpos hr
  intro p hp
  have h := this p hp
  simp only [List.length_map, List.length_cons] at h
  exact h

/-- **Weights of step 1.** -/
theorem wit_top (N : TurnNet V D ℚ) (a : D) {Dr Br : ℕ} (hr : Wit (N.r a) Dr Br) :
    ∀ p ∈ top N a, Wit p.1 Dr (2 * (Dr + Br)) := by
  have := wit_mulR (m := [(1, [(a, true)])]) (fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact Wit.one) one_pos hr
  intro p hp
  have h := this p hp
  simpa using h

end Witnesses

end CriticalCounting.Walks.Cost
