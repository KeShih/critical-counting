import CriticalCounting.Walks.Cost.IsingBase
import CriticalCounting.Walks.Ising.FinalDefs

/-!
# Walks/Cost/IsingNet: the costed oracle of the port network of one insertion

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2,
paragraph "The walk" and the first paragraph of §2:

> Insert one edge `e = uv` at a time … replace each vertex by a path of `Δ` ports, attaching its
> incident edges to distinct ports. Put `e` at an end port `x` of `u`. …
> A dart is an oriented edge. Give internal edges weight `w = 1` and external edges weight
> `w = 1/d`. Write `r_a = t_a / w_a`. … On nonreversing turns use `Q_ab = w_b h_b / h_a` (2.1).

and §2, last paragraph: "All arithmetic and comparisons therefore take polynomial bit time in the
input size and `1/ε`."

The generic cost files (`IsingBase*.lean`) take the primitive operations of a turn network as
monadic oracles `o : NetOps V D`.  This file supplies the oracle of the network `rawNet G ok k`
of the `k`-th insertion (`Walks/Ising/RatioPorts.lean`), **computed from the raw input** in the
cost model of `Ising/Cost/TimeM.lean`:

* the input multigraph `G : QMultigraph (Fin n) (Fin m)` is read through `readF` (reading entry
  `e` of `fst`, `snd` or `t` costs `e + 1`);
* the slot port of an edge-end (`QMultigraph.endSlot`, the number of earlier edge-ends at the same
  vertex) is computed by a charged scan over all `2m` edge-ends (`endSlotM`, a count `countL`);
* the front swap of `RatioFront.lean` (`frontSwapM`, `swapM`), the heads and tails (`headM`,
  `tailM`), the numerators `hNum` (`hNumM`), the weights `w`, `h` (`wQM`, `hQM`), the turn weight
  `Q_ab` (`QM`) and the dart factor `r_f = t_f / w_f` of the prefix graph (`rM`) are computed with
  charged natural and rational operations;
* vertex and dart equality (`eqVM`, `eqDM`) compare the `Fin` components with `eqN`.

`rawOps G ok k : NetOps …` packages them.

## Main results

* `rawOps_computes`: `(rawOps G ok k).Computes (rawNet G ok k)` (value theorems for every oracle).
* `validM` (the input check `3 ≤ Δ ∧ G.Fits Δ` of `isingAlg`, by `2m` slot scans) with
  `validM_val : (validM G Δ).val = decide (3 ≤ Δ ∧ G.Fits Δ)`.
* **`rawOps_timeLe`**: every oracle call costs at most
  `netCost W T = 400 W² + (T + W + 3)²`, with `W = n + m + Δ + 2` and `T` a bound for the bit
  sizes `sizeQ (t_e)` of the input parameters; `validM_time_le`.

## Deviations

* The slot of an edge-end is recomputed by a scan on every query (no precomputed slot table); this
  costs `O(m · W)` per query and keeps the oracle a function of the raw input only.
* The increment `p.2 + 1` inside `portHi` is charged as one `addN` and the port is then formed
  (its bound is a proof, not a computation).
* A slot computed by `endSlotM` is turned into a port `Fin Δ` through `TimeM.certify` (the
  computed value is used; the proof `ok` provides the bound).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Ising
open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph
open Finset

namespace IsingNet

/-! ## Counting -/

section Count

variable {α : Type}

/-- Count the elements of a list satisfying a monadic predicate (one charged increment per hit,
one structural step per cell). -/
def countL (p : α → TimeM Bool) : List α → TimeM ℕ
  | [] => charge 0 1
  | a :: l => do
    let b ← p a
    let r ← countL p l
    if b then addN r 1 else charge r 1

theorem countL_val (p : α → TimeM Bool) (l : List α) :
    (countL p l).val = (l.filter fun a => (p a).val).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [countL, val_bind]
    by_cases h : (p a).val = true
    · simp [h, ih, addN]
    · simp [h, ih]

theorem countL_val_le (p : α → TimeM Bool) (l : List α) : (countL p l).val ≤ l.length := by
  rw [countL_val]; exact List.length_filter_le _ _

theorem countL_time_le (p : α → TimeM Bool) (l : List α) {c : ℕ} (hp : ∀ a ∈ l, (p a).time ≤ c) :
    (countL p l).time ≤ l.length * (c + l.length + 3) + 1 := by
  induction l with
  | nil => simp [countL]
  | cons a l ih =>
    have h1 := hp a List.mem_cons_self
    have h2 := ih fun b hb => hp b (List.mem_cons_of_mem a hb)
    have h3 := countL_val_le p l
    have h4 : sizeN (countL p l).val ≤ l.length := (size_le_self _).trans h3
    have hs1 : sizeN 1 = 1 := size_one
    simp only [countL, time_bind, List.length_cons]
    have e : (l.length + 1) * (c + (l.length + 1) + 3) =
        l.length * (c + l.length + 3) + l.length + (c + l.length + 4) := by ring
    have e2 : l.length * (c + l.length + 3) ≤ l.length * (c + (l.length + 1) + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    split_ifs
    · simp only [addN, time_charge]; omega
    · simp only [time_charge]; omega

/-- A filter over a complete list without repetitions counts the `Finset` filter. -/
theorem length_filter_eq_card {β : Type} [Fintype β] [DecidableEq β] {l : List β} (hnd : l.Nodup)
    (hl : ∀ b, b ∈ l) (q : β → Prop) [DecidablePred q] :
    (l.filter fun b => decide (q b)).length = #(univ.filter q) := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext b
  simp [hl b]

end Count

/-! ## The raw input -/

variable {n m Δ : ℕ}

/-- All edge-ends: `inl 0, …, inl (m−1), inr 0, …, inr (m−1)`. -/
def endsList (m : ℕ) : List (Fin m ⊕ Fin m) :=
  (List.finRange m).map Sum.inl ++ (List.finRange m).map Sum.inr

theorem mem_endsList (s : Fin m ⊕ Fin m) : s ∈ endsList m := by
  rcases s with e | e
  · exact List.mem_append_left _ (List.mem_map.2 ⟨e, List.mem_finRange e, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_finRange e, rfl⟩)

theorem nodup_endsList (m : ℕ) : (endsList m).Nodup := by
  unfold endsList
  refine List.Nodup.append ((List.nodup_finRange m).map Sum.inl_injective)
    ((List.nodup_finRange m).map Sum.inr_injective) ?_
  intro a ha hb
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨f, -, hf⟩ := List.mem_map.1 hb
  cases hf

theorem length_endsList (m : ℕ) : (endsList m).length = m + m := by
  simp [endsList]

variable (G : QMultigraph (Fin n) (Fin m))

/-- The vertex of an edge-end, read from the input. -/
def ownerM : Fin m ⊕ Fin m → TimeM (Fin n)
  | Sum.inl e => readF G.fst e
  | Sum.inr e => readF G.snd e

/-- The code of an edge-end in `Fin (m + m)` (`inl e ↦ e`, `inr e ↦ m + e`). -/
def codeM : Fin m ⊕ Fin m → TimeM ℕ
  | Sum.inl e => charge e.val 1
  | Sum.inr e => addN m e.val

theorem ownerM_val (s : Fin m ⊕ Fin m) : (ownerM G s).val = G.endOwner s := by
  cases s <;> rfl

theorem codeM_val (s : Fin m ⊕ Fin m) : (codeM s).val = (QMultigraph.endCode s : ℕ) := by
  rcases s with e | e
  · simp [codeM, QMultigraph.endCode]
  · simp [codeM, QMultigraph.endCode, addN]
    omega

/-- The test "`s'` is an earlier edge-end at the vertex `u`" (`cs` the code of the reference). -/
def earlierM (u : Fin n) (cs : ℕ) (s' : Fin m ⊕ Fin m) : TimeM Bool := do
  let u' ← ownerM G s'
  let e ← eqN u'.val u.val
  if e then do
    let c' ← codeM s'
    ltN c' cs
  else charge false 1

/-- **The slot of an edge-end** (`QMultigraph.endSlot`): the number of earlier edge-ends at the
same vertex, by a scan over all edge-ends. -/
def endSlotM (s : Fin m ⊕ Fin m) : TimeM ℕ := do
  let u ← ownerM G s
  let cs ← codeM s
  countL (earlierM G u cs) (endsList m)

theorem earlierM_val (s s' : Fin m ⊕ Fin m) :
    (earlierM G (G.endOwner s) (QMultigraph.endCode s : ℕ) s').val =
      decide (G.endOwner s' = G.endOwner s ∧ QMultigraph.endCode s' < QMultigraph.endCode s) := by
  simp only [earlierM, val_bind, ownerM_val]
  split_ifs with he
  · simp only [eqN_val, decide_eq_true_eq] at he
    have h : G.endOwner s' = G.endOwner s := Fin.ext he
    simp only [val_bind, codeM_val, ltN_val, h, true_and]
    exact decide_eq_decide.2 Fin.lt_def.symm
  · simp only [eqN_val, decide_eq_true_eq] at he
    have h : G.endOwner s' ≠ G.endOwner s := fun h => he (congrArg Fin.val h)
    simp [h]

theorem endSlotM_val (s : Fin m ⊕ Fin m) : (endSlotM G s).val = G.endSlot s := by
  simp only [endSlotM, val_bind, ownerM_val, codeM_val, countL_val, earlierM_val]
  exact length_filter_eq_card (nodup_endsList m) mem_endsList _

/-- **The input check** `3 ≤ Δ ∧ G.Fits Δ` (maximum degree at most `Δ`), by `2m` slot scans. -/
def validM (Δ : ℕ) : TimeM Bool := do
  let b₁ ← leN 3 Δ
  let b₂ ← allL (fun s => do
      let v ← endSlotM G s
      ltN v Δ) (endsList m)
  pure (b₁ && b₂)

theorem validM_val (Δ : ℕ) : (validM G Δ).val = decide (3 ≤ Δ ∧ G.Fits Δ) := by
  simp only [validM, val_bind, leN_val, allL_val, endSlotM_val, ltN_val, val_pure]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s => by simpa using h2 s (mem_endsList s)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s _ => by simpa using h2 s⟩

/-! ## Ports -/

/-- The slot port of an edge-end (computed value, bound from `ok`). -/
def slotM {Δ : ℕ} (ok : G.Fits Δ) (s : Fin m ⊕ Fin m) : TimeM (Fin Δ) := do
  let v ← certify (endSlotM G s) (P := fun v => v = G.endSlot s) (endSlotM_val G s)
  charge ⟨v.1, by rw [v.2]; exact ok s⟩ 1

theorem slotM_val {Δ : ℕ} (ok : G.Fits Δ) (s : Fin m ⊕ Fin m) :
    (slotM G ok s).val = G.slotPort ok s := by
  apply Fin.ext
  simp only [slotM, val_bind, val_charge, val_certify]
  exact endSlotM_val G s

/-- `Equiv.swap i z j`, by two comparisons. -/
def swapM (i z j : Fin Δ) : TimeM (Fin Δ) := do
  let e₁ ← eqN j.val i.val
  if e₁ then charge z 1 else do
    let e₂ ← eqN j.val z.val
    if e₂ then charge i 1 else charge j 1

theorem swapM_val (i z j : Fin Δ) : (swapM i z j).val = Equiv.swap i z j := by
  rw [Equiv.swap_apply_def]
  simp only [swapM, val_bind, eqN_val, val_ite, val_charge, decide_eq_true_eq, Fin.val_inj]

/-- The front swap of `RatioFront.lean` (port `i` and port `0` exchanged at `u`). -/
def frontSwapM (u : Fin n) (i : Fin Δ) (p : Fin n × Fin Δ) : TimeM (Fin n × Fin Δ) := do
  let e ← eqN p.1.val u.val
  if e then do
    let j ← swapM i ⟨0, i.pos⟩ p.2
    pure (p.1, j)
  else charge p 1

theorem frontSwapM_val (u : Fin n) (i : Fin Δ) (p : Fin n × Fin Δ) :
    (frontSwapM u i p).val = frontSwap u i p := by
  simp only [frontSwapM, frontSwap, val_bind, eqN_val, val_ite, val_charge, val_pure,
    decide_eq_true_eq, Fin.val_inj, swapM_val]

variable {G}

/-- The front-swapped port of the first end of `e` (insertion `k`). -/
def pfM (ok : G.Fits Δ) (k e : Fin m) : TimeM (Fin Δ) := do
  let u ← readF G.fst k
  let i ← slotM G ok (Sum.inl k)
  let v ← readF G.fst e
  let j ← slotM G ok (Sum.inl e)
  let q ← frontSwapM u i (v, j)
  pure q.2

/-- The front-swapped port of the second end of `e` (insertion `k`). -/
def psM (ok : G.Fits Δ) (k e : Fin m) : TimeM (Fin Δ) := do
  let u ← readF G.fst k
  let i ← slotM G ok (Sum.inl k)
  let v ← readF G.snd e
  let j ← slotM G ok (Sum.inr e)
  let q ← frontSwapM u i (v, j)
  pure q.2

theorem pfM_val (ok : G.Fits Δ) (k e : Fin m) :
    (pfM ok k e).val = frontPf G.fst (G.slotPf ok) k e := by
  simp only [pfM, val_bind, slotM_val, frontSwapM_val, val_pure, readF, val_charge]
  rfl

theorem psM_val (ok : G.Fits Δ) (k e : Fin m) :
    (psM ok k e).val = frontPs G.fst G.snd (G.slotPf ok) (G.slotPs ok) k e := by
  simp only [psM, val_bind, slotM_val, frontSwapM_val, val_pure, readF, val_charge]
  rfl

/-! ## Heads, tails, weights -/

/-- The head of a dart of the expansion (insertion `k`). -/
def headM (ok : G.Fits Δ) (k : Fin m) : XDart (Fin n) (Fin m) Δ → TimeM (Fin n × Fin Δ)
  | (Sum.inl p, true) => do
    let _ ← addN (p.2 : ℕ) 1
    pure (portHi p)
  | (Sum.inl p, false) => charge (portLo p) 1
  | (Sum.inr e, true) => do
    let v ← readF G.snd e
    let j ← psM ok k e
    pure (v, j)
  | (Sum.inr e, false) => do
    let v ← readF G.fst e
    let j ← pfM ok k e
    pure (v, j)

/-- The tail of a dart of the expansion (insertion `k`). -/
def tailM (ok : G.Fits Δ) (k : Fin m) : XDart (Fin n) (Fin m) Δ → TimeM (Fin n × Fin Δ)
  | (Sum.inl p, true) => charge (portLo p) 1
  | (Sum.inl p, false) => do
    let _ ← addN (p.2 : ℕ) 1
    pure (portHi p)
  | (Sum.inr e, true) => do
    let v ← readF G.fst e
    let j ← pfM ok k e
    pure (v, j)
  | (Sum.inr e, false) => do
    let v ← readF G.snd e
    let j ← psM ok k e
    pure (v, j)

theorem headM_val (ok : G.Fits Δ) (k : Fin m) (a : XDart (Fin n) (Fin m) Δ) :
    (headM ok k a).val = (rawNet G ok k).head a := by
  obtain ⟨p | e, _ | _⟩ := a
  · rfl
  · rfl
  · simp only [headM, val_bind, val_pure, pfM_val]; rfl
  · simp only [headM, val_bind, val_pure, psM_val]; rfl

theorem tailM_val (ok : G.Fits Δ) (k : Fin m) (a : XDart (Fin n) (Fin m) Δ) :
    (tailM ok k a).val = (rawNet G ok k).tail a := by
  obtain ⟨p | e, _ | _⟩ := a
  · rfl
  · rfl
  · simp only [tailM, val_bind, val_pure, psM_val]; rfl
  · simp only [tailM, val_bind, val_pure, pfM_val]; rfl

/-- Vertex equality. -/
def eqVM (u v : Fin n × Fin Δ) : TimeM Bool := do
  let e₁ ← eqN u.1.val v.1.val
  let e₂ ← eqN u.2.val v.2.val
  pure (e₁ && e₂)

theorem eqVM_val (u v : Fin n × Fin Δ) : (eqVM u v).val = decide (u = v) := by
  simp only [eqVM, val_bind, eqN_val, val_pure, Fin.val_inj, Prod.ext_iff]
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;> simp [h1, h2]

/-- Dart equality. -/
def eqDM : XDart (Fin n) (Fin m) Δ → XDart (Fin n) (Fin m) Δ → TimeM Bool
  | (Sum.inl p, σ), (Sum.inl q, τ) => do
    let e₁ ← eqN p.1.val q.1.val
    let e₂ ← eqN p.2.val q.2.val
    pure (e₁ && e₂ && (σ == τ))
  | (Sum.inr e, σ), (Sum.inr f, τ) => do
    let e₁ ← eqN e.val f.val
    pure (e₁ && (σ == τ))
  | (Sum.inl _, _), (Sum.inr _, _) => charge false 1
  | (Sum.inr _, _), (Sum.inl _, _) => charge false 1

theorem eqDM_val (a b : XDart (Fin n) (Fin m) Δ) : (eqDM a b).val = decide (a = b) := by
  obtain ⟨p | e, σ⟩ := a <;> obtain ⟨q | f, τ⟩ := b
  · simp only [eqDM, val_bind, eqN_val, val_pure, Fin.val_inj]
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> by_cases h3 : σ = τ <;> simp [h1, h2, h3]
  · simp [eqDM]
  · simp [eqDM]
  · simp only [eqDM, val_bind, eqN_val, val_pure, Fin.val_inj]
    by_cases h1 : e = f <;> by_cases h3 : σ = τ <;> simp [h1, h3]

/-- `d = Δ − 1` as a rational. -/
def dQM (Δ : ℕ) : TimeM ℚ := do
  let d ← subN Δ 1
  castQ d

theorem dQM_val (Δ : ℕ) : (dQM Δ).val = ((Δ - 1 : ℕ) : ℚ) := rfl

/-- The numerator `hNum` of `h`. -/
def hNumM : XDart (Fin n) (Fin m) Δ → TimeM ℕ
  | (Sum.inl p, true) => do
    let d ← subN Δ 1
    subN d p.2.val
  | (Sum.inl p, false) => addN p.2.val 1
  | (Sum.inr _, _) => subN Δ 1

theorem hNumM_val (a : XDart (Fin n) (Fin m) Δ) : (hNumM a).val = hNum a := by
  obtain ⟨p | e, _ | _⟩ := a <;> rfl

/-- The weight `w` over `ℚ`. -/
def wQM : XDart (Fin n) (Fin m) Δ → TimeM ℚ
  | (Sum.inl _, _) => charge 1 1
  | (Sum.inr _, _) => do
    let dq ← dQM Δ
    divQ 1 dq

/-- The function `h` over `ℚ`. -/
def hQM : XDart (Fin n) (Fin m) Δ → TimeM ℚ
  | (Sum.inl p, b) => do
    let k ← hNumM ((Sum.inl p, b) : XDart (Fin n) (Fin m) Δ)
    let kq ← castQ k
    let dq ← dQM Δ
    divQ kq dq
  | (Sum.inr _, _) => charge 1 1

theorem wQM_val (a : XDart (Fin n) (Fin m) Δ) : (wQM a).val = wQ a := by
  obtain ⟨p | e, _ | _⟩ := a <;> rfl

theorem hQM_val (a : XDart (Fin n) (Fin m) Δ) : (hQM a).val = hQ a := by
  obtain ⟨p | e, b⟩ := a
  · simp only [hQM, val_bind, hNumM_val, divQ_val, dQM_val]; rfl
  · rfl

/-- **The turn weight** `Q_ab = [tail b = head a, b ≠ rev a] · w_b h_b / h_a` (insertion `k`). -/
def QM (ok : G.Fits Δ) (k : Fin m) (a b : XDart (Fin n) (Fin m) Δ) : TimeM ℚ := do
  let tb ← tailM ok k b
  let ha ← headM ok k a
  let e₁ ← eqVM tb ha
  let ra ← charge (rev a) 1
  let e₂ ← eqDM b ra
  if e₁ && !e₂ then do
    let wb ← wQM b
    let hb ← hQM b
    let hA ← hQM a
    let x ← mulQ wb hb
    divQ x hA
  else pure 0

theorem QM_val (ok : G.Fits Δ) (k : Fin m) (a b : XDart (Fin n) (Fin m) Δ) :
    (QM ok k a b).val = (rawNet G ok k).Q a b := by
  simp only [QM, val_bind, tailM_val, headM_val, eqVM_val, val_charge, eqDM_val, val_ite,
    wQM_val, hQM_val, mulQ_val, divQ_val, val_pure]
  change _ = if xTail G.fst G.snd _ _ b = xHead G.fst G.snd _ _ a ∧ b ≠ rev a then
    wQ b * hQ b / hQ a else 0
  by_cases hc : (rawNet G ok k).tail b = (rawNet G ok k).head a ∧ b ≠ rev a
  · have hb : (decide ((rawNet G ok k).tail b = (rawNet G ok k).head a) &&
        !decide (b = rev a)) = true := by simp [hc.1, hc.2]
    rw [if_pos hb]
    exact (if_pos hc).symm
  · have hb : ¬ (decide ((rawNet G ok k).tail b = (rawNet G ok k).head a) &&
        !decide (b = rev a)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact hc
    rw [if_neg hb]
    exact (if_neg hc).symm

/-- The parameter of an edge of the expansion in the graph after the insertions `0, …, k`. -/
def tQM (k : Fin m) : (Fin n × Fin (Δ - 1)) ⊕ Fin m → TimeM ℚ
  | Sum.inl _ => charge 1 1
  | Sum.inr e => do
    let lt ← ltN e.val (k.val + 1)
    if lt then readF G.t e else charge 0 1

/-- **The dart factor** `r_f = t_f / w_f` of the network of insertion `k`. -/
def rM (k : Fin m) (f : XDart (Fin n) (Fin m) Δ) : TimeM ℚ := do
  let tv ← tQM (G := G) (Δ := Δ) k f.1
  let w ← wQM f
  divQ tv w

theorem tQM_val (k : Fin m) (s : (Fin n × Fin (Δ - 1)) ⊕ Fin m) :
    (tQM (G := G) k s).val = tQ (Δ := Δ) (G.prefixQ (k + 1)) s := by
  rcases s with p | e
  · rfl
  · simp only [tQM, val_bind, ltN_val, val_ite, readF, val_charge, tQ, Sum.elim_inr,
      QMultigraph.prefixQ, decide_eq_true_eq]

theorem rM_val (ok : G.Fits Δ) (k : Fin m) (f : XDart (Fin n) (Fin m) Δ) :
    (rM (G := G) k f).val = (rawNet G ok k).r f := by
  simp only [rM, val_bind, tQM_val, wQM_val, divQ_val]
  rfl

/-- **The oracle of the network of insertion `k`.** -/
def rawOps (ok : G.Fits Δ) (k : Fin m) : NetOps (Fin n × Fin Δ) (XDart (Fin n) (Fin m) Δ) where
  head := headM ok k
  Q := QM ok k
  r := rM (G := G) k
  eqV := eqVM
  eqD := eqDM

/-- **The oracle computes the network** `rawNet G ok k`. -/
theorem rawOps_computes (ok : G.Fits Δ) (k : Fin m) : (rawOps ok k).Computes (rawNet G ok k) :=
  ⟨headM_val ok k, QM_val ok k, rM_val ok k, eqVM_val, eqDM_val⟩

/-! ## Time of the oracle -/

section Time

/-- The word bound of the oracle: every natural number it compares is at most `2W`. -/
def wordW (n m Δ : ℕ) : ℕ := n + m + Δ + 2

/-- **The price of one oracle call** (`T` bounds the bit sizes of the input parameters). -/
def netCost (W T : ℕ) : ℕ := 400 * W ^ 2 + (T + W + 4) ^ 2

theorem sizeN_le_of {x W : ℕ} (h : x ≤ W) : sizeN x ≤ W := (size_le_self x).trans h

theorem two_le_wordW (n m Δ : ℕ) : 2 ≤ wordW n m Δ := by unfold wordW; omega

variable (G)

theorem ownerM_time (s : Fin m ⊕ Fin m) : (ownerM G s).time ≤ m := by
  rcases s with e | e <;> simp [ownerM, readF]

theorem codeM_time (s : Fin m ⊕ Fin m) : (codeM s).time ≤ 2 * m + 1 := by
  rcases s with e | e
  · simp [codeM]
  · simp only [codeM, addN, time_charge]
    have := sizeN_le_of (le_refl m)
    have := sizeN_le_of (W := m) e.isLt.le
    omega

theorem codeM_val_lt (s : Fin m ⊕ Fin m) : (codeM s).val < 2 * m := by
  rw [codeM_val]; have := (QMultigraph.endCode s).isLt; omega

theorem earlierM_time (u : Fin n) {cs : ℕ} (hcs : cs ≤ 2 * m) (s' : Fin m ⊕ Fin m) :
    (earlierM G u cs s').time ≤ 7 * wordW n m Δ + 3 := by
  have h1 := ownerM_time G s'
  have h2 := codeM_time s'
  have h3 : sizeN (ownerM G s').val.val ≤ n := sizeN_le_of (Fin.isLt _).le
  have h4 : sizeN u.val ≤ n := sizeN_le_of u.isLt.le
  have h5 : sizeN (codeM s').val ≤ 2 * m := sizeN_le_of (codeM_val_lt s').le
  have h6 : sizeN cs ≤ 2 * m := sizeN_le_of hcs
  simp only [earlierM, time_bind, eqN_time, time_ite, ltN_time, time_charge]
  unfold wordW
  split_ifs <;> omega

theorem endSlotM_time (s : Fin m ⊕ Fin m) :
    (endSlotM G s).time ≤ 30 * wordW n m Δ ^ 2 := by
  have hW := two_le_wordW n m Δ
  have h1 := ownerM_time G s
  have h2 := codeM_time s
  have h3 := countL_time_le (earlierM G (ownerM G s).val (codeM s).val) (endsList m)
    (c := 7 * wordW n m Δ + 3) fun s' _ => earlierM_time G _ (codeM_val_lt s).le s'
  rw [length_endsList] at h3
  simp only [endSlotM, time_bind]
  have hm : m + m ≤ 2 * wordW n m Δ := by unfold wordW; omega
  have hmW : m ≤ wordW n m Δ := by unfold wordW; omega
  have h4 : (m + m) * (7 * wordW n m Δ + 3 + (m + m) + 3) ≤
      2 * wordW n m Δ * (9 * wordW n m Δ + 6) := Nat.mul_le_mul hm (by omega)
  nlinarith

theorem slotM_time {Δ : ℕ} (ok : G.Fits Δ) (s : Fin m ⊕ Fin m) :
    (slotM G ok s).time ≤ 30 * wordW n m Δ ^ 2 + 1 := by
  have := endSlotM_time (Δ := Δ) G s
  simp only [slotM, time_bind, time_certify, time_charge]
  omega

theorem swapM_time (i z j : Fin Δ) : (swapM i z j).time ≤ 4 * wordW n m Δ + 3 := by
  have h1 := sizeN_le_of (W := Δ) i.isLt.le
  have h2 := sizeN_le_of (W := Δ) z.isLt.le
  have h3 := sizeN_le_of (W := Δ) j.isLt.le
  simp only [swapM, time_bind, eqN_time, time_ite, time_charge]
  unfold wordW
  split_ifs <;> omega

theorem frontSwapM_time (u : Fin n) (i : Fin Δ) (p : Fin n × Fin Δ) :
    (frontSwapM u i p).time ≤ 6 * wordW n m Δ + 4 := by
  have h1 := sizeN_le_of (W := n) p.1.isLt.le
  have h2 := sizeN_le_of (W := n) u.isLt.le
  have h3 := swapM_time (n := n) (m := m) i ⟨0, i.pos⟩ p.2
  simp only [frontSwapM, time_bind, eqN_time, time_ite, time_charge, time_pure]
  unfold wordW at h3 ⊢
  split_ifs <;> omega

variable {G}

theorem pfM_time (ok : G.Fits Δ) (k e : Fin m) : (pfM ok k e).time ≤ 70 * wordW n m Δ ^ 2 := by
  have hW := two_le_wordW n m Δ
  have h1 := slotM_time G ok (Sum.inl k)
  have h2 := slotM_time G ok (Sum.inl e)
  have h3 := frontSwapM_time (m := m) (G.fst k) (slotM G ok (Sum.inl k)).val
    (G.fst e, (slotM G ok (Sum.inl e)).val)
  have hk : k.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
  have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
  simp only [pfM, time_bind, readF, time_charge, time_pure, val_charge]
  nlinarith

theorem psM_time (ok : G.Fits Δ) (k e : Fin m) : (psM ok k e).time ≤ 70 * wordW n m Δ ^ 2 := by
  have hW := two_le_wordW n m Δ
  have h1 := slotM_time G ok (Sum.inl k)
  have h2 := slotM_time G ok (Sum.inr e)
  have h3 := frontSwapM_time (m := m) (G.fst k) (slotM G ok (Sum.inl k)).val
    (G.snd e, (slotM G ok (Sum.inr e)).val)
  have hk : k.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
  have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
  simp only [psM, time_bind, readF, time_charge, time_pure, val_charge]
  nlinarith

theorem headM_time (ok : G.Fits Δ) (k : Fin m) (a : XDart (Fin n) (Fin m) Δ) :
    (headM ok k a).time ≤ 71 * wordW n m Δ ^ 2 := by
  have hW := two_le_wordW n m Δ
  obtain ⟨p | e, _ | _⟩ := a
  · simp only [headM, time_charge]; nlinarith
  · have h := sizeN_le_of (W := Δ) (show (p.2 : ℕ) ≤ Δ by have := p.2.isLt; omega)
    simp only [headM, time_bind, addN, time_charge, time_pure]
    have : Δ ≤ wordW n m Δ := by unfold wordW; omega
    have : sizeN 1 = 1 := size_one
    nlinarith
  · have h1 := pfM_time ok k e
    have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
    simp only [headM, time_bind, readF, time_charge, time_pure]
    nlinarith
  · have h1 := psM_time ok k e
    have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
    simp only [headM, time_bind, readF, time_charge, time_pure]
    nlinarith

theorem tailM_time (ok : G.Fits Δ) (k : Fin m) (a : XDart (Fin n) (Fin m) Δ) :
    (tailM ok k a).time ≤ 71 * wordW n m Δ ^ 2 := by
  have hW := two_le_wordW n m Δ
  obtain ⟨p | e, _ | _⟩ := a
  · have h := sizeN_le_of (W := Δ) (show (p.2 : ℕ) ≤ Δ by have := p.2.isLt; omega)
    simp only [tailM, time_bind, addN, time_charge, time_pure]
    have : Δ ≤ wordW n m Δ := by unfold wordW; omega
    have : sizeN 1 = 1 := size_one
    nlinarith
  · simp only [tailM, time_charge]; nlinarith
  · have h1 := psM_time ok k e
    have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
    simp only [tailM, time_bind, readF, time_charge, time_pure]
    nlinarith
  · have h1 := pfM_time ok k e
    have he : e.val + 1 ≤ wordW n m Δ := by unfold wordW; omega
    simp only [tailM, time_bind, readF, time_charge, time_pure]
    nlinarith

theorem eqVM_time (u v : Fin n × Fin Δ) : (eqVM u v).time ≤ 4 * wordW n m Δ + 2 := by
  have h1 := sizeN_le_of (W := n) u.1.isLt.le
  have h2 := sizeN_le_of (W := n) v.1.isLt.le
  have h3 := sizeN_le_of (W := Δ) u.2.isLt.le
  have h4 := sizeN_le_of (W := Δ) v.2.isLt.le
  simp only [eqVM, time_bind, eqN_time, time_pure]
  unfold wordW
  omega

theorem eqDM_time (a b : XDart (Fin n) (Fin m) Δ) : (eqDM a b).time ≤ 4 * wordW n m Δ + 2 := by
  obtain ⟨p | e, σ⟩ := a <;> obtain ⟨q | f, τ⟩ := b
  · have h1 := sizeN_le_of (W := n) p.1.isLt.le
    have h2 := sizeN_le_of (W := n) q.1.isLt.le
    have h3 := sizeN_le_of (W := Δ) (show (p.2 : ℕ) ≤ Δ by have := p.2.isLt; omega)
    have h4 := sizeN_le_of (W := Δ) (show (q.2 : ℕ) ≤ Δ by have := q.2.isLt; omega)
    simp only [eqDM, time_bind, eqN_time, time_pure]
    unfold wordW
    omega
  · simp only [eqDM, time_charge]; unfold wordW; omega
  · simp only [eqDM, time_charge]; unfold wordW; omega
  · have h1 := sizeN_le_of (W := m) e.isLt.le
    have h2 := sizeN_le_of (W := m) f.isLt.le
    simp only [eqDM, time_bind, eqN_time, time_pure]
    unfold wordW
    omega

theorem dQM_time (Δ : ℕ) : (dQM Δ).time ≤ 2 * Δ + 3 := by
  have h1 := sizeN_le_of (le_refl Δ)
  have h2 := sizeN_le_of (show Δ - 1 ≤ Δ by omega)
  simp only [dQM, time_bind, subN, castQ, time_charge, val_charge, sizeN, size_one]
  unfold sizeN at h1 h2
  omega

theorem sizeQ_dQ (Δ : ℕ) : sizeQ ((Δ - 1 : ℕ) : ℚ) ≤ Δ + 1 := by
  rw [sizeQ_natCast]; have := size_le_self (Δ - 1); omega

theorem hNumM_time (a : XDart (Fin n) (Fin m) Δ) : (hNumM a).time ≤ 3 * Δ + 3 := by
  have h1 := sizeN_le_of (le_refl Δ)
  have h2 := sizeN_le_of (show Δ - 1 ≤ Δ by omega)
  obtain ⟨p | e, _ | _⟩ := a
  · have h3 := sizeN_le_of (W := Δ) (show (p.2 : ℕ) ≤ Δ by have := p.2.isLt; omega)
    simp only [hNumM, addN, time_charge, sizeN, size_one]
    unfold sizeN at h3; omega
  · have h3 := sizeN_le_of (W := Δ) (show (p.2 : ℕ) ≤ Δ by have := p.2.isLt; omega)
    simp only [hNumM, time_bind, subN, time_charge, val_charge, sizeN, size_one]
    unfold sizeN at h1 h2 h3; omega
  · simp only [hNumM, subN, time_charge, sizeN, size_one]
    unfold sizeN at h1; omega
  · simp only [hNumM, subN, time_charge, sizeN, size_one]
    unfold sizeN at h1; omega

theorem hNum_le (a : XDart (Fin n) (Fin m) Δ) : hNum a ≤ Δ := by
  obtain ⟨p | e, _ | _⟩ := a <;> simp [hNum] <;> omega

theorem sizeQ_wQ (a : XDart (Fin n) (Fin m) Δ) : sizeQ (wQ a) ≤ Δ + 1 := by
  obtain ⟨p | e, b⟩ := a
  · have := p.2.isLt
    show sizeQ 1 ≤ Δ + 1
    rw [sizeQ_one]; omega
  · simp only [wQ, one_div]
    exact (sizeQ_inv_le _).trans (sizeQ_dQ Δ)

theorem sizeQ_hQ (a : XDart (Fin n) (Fin m) Δ) : sizeQ (hQ a) ≤ 2 * Δ + 2 := by
  obtain ⟨p | e, b⟩ := a
  · simp only [hQ]
    refine (sizeQ_div_le _ _).trans ?_
    have h1 := sizeQ_dQ Δ
    have h2 : sizeQ ((hNum ((Sum.inl p, b) : XDart (Fin n) (Fin m) Δ) : ℕ) : ℚ) ≤ Δ + 1 := by
      rw [sizeQ_natCast]; have := (size_le_self _).trans (hNum_le ((Sum.inl p, b) :
        XDart (Fin n) (Fin m) Δ)); omega
    omega
  · simp only [hQ, sizeQ_one]; omega

theorem wQM_time (a : XDart (Fin n) (Fin m) Δ) : (wQM a).time ≤ 2 * Δ + 3 + (Δ + 4) ^ 2 := by
  obtain ⟨p | e, b⟩ := a
  · simp [wQM]; omega
  · have h1 := dQM_time Δ
    have h2 := sizeQ_dQ Δ
    simp only [wQM, time_bind, divQ_time, dQM_val, sizeQ_one]
    have := Nat.pow_le_pow_left (show 2 + sizeQ ((Δ - 1 : ℕ) : ℚ) + 1 ≤ Δ + 4 by omega) 2
    omega

theorem hQM_time (a : XDart (Fin n) (Fin m) Δ) : (hQM a).time ≤ 6 * Δ + 7 + (2 * Δ + 3) ^ 2 := by
  obtain ⟨p | e, b⟩ := a
  · have h1 := dQM_time Δ
    have h2 := sizeQ_dQ Δ
    have h3 := hNumM_time ((Sum.inl p, b) : XDart (Fin n) (Fin m) Δ)
    have h4 : sizeN (hNumM ((Sum.inl p, b) : XDart (Fin n) (Fin m) Δ)).val ≤ Δ := by
      rw [hNumM_val]; exact sizeN_le_of (hNum_le _)
    have h5 : sizeQ (((hNumM ((Sum.inl p, b) : XDart (Fin n) (Fin m) Δ)).val : ℕ) : ℚ) ≤ Δ + 1 := by
      rw [sizeQ_natCast]; unfold sizeN at h4; omega
    simp only [hQM, time_bind, castQ, time_charge, divQ_time, dQM_val, val_charge]
    have := Nat.pow_le_pow_left (show sizeQ (((hNumM ((Sum.inl p, b) :
      XDart (Fin n) (Fin m) Δ)).val : ℕ) : ℚ) + sizeQ ((Δ - 1 : ℕ) : ℚ) + 1 ≤ 2 * Δ + 3 by omega) 2
    omega
  · simp [hQM]; omega

theorem QM_time (ok : G.Fits Δ) (k : Fin m) (a b : XDart (Fin n) (Fin m) Δ) :
    (QM ok k a b).time ≤ 300 * wordW n m Δ ^ 2 := by
  obtain ⟨W, hWd⟩ : ∃ W, W = wordW n m Δ := ⟨_, rfl⟩
  have hW : 2 ≤ W := hWd ▸ two_le_wordW n m Δ
  have hΔ : Δ ≤ W := by rw [hWd]; unfold wordW; omega
  have h1 := tailM_time ok k b
  have h2 := headM_time ok k a
  have h3 := eqVM_time (m := m) (tailM ok k b).val (headM ok k a).val
  have h4 := eqDM_time b (rev a)
  rw [← hWd] at h1 h2 h3 h4
  have h5 := wQM_time b
  have h6 := hQM_time b
  have h7 := hQM_time a
  have s1 : sizeQ (wQM b).val ≤ Δ + 1 := by rw [wQM_val]; exact sizeQ_wQ b
  have s2 : sizeQ (hQM b).val ≤ 2 * Δ + 2 := by rw [hQM_val]; exact sizeQ_hQ b
  have s3 : sizeQ (hQM a).val ≤ 2 * Δ + 2 := by rw [hQM_val]; exact sizeQ_hQ a
  have s4 : sizeQ ((wQM b).val * (hQM b).val) ≤ 3 * Δ + 3 :=
    (sizeQ_mul_le _ _).trans (by omega)
  have m1 := Nat.pow_le_pow_left (show sizeQ (wQM b).val + sizeQ (hQM b).val + 1 ≤ 3 * W + 4 by
    omega) 2
  have m2 := Nat.pow_le_pow_left (show sizeQ ((wQM b).val * (hQM b).val) + sizeQ (hQM a).val + 1 ≤
    5 * W + 6 by omega) 2
  have k1 : (Δ + 4) ^ 2 ≤ (W + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have k2 : (2 * Δ + 3) ^ 2 ≤ (2 * W + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e1 : (W + 4) ^ 2 = W ^ 2 + 8 * W + 16 := by ring
  have e2 : (2 * W + 3) ^ 2 = 4 * W ^ 2 + 12 * W + 9 := by ring
  have e3 : (3 * W + 4) ^ 2 = 9 * W ^ 2 + 24 * W + 16 := by ring
  have e4 : (5 * W + 6) ^ 2 = 25 * W ^ 2 + 60 * W + 36 := by ring
  have hX : 2 * W ≤ W ^ 2 := by nlinarith
  rw [← hWd]
  simp only [QM, time_bind, time_charge, val_charge, time_ite, mulQ_time, divQ_time, mulQ_val, time_pure]
  split_ifs <;> omega

theorem tQM_time (k : Fin m) (s : (Fin n × Fin (Δ - 1)) ⊕ Fin m) :
    (tQM (G := G) k s).time ≤ 3 * wordW n m Δ + 1 := by
  rcases s with p | e
  · simp [tQM]
  · have h1 := sizeN_le_of (W := m) e.isLt.le
    have h2 := sizeN_le_of (W := m) (show k.val + 1 ≤ m from k.isLt)
    simp only [tQM, time_bind, ltN_time, time_ite, readF, time_charge]
    unfold wordW
    split_ifs <;> omega

theorem rM_time {T : ℕ} (hT : ∀ e, sizeQ (G.t e) ≤ T) (k : Fin m) (f : XDart (Fin n) (Fin m) Δ) :
    (rM (G := G) k f).time ≤ 30 * wordW n m Δ ^ 2 + (T + wordW n m Δ + 4) ^ 2 := by
  have hW := two_le_wordW n m Δ
  have hΔ : Δ ≤ wordW n m Δ := by unfold wordW; omega
  have h1 := tQM_time (G := G) k f.1
  have h2 := wQM_time f
  have s1 : sizeQ (tQM (G := G) (Δ := Δ) k f.1).val ≤ T + 2 := by
    rw [tQM_val]
    obtain ⟨p | e, b⟩ := f
    · simp [tQ]
    · simp only [tQ, Sum.elim_inr, QMultigraph.prefixQ]
      split_ifs
      · have := hT e; omega
      · simp
  have s2 : sizeQ (wQM f).val ≤ Δ + 1 := by rw [wQM_val]; exact sizeQ_wQ f
  have m1 := Nat.pow_le_pow_left (show sizeQ (tQM (G := G) (Δ := Δ) k f.1).val + sizeQ (wQM f).val
    + 1 ≤ T + wordW n m Δ + 4 by omega) 2
  have k1 : (Δ + 4) ^ 2 ≤ (wordW n m Δ + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  simp only [rM, time_bind, divQ_time]
  nlinarith

/-- **Every oracle call costs at most `netCost W T`.** -/
theorem rawOps_timeLe (ok : G.Fits Δ) (k : Fin m) {T : ℕ} (hT : ∀ e, sizeQ (G.t e) ≤ T) :
    (rawOps ok k).TimeLe (netCost (wordW n m Δ) T) := by
  have hW := two_le_wordW n m Δ
  have hsq : (0 : ℕ) ≤ (T + wordW n m Δ + 4) ^ 2 := Nat.zero_le _
  unfold netCost
  refine ⟨fun a => ?_, fun a b => ?_, fun f => ?_, fun u v => ?_, fun a b => ?_⟩
  · have := headM_time ok k a
    change (headM ok k a).time ≤ _
    nlinarith
  · have := QM_time ok k a b
    change (QM ok k a b).time ≤ _
    nlinarith
  · have := rM_time hT k f
    change (rM k f).time ≤ _
    nlinarith
  · have := eqVM_time (m := m) u v
    change (eqVM u v).time ≤ _
    nlinarith
  · have := eqDM_time a b
    change (eqDM a b).time ≤ _
    nlinarith

variable (G) in
/-- **Time of the input check.** -/
theorem validM_time_le (Δ : ℕ) :
    (validM G Δ).time ≤ 2 * wordW n m Δ * (30 * wordW n m Δ ^ 2 + 3 * wordW n m Δ + 2) +
      4 * wordW n m Δ + 4 := by
  have hW := two_le_wordW n m Δ
  have hΔ : Δ ≤ wordW n m Δ := by unfold wordW; omega
  have hm : m + m ≤ 2 * wordW n m Δ := by unfold wordW; omega
  have hall := allL_time (fun s => do
      let v ← endSlotM G s
      ltN v Δ) (endsList m)
  have hbody : ∀ s ∈ endsList m, ((do
      let v ← endSlotM G s
      ltN v Δ : TimeM Bool)).time ≤ 30 * wordW n m Δ ^ 2 + 3 * wordW n m Δ + 1 := by
    intro s _
    have h1 := endSlotM_time (Δ := Δ) G s
    have h2 : sizeN (endSlotM G s).val ≤ 2 * wordW n m Δ := by
      refine sizeN_le_of ?_
      rw [endSlotM_val]
      refine (card_filter_le _ _).trans ?_
      simp only [card_univ, Fintype.card_sum, Fintype.card_fin]
      exact hm
    have h3 := sizeN_le_of hΔ
    simp only [time_bind, ltN_time]
    omega
  have hsum := sum_map_le_mul (endsList m) _ _ hbody
  rw [length_endsList] at hsum hall
  have h3 := sizeN_le_of (show 3 ≤ wordW n m Δ + 1 by omega)
  have h4 := sizeN_le_of hΔ
  simp only [validM, time_bind, leN_time, time_pure]
  have := Nat.mul_le_mul_right (30 * wordW n m Δ ^ 2 + 3 * wordW n m Δ + 1) hm
  nlinarith

end Time

end IsingNet

end CriticalCounting.Walks.Cost
