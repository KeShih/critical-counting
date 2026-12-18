import CriticalCounting.Walks.HardCore.AlgTrial
import CriticalCounting.Walks.HardCore.Brute

/-!
# Walks/HardCore/AlgMain: the hard-core algorithm and its unconditional correctness

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1 and §3.3:

> We use an accuracy of the form `2^{-k}`, rounding down within a factor two if necessary.
>
> **Theorem 1 part 2.** For `0 < ε < 1`, the following deterministic algorithms return `Ẑ` with
> `|Ẑ/Z − 1| ≤ ε`. … 2. For `λ = d^d/(d−1)^{d+1}`, the time for `Z_HC` is
> `exp(O_Δ((1+log((n+2)/ε))^{C_Δ}))`.
>
> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`.

## The algorithm (computable over `ℚ`)

* `accQ ε = 2^{-gridExp ε}`: the accuracy rounded down to a power of two (`accQ_le`:
  `accQ ε ≤ ε`; `gridExp ε = clog₂⌈1/ε⌉` is HC-check's dyadic grid exponent).
* `ordCap d n ε = n + 2 + gridExp θ` (`θ = accQ ε/(16Δ(n+2)²)`, so `2^{-gridExp θ} ≤ θ`): the
  cap on the orders; `ordList L = [1, 2, 4, …, 2^{⌊log₂ L⌋}]` (all powers of two `≤ L`),
  `trialList L`: for each `l` of `ordList L`, the trials `(l, h)` with `h = l, l − 1, …, 1` (the
  order of the Python reference `hard_core_qp`).
* `trialAt P vl ε (l, h)`: the trial of `AlgTrial.lean` with the parameters `mkPar d n (accQ ε) h l`
  and the deletion order `vl`.
* `hcAlgP P vl ε`: the first accepted trial in `trialList`, or — if none is accepted — the exact
  partition function `bruteHC` (**fallback**, see Deviations).
* `hcAlg G Δ ε` for a graph on `Fin n`: `d = Δ − 1`; port numbering `portNum` from the increasing
  neighbour order, deletion order `0, …, n − 1`; if `Δ < 3` or some degree exceeds `Δ`, the exact
  value is returned (these inputs are outside Theorem 1 part 2).

## Main results

* `hcAlg_correct` (**Theorem 1 part 2, accuracy, unconditional**): for a simple graph on `Fin n` with
  maximum degree `≤ Δ`, `3 ≤ Δ`, rational `0 < ε < 1`:
  `|hcAlg G Δ ε / Z_HC(G, λ_c(Δ−1)) − 1| ≤ ε`.  No Proposition 3.1 hypothesis.
* `hcAlgP_correct`: the same for any injective port numbering and duplicate-free covering
  deletion order; `hcAlg_eq`: on the inputs of Theorem 1 part 2, `hcAlg` is `hcAlgP` on `portNum` and
  `vertList`.
* Structure of the driver (for the cost and completeness lanes): `acceptOrder` is the first
  accepted trial (`List.find?`); `hcAlgP_eq`: the output is the estimate of `acceptOrder` if there
  is one, else `bruteHC`; `acceptOrder_eq_some_iff`: `acceptOrder = some lh` iff
  `trialList = as ++ lh :: bs` with every trial of `as` rejected and `lh` accepted (so the trials
  executed are exactly `as ++ [lh]`); `acceptOrder_eq_none_iff`: no trial accepted (all of
  `trialList` executed, then the fallback); `mem_trialList`: every trial has `1 ≤ h ≤ l ≤ L`.

## Deviations

* **Fallback.** The paper tries `l = 1, 2, 4, …` without bound; termination then rests on
  Proposition 3.1 ("why a small trial succeeds").  Here the orders stop at
  `l ≤ L = n + 2 + gridExp θ`, after which the exact partition function is computed by
  enumerating all `2^n` vertex subsets.  This makes the algorithm total and correct
  unconditionally.  Under Proposition 3.1 a trial with `l = polylog((n+2)/ε)` is accepted; if
  that order exceeds `L ≥ n + 2` then `2^n ≤ 2^l`, so the fallback stays within the
  quasipolynomial bound.  (The term `gridExp θ ≈ log₂(1/θ)` only lets small graphs reach the
  orders `h ≈ log₄(1/θ)` that the ridge penalty `2^{-2h}` of (3.4) needs before a level can
  pass; with the cap `n + 2` alone no trial is ever accepted on very small graphs.)
* The accuracy is rounded down to a power of two (the paper: "rounding down within a factor two
  if necessary"); `accQ ε ≥ ε/2` up to the ceiling in `gridExp` (not needed for correctness).
* Inputs outside Theorem 1 part 2 (`Δ < 3`, or a degree above `Δ`) are answered by the brute-force
  sum `bruteHC G (Δ − 1)` (exponential time).  For a degree above `Δ ≥ 3` this is the exact `Z` at
  `λ_c(Δ − 1)`; for `Δ ≤ 2` it is meaningless (`lamQ 1 = 0` in `ℚ`).  No theorem covers these inputs.
* The fallback: if no trial up to the cap `ordCap = n + 2 + gridExp θ` is accepted, the exact sum is
  returned.  This is not in the paper; it makes termination and accuracy unconditional, so
  `hcAlg_correct` by itself says nothing about efficiency (its substance is `trial_sound`, the
  paper's accuracy upon acceptance).  Without Proposition 3.1 no time bound is proved; the driver may
  run every trial up to the cap before falling back.
* Trials are tried in the order `h = l, l − 1, …, 1` (as in `hard_core.py`), the paper says
  "for each `l` try `1 ≤ h ≤ l`"; this only affects which accepted trial is returned.
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting

/-! ### Accuracy and the list of trials -/

/-- The accuracy rounded down to a power of two: `2^{-gridExp ε}`. -/
def accQ (ε : ℚ) : ℚ := ((2 : ℚ) ^ Arith.gridExp ε)⁻¹

lemma accQ_pos (ε : ℚ) : 0 < accQ ε := by unfold accQ; positivity

lemma accQ_le {ε : ℚ} (hε : 0 < ε) : accQ ε ≤ ε := Arith.inv_two_pow_gridExp_le hε

/-- The cap on the orders: `L = n + 2 + gridExp θ` with `θ = accQ ε/(16Δ(n+2)²)`
(`2^{-gridExp θ} ≤ θ`, so `L ≥ n + 2` and `L ≥ log₂(1/θ)`). -/
def ordCap (d n : ℕ) (ε : ℚ) : ℕ := n + 2 + Arith.gridExp (thetaParQ d n (accQ ε))

lemma le_ordCap (d n : ℕ) (ε : ℚ) : n + 2 ≤ ordCap d n ε := by unfold ordCap; omega

/-- The orders `l = 1, 2, 4, …` up to `L`. -/
def ordList (L : ℕ) : List ℕ := (List.range (Nat.log 2 L + 1)).map (2 ^ ·)

/-- The trials `(l, h)`: for each order `l ≤ L`, `h = l, l − 1, …, 1`. -/
def trialList (L : ℕ) : List (ℕ × ℕ) :=
  (ordList L).flatMap fun l => (List.range l).map fun i => (l, l - i)

lemma mem_trialList {L : ℕ} (hL : 1 ≤ L) {lh : ℕ × ℕ} (h : lh ∈ trialList L) :
    1 ≤ lh.2 ∧ lh.2 ≤ lh.1 ∧ lh.1 ≤ L := by
  simp only [trialList, ordList, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨l, ⟨j, hj, rfl⟩, i, hi, rfl⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  have : 2 ^ j ≤ 2 ^ Nat.log 2 L := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact this.trans (Nat.pow_log_le_self 2 (by omega))

/-! ### The driver -/

section Driver

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (vl : List V)

/-- The trial `(l, h)` with accuracy `ε` (rounded down to a power of two). -/
def trialAt (ε : ℚ) (lh : ℕ × ℕ) : Option ℚ :=
  trialProd P (mkPar d (Fintype.card V) (accQ ε) lh.2 lh.1) vl univ

/-- The first accepted trial, if any. -/
def acceptOrder (ε : ℚ) : Option (ℕ × ℕ) :=
  (trialList (ordCap d (Fintype.card V) ε)).find? fun lh => (trialAt P vl ε lh).isSome

/-- **The algorithm** on a port numbering and a deletion order: the first accepted trial, else the
exact value (brute-force fallback, a deviation from the paper). -/
def hcAlgP (ε : ℚ) : ℚ :=
  match (trialList (ordCap d (Fintype.card V) ε)).findSome? (trialAt P vl ε) with
  | some z => z
  | none => bruteHC G d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma findSome?_eq_find?_bind {α β : Type*} (f : α → Option β) :
    ∀ l : List α, l.findSome? f = (l.find? fun a => (f a).isSome).bind f
  | [] => rfl
  | a :: l => by
    rw [List.findSome?_cons, List.find?_cons]
    rcases h : f a with _ | b
    · simp only [Option.isSome_none]
      exact findSome?_eq_find?_bind f l
    · simp [h]

/-- **The driver's output is the first accepted trial's estimate, or the fallback.** -/
theorem hcAlgP_eq (ε : ℚ) :
    hcAlgP P vl ε = match acceptOrder P vl ε with
      | some lh => (trialAt P vl ε lh).getD 0
      | none => bruteHC G d := by
  unfold hcAlgP acceptOrder
  rw [findSome?_eq_find?_bind]
  rcases h : (trialList (ordCap d (Fintype.card V) ε)).find?
      (fun lh => (trialAt P vl ε lh).isSome) with _ | lh
  · rfl
  · have hs : (trialAt P vl ε lh).isSome := by
      have := List.find?_some h
      simpa using this
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
    simp [hz]

/-- The trials executed before acceptance: `acceptOrder = some lh` iff the trial list is
`as ++ lh :: bs` with every trial of `as` rejected and `lh` accepted. -/
theorem acceptOrder_eq_some_iff (ε : ℚ) (lh : ℕ × ℕ) :
    acceptOrder P vl ε = some lh ↔ (trialAt P vl ε lh).isSome ∧
      ∃ as bs, trialList (ordCap d (Fintype.card V) ε) = as ++ lh :: bs ∧
        ∀ a ∈ as, trialAt P vl ε a = none := by
  unfold acceptOrder
  rw [List.find?_eq_some_iff_append]
  simp

/-- No trial is accepted: all of `trialList` is executed, then the fallback. -/
theorem acceptOrder_eq_none_iff (ε : ℚ) :
    acceptOrder P vl ε = none ↔
      ∀ lh ∈ trialList (ordCap d (Fintype.card V) ε), trialAt P vl ε lh = none := by
  unfold acceptOrder
  rw [List.find?_eq_none]
  simp

/-- **Correctness of the driver** for an injective port numbering and a duplicate-free deletion
order covering all vertices: `|hcAlgP / Z − 1| ≤ ε` for `0 < ε ≤ 1`. -/
theorem hcAlgP_correct (hP : PortInj P) (hd : 2 ≤ d) (hl : vl.Nodup) (hcov : vl.toFinset = univ)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |(hcAlgP P vl ε : ℝ) / hcZ G (lamC d) univ - 1| ≤ ε := by
  unfold hcAlgP
  rcases h : (trialList (ordCap d (Fintype.card V) ε)).findSome? (trialAt P vl ε) with _ | z
  · simp only
    rw [bruteHC_cast]
    have := hcZ_pos (G := G) (lamC_pos hd).le univ
    rw [div_self this.ne', sub_self, abs_zero]
    exact_mod_cast hε0.le
  · simp only
    obtain ⟨lh, hmem, hz⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨-, hhl, -⟩ :=
      mem_trialList (by have := le_ordCap d (Fintype.card V) ε; omega) hmem
    have hacc : (0 : ℚ) < accQ ε := accQ_pos ε
    have hacc1 : accQ ε ≤ 1 := (accQ_le hε0).trans hε1
    have := trial_sound P hP hd vl hl hcov hacc hacc1 hhl hz
    exact this.trans (by exact_mod_cast accQ_le hε0)

end Driver

/-! ### Raw graphs on `Fin n` -/

/-- **The hard-core algorithm** (Theorem 1 part 2): graph `G` on `Fin n`, degree bound `Δ`, accuracy
`ε`.  Returns an approximation of `Z_HC(G)` at `λ_c(Δ − 1)`. -/
def hcAlg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) (ε : ℚ) : ℚ :=
  if h : 2 ≤ Δ - 1 ∧ DegOK G (Δ - 1) then hcAlgP (portNum G (Δ - 1) h.2) (vertList n) ε
  else bruteHC G (Δ - 1)

/-- On the inputs of Theorem 1 part 2 the algorithm is the driver `hcAlgP` on the port numbering of the
increasing neighbour order and the deletion order `0, …, n − 1`. -/
theorem hcAlg_eq {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : 3 ≤ Δ)
    (hdeg : DegOK G (Δ - 1)) (ε : ℚ) :
    hcAlg G Δ ε = hcAlgP (portNum G (Δ - 1) hdeg) (vertList n) ε := by
  unfold hcAlg
  rw [dif_pos ⟨by omega, hdeg⟩]

/-- **Theorem 1, part 2 (hard-core), accuracy — unconditional.**  For a simple graph `G` on `n`
vertices of maximum degree at most `Δ ≥ 3` and rational `0 < ε < 1`, the deterministic algorithm
`hcAlg` returns `Ẑ` with `|Ẑ/Z_HC(G) − 1| ≤ ε`, where `Z_HC` is the hard-core partition function at
the critical activity `λ = d^d/(d−1)^{d+1}`, `d = Δ − 1`. -/
theorem hcAlg_correct {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v, G.degree v ≤ Δ) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |(hcAlg G Δ ε : ℝ) / hcZ G (lamC (Δ - 1)) univ - 1| ≤ ε := by
  have hd : 2 ≤ Δ - 1 := by omega
  have hdeg' : DegOK G (Δ - 1) := degOK_of_degree_le G fun v => by
    have := hdeg v; omega
  unfold hcAlg
  rw [dif_pos ⟨hd, hdeg'⟩]
  have := hcAlgP_correct (portNum G (Δ - 1) hdeg') (vertList n) (portInj_portNum G _ hdeg') hd
    (nodup_vertList n) (toFinset_vertList n) hε0 hε1.le
  simpa using this

end CriticalCounting.Walks.HardCore.Alg
