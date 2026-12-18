import CriticalCounting.Walks.Prop31.Lift.Inst
import CriticalCounting.Walks.Prop31.Join.Exchange

/-!
# Walks Prop 3.1, lane L13: the objects of §9 on the concrete system (blueprint B4 §1, O3–O9)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 746–760):

> Normalize `‖u‖ = 1` and fix an outer prefix `p : x → v`. Let `D_p` be the permanent prior `D`
> together with all its earlier emissions. Let `a_t` be the successive departing pivots of the fresh
> word `χ`, `j_t` its chosen slot and `D_{<t}` its earlier emissions. Compare the angles at `a_t` in
> the presence of `D_p ∪ D_{<t} ∪ U` with and without the additional deletion of `v`. Include all
> candidate children with their prescribed earlier deletions. Even if the two parent rules differ,
> these values exist.
>
> Use (eq:calibration) and denote the maximum of `‖W̃ u‖` at the parent and its candidate children
> by `M_t`. [...] For an indexed quantity write `𝒮 g = Σ_p P(p) ∫ Σ_t g_{p,χ,t} dχ`.

and (§9.2 "Where to stop a run", tex 787–791):

> From `a_t` continue the raw word to sites `y_s` with `y_0 = a_t`. Let `V_s` be the graph with
> `D_p, D_{<t}` and all earlier continuation emissions removed. Stop on a fixed failure common to
> both queries, when `v` has already been erased, or when `G_{V_s,≤R_0}(y_s, v) ≥ τ_0` (eq:source).
> [...] Also stop at the path cutoff of Section 7 for the fresh prefix together with its
> continuation.

Blueprint B4 §1 (O3–O9), B4.2.1, B4.2.8, with the review fixes R-B4b MINOR 1 (every raw walk dies
on arriving outside the current vertex set `S_*`: all residual sets below are subsets of the alive
set `S_p ⊆ S_*` of the outer prefix) and MINOR 2 (priors contain the initial predecessors: this is
`Adm` of `sysOf`).

## Objects (all on the concrete data of `Lift.sysOf`)

* **O3 (outer prefix).** `p : Pref d` in `prefTree P st`; `pEnd P st p = v_p` (its last vertex),
  `pSet P st p = S_p` (alive set after the prefix: `st.S` minus the prefix's own erasures `E_p`).
  `angAt_eq`: the §6 angle is `hcAngle (S_p ∖ E) v_p` (also on dead prefixes, where `S_p = ∅`).
* **O4 (fresh word).** Start dart `σ₀`, word `χ : Word d ℓ`; darts `wDart P σ₀ χ t = β_t`
  (L5's nominal darts `drt`), pivot `a_t = β_t.1` (`wPiv`), slot `j_t = χ t`, earlier emissions
  `emit P σ₀ χ t = D_{<t}` (L5's `erUp`), slot neighbours `slotNb P β i = n_{t,i}`, the erasure
  of a departure through slot `i` = L5's `er P β i = {a_t} ∪ {n_{t,k} : k < i}`.
* **O6/O7 (compared angles at a node).** A node is a residual set `W` (everything alive, i.e.
  the complement of the prior and the vacancies) and an optional site `y`;
  `Y⁰ = angO G d W y`, `Y¹ = angO G d (W.erase v) y` (angle `0` at a missing site, and at a deleted
  site by the definition of `hcAngle`). The word node at departure `t` has residual
  `wRes P st p D Ua σ₀ χ t = S_p ∖ (D ∪ U) ∖ D_{<t}` and site `a_t`; its candidate child `i` has
  residual `W ∖ er P β_t i` (`chRes`) and site `n_{t,i}`.
* **O8 (calibration).** `calH κ₀ b X₁ X₂ = (κ₀/b)(√(1 + b²(X₁² + X₂²)) − 1)`,
  `calW d κ₀ b Y⁰ Y¹ = e^{h(Y⁰ − y_*, Y¹ − y_*)}(Y¹ − Y⁰)`, `dLog Y⁰ Y¹ = ℓ(Y¹) − ℓ(Y⁰)` with
  `ℓ = Join.ell = −2 log cosh`. As functions of the assignment (residual map `Wf`):
  `nodeW`, `nodeD`; lifted and applied to `u`: `liftC`.
* **`M_t`** (`Mnode`): the maximum of `‖W̃ u‖` over the parent and its `d` candidate children.
* **Continuation and stops (B4.2.8).** From a dart `β` (the word dart `β_t`) and an
  `ω`-independent residual `R` (`= S_p ∖ D ∖ D_{<t}`), the raw continuation word `γ` has darts
  `drt P (some β) γ s`, own emissions `C_{<s} = erUp P (some β) γ s`, node residual
  `cRes = R ∖ C_{<s}`. Stops at a node with residual `R'` and site `y`: (a) `stopA` (missing or
  deleted site), (b) `stopB` (`v` erased), (c) `stopC` (source: `G_{R',≤R₀}(y, v) ≥ τ₀`, `shortG`),
  (d) `stopD` (path cutoff: the neighbourhood list costs more than `2S`). `Exc` = (a) ∨ (b) ∨ (c):
  a node is **ordinary** iff `¬ Exc`. `hitTime T Q` = first time `≤ T` at which `Q` holds (or `T`).
* **`𝒮`** (`sumS`): `Σ_{p ∈ prefTree} P(p) Σ_j Σ_χ ρ_j(χ) Σ_{t < ℓ_j} g p j χ t`.

## Deviations

* Residual sets instead of priors: the prior `A` of B4 corresponds to the residual `S_p ∖ A`
  (vertices outside `S_p` — outside `S_*`, the start's predecessor, and `E_p` — are deleted).
* Laws are summed over all words with weight `ρ.p j χ` (zero off the support), as in `Prop61`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### O3: the outer prefix -/

section Prefix

variable (P : PortNumbering G d) (st : HState V d)

/-- The last vertex `v_p` of a prefix (the start vertex on a dead prefix; never used there). -/
def pEnd (p : Pref d) : V := ((P.runF st p.1 p.2).map HState.x).getD st.x

/-- The alive set `S_p` after a prefix (`∅` on a dead prefix). -/
def pSet (p : Pref d) : Finset V := ((P.runF st p.1 p.2).map HState.S).getD ∅

/-- The §6 angle of a prefix is the hard-core angle of `v_p` in `S_p ∖ E`. -/
theorem angAt_eq (p : Pref d) (E : Finset V) :
    angAt P st p E = hcAngle G (lamC d) (pSet P st p \ E) (pEnd P st p) := by
  unfold angAt pSet pEnd
  cases P.runF st p.1 p.2 with
  | none => simp [hcAngle]
  | some s' => simp

lemma child_S_subset {s s' : HState V d} {k : Fin d} (h : P.child s k = some s') :
    s'.S ⊆ s.S := by
  unfold PortNumbering.child at h
  rcases hu : P.slotNbr s k with _ | u
  · rw [hu] at h; simp at h
  · rw [hu] at h
    simp only [Option.bind_some] at h
    split_ifs at h with hmem
    cases h
    exact fun z hz => (mem_erase.1 (mem_sdiff.1 hz).1).2

lemma runF_S_subset : ∀ (t : ℕ) (w : Word d t) {s' : HState V d},
    P.runF st t w = some s' → s'.S ⊆ st.S := by
  intro t
  induction t with
  | zero => intro w s' h; cases h; exact le_rfl
  | succ t ih =>
    intro w s' h
    simp only [PortNumbering.runF] at h
    rcases h1 : P.runF st t (Fin.init w) with _ | s''
    · rw [h1] at h; cases h
    · rw [h1] at h
      exact (child_S_subset P h).trans (ih _ h1)

lemma pSet_subset (p : Pref d) : pSet P st p ⊆ st.S := by
  unfold pSet
  rcases h : P.runF st p.1 p.2 with _ | s'
  · simp
  · simpa using runF_S_subset P st p.1 p.2 h

lemma pEnd_mem_pSet {p : Pref d} (hst : P.Good st) (hp : (P.runF st p.1 p.2).isSome) :
    pEnd P st p ∈ pSet P st p := by
  unfold pEnd pSet
  rcases h : P.runF st p.1 p.2 with _ | s'
  · rw [h] at hp; cases hp
  · simpa using (P.runF_good hst p.1 p.2 h).1

end Prefix

/-! ### O4: the fresh word -/

section Fresh

variable (P : PortNumbering G d)

/-- The dart `β_t` of a word from the start dart `σ₀` (L5's nominal darts). -/
abbrev wDart (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) : Option (Dart V d) :=
  drt P (some σ₀) χ t

/-- The pivot `a_t` (departing vertex at departure `t`). -/
abbrev wPiv (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) : Option V :=
  (wDart P σ₀ χ t).map Prod.fst

/-- The earlier emissions `D_{<t}` of the word. -/
abbrev emit (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) : Finset V :=
  erUp P (some σ₀) χ t

/-- The slot neighbour `n_{β,i}` of a dart through nonreverse slot `i`. -/
def slotNb (β : Dart V d) (i : Fin d) : Option V := P.nbr β.1 (β.2.succAbove i)

/-- The slot neighbour of an optional dart (`none` at the dummy). -/
def slotNbO : Option (Dart V d) → Fin d → Option V
  | none, _ => none
  | some β, i => slotNb P β i

/-- The erasure of a departure from an optional dart through slot `i` (L5's `erO`). -/
abbrev erD (β : Option (Dart V d)) (i : Fin d) : Finset V := erO P β i

end Fresh

/-! ### O6–O8: compared angles, calibration, log-vacancy changes -/

section Node

variable (G) (d)

/-- Angle at an optional site in the residual set `W` (`0` at a missing site). -/
def angO (W : Finset V) : Option V → ℝ
  | none => 0
  | some y => hcAngle G (lamC d) W y

variable {G} {d}

/-- The calibration function `h(X) = (κ₀/b)(√(1 + b²|X|²) − 1)` (eq:calibration). -/
def calH (κ₀ b X₁ X₂ : ℝ) : ℝ := κ₀ / b * (Real.sqrt (1 + b ^ 2 * (X₁ ^ 2 + X₂ ^ 2)) - 1)

variable (d) in
/-- The calibrated difference `W = e^{h(X)} (Y¹ − Y⁰)`, `X = (Y⁰ − y_*, Y¹ − y_*)`. -/
def calW (κ₀ b Y₀ Y₁ : ℝ) : ℝ := Real.exp (calH κ₀ b (Y₀ - yStar d) (Y₁ - yStar d)) * (Y₁ - Y₀)

/-- The log-vacancy change `ℓ(Y¹) − ℓ(Y⁰)`. -/
def dLog (Y₀ Y₁ : ℝ) : ℝ := Join.ell Y₁ - Join.ell Y₀

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}

variable (G) (d)

/-- `W` at a node (residual map `Wf`, site `y`, target `v`) as a function of the assignment. -/
def nodeW (κ₀ b : ℝ) (v : V) (Wf : Lift.Asg Ω → Finset V) (y : Option V) : Lift.Asg Ω → ℂ :=
  fun a => (calW d κ₀ b (angO G d (Wf a) y) (angO G d ((Wf a).erase v) y) : ℂ)

/-- `d = ℓ(Y¹) − ℓ(Y⁰)` at a node, as a function of the assignment. -/
def nodeD (v : V) (Wf : Lift.Asg Ω → Finset V) (y : Option V) : Lift.Asg Ω → ℂ :=
  fun a => (dLog (angO G d (Wf a) y) (angO G d ((Wf a).erase v) y) : ℂ)

/-- The pair of compared angles `(Y⁰, Y¹)` at a node, as functions of the assignment. -/
def nodeY0 (Wf : Lift.Asg Ω → Finset V) (y : Option V) : Lift.Asg Ω → ℂ :=
  fun a => (angO G d (Wf a) y : ℂ)

/-- The angle with `v` deleted. -/
def nodeY1 (v : V) (Wf : Lift.Asg Ω → Finset V) (y : Option V) : Lift.Asg Ω → ℂ :=
  fun a => (angO G d ((Wf a).erase v) y : ℂ)

variable {G} {d}

end Node

/-! ### Residual sets of the word nodes and of the continuation nodes -/

section Resid

variable (P : PortNumbering G d) (st : HState V d)

/-- Residual of the word node at departure `t` for the outer prefix `p`, the prior `D` and the
vacancy set `Ua`: `S_p ∖ (D ∪ U) ∖ D_{<t}`. -/
def wRes (p : Pref d) (D Ua : Finset V) (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) :
    Finset V :=
  (pSet P st p \ (D ∪ Ua)) \ emit P σ₀ χ t

/-- Residual of a candidate child: the parent residual minus the erasure through slot `i`. -/
def chRes (W : Finset V) (β : Option (Dart V d)) (i : Fin d) : Finset V := W \ erD P β i

/-- Residual of the continuation node `s` from the dart `β` and the (word node) residual `R`. -/
def cRes (R : Finset V) (β : Option (Dart V d)) {T : ℕ} (γ : Word d T) (s : ℕ) : Finset V :=
  R \ erUp P β γ s

end Resid

/-! ### Lifted node quantities and `M` -/

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- `f̃ u` for the lift of sign `sg` on `ℋ_s`. -/
abbrev liftC (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (f u : Lift.Asg Ω → ℂ) :
    Lift.Asg Ω → ℂ :=
  lift ρ α s sg f u

/-- The norm `‖w‖` of `ℋ_s`. -/
def nrm (ρ : ∀ j, Ω j → ℝ) (s : ℕ) (w : Lift.Asg Ω → ℂ) : ℝ := Real.sqrt (nrm2 ρ s w)

variable (P : PortNumbering G d)

/-- **`M` at a node** (B4.2.1): the maximum of `‖W̃ u‖` over the parent (residual map `Wf`, site
of the dart `β`) and its `d` candidate children (residual `Wf ∖ er β i`, site `n_{β,i}`). -/
def Mnode (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (κ₀ b : ℝ) (v : V)
    (Wf : Lift.Asg Ω → Finset V) (β : Option (Dart V d)) (u : Lift.Asg Ω → ℂ) : ℝ :=
  max (nrm ρ s (liftC ρ α s sg (nodeW G d κ₀ b v Wf (β.map Prod.fst)) u))
    (univ.fold max 0 fun i : Fin d =>
      nrm ρ s (liftC ρ α s sg (nodeW G d κ₀ b v (fun a => chRes P (Wf a) β i) (slotNbO P β i)) u))

end Lifted

/-! ### Stops of the continuation and ordinary nodes (B4.2.8) -/

section Stops

variable (G) (d)

/-- The short Green function `G_{R,≤R₀}(y, v)` of the graph induced on `R`. -/
def shortG (R : Finset V) (R₀ : ℕ) (y v : V) : ℝ :=
  ∑ j ∈ range (R₀ + 1), HardCore.Walk.greenJ (Geom.onSet G R) d j y v

variable {G} {d}

/-- Stop (a), common fixed failure: the site is missing or deleted (not in the residual). -/
def stopA (R : Finset V) (y : Option V) : Prop := ∀ z, y = some z → z ∉ R

/-- Stop (b): `v` has been erased. -/
def stopB (R : Finset V) (v : V) : Prop := v ∉ R

variable (G) (d) in
/-- Stop (c), the source test (eq:source): `G_{R,≤R₀}(y, v) ≥ τ₀`. -/
def stopC (R : Finset V) (R₀ : ℕ) (τ₀ : ℝ) (y : Option V) (v : V) : Prop :=
  ∃ z, y = some z ∧ τ₀ ≤ shortG G d R R₀ z v

variable (G) (d) in
/-- Stop (d), the path cutoff: the neighbourhood list `A` costs more than `2S` (`b_{S_*}(A) > 2S`). -/
def stopD (Sst : Finset V) (S : ℝ) (A : V → ℝ) : Prop := ¬ AccLe G d Sst A (2 * S)

variable (G) (d) in
/-- An exceptional node: (a), (b) or (c). A node is **ordinary** iff it is not exceptional. -/
def Exc (R : Finset V) (R₀ : ℕ) (τ₀ : ℝ) (y : Option V) (v : V) : Prop :=
  stopA R y ∨ stopB R v ∨ stopC G d R R₀ τ₀ y v

/-- The first time `≤ T` at which `Q` holds (`T` if none). -/
def hitTime (T : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : ℕ :=
  Nat.find (p := fun s => s = T ∨ Q s) ⟨T, Or.inl rfl⟩

lemma hitTime_le (T : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : hitTime T Q ≤ T :=
  Nat.find_min' _ (Or.inl rfl)

lemma not_of_lt_hitTime {T : ℕ} {Q : ℕ → Prop} [DecidablePred Q] {s : ℕ} (hs : s < hitTime T Q) :
    ¬ Q s := fun h => (Nat.find_min _ hs) (Or.inr h)

lemma hitTime_spec {T : ℕ} {Q : ℕ → Prop} [DecidablePred Q] (h : hitTime T Q < T) :
    Q (hitTime T Q) := by
  rcases Nat.find_spec (p := fun s => s = T ∨ Q s) ⟨T, Or.inl rfl⟩ with h' | h'
  · exact absurd h' (ne_of_lt h)
  · exact h'

end Stops

/-! ### The outer sum `𝒮` -/

section SumS

variable (P : PortNumbering G d) (st : HState V d)

/-- **`𝒮 g = Σ_p P(p) ∫ Σ_t g_{p,χ,t} dχ`** over the prefix tree, all word types `j`, all words
(weighted by `ρ_j`) and all departures `t < ℓ_j`. -/
def sumS {m : ℕ} {ℓ : Fin m → ℕ} (ρ : Anova.PW (fun j => Word d (ℓ j)))
    (g : Pref d → (j : Fin m) → Word d (ℓ j) → ℕ → ℝ) : ℝ :=
  ∑ p ∈ prefTree P st, Hist.mu P st p.1 p.2 *
    ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j), g p j χ t

lemma sumS_nonneg {m : ℕ} {ℓ : Fin m → ℕ} (ρ : Anova.PW (fun j => Word d (ℓ j)))
    {g : Pref d → (j : Fin m) → Word d (ℓ j) → ℕ → ℝ} (hg : ∀ p j χ t, 0 ≤ g p j χ t) :
    0 ≤ sumS P st ρ g :=
  sum_nonneg fun p _ => mul_nonneg (Hist.mu_nonneg P st p.1 p.2) <|
    sum_nonneg fun j _ => sum_nonneg fun χ _ => mul_nonneg (ρ.nonneg j χ) <|
      sum_nonneg fun t _ => hg p j χ t

lemma sumS_mono {m : ℕ} {ℓ : Fin m → ℕ} (ρ : Anova.PW (fun j => Word d (ℓ j)))
    {g g' : Pref d → (j : Fin m) → Word d (ℓ j) → ℕ → ℝ} (h : ∀ p j χ t, g p j χ t ≤ g' p j χ t) :
    sumS P st ρ g ≤ sumS P st ρ g' :=
  sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun χ _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h p j χ t) (ρ.nonneg j χ))
    (Hist.mu_nonneg P st p.1 p.2)

end SumS

end CriticalCounting.Walks.Prop31.Word
