import CriticalCounting.Walks.Prop31.Word.Defs

/-!
# Walks Prop 3.1, lane L13: the exchange identity along the added word, (eq:tel) (B4.2.3)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 760–764):

> Let `d_t, d_{ti}` be the changes of log vacancy under deletion of `v` at the parent and the
> indicated child. The log vacancy change at `v` due to all fresh erasures is exactly
> `Σ_t (d_t + Σ_{i<j_t} d_{ti})`.                                                       (eq:tel)
> Indeed interchange the two sites for each consecutive erasure. Missing or previously erased
> sites contribute zero.

Blueprint B4.2.3 (with Remark R1: no legality of `D` relative to `χ` is used). The erasures of
departure `t` through slot `j_t` are listed in the order `a_t, n_{t,0}, …, n_{t,j_t−1}`; the
residual before `n_{t,i}` is `W_t ∖ er(β_t, i)` (the child residual `chRes`), and the exchange
identity of L9 (`Join.logVac_exchange`) turns each consecutive deletion into the change of the
log vacancy of the deleted site under deletion of `v`. With `Join.logVac_eq_ell`
(`ℓ_x(W) = ell(Y_x(W))` for **every** `x`) all terms become `dLog` of compared angles.

## Main statements

* `exch_departure`: one departure, `ℓ_v(W ∖ er(β,k)) − ℓ_v(W) = d_t + Σ_{i<k} d_{t,i}`.
* `tel_set`: the whole word, `ℓ_v(W ∖ D_χ) − ℓ_v(W) = Σ_{t<ℓ} (d_t + Σ_{i<j_t} d_{t,i})`.
* `tel_assign`: (eq:tel) for the §6 angles `Y^{D∪D_χ}_p`, `Y^D_p` of `sysOf` at every assignment,
  in the node functions `nodeD` of `Defs` (word residual `wRes`, child residual `chRes`).
* `lift_add`, `lift_sub`, `lift_sum`: lifts of either sign are additive in the multiplier, so
  (eq:tel) holds after lifting and applying to `u` (`tel_lift`).

## Deviations
None. (Nominally dead words — a missing slot — contribute zero terms from then on, as do missing
slots and previously erased sites.)
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Join

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Erasure of a departure, indexed by a natural number -/

/-- `erN β i = {β.1} ∪ {n_{β,k} : k < i}` (the erasure through slot `i`, for any `i : ℕ`). -/
def erN (β : Dart V d) (i : ℕ) : Finset V :=
  insert β.1 ((univ.filter fun k : Fin d => (k : ℕ) < i).biUnion fun k => (slotNb P β k).toFinset)

lemma er_eq_erN (β : Dart V d) (k : Fin d) : er P β k = erN P β k := by
  simp only [er, erN, slotNb, Fin.lt_def]

lemma erN_zero (β : Dart V d) : erN P β 0 = {β.1} := by
  ext y; simp [erN]

/-- The `i`-th slot neighbour as an option over `ℕ` (`none` beyond the `d` slots). -/
def slotN (β : Dart V d) (i : ℕ) : Option V := if h : i < d then slotNb P β ⟨i, h⟩ else none

lemma erN_succ (β : Dart V d) (i : ℕ) : erN P β (i + 1) = erN P β i ∪ (slotN P β i).toFinset := by
  ext y
  simp only [erN, slotN, mem_insert, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, hk, hy⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact Or.inl (Or.inr ⟨k, hk, hy⟩)
      · subst hk; right; simpa [k.isLt] using hy
  · rintro ((h | ⟨k, hk, hy⟩) | hy)
    · exact Or.inl h
    · exact Or.inr ⟨k, by omega, hy⟩
    · by_cases hi : i < d
      · simp only [hi, dite_true] at hy
        exact Or.inr ⟨⟨i, hi⟩, by simp, hy⟩
      · simp [hi] at hy

lemma sdiff_union' (s t u : Finset V) : s \ (t ∪ u) = (s \ t) \ u := by
  ext x; simp [not_or, and_assoc]

/-! ### The exchange terms -/

variable (G) in
/-- The exchange term of a deleted site `x` in the residual `W`: `ℓ_x(W ∖ v) − ℓ_x(W)`. -/
def xterm (W : Finset V) (v x : V) : ℝ := logVac G (lamC d) (W.erase v) x - logVac G (lamC d) W x

variable (G) in
/-- The exchange term at an optional site (`0` at a missing site). -/
def xtermO (W : Finset V) (v : V) : Option V → ℝ
  | none => 0
  | some x => xterm G (d := d) W v x

lemma xtermO_eq_dLog (hd : 2 ≤ d) (W : Finset V) (v : V) (y : Option V) :
    xtermO G (d := d) W v y = dLog (angO G d W y) (angO G d (W.erase v) y) := by
  have hl := (lamC_pos hd).le
  cases y with
  | none => simp [xtermO, angO, dLog]
  | some x => simp [xtermO, xterm, angO, dLog, logVac_eq_ell hl]

/-- One exchange step: deleting the optional site `y` from `W`. -/
lemma exch_step (hd : 2 ≤ d) (W : Finset V) (v : V) (y : Option V) :
    logVac G (lamC d) (W \ y.toFinset) v - logVac G (lamC d) W v = xtermO G (d := d) W v y := by
  have hl := (lamC_pos hd).le
  cases y with
  | none => simp [xtermO]
  | some x =>
    simp only [Option.toFinset_some, xtermO, xterm]
    rw [← logVac_exchange hl W x v, sdiff_singleton_eq_erase]

/-! ### One departure -/

/-- **One departure**: `ℓ_v(W ∖ er(β, k)) − ℓ_v(W) = d_t + Σ_{i<k} d_{t,i}` (the deletions
`a_t, n_{t,0}, …, n_{t,k−1}` exchanged one by one). -/
theorem exch_departure (hd : 2 ≤ d) (W : Finset V) (v : V) (β : Dart V d) (k : ℕ) :
    logVac G (lamC d) (W \ erN P β k) v - logVac G (lamC d) W v =
      xterm G (d := d) W v β.1 + ∑ i ∈ range k, xtermO G (d := d) (W \ erN P β i) v (slotN P β i) := by
  induction k with
  | zero =>
    have := exch_step (G := G) hd W v (some β.1)
    simpa [erN_zero, xtermO] using this
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, ← exch_step hd (W \ erN P β k) v (slotN P β k),
      erN_succ, sdiff_union']
    ring

/-! ### The whole word -/

/-- The departure term `d_t + Σ_{i<j_t} d_{t,i}` at an optional dart, in exchange form. -/
def depX (W : Finset V) (v : V) : Option (Dart V d) → ℕ → ℝ
  | none, _ => 0
  | some β, k => xterm G (d := d) W v β.1 +
      ∑ i ∈ range k, xtermO G (d := d) (W \ erN P β i) v (slotN P β i)

/-- **(eq:tel), set form**: `ℓ_v(W ∖ D_χ) − ℓ_v(W) = Σ_{t<ℓ} (d_t + Σ_{i<j_t} d_{t,i})`, every
residual `W`, target `v`, start dart and word (no legality used). -/
theorem tel_set (hd : 2 ≤ d) (W : Finset V) (v : V) (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) :
    logVac G (lamC d) (W \ wErase P (some σ₀) χ) v - logVac G (lamC d) W v =
      ∑ t : Fin ℓ, depX P (W \ emit P σ₀ χ t) v (wDart P σ₀ χ t) (χ t) := by
  have key : ∀ t : Fin ℓ, logVac G (lamC d) (W \ emit P σ₀ χ (t + 1)) v
      - logVac G (lamC d) (W \ emit P σ₀ χ t) v
      = depX P (W \ emit P σ₀ χ t) v (wDart P σ₀ χ t) (χ t) := by
    intro t
    simp only [emit, erUp_succ, sdiff_union', stepEr_of_lt P _ χ t.isLt, wDart, Fin.eta]
    rcases h : drt P (some σ₀) χ t with _ | β
    · simp [erO, depX]
    · simp only [erO, depX, er_eq_erN]
      exact exch_departure P hd _ v β (χ t)
  have tele := Finset.sum_range_sub (fun t => logVac G (lamC d) (W \ emit P σ₀ χ t) v) ℓ
  simp only [emit, erUp_zero, sdiff_empty] at tele
  rw [wErase, ← tele, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun t _ => key t

lemma sum_fin_lt (k : Fin d) (f : ℕ → ℝ) :
    ∑ i ∈ univ.filter (fun i : Fin d => i < k), f i = ∑ i ∈ range k, f i := by
  rw [sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (k : ℕ) then f i else 0) d, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  have := k.isLt
  omega

/-- The departure term in the node functions of `Defs`. -/
lemma depX_eq (hd : 2 ≤ d) (W : Finset V) (v : V) (β : Option (Dart V d)) (k : Fin d) :
    depX P W v β k = dLog (angO G d W (β.map Prod.fst)) (angO G d (W.erase v) (β.map Prod.fst)) +
      ∑ i ∈ univ.filter (fun i : Fin d => i < k),
        dLog (angO G d (chRes P W β i) (slotNbO P β i))
          (angO G d ((chRes P W β i).erase v) (slotNbO P β i)) := by
  cases β with
  | none => simp [depX, angO, dLog, slotNbO]
  | some β =>
    simp only [depX, Option.map_some]
    rw [← xtermO_eq_dLog hd W v (some β.1)]
    congr 1
    rw [← sum_fin_lt k (fun i => xtermO G (d := d) (W \ erN P β i) v (slotN P β i))]
    refine sum_congr rfl fun i _ => ?_
    rw [xtermO_eq_dLog hd]
    simp [chRes, erD, erO, er_eq_erN, slotNbO, slotN, i.isLt]


/-! ### The concrete form of (eq:tel) -/

section Concrete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}

/-- **(eq:tel)** for the §6 angles of `sysOf`, at every assignment `a`: with `v = v_p`,
`ℓ(Y^{D ∪ D_χ}_p(a)) − ℓ(Y^D_p(a)) = Σ_t (d_t(a) + Σ_{i<j_t} d_{t,i}(a))`, where `d_t` is the
log-vacancy change at the word node `t` (residual `wRes`, site `a_t`) and `d_{t,i}` at its child
`i` (residual `chRes`, site `n_{t,i}`). -/
theorem tel_assign (hd : 2 ≤ d) (st : HState V d) (p : Pref d) (D : Finset V)
    (Dw : ∀ j, Ω j → Finset V) (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (a : Lift.Asg Ω) :
    ell (angAt P st p ((D ∪ wErase P (some σ₀) χ) ∪ Lift.Asg.U Dw a)) -
        ell (angAt P st p (D ∪ Lift.Asg.U Dw a)) =
      ∑ t : Fin ℓ, (dLog (angO G d (wRes P st p D (Lift.Asg.U Dw a) σ₀ χ t) (wPiv P σ₀ χ t))
          (angO G d ((wRes P st p D (Lift.Asg.U Dw a) σ₀ χ t).erase (pEnd P st p)) (wPiv P σ₀ χ t)) +
        ∑ i ∈ univ.filter (fun i : Fin d => i < χ t),
          dLog (angO G d (chRes P (wRes P st p D (Lift.Asg.U Dw a) σ₀ χ t) (wDart P σ₀ χ t) i)
              (slotNbO P (wDart P σ₀ χ t) i))
            (angO G d ((chRes P (wRes P st p D (Lift.Asg.U Dw a) σ₀ χ t) (wDart P σ₀ χ t) i).erase
              (pEnd P st p)) (slotNbO P (wDart P σ₀ χ t) i))) := by
  have hl := (lamC_pos hd).le
  have hset : pSet P st p \ ((D ∪ wErase P (some σ₀) χ) ∪ Lift.Asg.U Dw a) =
      (pSet P st p \ (D ∪ Lift.Asg.U Dw a)) \ wErase P (some σ₀) χ := by
    ext z; simp only [mem_sdiff, mem_union]; tauto
  rw [angAt_eq, angAt_eq, hset, ← logVac_eq_ell hl, ← logVac_eq_ell hl, tel_set P hd]
  refine sum_congr rfl fun t _ => ?_
  rw [depX_eq P hd]
  rfl

end Concrete

/-! ### Lifts are additive in the multiplier -/

section LiftLin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

lemma lift_add (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (f g u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg (f + g) u = lift ρ α s sg f u + lift ρ α s sg g u := by
  cases sg with
  | plus => exact liftP_add α f g u
  | minus =>
    funext b
    simp only [lift, Lift.liftM, Pi.add_apply, mdiff_add, mul_add, add_mul, sum_add_distrib]

lemma lift_zero (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg 0 u = 0 := by
  have h := lift_add ρ α s sg 0 0 u
  simp only [add_zero] at h
  have : lift ρ α s sg 0 u + 0 = lift ρ α s sg 0 u + lift ρ α s sg 0 u := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

lemma lift_sum {κ : Type*} (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (T : Finset κ)
    (f : κ → Lift.Asg Ω → ℂ) (u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg (∑ k ∈ T, f k) u = ∑ k ∈ T, lift ρ α s sg (f k) u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [lift_zero]
  | insert k T hk ih => rw [sum_insert hk, sum_insert hk, lift_add, ih]

lemma lift_neg (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (f u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg (-f) u = -lift ρ α s sg f u := by
  have h := lift_add ρ α s sg f (-f) u
  rw [add_neg_cancel, lift_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma lift_sub (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (f g u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg (f - g) u = lift ρ α s sg f u - lift ρ α s sg g u := by
  rw [sub_eq_add_neg, lift_add, lift_neg, ← sub_eq_add_neg]

end LiftLin

/-! ### (eq:tel) after lifting -/

section Lifted

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The log-vacancy change `Λ = ℓ(Y^{D∪D_χ}_p) − ℓ(Y^D_p)` as a function of the assignment. -/
def LamF (st : HState V d) (p : Pref d) (D : Finset V) (Dw : ∀ j, Ω j → Finset V)
    (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) : Lift.Asg Ω → ℂ := fun a =>
  ((ell (angAt P st p ((D ∪ wErase P (some σ₀) χ) ∪ Lift.Asg.U Dw a)) -
    ell (angAt P st p (D ∪ Lift.Asg.U Dw a)) : ℝ) : ℂ)

/-- The word-node residual map `a ↦ wRes … (U(a)) … t`. -/
abbrev wResF (st : HState V d) (p : Pref d) (D : Finset V) (Dw : ∀ j, Ω j → Finset V)
    (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) : Lift.Asg Ω → Finset V :=
  fun a => wRes P st p D (Lift.Asg.U Dw a) σ₀ χ t

/-- The departure function `d_t + Σ_{i<j_t} d_{t,i}` (as a function of the assignment). -/
def depF (st : HState V d) (p : Pref d) (D : Finset V) (Dw : ∀ j, Ω j → Finset V)
    (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) (k : Fin d) : Lift.Asg Ω → ℂ :=
  nodeD G d (pEnd P st p) (wResF P st p D Dw σ₀ χ t) (wPiv P σ₀ χ t) +
    ∑ i ∈ univ.filter (fun i : Fin d => i < k),
      nodeD G d (pEnd P st p) (fun a => chRes P (wResF P st p D Dw σ₀ χ t a) (wDart P σ₀ χ t) i)
        (slotNbO P (wDart P σ₀ χ t) i)

/-- (eq:tel) as an identity of functions of the assignment. -/
theorem tel_fun (hd : 2 ≤ d) (st : HState V d) (p : Pref d) (D : Finset V)
    (Dw : ∀ j, Ω j → Finset V) (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) :
    LamF P st p D Dw σ₀ χ = ∑ t : Fin ℓ, depF P st p D Dw σ₀ χ t (χ t) := by
  funext a
  simp only [LamF, tel_assign P hd st p D Dw σ₀ χ a, Finset.sum_apply, depF, Pi.add_apply,
    nodeD, Complex.ofReal_sum, Complex.ofReal_add]

/-- **(eq:tel) lifted**: `Λ̃ u = Σ_t (d̃_t + Σ_{i<j_t} d̃_{t,i}) u`, both signs. -/
theorem tel_lift (hd : 2 ≤ d) (ρ : ∀ j, Ω j → ℝ) (α : ℝ) (s : ℕ) (sg : Sgn) (st : HState V d)
    (p : Pref d) (D : Finset V) (Dw : ∀ j, Ω j → Finset V) (σ₀ : Dart V d) {ℓ : ℕ}
    (χ : Word d ℓ) (u : Lift.Asg Ω → ℂ) :
    lift ρ α s sg (LamF P st p D Dw σ₀ χ) u =
      ∑ t : Fin ℓ, lift ρ α s sg (depF P st p D Dw σ₀ χ t (χ t)) u := by
  rw [tel_fun P hd, lift_sum]

end Lifted

end CriticalCounting.Walks.Prop31.Word
