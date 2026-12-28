import CritFPTAS.IntegT4Base

/-!
# Satisfiability of `ContactIntSpecT`, KD part 1: the local residual form (round 2)

Design: `formalization/reports/I4-design.md` (§3 KD-1, KD-2; R2).

The residuals `res b a v w π k` of `Residuals.lean` read the predictions `(a, v)` only at the
history `w` and at its children `ext w ℓ`, through the step factors `b t w ℓ` and the live flags of
the children.  We record this as a **rational linear form** on the local family
`Option (Letter d) × Bool` (`none` = `w`, `some ℓ` = the child `ext w ℓ`; `true` = `a`,
`false` = `v`):

* `LocD d = Letter d → ℚ × Bool` — local data (rational step factor, child live);
* `XsL`, `resL` — `Xs` and `res` as rational linear forms (same recursion);
* `ev f fam` — evaluation of a form on a real family; `res_eq_ev`: at a live history with walk
  state `st`, `res = ev (resL (locOf st) π k) (famOf Z w)`, where `locOf st` is computed from the
  radius-`rt` view and the live letters of `st` (`tableFactor`);
* `Qq L e c e' c' = ∑_{π,k} resL·resL` — the rational coefficients of the bilinear form;
* `lossInner_eq_Qq` — `lossInner` as a sum of `Qq`-weighted products of local values;
* `yOf`, `pc_yOf`, `a5C_eq` and **`lossInner_yOf`** — the (A5) slice functional is
  `-2 · lossInner(pinRoot X, yOf cmp t g)`, which splits into an `A` part (`aPart`, level `t`) and a
  `B` part (`bPart`, level `t - 1`), each a sum over live histories of `Qq`-weighted products of
  the known local values and the unknown reading.

Vanishing facts used by the term construction: `resL_some_eq_zero` (a dead child is never read),
`resL_dead` (with no live child, the forms do not depend on the factors).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I4

open Finset
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ## Local data and rational linear forms -/

section Forms

/-- Local data at a live history: per letter, the rational step factor and whether the child is
live. -/
abbrev LocD (d : ℕ) := Letter d → ℚ × Bool

/-- A rational linear form on the local family (`none` = the history, `some ℓ` = its child;
`true` = first component, `false` = second component). -/
abbrev LForm (d : ℕ) := Option (Letter d) → Bool → ℚ

/-- `q = (d-1)/d` as a rational. -/
def qdQ (d : ℕ) : ℚ := ((d : ℚ) - 1) / d

theorem qdQ_cast (d : ℕ) : ((qdQ d : ℚ) : ℝ) = qd d := by
  simp [qdQ, qd]

/-- The basis form at `(e, c)`. -/
def bas (e : Option (Letter d)) (c : Bool) : LForm d :=
  fun e' c' => if e' = e ∧ c' = c then 1 else 0

/-- `Xs` as a rational linear form. -/
def XsL (L : LocD d) (π : Equiv.Perm (Fin d)) : ℕ → LForm d
  | 0 => (qdQ d)⁻¹ • bas none false
  | i + 1 =>
    if h : i < d then
      (if (L (π, ⟨i, h⟩)).2 then (qdQ d * (L (π, ⟨i, h⟩)).1)⁻¹ • bas (some (π, ⟨i, h⟩)) false
        else (qdQ d)⁻¹ • XsL L π i)
    else XsL L π i

/-- The residual `res` as a rational linear form. -/
def resL (L : LocD d) (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) : LForm d :=
  if h : (k : ℕ) < d then
    (if (L (π, ⟨k, h⟩)).2 then
        ((L (π, ⟨k, h⟩)).1)⁻¹ • bas (some (π, ⟨k, h⟩)) true - XsL L π k
      else 0)
  else bas none true - bas none false - (d : ℚ)⁻¹ • XsL L π d

/-- **The rational coefficients of the residual bilinear form** at local data `L`. -/
def Qq (L : LocD d) (e : Option (Letter d)) (c : Bool) (e' : Option (Letter d)) (c' : Bool) : ℚ :=
  ∑ π : Equiv.Perm (Fin d), ∑ k : Fin (d + 1), resL L π k e c * resL L π k e' c'

/-- Evaluation of a rational form on a real family. -/
noncomputable def ev (f : LForm d) (fam : Option (Letter d) → Bool → ℝ) : ℝ :=
  ∑ e, ∑ c, ((f e c : ℚ) : ℝ) * fam e c

theorem ev_smul (q : ℚ) (f : LForm d) (fam : Option (Letter d) → Bool → ℝ) :
    ev (q • f) fam = (q : ℝ) * ev f fam := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum, mul_assoc]

theorem ev_sub (f g : LForm d) (fam : Option (Letter d) → Bool → ℝ) :
    ev (f - g) fam = ev f fam - ev g fam := by
  simp only [ev, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem ev_zero (fam : Option (Letter d) → Bool → ℝ) : ev (0 : LForm d) fam = 0 := by
  simp [ev]

theorem ev_bas (e : Option (Letter d)) (c : Bool) (fam : Option (Letter d) → Bool → ℝ) :
    ev (bas e c) fam = fam e c := by
  unfold ev bas
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc
      simp [hc]
    · simp
  · intro e' _ he
    refine Finset.sum_eq_zero fun c' _ => ?_
    simp [he]
  · simp

theorem ev_mul_ev (f : LForm d) (f₁ f₂ : Option (Letter d) → Bool → ℝ) :
    ev f f₁ * ev f f₂ =
      ∑ e, ∑ c, ∑ e', ∑ c', ((f e c * f e' c' : ℚ) : ℝ) * f₁ e c * f₂ e' c' := by
  simp only [ev, Finset.sum_mul]
  simp only [Finset.mul_sum, Rat.cast_mul]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

/-- **The product of two evaluations of one family of forms, summed over orders and residual
indices**, is the `Qq`-type bilinear expression. -/
theorem sum_ev_mul_ev {ι κ : Type*} [Fintype ι] [Fintype κ] (F : ι → κ → LForm d)
    (f₁ f₂ : Option (Letter d) → Bool → ℝ) :
    ∑ i, ∑ k, ev (F i k) f₁ * ev (F i k) f₂ =
      ∑ e, ∑ c, ∑ e', ∑ c', ((∑ i, ∑ k, F i k e c * F i k e' c' : ℚ) : ℝ) * f₁ e c * f₂ e' c' := by
  have swap3 : ∀ {α : Type} [Fintype α] (X : ι → κ → α → ℝ),
      ∑ i, ∑ k, ∑ a, X i k a = ∑ a, ∑ i, ∑ k, X i k a := fun X =>
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  simp only [ev_mul_ev]
  refine (swap3 _).trans (Finset.sum_congr rfl fun e _ => ?_)
  refine (swap3 _).trans (Finset.sum_congr rfl fun c _ => ?_)
  refine (swap3 _).trans (Finset.sum_congr rfl fun e' _ => ?_)
  refine (swap3 _).trans (Finset.sum_congr rfl fun c' _ => ?_)
  simp only [Rat.cast_sum, Finset.sum_mul]

/-- The dead local data: no live child. -/
def Ldead (d : ℕ) : LocD d := fun _ => (1, false)

theorem XsL_dead {L : LocD d} (hL : ∀ ℓ, (L ℓ).2 = false) (π : Equiv.Perm (Fin d)) :
    ∀ i, XsL L π i = XsL (Ldead d) π i
  | 0 => rfl
  | i + 1 => by
    simp only [XsL, hL, Ldead, Bool.false_eq_true, if_false, XsL_dead hL π i]

/-- **With no live child the forms do not depend on the step factors.** -/
theorem resL_dead {L : LocD d} (hL : ∀ ℓ, (L ℓ).2 = false) (π : Equiv.Perm (Fin d))
    (k : Fin (d + 1)) : resL L π k = resL (Ldead d) π k := by
  simp only [resL, hL, Ldead, Bool.false_eq_true, if_false, XsL_dead hL π]

theorem Qq_dead {L : LocD d} (hL : ∀ ℓ, (L ℓ).2 = false) (e : Option (Letter d)) (c : Bool)
    (e' : Option (Letter d)) (c' : Bool) : Qq L e c e' c' = Qq (Ldead d) e c e' c' := by
  simp only [Qq, resL_dead hL]

theorem XsL_some_eq_zero {L : LocD d} {ℓ : Letter d} (hℓ : (L ℓ).2 = false)
    (π : Equiv.Perm (Fin d)) (c : Bool) : ∀ i, XsL L π i (some ℓ) c = 0
  | 0 => by simp [XsL, bas]
  | i + 1 => by
    simp only [XsL]
    split_ifs with h1 h2
    · have hne : (π, (⟨i, h1⟩ : Fin d)) ≠ ℓ := by
        rintro rfl; rw [hℓ] at h2; exact Bool.false_ne_true h2
      simp [bas, Ne.symm hne]
    · simp [XsL_some_eq_zero hℓ π c i]
    · exact XsL_some_eq_zero hℓ π c i

/-- **A dead child is never read.** -/
theorem resL_some_eq_zero {L : LocD d} {ℓ : Letter d} (hℓ : (L ℓ).2 = false)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) (c : Bool) : resL L π k (some ℓ) c = 0 := by
  simp only [resL]
  split_ifs with h1 h2
  · have hne : (π, (⟨k, h1⟩ : Fin d)) ≠ ℓ := by
      rintro rfl; rw [hℓ] at h2; exact Bool.false_ne_true h2
    simp [bas, Ne.symm hne, XsL_some_eq_zero hℓ π c]
  · rfl
  · simp [bas, XsL_some_eq_zero hℓ π c]

theorem Qq_some_left {L : LocD d} {ℓ : Letter d} (hℓ : (L ℓ).2 = false) (c : Bool)
    (e' : Option (Letter d)) (c' : Bool) : Qq L (some ℓ) c e' c' = 0 := by
  simp [Qq, resL_some_eq_zero hℓ]

theorem Qq_some_right {L : LocD d} {ℓ : Letter d} (hℓ : (L ℓ).2 = false) (e : Option (Letter d))
    (c c' : Bool) : Qq L e c (some ℓ) c' = 0 := by
  simp [Qq, resL_some_eq_zero hℓ]

end Forms

/-! ## Local data of a walk state, and the residuals as forms -/

section Walk

variable {V : Type*} [DecidableEq V]

/-- Local data from a view and a live pattern. -/
def mkL {rt : ℕ} (tab : LocalTable d rt) (key : BallView d rt × (Letter d → Bool)) : LocD d :=
  fun ℓ => (bif key.2 ℓ then tab key.1 ℓ else 1, key.2 ℓ)

/-- The local key of a walk state: its radius-`rt` view and its live letters. -/
def locKey (P : DirectedProblem V d) (rt : ℕ) (st : WalkState V) :
    BallView d rt × (Letter d → Bool) :=
  (P.ballView rt st, fun ℓ => (P.step st ℓ).isSome)

/-- **The local data of a walk state** (step factors of `tableFactor tab`, live children). -/
def locOf (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) (st : WalkState V) :
    LocD d :=
  mkL tab (locKey P rt st)

/-- The local data at a history (no live child on dead histories). -/
def locW (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) {t : ℕ} (w : Word d t) :
    LocD d :=
  match P.run w with
  | some st => locOf P tab st
  | none => Ldead d

theorem locW_of_run (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) {t : ℕ}
    {w : Word d t} {st : WalkState V} (h : P.run w = some st) : locW P tab w = locOf P tab st := by
  simp [locW, h]

/-- A component of a state (`true`: first, `false`: second). -/
def pc (Z : LState d) (c : Bool) : Fn d := if c then Z.1 else Z.2

/-- The local family of a state at `w`: values at `w` and at its children. -/
noncomputable def famOf (Z : LState d) {t : ℕ} (w : Word d t) :
    Option (Letter d) → Bool → ℝ
  | none, c => pc Z c t w
  | some ℓ, c => pc Z c (t + 1) (ext w ℓ)

theorem tableFactor_eq (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) {t : ℕ}
    {w : Word d t} {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    P.tableFactor tab t w ℓ = (((locOf P tab st ℓ).1 : ℚ) : ℝ) := by
  simp only [DirectedProblem.tableFactor, hst, locOf, mkL, locKey]
  cases h : (P.step st ℓ).isSome <;> simp

theorem live_ext_iff (hd : 2 ≤ d) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    {t : ℕ} {w : Word d t} {st : WalkState V} (hst : P.run w = some st) (ℓ : Letter d) :
    (P.toTree hd).live (ext w ℓ) ↔ (locOf P tab st ℓ).2 = true := by
  show P.live (ext w ℓ) ↔ _
  simp [DirectedProblem.live, DirectedProblem.run_ext, hst, locOf, mkL, locKey]

open Classical in
theorem Xs_eq_ev (hd : 2 ≤ d) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    {t : ℕ} {w : Word d t} {st : WalkState V} (hst : P.run w = some st) (Z : LState d)
    (π : Equiv.Perm (Fin d)) :
    ∀ i, (P.toTree hd).Xs (P.tableFactor tab) Z.2 w π i =
      ev (XsL (locOf P tab st) π i) (famOf Z w)
  | 0 => by
    simp only [DeletionTree.Xs, XsL, ev_smul, ev_bas, famOf, pc, Bool.false_eq_true, if_false]
    rw [Rat.cast_inv, qdQ_cast, div_eq_inv_mul]
  | i + 1 => by
    simp only [DeletionTree.Xs, XsL]
    split_ifs with h1 h2 h3 h3
    · rw [ev_smul, ev_bas, Rat.cast_inv, Rat.cast_mul, qdQ_cast, ← tableFactor_eq P tab hst,
        div_eq_inv_mul]
      rfl
    · exact absurd ((live_ext_iff hd P tab hst _).1 h2) h3
    · exact absurd ((live_ext_iff hd P tab hst _).2 h3) h2
    · rw [ev_smul, Rat.cast_inv, qdQ_cast, Xs_eq_ev hd P tab hst Z π i, div_eq_inv_mul]
    · exact Xs_eq_ev hd P tab hst Z π i

open Classical in
/-- **The residuals are the local forms evaluated on the local family** (at a live history). -/
theorem res_eq_ev (hd : 2 ≤ d) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    {t : ℕ} {w : Word d t} {st : WalkState V} (hst : P.run w = some st) (Z : LState d)
    (π : Equiv.Perm (Fin d)) (k : Fin (d + 1)) :
    (P.toTree hd).res (P.tableFactor tab) Z.1 Z.2 w π k =
      ev (resL (locOf P tab st) π k) (famOf Z w) := by
  simp only [DeletionTree.res, resL]
  split_ifs with h1 h2 h3 h3
  · rw [ev_sub, ev_smul, ev_bas, Rat.cast_inv, ← tableFactor_eq P tab hst,
      Xs_eq_ev hd P tab hst Z π, div_eq_inv_mul]
    rfl
  · exact absurd ((live_ext_iff hd P tab hst _).1 h2) h3
  · exact absurd ((live_ext_iff hd P tab hst _).2 h3) h2
  · rw [ev_zero]
  · rw [ev_sub, ev_sub, ev_smul, ev_bas, ev_bas, Xs_eq_ev hd P tab hst Z π, Rat.cast_inv,
      Rat.cast_natCast, div_eq_inv_mul]
    rfl

end Walk

/-! ## The bilinear form and the (A5) slice functional -/

section Expand

variable {V : Type} [DecidableEq V]

open Classical in
/-- **`lossInner` as a `Qq`-weighted sum of products of local values.** -/
theorem lossInner_eq_Qq (hd : 2 ≤ d) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    (Z Y : LState d) :
    (P.toTree hd).lossInner (P.tableFactor tab) Z Y =
      ∑ t' ∈ Finset.range P.S.card, ∑ w : Word d t',
        if P.live w then mass d t' * (((d.factorial : ℝ))⁻¹ *
          ∑ e, ∑ c, ∑ e', ∑ c', ((Qq (locW P tab w) e c e' c' : ℚ) : ℝ) * famOf Z w e c *
            famOf Y w e' c')
        else 0 := by
  unfold DeletionTree.lossInner
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · have hw' : (P.toTree hd).live w := hw
    rw [if_pos hw', if_pos hw]
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hw
    rw [locW_of_run P tab hst]
    congr 2
    simp only [res_eq_ev hd P tab hst]
    exact sum_ev_mul_ev _ _ _
  · have hw' : ¬ (P.toTree hd).live w := hw
    rw [if_neg hw', if_neg hw]

/-- The unknown's state: the free part of the level-`t` slice, in the first (`true`) or the
second (`false`) component. -/
noncomputable def yOf (cmp : Bool) (t : ℕ) (g : Fn d) : LState d :=
  if cmp then freeLin (slice t g, 0) else freeLin (0, slice t g)

theorem freeLin_fst_apply (x : LState d) (s : ℕ) (w : Word d s) :
    (freeLin x).1 s w = x.1 s w - x.1 0 (hroot d) * rootInd d s w := rfl

theorem freeLin_snd (x : LState d) : (freeLin x).2 = x.2 := rfl

theorem pc_yOf (cmp : Bool) (t : ℕ) (g : Fn d) (c : Bool) (s : ℕ) (w : Word d s) :
    pc (yOf cmp t g) c s w = if c = cmp ∧ s = t ∧ (cmp = false ∨ s ≠ 0) then g s w else 0 := by
  cases cmp <;> cases c
  · simp [yOf, pc, freeLin_snd, slice_apply]
  · simp [yOf, pc, freeLin_fst_apply, rootInd]
  · simp [yOf, pc, freeLin_snd]
  · simp only [yOf, pc, if_true, freeLin_fst_apply, slice_apply, rootInd]
    by_cases hs : s = 0
    · subst hs
      simp [word_zero_eq w]
    · simp [hs]

theorem a5C_eq (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (X : LState d) (cmp : Bool)
    (t : ℕ) (g : Fn d) :
    a5C hd P b X cmp (slice t g) = -(2 * (P.toTree hd).lossInner b (pinRoot X) (yOf cmp t g)) := by
  cases cmp <;> rfl

theorem inner_yOf (cmp : Bool) (t : ℕ) (g : Fn d) {t' : ℕ} (w : Word d t')
    (q : Option (Letter d) → Bool → ℝ) :
    ∑ e', ∑ c', q e' c' * famOf (yOf cmp t g) w e' c' =
      (if t' = t ∧ (cmp = false ∨ t' ≠ 0) then q none cmp * g t' w else 0) +
        (if t' + 1 = t then ∑ ℓ, q (some ℓ) cmp * g (t' + 1) (ext w ℓ) else 0) := by
  rw [Fintype.sum_option]
  simp only [famOf, pc_yOf]
  congr 1
  · by_cases h : t' = t ∧ (cmp = false ∨ t' ≠ 0)
    · rw [if_pos h, Finset.sum_eq_single cmp]
      · rw [if_pos ⟨rfl, h⟩]
      · intro c' _ hc
        rw [if_neg (fun h' => hc h'.1), mul_zero]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun c' _ => ?_
      rw [if_neg (fun h' => h h'.2), mul_zero]
  · by_cases h : t' + 1 = t
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_eq_single cmp]
      · rw [if_pos ⟨rfl, h, Or.inr (Nat.add_one_ne_zero t')⟩]
      · intro c' _ hc
        rw [if_neg (fun h' => hc h'.1), mul_zero]
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun c' _ => ?_
      rw [if_neg (fun h' => h h'.2.1), mul_zero]

open Classical in
/-- The level-`t'` part of the expansion in which the unknown sits at the history itself. -/
noncomputable def aPart (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) (Z : LState d)
    (cmp : Bool) (g : Fn d) (t' : ℕ) : ℝ :=
  ∑ w : Word d t', if P.live w then mass d t' * (((d.factorial : ℝ))⁻¹ *
    ∑ e, ∑ c, ((Qq (locW P tab w) e c none cmp : ℚ) : ℝ) * famOf Z w e c * g t' w) else 0

open Classical in
/-- The level-`t'` part of the expansion in which the unknown sits at a child. -/
noncomputable def bPart (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt) (Z : LState d)
    (cmp : Bool) (g : Fn d) (t' : ℕ) : ℝ :=
  ∑ w : Word d t', if P.live w then mass d t' * (((d.factorial : ℝ))⁻¹ *
    ∑ e, ∑ c, ∑ ℓ, ((Qq (locW P tab w) e c (some ℓ) cmp : ℚ) : ℝ) * famOf Z w e c *
      g (t' + 1) (ext w ℓ)) else 0

open Classical in
/-- **The (A5) bilinear form at the unknown's state splits into the level-`t` and the
level-`(t-1)` parts.** -/
theorem lossInner_yOf (hd : 2 ≤ d) (P : DirectedProblem V d) {rt : ℕ} (tab : LocalTable d rt)
    (Z : LState d) (cmp : Bool) (t : ℕ) (g : Fn d) :
    (P.toTree hd).lossInner (P.tableFactor tab) Z (yOf cmp t g) =
      (∑ t' ∈ Finset.range P.S.card,
          if t' = t ∧ (cmp = false ∨ t' ≠ 0) then aPart P tab Z cmp g t' else 0) +
        ∑ t' ∈ Finset.range P.S.card, if t' + 1 = t then bPart P tab Z cmp g t' else 0 := by
  rw [lossInner_eq_Qq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t' _ => ?_
  have key : ∀ w : Word d t', ∑ e, ∑ c, ∑ e', ∑ c',
      ((Qq (locW P tab w) e c e' c' : ℚ) : ℝ) * famOf Z w e c * famOf (yOf cmp t g) w e' c' =
      ∑ e, ∑ c, ((if t' = t ∧ (cmp = false ∨ t' ≠ 0) then
          ((Qq (locW P tab w) e c none cmp : ℚ) : ℝ) * famOf Z w e c * g t' w else 0) +
        (if t' + 1 = t then ∑ ℓ, ((Qq (locW P tab w) e c (some ℓ) cmp : ℚ) : ℝ) * famOf Z w e c *
          g (t' + 1) (ext w ℓ) else 0)) := by
    intro w
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
    exact inner_yOf cmp t g w (fun e' c' => ((Qq (locW P tab w) e c e' c' : ℚ) : ℝ) * famOf Z w e c)
  simp only [key]
  by_cases hA : t' = t ∧ (cmp = false ∨ t' ≠ 0)
  · have hB : ¬ t' + 1 = t := by omega
    simp only [if_pos hA, if_neg hB, add_zero, aPart]
  · by_cases hB : t' + 1 = t
    · simp only [if_neg hA, if_pos hB, zero_add, bPart]
    · simp only [if_neg hA, if_neg hB, add_zero, Finset.sum_const_zero, mul_zero, ite_self]

end Expand

end I4

end CritFPTAS
