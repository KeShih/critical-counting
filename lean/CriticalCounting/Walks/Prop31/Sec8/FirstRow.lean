import CriticalCounting.Walks.Prop31.Sec8.FirstScalar

/-!
# Sec8/FirstRow: the tilted first-factor rows and the first product (B3 S8.17, S8.18)

Lane L8. Paper (§8, proof of Lemma 8.1, tex 657–667):

> For a group of targets choose a reference tuple `z` and use the same first factor
> `K_i^* = K_i(π a(z))` for the group. … On an event determined by the stopped path with raw
> probability `p > 0`, the expected squared norm restricted to the event is at most
> `C p^{2θ} ‖u‖²` for the first product (eq:event) … To prove (eq:event), multiply each factor by
> `h_i^θ` … Apply the forward conclusion of Lemma 7.1 to these modified products.
> For the first factor take `B² = Var_i z_i + Var_i h_i`. … For the first factor use centered
> offsets `z_i - z̄` at a moving mean. … The analytic observation with `l = √Var h` proves
> (eq:pert). … Thus the first bound of (eq:event) has a fixed constant.

Objects (for a reference angle system `Yr`, `z_i = Yr(y·i)`, tilt `h`):
* `fstD hw Λ Yr y` — the seminorm `D⁽¹⁾(u) = Σ_{σ, i} ‖(Ỹr^σ_{y·i} - Yr_{y·i}) u‖` (all reference
  children lift errors, both signs);
* `fstB Yr h y = √(Var_i z_i + Var_i h_i)`;
* `fstRow hw Λ σ Yr h` — the rows `K_i = h_i^θ K^*_i`, `A_i = h_i^θ (K̃^{*,σ}_i - K^*_i)`,
  `A_i^* = h_i^θ (K̃^{*,¬σ}_i - K^*_i)` (an instance of `secRow` with `Q = Q^{diag} = K^*`);
* `FstPert hw Λ σ Yr Cp γ` — the **cross-lane** (eq:pert) input (analytic observation, L7, with
  offsets `z - z̄𝟏`, parameter `z̄`, `l = √Var h`; uses S8.14(f,g)): `PertHyp` of `fstRow` at
  every row for every tilt vector `t` with `0 ≤ t ≤ d`, `E t = 1`.

Main statements:
* `fst_car` (S8.17 (car)): `E Σ_{rows} D⁽¹⁾(u)² ≤ (2d)² d β² ‖u‖²` from every subtree root,
  from `TrialSub Λ Yr β`;
* **`first_RHyp`** (**S8.17**): the tilted rows satisfy L4's `RHyp` with the fixed constants
  `C = max(C₁, C_p)`, `c = c₁` (`FirstScalar`) and `γ₁` with `(2d)² d β² ≤ γ₁²`;
* **`first_event`** (**S8.18**): `E[𝟙_E ‖(∏ K̃^{*,s}) u‖²] ≤ p^{2θ} C_E ‖u‖²`,
  `C_E = CE d Cp = 32 max(C₁, C_p)/c₁` (fixed), for every stopped tree, event `E` and sign `s`
  (the forward product of sign `s` is the adjoint product of the rows of sign `¬s`).

Deviation: the constants are explicit; `γ₁² ≥ (2d)² d β²` replaces the blueprint's `8dβ²` (our
`D⁽¹⁾` is the sum of `2d` norms, not the root of the sum of squares).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair
open CriticalCounting.AngularLoss.Chord

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

/-- The first-row seminorm: sum of the norms of all reference-children lift errors. -/
def fstD (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (Yr : Word d → ι → ℝ) (y : Word d) :
    Seminorm ℂ (ι → ℂ) :=
  sumSN hw univ (fun k : Bool × Fin d => Λ.err k.1 (Yr (y ++ [k.2])))

/-- `B = √(Var_i z_i + Var_i h_i)`. -/
def fstB (Yr : Word d → ι → ℝ) (h : Word d → Fin d → ℝ) (y : Word d) : ι → ℝ :=
  fun x => √(var (refCh Yr y x) + var (h y))

/-- The tilted first-factor rows of sign `σ`. -/
def fstRow (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (σ : Bool) (Yr : Word d → ι → ℝ)
    (h : Word d → Fin d → ℝ) : Word d → Row d ι :=
  secRow Λ σ (KstS d Yr) (KstS d Yr) (fun y i => h y i ^ thetaF d) (fstB Yr h) (fstD hw Λ Yr)

/-- **Cross-lane interface** (analytic observation for the first factor): (eq:pert) for the
first-factor rows at every row and every admissible tilt vector. -/
def FstPert (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (σ : Bool) (Yr : Word d → ι → ℝ)
    (Cp γ : ℝ) : Prop :=
  ∀ (y : Word d) (t : Fin d → ℝ), (∀ i, 0 ≤ t i) → (∀ i, t i ≤ d) → slotAvg t = 1 →
    PertHyp w Cp γ (fstRow hw Λ σ Yr (fun _ => t) y)

/-- The fixed constant `C_E = 32 max(C₁, C_p)/c₁` of the first product. -/
def CE (d : ℕ) (Cp : ℝ) : ℝ := 32 * max (C1F d) Cp / c1F d

lemma one_le_CE (hd : 2 ≤ d) (Cp : ℝ) : 1 ≤ CE d Cp := by
  unfold CE
  have h1 := c1F_pos hd; have h2 := c1F_le_one hd
  have h3 : 1 ≤ max (C1F d) Cp := (one_le_C1F hd).trans (le_max_left _ _)
  rw [le_div_iff₀ h1]; nlinarith

lemma card_fstIx : Fintype.card (Bool × Fin d) = 2 * d := by
  simp [Fintype.card_prod]

/-- **S8.17 (car)** for the first-factor rows. -/
theorem fst_car (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) {Yr : Word d → ι → ℝ}
    {β : ℝ} (hTr : TrialSub Λ Yr β) (stop : Word d → Bool) (q : Word d) (n : ℕ) (u : ι → ℂ) :
    tS stop (fun y => fstD hw Λ Yr y u ^ 2) q n ≤ (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) * nsq w u := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K : ℝ := 2 * (d : ℝ)
  set T : Word d → Bool × Fin d → Op ι := fun y k => Λ.err k.1 (Yr (y ++ [k.2]))
  have hcard : ((univ : Finset (Bool × Fin d)).card : ℝ) = K := by
    rw [card_univ, card_fstIx]; push_cast; ring
  have hu := nsq_nonneg hw u
  have hterm : ∀ k : Bool × Fin d,
      tS stop (fun y => nsq w (T y k u)) q n ≤ d * β ^ 2 * nsq w u := by
    rintro ⟨σ, i⟩
    have a := tS_child_le hd stop (g := fun y => nsq w (Λ.err σ (Yr y) u))
      (fun _ => nsq_nonneg hw _) i q n
    have b := mul_le_mul_of_nonneg_left (hTr σ q (n + 1) u) hd0.le
    simp only [T]
    nlinarith
  calc tS stop (fun y => fstD hw Λ Yr y u ^ 2) q n
      ≤ tS stop (fun y => K * ∑ k, nsq w (T y k u)) q n := by
        refine tS_mono _ fun x _ _ => ?_
        have := sumSN_sq_le hw univ (T (q ++ x)) u
        rw [hcard] at this
        exact this
    _ = K * ∑ k, tS stop (fun y => nsq w (T y k u)) q n := by
        rw [tS_mul_left, tS_sum]
    _ ≤ K * ∑ _k : Bool × Fin d, d * β ^ 2 * nsq w u := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hterm k) (by positivity)
    _ = K ^ 2 * (d * β ^ 2) * nsq w u := by
        rw [sum_const, card_univ, card_fstIx, nsmul_eq_mul]
        simp only [K]; push_cast; ring

/-- The adjoint row operator of `fstRow`: `h_i^θ K̃^{*,¬σ}_i`. -/
lemma fstRow_opS (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (σ : Bool) (Yr : Word d → ι → ℝ)
    (h : Word d → Fin d → ℝ) (y : Word d) (i : Fin d) (u : ι → ℂ) :
    (fstRow hw Λ σ Yr h y).opS i u = ((h y i ^ thetaF d : ℝ) : ℂ) • Λ.Lr (!σ) (KstS d Yr y i) u :=
  secRow_opS Λ σ _ _ _ _ _ y i u

/-- **S8.17**: the tilted first-factor rows satisfy the hypotheses of Lemma 7.1 with fixed
constants. -/
theorem first_RHyp (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (σ : Bool)
    {Yr : Word d → ι → ℝ} (hYr : ∀ y x, Yr y x ∈ Set.Icc (0 : ℝ) 2) {β : ℝ}
    (hTr : TrialSub Λ Yr β) {Cp γ1 : ℝ} (hγ1 : 0 ≤ γ1)
    (hγ : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2) (hPert : FstPert hw Λ σ Yr Cp γ1)
    (stop : Word d → Bool) {E : Word d → ℝ} (hE01 : ∀ y, E y = 0 ∨ E y = 1) (v : Word d)
    (n : ℕ) :
    RHyp w (max (C1F d) Cp) (c1F d) γ1 stop (fstRow hw Λ σ Yr (tilt stop E v n)) v n where
  w_nonneg := hw
  car x _ u := (fst_car hd hw Λ hTr stop _ _ u).trans
    (mul_le_mul_of_nonneg_right hγ (nsq_nonneg hw u))
  row x hx hs := by
    have hE : ∀ y, 0 ≤ E y := fun y => by rcases hE01 y with h | h <;> rw [h] <;> norm_num
    set h := tilt stop E v n (v ++ x) with hhdef
    have hm : slotAvg h = 1 := by
      unfold slotAvg; rw [tilt_sum stop hd v x n hx hs]; exact div_self (d_pos hd).ne'
    have h0 : ∀ i, 0 ≤ h i := fun i => tilt_nonneg stop hE v n _ i
    have hD : ∀ i, h i ≤ d := fun i => tilt_le_d stop hd hE v x n hx hs i
    have hp := (hPert (v ++ x) h h0 hD hm).mono hw (le_max_right (C1F d) Cp) hγ1
    have hz : ∀ y, Box (refCh Yr (v ++ x) y) := fun y j => hYr _ y
    have hB : ∀ y, fstB Yr (tilt stop E v n) (v ++ x) y ^ 2 = var (refCh Yr (v ++ x) y) + var h :=
      fun y => Real.sq_sqrt (add_nonneg (var_nonneg _) (var_nonneg _))
    exact {
      K_nonneg := fun i y => by
        simp only [fstRow, secRow]
        exact mul_nonneg (Real.rpow_nonneg (h0 i) _)
          ((kappa0_pos hd).le.trans (KstS_ge hd hYr _ i y))
      B_nonneg := fun y => Real.sqrt_nonneg _
      row1 := fun y => by
        simp only [Row.K2, fstRow, secRow]
        rw [hB y]
        exact first_row1 hd (hz y) hm h0 hD
      row2 := fun i y => by
        simp only [Row.Kbar, fstRow, secRow]
        rw [hB y]
        refine (first_row2 hd (hz y) hm h0 hD i).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (add_nonneg (var_nonneg _) (var_nonneg _))
      adj := fun i u z => secRow_adj Λ σ _ _ _ _ _ _ i u z
      pert1 := hp.pert1
      pert2 := hp.pert2 }

/-- **S8.18 (first product; paper (eq:event), first bound).** For every stopped tree
`(stop, v, n)`, event `E` (`{0,1}`-valued at terminal nodes) and sign `s`:
`E[𝟙_E ‖(∏ K̃^{*,s}) u‖²] ≤ p^{2θ} C_E ‖u‖²`, `p = P(E)`. -/
theorem first_event (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {Yr : Word d → ι → ℝ} (hYr : ∀ y x, Yr y x ∈ Set.Icc (0 : ℝ) 2) {β : ℝ}
    (hTr : TrialSub Λ Yr β) {Cp γ1 : ℝ} (hγ1 : 0 ≤ γ1)
    (hγ : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2) (hPert : FstPert hw Λ (!s) Yr Cp γ1)
    (stop : Word d → Bool) {E : Word d → ℝ} (hE01 : ∀ y, E y = 0 ∨ E y = 1) (v : Word d)
    (n : ℕ) (hsm : T71Small n (max (C1F d) Cp) (c1F d) γ1) (u : ι → ℂ) :
    tE stop (fun y => E y * nsq w (fwdProc Λ s (KstS d Yr) v u y)) v n ≤
      condP stop E v n v ^ (2 * thetaF d) * CE d Cp * nsq w u := by
  have hRH := first_RHyp hd hw Λ (!s) hYr hTr hγ1 hγ hPert stop hE01 v n
  have h := second_event hd hw Λ (!s) stop hE01 (KstS d Yr) (KstS d Yr)
    (fstB Yr (tilt stop E v n)) (fstD hw Λ Yr) (thetaF_pos hd) v n hRH
    ((one_le_C1F hd).trans (le_max_left _ _)) (c1F_pos hd) (c1F_le_one hd) hγ1 hsm u
  rw [Bool.not_not] at h
  exact h

/-- S8.18 with `p ≤ 1`: `E[𝟙_E ‖(∏ K̃^{*,s}) u‖²] ≤ C_E ‖u‖²`. -/
theorem first_event_one (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {Yr : Word d → ι → ℝ} (hYr : ∀ y x, Yr y x ∈ Set.Icc (0 : ℝ) 2) {β : ℝ}
    (hTr : TrialSub Λ Yr β) {Cp γ1 : ℝ} (hγ1 : 0 ≤ γ1)
    (hγ : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2) (hPert : FstPert hw Λ (!s) Yr Cp γ1)
    (stop : Word d → Bool) {E : Word d → ℝ} (hE01 : ∀ y, E y = 0 ∨ E y = 1) (v : Word d)
    (n : ℕ) (hsm : T71Small n (max (C1F d) Cp) (c1F d) γ1) (u : ι → ℂ) :
    tE stop (fun y => E y * nsq w (fwdProc Λ s (KstS d Yr) v u y)) v n ≤ CE d Cp * nsq w u := by
  have h := first_event hd hw Λ s hYr hTr hγ1 hγ hPert stop hE01 v n hsm u
  have hNE : NeZero d := ⟨by omega⟩
  have hE : ∀ y, 0 ≤ E y := fun y => by rcases hE01 y with h | h <;> rw [h] <;> norm_num
  have hE1 : ∀ y, E y ≤ 1 := fun y => by rcases hE01 y with h | h <;> rw [h] <;> norm_num
  have hp0 : 0 ≤ condP stop E v n v := condP_nonneg stop hE v n v
  have hp1 : condP stop E v n v ≤ 1 := by
    unfold condP
    have := tE_mono stop (g := E) (g' := fun _ => (1 : ℝ)) (v := v)
      (n := n + v.length - v.length) (fun x _ _ => hE1 _)
    rwa [tE_const] at this
  have hpp : condP stop E v n v ^ (2 * thetaF d) ≤ 1 :=
    Real.rpow_le_one hp0 hp1 (by have := thetaF_pos hd; positivity)
  have hCE : 0 ≤ CE d Cp * nsq w u := mul_nonneg (by linarith [one_le_CE hd Cp]) (nsq_nonneg hw u)
  calc _ ≤ condP stop E v n v ^ (2 * thetaF d) * CE d Cp * nsq w u := h
    _ = condP stop E v n v ^ (2 * thetaF d) * (CE d Cp * nsq w u) := by ring
    _ ≤ 1 * (CE d Cp * nsq w u) := mul_le_mul_of_nonneg_right hpp hCE
    _ = _ := one_mul _

end CriticalCounting.Walks.Prop31.Sec8
