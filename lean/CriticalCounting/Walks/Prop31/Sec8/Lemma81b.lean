import CriticalCounting.Walks.Prop31.Sec8.Second

/-!
# Sec8/Lemma81b: Lemma 8.1 with the second-factor rows verified (B3 S8.21 (row) inside)

Lane L8. Same statement as `lemma81` (paper Lemma 8.1, (eq:sharing)), but the hypothesis "the
tilted second-factor rows satisfy Lemma 7.1" is split into
* (eq:row) — **proved** here (`second_row1`, `second_row2` with the tilts of `Tilt.lean`,
  diagonal row `Q_i = (1-J²) b_i / K_i(π b)`, `B² = B_0² + J + Var h`, constants `c₂ = c2S d σ₁`,
  `C₂ = C2S d`) and the adjoint relation (`secRow_adj`);
* (eq:pert) — `hPert2`, the analytic observation applied to `h_i^{σ₁}(1-J²) b_i/K_i(πb + πω)`
  (cross-lane, L7; offsets `y-y_*, y'-y_*, J, ω` with free centred `ω`, review m4);
* (eq:car) — `hCar2`, which is S8.23 (§8-internal; uses S8.10, S8.20, S8.22): **OPEN** here.

`second_RHyp` assembles L4's `RHyp` for the tilted second-factor rows from these.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real
open CriticalCounting CriticalCounting.AngularLoss CriticalCounting.AngularLoss.RealPair

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ}

lemma c2S_pos (hd : 2 ≤ d) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) : 0 < c2S d σ := by
  unfold c2S
  have := cQ_pos hd; have := d_pos hd
  have : 0 < 1 - 2 * σ := by linarith
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

lemma c2S_le_one (hd : 2 ≤ d) (σ : ℝ) : c2S d σ ≤ 1 := by
  unfold c2S
  have := cQ_le hd; have := cQ_pos hd
  exact (min_le_left _ _).trans (by linarith)

lemma one_le_C2S (hd : 2 ≤ d) : 1 ≤ C2S d := by
  unfold C2S
  have := d_pos hd; have := CQ_pos hd
  nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg (CQ d))]

/-- The tilted second-factor rows satisfy `RHyp` given (eq:pert) and (eq:car). -/
theorem second_RHyp (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {P : CmpData d ι} (H : CmpHyp P) {E : Word d → ℝ} (hE01 : ∀ y, E y = 0 ∨ E y = 1)
    (Q : Word d → Fin d → ι → ℝ) (D : Word d → Seminorm ℂ (ι → ℂ)) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1 / 2) (v : Word d) (n : ℕ) {Cp2 γ2 : ℝ} (hγ2 : 0 ≤ γ2)
    (hPert2 : ∀ x : Word d, x.length < n → P.stop (v ++ x) = false →
      PertHyp w Cp2 γ2 (secRow Λ s Q (QdS P) (fun y i => tilt P.stop E v n y i ^ σ)
        (BS P (tilt P.stop E v n)) D (v ++ x)))
    (hCar2 : ∀ x : Word d, x.length ≤ n → ∀ u : ι → ℂ,
      tS P.stop (fun y => (secRow Λ s Q (QdS P) (fun y i => tilt P.stop E v n y i ^ σ)
        (BS P (tilt P.stop E v n)) D y).D u ^ 2) (v ++ x) (n - x.length) ≤ γ2 ^ 2 * nsq w u) :
    RHyp w (max (C2S d) Cp2) (c2S d σ) γ2 P.stop
      (secRow Λ s Q (QdS P) (fun y i => tilt P.stop E v n y i ^ σ)
        (BS P (tilt P.stop E v n)) D) v n where
  w_nonneg := hw
  car := hCar2
  row x hx hs := by
    have hE : ∀ y, 0 ≤ E y := fun y => by rcases hE01 y with h | h <;> rw [h] <;> norm_num
    set h := tilt P.stop E v n (v ++ x)
    have hm : slotAvg h = 1 := by
      unfold slotAvg; rw [tilt_sum P.stop hd v x n hx hs]; exact div_self (d_pos hd).ne'
    have h0 : ∀ i, 0 ≤ h i := fun i => tilt_nonneg P.stop hE v n _ i
    have hD : ∀ i, h i ≤ d := fun i => tilt_le_d P.stop hd hE v x n hx hs i
    have hp := (hPert2 x hx hs).mono hw (le_max_right (C2S d) Cp2) hγ2
    have hBsq : ∀ y, (BS P (tilt P.stop E v n) (v ++ x)) y ^ 2 = B0sq (P.ch1 (v ++ x) y) (P.ch2 (v ++ x) y) +
        P.J (v ++ x) y + var h := fun y =>
      Real.sq_sqrt (add_nonneg (add_nonneg (B0sq_nonneg _ _) (H.J_nonneg _ _)) (var_nonneg _))
    exact {
      K_nonneg := fun i y => by
        simp only [secRow]
        refine mul_nonneg (Real.rpow_nonneg (h0 i) _) ?_
        rcases H.J01 (v ++ x) y with hJ | hJ
        · rw [QdS_J0 hJ]
          exact (ratio_chord_bounds hd (H.ch1_box _ y) (H.ch2_box _ y) i).1
        · rw [QdS_J1 hJ]
      B_nonneg := fun y => Real.sqrt_nonneg _
      row1 := fun y => by
        simp only [Row.K2, secRow]
        have := second_row1 hd H hσ0 hσ1 hm h0 hD (v ++ x) y
        unfold BS at hBsq ⊢
        rw [hBsq y]; exact this
      row2 := fun i y => by
        simp only [Row.Kbar, secRow]
        have := second_row2 hd H hσ0 (by linarith) hm h0 hD (v ++ x) y i
        refine this.trans ?_
        unfold BS at hBsq ⊢
        rw [hBsq y]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (add_nonneg (add_nonneg (B0sq_nonneg _ _) (H.J_nonneg _ _)) (var_nonneg _))
      adj := fun i u z => secRow_adj Λ s Q (QdS P) _ _ D _ i u z
      pert1 := hp.pert1
      pert2 := hp.pert2 }

/-- **Lemma 8.1 (eq:sharing)** with the second-factor rows verified: the remaining hypotheses on the
second factor are its (eq:pert) (analytic observation, cross-lane) and its (eq:car) (S8.23, OPEN). -/
theorem lemma81_split (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    {κ : Type*} (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    (Kst Q : κ → Word d → Fin d → ι → ℝ) (hfac : ∀ j y i, (P j).Kch y i = Kst j y i * Q j y i)
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    {σ1 Cp2 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2) (D2 : κ → Word d → Seminorm ℂ (ι → ℂ))
    (hPert2 : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      PertHyp w Cp2 γ2 (secRow Λ s (Q j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n)) (D2 j) x))
    (hCar2 : ∀ j ∈ J, ∀ x : Word d, x.length ≤ n → ∀ u : ι → ℂ,
      tS (P j).stop (fun y => (secRow Λ s (Q j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n)) (D2 j) y).D u ^ 2) x (n - x.length)
        ≤ γ2 ^ 2 * nsq w u)
    (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n (max (C2S d) Cp2) (c2S d σ1) γ2)
    {PF : ℝ} (u : ι → ℂ)
    (hFs : ∑ j ∈ J, tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ s (Kst j) [] u y)) [] n
      ≤ PF * nsq w u)
    (h : κ → ℝ) (hh : ∀ j ∈ J, 0 ≤ h j) {a δ εc : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 < δ)
    (hp : ∀ j ∈ J, tE (P j).stop (tgt j) [] n ≤ h j / a)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) Cp2 / c2S d σ1) * a⁻¹ *
        δ ^ (2 * σ1 - 1) * PF) * nsq w u := by
  refine lemma81 hd hw Λ s J P H hβ h1 h2 hJ hAO hγ0 hγ n hsmall Kst Q (fun j => QdS (P j)) hfac
    tgt ct htgt hct hclass hσ hσ1.le (fun j => BS (P j) (tilt (P j).stop (tgt j) [] n)) D2
    (fun j hj => ?_) ((one_le_C2S hd).trans (le_max_left _ _)) (c2S_pos hd hσ hσ1)
    (c2S_le_one hd σ1) hγ2 hsm2 u hFs h hh ha ha1 hδ hp hPc hcut
  exact second_RHyp hd hw Λ s (H j) (htgt j) (Q j) (D2 j) hσ hσ1 [] n hγ2
    (fun x hx hs => by simpa using hPert2 j hj x hx (by simpa using hs))
    (fun x hx u' => by simpa using hCar2 j hj x hx u')

end CriticalCounting.Walks.Prop31.Sec8
