import CriticalCounting.Walks.Prop31.Sec8.HoloGlue4
import CriticalCounting.Walks.Prop31.Sec8.Stage81

/-!
# Sec8/HoloGlue5: the hypotheses `hPert2`, `hpertI`, `hpertj` of `lemma81_stage` from the analytic data

Lane L8 (analytic inputs of §8). Paper (§8, tex 676–680): "To prove (eq:event), multiply each
factor by `h_i^θ` or `h_i^{σ_1}` respectively … The analytic observation with `l = √Var h` proves
(eq:pert)."

`lemma81_stage` (`Stage81.lean`) carries
* `hPert2 : ∀ j ∈ J, ∀ x, x.length < n → (P j).stop x = false → PertHyp w Cp2 γ2 (secRow Λ s
  (S.Qst P j) (QdS (P j)) (tilt^{σ₁}) (BS (P j) tilt) (D2 j) x)`;
* `hpertI`, `hpertj : FstPert hw Λ (!s) Yr Cp1 γ1` for the stage references.

* **`hPert2_holo`** gives `hPert2` with `Cp2 = CSec d hd` and `D2 j y = secD hw Λ (P j)
  (S.refOf j (S.stage j y)) y`, from `IsSimLift`, `CmpHyp`, the reference boxes, `tgt ∈ {0,1}`,
  `σ₁ ∈ (0,1/2)`, and input closeness at the rows (`γ2 ≤ rS2 d hd / 4`): the chord inputs
  `OpLe w (Λ.err s (chordIn (P j) x ·)) γ2` and the lifted offsets `OpLe w (Λ.Lr s (wS …)) γ2`.
* **`fstPert_holo_not`**: `FstPert hw Λ (!s) Yr (CFst d hd) γ1` from `IsSimLift Λ s Ψ` (the sign
  used by `lemma81_stage`) and closeness `OpLe w (Λ.err (!s) (Yr (y·k))) γ1`, `γ1 ≤ rF d hd / 4`.

## Deviations

None.
-/

noncomputable section

namespace CriticalCounting.Walks.Prop31.Sec8.Holo

open Complex Set CriticalCounting CriticalCounting.AngularLoss CriticalCounting.Walks.Prop31.FC
open CriticalCounting.AngularLoss.Chord CriticalCounting.Walks.Prop31.Glue Transport

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- The stage references are angle systems with values in `[0,2]`. -/
lemma refOf_box (S : StageData d ι κ) {P : κ → CmpData d ι} (hYj : ∀ j, S.Yj j = (P j).Y1)
    (hboxI : ∀ I y x, S.YI I y x ∈ Icc (0 : ℝ) 2) (H : ∀ j, CmpHyp (P j)) (j : κ) (st : Stg κ) :
    ∀ y a, S.refOf j st y a ∈ Icc (0 : ℝ) 2 := by
  intro y a
  cases st with
  | inter I => exact hboxI I y a
  | indiv => simp only [StageData.refOf, hYj]; exact (H j).box1 y a

/-- **`lemma81_stage`'s `hPert2` from the formalized analytic data.** -/
theorem hPert2_holo (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j)) (S : StageData d ι κ)
    (hYj : ∀ j, S.Yj j = (P j).Y1) (hboxI : ∀ I y x, S.YI I y x ∈ Icc (0 : ℝ) 2)
    (tgt : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1) (n : ℕ) {σ1 : ℝ}
    (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2) {γ2 : ℝ} (hγ0 : 0 ≤ γ2) (hγ2 : γ2 ≤ rS2 d hd / 4)
    (hin : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      ∀ x', OpLe w (Λ.err s (chordIn (P j) x x')) γ2)
    (hω : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      ∀ k, OpLe w (Λ.Lr s (wS (P j) (S.refOf j (S.stage j x)) x k)) γ2) :
    ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      PertHyp w (CSec d hd) γ2 (secRow Λ s (S.Qst P j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n))
        (fun y => secD (fun a => (hw a).le) Λ (P j) (S.refOf j (S.stage j y)) y) x) := by
  intro j hj x hx hs
  have hYr := refOf_box S hYj hboxI H j (S.stage j x)
  have hE : ∀ y, 0 ≤ tgt j y := fun y => by rcases htgt j y with h | h <;> rw [h] <;> norm_num
  have hs' : (P j).stop ([] ++ x) = false := by simpa using hs
  have hsum := tilt_sum (P j).stop (E := tgt j) hd [] x n hx hs'
  rw [List.nil_append] at hsum
  have hm : slotAvg (tilt (P j).stop (tgt j) [] n x) = 1 := by
    unfold slotAvg; rw [hsum]; exact div_self (Sec8.d_pos hd).ne'
  have h0 : ∀ i, 0 ≤ tilt (P j).stop (tgt j) [] n x i := fun i =>
    tilt_nonneg (P j).stop hE [] n x i
  have hD : ∀ i, tilt (P j).stop (tgt j) [] n x i ≤ d := fun i => by
    have := tilt_le_d (P j).stop hd hE [] x n hx hs' i
    rwa [List.nil_append] at this
  have hQ : S.Qst P j x = QS (P j) (S.refOf j (S.stage j x)) x := rfl
  have hres := pertHyp_secRow_holo (h := tilt (P j).stop (tgt j) [] n x) (σ := σ1) hd hw hΨ
    (P j) (H j) hYr x hm h0 hD hσ (by linarith) (S.Qst P j) hQ
    (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1) rfl (tilt (P j).stop (tgt j) [] n) rfl
    (fun y => secD (fun a => (hw a).le) Λ (P j) (S.refOf j (S.stage j y)) y) rfl hγ0 hγ2
    (hin j hj x hx hs) (hω j hj x hx hs)
  exact hres

/-- **`FstPert` for the sign used by `lemma81_stage`** (`!s`, with `IsSimLift Λ s Ψ`). -/
theorem fstPert_holo_not (hd : 2 ≤ d) (hw : ∀ a, 0 < w a) {Λ : LiftSys ι w} {s : Bool}
    {Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι} (hΨ : IsSimLift Λ s Ψ)
    {Yr : Word d → ι → ℝ} (hYr : ∀ y a, Yr y a ∈ Icc (0 : ℝ) 2) {γ1 : ℝ} (hγ0 : 0 ≤ γ1)
    (hγ1 : γ1 ≤ rF d hd / 4)
    (hzw : ∀ (y : Word d) (k : Fin d), OpLe w (Λ.err (!s) (Yr (y ++ [k]))) γ1) :
    FstPert (fun a => (hw a).le) Λ (!s) Yr (CFst d hd) γ1 :=
  fstPert_holo hd hw (isSimLift_not hw hΨ) hYr hγ0 hγ1 hzw

end CriticalCounting.Walks.Prop31.Sec8.Holo
