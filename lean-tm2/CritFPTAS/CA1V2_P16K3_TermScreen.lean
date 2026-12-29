import CritFPTAS.CA1V2_P16_alt_agy_EuFull
import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom

/-! The complex (U2) gate on actual terminal rows and the shifted scores.
A low correction vanishes unless the forward cap lies below the threshold.
The high level uses the original gate, with no loss from separately estimating
its two indicators. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Terminal
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words ConcreteD
open P16 altAgy altAgy.ShiftedN15 SCStops
open Probe3LEVELS (ind ind_nonneg ind_true ind_false)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

section Screen
variable {Ω ι Λ Y Ex P K : Type} [Fintype Λ] (X : Sys Ω ι Λ Y Ex P K)
  (i : ι) (M N CB m : ℕ)

/-- A single low correction fits the full low-depth square, even when
the forward cap is infinite or the two deterministic caps coincide. -/
theorem low_le (β : ℝ) (hm : m ∈ X.sizes) (ℓ : ℕ) (A : ℕ → ℂ)
    {B : ℝ} (hA : ∀ n, ‖A n‖ ≤ B) :
    ‖(SC.KID.RowSplitKind.u2 A (X.rho i) (X.S i) ℓ (Ng M N (gOf CB m)) (X.R i)).termVal
      0 .u2lo‖ ≤ B * Real.exp (β * m) * X.dlo CB M N β i := by
  let n := Ng M N (gOf CB m)
  have hB := (norm_nonneg _).trans (hA 0)
  have hz : 0 ≤ B * Real.exp (β * m) * X.dlo CB M N β i :=
    mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  change ‖if X.rho i < n then A (X.rho i) - (if X.S i < n then A (X.S i) else A ℓ) else 0‖ ≤ _
  by_cases hρ : X.rho i < n
  · rw [if_pos hρ]
    by_cases hF : X.F i < (n : ℕ∞)
    · have hterm : Real.exp (-(β * m)) ^ 2 ≤ ∑ k ∈ X.sizes, Real.exp (-(2 * β * k)) *
          ind (X.F i < ((Ng M N (gOf CB k) : ℕ) : ℕ∞)) := by
        have hs := single_le_sum (f := fun k : ℕ => Real.exp (-(2 * β * k)) *
          ind (X.F i < ((Ng M N (gOf CB k) : ℕ) : ℕ∞)))
          (fun k _ => mul_nonneg (Real.exp_pos _).le (ind_nonneg _)) hm
        dsimp only [n] at hF
        rw [ind_true hF, mul_one] at hs
        refine le_trans (le_of_eq ?_) hs
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hs := Real.sqrt_le_sqrt hterm
      rw [Real.sqrt_sq (Real.exp_pos _).le] at hs
      have ha : ‖if X.S i < n then A (X.S i) else A ℓ‖ ≤ B := by split <;> exact hA _
      calc
        _ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hA _) ha)
        _ = B * Real.exp (β * m) * (2 * Real.exp (-(β * m))) := by
          rw [Real.exp_neg]
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num))
          (mul_nonneg hB (Real.exp_pos _).le)
    · have he : X.rho i = X.S i := by
        by_contra hne
        apply hF
        rw [X.F_eq_of_rho_lt_S i (lt_of_le_of_ne (X.rho_le_S _) hne)]
        exact_mod_cast hρ
      rw [if_pos (show X.S i < n by rwa [← he]), he, sub_self, norm_zero]
      exact hz
  · rw [if_neg hρ, norm_zero]
    exact hz

/-- Pointwise (U2) high-level estimate using the actual sign of the gate. -/
theorem high_le (σ : Ω) (g n j : ℕ) (A : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ‖A j - A (j+1)‖ ≤ B * ∑ y ∈ X.obs i g, |X.dt y j σ|) :
    ‖(SC.KID.RowSplitKind.u2 A (X.rho i) (X.S i) (X.ell i g σ) n (X.R i)).termVal
      0 (.u2hi j)‖ ≤ B * X.Lsc i g j σ := by
  have hz : 0 ≤ B * ∑ y ∈ X.obs i g, |X.dt y j σ| :=
    mul_nonneg hB (sum_nonneg fun _ _ => abs_nonneg _)
  simp only [SC.KID.RowSplitKind.termVal, Sys.Lsc, Sys.gate]
  rw [← mul_assoc]
  by_cases ha : n ≤ X.rho i
  · rw [if_pos ha]
    by_cases hρ : X.rho i ≤ j <;> by_cases he : X.ell i g σ ≤ j <;>
      simp [ind, hρ, he, hA]
    exact (norm_sub_rev _ _).le.trans hA
  · rw [if_neg ha, norm_zero]
    exact mul_nonneg hz (abs_nonneg _)

/-- All high levels of a single trajectory size are paid by the same shifted square. -/
theorem sum_high_le (memp : m ∈ X.sizes) (σ : Ω) {κ κ₁ B : ℝ} (hκ : 2*κ < κ₁)
    (hB : 0 ≤ B) (W : ℕ → ℂ)
    (hw : ∀ j ∈ Ico (Ng M N (gOf CB m)) (X.R i), ‖W j‖ ≤ B * X.Lsc i (gOf CB m) j σ) :
    ∑ j ∈ Ico (Ng M N (gOf CB m)) (X.R i), Real.exp (κ * j) * ‖W j‖ ≤
      B * (cKap κ κ₁ * Real.sqrt (X.hiSq CB M N κ₁ i σ)) := by
  let s := Ico (Ng M N (gOf CB m)) (X.R i)
  have hls (j : ℕ) : 0 ≤ X.Lsc i (gOf CB m) j σ :=
    mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hin : ∑ j ∈ s, Real.exp (κ₁ * j) * X.Lsc i (gOf CB m) j σ ^ 2 ≤
      X.hiSq CB M N κ₁ i σ :=
    single_le_sum (f := fun k : ℕ => ∑ j ∈ Ico (Ng M N (gOf CB k)) (X.R i),
      Real.exp (κ₁ * j) * X.Lsc i (gOf CB k) j σ ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) memp
  calc
    _ ≤ B * ∑ j ∈ s, Real.exp (κ * j) * X.Lsc i (gOf CB m) j σ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hw j hj) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left ((wcs_exp s _ hls hκ).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hin) (cKap_nonneg _ _))) hB

end Screen

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "D" => (D6.observed x L₀ p η)
local notation "α₀" => (auxSrc hd Q ε h x w (D6.Draw.status D))
set_option quotPrecheck false in
local notation "X₀" => (shSys hd Q ε h x (D0.layout hd ε).Dc (x.t + 2 * Fintype.card x.V + 4) w (D6.Draw.status D))
local notation "A₀" => (D6.actual x w L₀ (D6.Draw.status D))
local notation "B₀" => (D6.auxiliary x w L₀ (D6.Draw.status D))
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))

def size (r : RowD) : ℕ := r.traj + (r.alt.map Prod.fst).getD 0

theorem mem_sizes (i : (α₀).ι) (r : RowD) (hsize : size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    size r ∈ (X₀).sizes :=
  mem_image.mpr ⟨(i, ⟨size r, Nat.lt_succ_of_le hsize⟩), mem_univ _, rfl⟩

theorem lowRange_eq (r : RowD) :
    D4.lowRange L₀ r = Ng (D0.stopSlope hd) (Nst_sh hd ε) (gOf 3 (size r)) := by
  unfold D4.lowRange
  rw [firstLevel_plan_eq]
  rfl

theorem agree (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    D6.book x w i.1 = some a ∧ D6.weight x w i.1 (some a) ≠ 1 := by
  have hn : D6.weight x w i.1 (D6.book x w i.1) ≠ 1 := of_decide_eq_false (mem_filter.mp i.2).2
  rw [D6.book_weight, D6.physical_placed x w i.1 a ha] at hn
  exact ⟨(D6.book_eq x w i.1 a ha (by rwa [ha])).symm.trans ha, hn⟩

theorem row_R (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) :
    (A₀).F.R i.1 = (X₀).R i := by
  change SCTransport.rIdx d (D6.weight x w i.1 (D6.physical x w i.1)) =
    SCTransport.rIdx d (D6.weight x w i.1 (D6.book x w i.1))
  rw [ha, (agree hd Q ε h p x w η i a ha).1]

theorem row_rho (hw : (x.P.bareRun w).isSome) (i : (α₀).ι) (a : D6.Label d)
    (ha : D6.physical x w i.1 = some a) : D6.cap x w L₀ A₀ i.1 = (X₀).rho i := by
  unfold D6.cap Geo3.rhoN4
  rw [D6.vertex_eq x w hw, row_R hd Q ε h p x w η i a ha]
  have hp : (A₀).F.pos i.1 = ((α₀).rows.pos i) := by
    change ((D6.physical x w i.1).map Prod.fst).getD i.1.st =
      ((D6.book x w i.1).map Prod.fst).getD i.1.st
    rw [ha, (agree hd Q ε h p x w η i a ha).1]
  rw [hp]
  rfl

theorem row_S (hw : (x.P.bareRun w).isSome) (i : (α₀).ι) (a : D6.Label d)
    (ha : D6.physical x w i.1 = some a) (r : RowD) (hpos : r.pos = a.1) :
    (min ((A₀).F.R i.1 : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat =
      (X₀).S i := by
  have hp : r.pos = (α₀).rows.pos i := by
    change r.pos = ((D6.book x w i.1).map Prod.fst).getD i.1.st
    rw [(agree hd Q ε h p x w η i a ha).1, hpos]
    rfl
  rw [D6.vertex_eq x w hw, row_R hd Q ε h p x w η i a ha, hp]
  rfl

theorem row_ell (i : (α₀).ι) (a : D6.Label d)
    (ha : D6.physical x w i.1 = some a) (g : ℕ) :
    D8.first L₀ p x w Y₀ i.1 g ((A₀).F.R i.1) (g + (L₀).block.Dc) =
      (X₀).ell i g (η.1, η.2.1) :=
  (firstAux_eq_D8_first hd x w L₀ Y₀ g (g + (L₀).block.Dc) i.1 a ha i.2).symm


/-- The shifted system observes precisely the descendants used by (U1),
with no overcount from the injection into the product index. -/
theorem row_obs (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a)
    (hn : ¬ (A₀).short i.1 = true) (g j : ℕ) :
    ∑ y ∈ (D6.cut x w i.1 (some a)).S.filter (fun y => y.length ≤ g + (L₀).block.Dc),
      |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { (A₀).F with y := fun _ => y } j
        (i.1,k) (bv (D).redraw)| =
      ∑ y ∈ (X₀).obs i g, |(X₀).dt y j (η.1, η.2.1)| := by
  have hb := (agree hd Q ε h p x w η i a ha).1
  have hp := ha.trans hb.symm
  have hn' : ¬ (B₀).short i.1 = true := by
    simpa only [D6.actual, D6.auxiliary, D6.represent, hp] using hn
  have he : (X₀).obs i g = (((D6.cut x w i.1 (some a)).S).filter
      fun y => y.length ≤ g + (L₀).block.Dc).image (fun y => (i,y)) := by
    change (if (B₀).short i.1 then ∅ else
      (((D6.cut x w i.1 (D6.book x w i.1)).S).filter fun y => y.length ≤ g + (L₀).block.Dc).image
        (fun y => (i,y))) = _
    rw [if_neg hn', hb]
  rw [he, Finset.sum_image (fun _ _ _ _ he => (Prod.mk.inj he).2)]
  refine sum_congr rfl fun y _ => ?_
  apply congrArg (fun t : ℝ => |t|)
  simp only [SCLevels.rowS]
  erw [SCLevels.chg3_sum]
  simp only [Sys.dt, shSys, auxRawSys, sysOf, auxSrc, SCLevels.LvRows.apre, apreY,
    D6.actual, D6.auxiliary, D6.represent, D6.frame, hp, D6.observed, D6.draw, Hid2.drop]

def lowPrice (r : RowD) : ℝ :=
  outputConst d * C_altDiff hd ε h *
    SC.Proj.dpow (d - 1) (ConcreteCA1.L.alphaK5T d (D0.small hd ε) * (1 - etaAlt) *
      ((D4.mainLeg r).length - 2 : ℕ)) *
    Real.exp (-(cAlt d * ((r.alt.map Prod.fst).getD 0 : ℝ)))

/-- Actual matrix-stripped terminal low correction, including the alternative decay. -/
theorem unit_low (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) (I : IRec2 d) (r : RowD)
    (hch : r.ch = .phys ∨ r.ch = .aux ∨ r.ch = .mat) (hterm : r.term = .u2lo)
    (i : (α₀).ι) (a : D6.Label d) (ha : D6.physical x w i.1 = some a) (hpos : r.pos = a.1)
    (hsz : size r ≤ x.t + 2 * Fintype.card x.V + 4) :
    ‖unitBefore L₀ p x w η I r i.1‖ ≤ lowPrice hd ε h r * Real.exp (D0.beta hd ε * size r) *
      (X₀).dlo 3 (D0.stopSlope hd) (Nst_sh hd ε) (D0.beta hd ε) i := by
  let A := fun n => unitAtDepth L₀ p x w η I r i.1 n none
  let g := gOf 3 (size r)
  let ℓ := D8.first L₀ p x w Y₀ i.1 g ((A₀).F.R i.1) (g + (L₀).block.Dc)
  have hA (n : ℕ) : ‖A n‖ ≤ lowPrice hd ε h r :=
    unitAtDepth_short_sharp_le hd Q ε h p x ht w hw η hη I r hch i.1 n
  have hc : unitBefore L₀ p x w η I r i.1 =
      if (A₀).short i.1 then 0 else
        (SC.KID.RowSplitKind.u2 A (D6.cap x w L₀ A₀ i.1)
          ((min ((A₀).F.R i.1 : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm r.pos)).toNat)
          ℓ (D4.lowRange L₀ r) ((A₀).F.R i.1)).termVal 0 .u2lo := by
    rcases hch with he | he | he <;>
      simp only [unitBefore, he, hterm, reduceCtorEq, ↓reduceIte] <;> rfl
  rw [hc, row_rho hd Q ε h p x w η hw i a ha, row_S hd Q ε h p x w η hw i a ha r hpos,
    row_R hd Q ε h p x w η i a ha, lowRange_eq hd Q ε h r]
  have hl := low_le X₀ i (D0.stopSlope hd) (Nst_sh hd ε) 3 (size r) (D0.beta hd ε)
    (mem_sizes hd Q ε h p x w η i r hsz) ℓ A hA
  split
  · rw [norm_zero]
    exact (norm_nonneg _).trans hl
  · exact hl

end CritFPTAS.CA1V2J.P16.P16K3.Terminal
end
