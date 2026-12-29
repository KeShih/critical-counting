import CritFPTAS.CA1V2_P16_alt_agy_EuFull
import CritFPTAS.CA1V2_P16_alt_agy_U6Diff

/-! At a stop the actual U4 correction is the gate times the numerical difference.
The observations in U6 agree with the observations in EuFull. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
variable (η : D6.Sample (plan hd Q ε h) p x)
local notation "Y₀" => (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x))
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "q₀" => (Prod.fst η, Prod.fst (Prod.snd η))
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "A₀" => (D6.actual x w L₀ s₀)
local notation "B₀" => (D6.auxiliary x w L₀ s₀)
variable (i : (auxSrc hd Q ε h x w (D6.observed x (plan hd Q ε h) p η).status).ι)

lemma nonstat {a : D6.Label d} (ha : D6.physical x w i.1 = some a) :
    D6.weight x w i.1 (some a) ≠ 1 := by
  have hn : D6.weight x w i.1 (D6.book x w i.1) ≠ 1 := of_decide_eq_false (mem_filter.mp i.2).2
  rw [D6.book_weight, D6.physical_placed x w i.1 a ha] at hn
  exact hn

lemma booked {a : D6.Label d} (ha : D6.physical x w i.1 = some a) :
    D6.physical x w i.1 = D6.book x w i.1 :=
  D6.book_eq x w i.1 a ha (ha.symm ▸ nonstat hd Q ε h p x w η i ha)

lemma row_depth {a : D6.Label d} (ha : D6.physical x w i.1 = some a) :
    (A₀).F.R i.1 = (X₀).R i := by
  change (A₀).F.R i.1 = (B₀).F.R i.1
  simp only [D6.actual, D6.auxiliary, D6.represent, D6.frame, LvRows.R,
    booked hd Q ε h p x w η i ha]

lemma row_cap (hw : (x.P.bareRun w).isSome) {a : D6.Label d} (ha : D6.physical x w i.1 = some a) :
    D6.cap x w L₀ A₀ i.1 = (X₀).rho i := by
  simp only [D6.cap, D6.vertex_eq x w hw, Geo3.rhoN4, SCStops.Sys.rho, shSys,
    auxRawSys, sysOf, auxSrc, D6.actual, D6.auxiliary, D6.represent, D6.frame, LvRows.R,
    booked hd Q ε h p x w η i ha]

lemma row_first {a : D6.Label d} (ha : D6.physical x w i.1 = some a) (g : ℕ) :
    D8.first L₀ p x w Y₀ i.1 g ((A₀).F.R i.1) g = (X₀).ell i g q₀ :=
  (firstAux_eq_D8_first hd x w L₀ Y₀ g g i.1 a ha i.2).symm

lemma row_dt {a : D6.Label d} (ha : D6.physical x w i.1 = some a) (r : ℕ) (y : Wd d) :
    (∑ k : Fin 3, rowS x.P.GS (bbOf x.P w) { (A₀).F with y := fun _ => y } r (i.1,k)
          (bv η.2.1)) = (X₀).dt (i,y) r q₀ := by
  unfold rowS
  simp only [LvRows.apre, D6.actual, D6.represent, D6.frame, booked hd Q ε h p x w η i ha]
  exact chg3_sum x.P.GS d _ _ _ _ r (bv η.2.1)

lemma row_obs {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (B₀).short i.1 = false) (g r : ℕ) :
    (∑ y ∈ (D6.cut x w i.1 (some a)).S.filter (fun y => y.length ≤ g),
      |∑ k : Fin 3, rowS x.P.GS (bbOf x.P w) { (A₀).F with y := fun _ => y } r (i.1,k)
          (bv η.2.1)|) =
      ∑ z ∈ (X₀).obs i g, |(X₀).dt z r q₀| := by
  have hob : (X₀).obs i g =
      ((D6.cut x w i.1 (some a)).S.filter (fun y => y.length ≤ g)).image (fun y => (i,y)) := by
    have hT : (B₀).F.T i.1 = D6.cut x w i.1 (some a) := by
      change D6.cut x w i.1 (D6.book x w i.1) = _
      rw [← booked hd Q ε h p x w η i ha, ha]
    simp only [shSys, hlong, Bool.false_eq_true, if_false, hT, add_zero]
  rw [hob, sum_image (fun a _ b _ hab => (Prod.mk.inj hab).2)]
  exact sum_congr rfl fun y _ => congrArg abs (row_dt hd Q ε h p x w η i ha r y)

variable (I : IRec2 d) (b : RowD)
local notation "g₀" => (D5.stopGap I.base b.pos)
local notation "A₁" => (unitAtDepth L₀ p x w η I b (Subtype.val i))

/-- The numerical coefficient selected by a stop at level r, with the actual D8 gap. -/
def correction (r : ℕ) : ℂ :=
  let ρ := D6.cap x w L₀ A₀ i.1
  let R := (A₀).F.R i.1
  let ℓ := D8.first L₀ p x w Y₀ i.1 g₀ R g₀
  (SC.KID.RowSplitKind.u4 (fun n => A₁ n none) ρ ℓ R).termVal 0 (.u4E 0 r)

local notation "E₁" => (correction hd Q ε h p x w η i I b)

lemma row_u4 (hc : b.ch = .stop) {g r : ℕ} (hb : b.term = .u4E g r) :
    unitBefore L₀ p x w η I b i.1 =
      if g = g₀ ∧ r < (A₀).F.R i.1 then E₁ r else 0 := by
  simp only [unitBefore, hc, hb, correction]

lemma correction_norm (hw : (x.P.bareRun w).isSome) {a : D6.Label d}
    (ha : D6.physical x w i.1 = some a) (r : ℕ) :
    ‖E₁ r‖ = ‖A₁ r none - A₁ (r+1) none‖ * |(X₀).gate i g₀ r q₀| := by
  simp only [correction, SC.KID.RowSplitKind.termVal, row_cap hd Q ε h p x w η i hw ha,
    row_first hd Q ε h p x w η i ha, SCStops.Sys.gate, Probe3LEVELS.ind]
  split_ifs <;> simp
  exact norm_sub_rev _ _

local notation "N₁" => (SCStops.Ng (D0.stopSlope hd) (D4.firstLevel L₀) g₀)
local notation "B₁" => (|D0.proj5 hd ε| * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g₀)

lemma at_depth_le (hc : b.ch = .stop) (r : ℕ) : ‖A₁ r none‖ ≤ B₁ := by
  unfold unitAtDepth
  simp only [hc]
  exact link_norm_early hd Q ε h p x _ _ _ g₀

lemma low_eq (hw : (x.P.bareRun w).isSome) {a : D6.Label d}
    (ha : D6.physical x w i.1 = some a) (r : ℕ) (hr : r < min N₁ ((X₀).R i)) :
    ‖E₁ r‖ = if (X₀).rho i ≤ r then ‖A₁ r none - A₁ (r+1) none‖ else 0 := by
  have hneg : ¬ (X₀).ell i g₀ q₀ ≤ r := not_le.mpr
    (lt_of_lt_of_le hr (min_le_firstAux hd x w L₀ s₀ N₁ (g₀+0) i.1 (bv η.2.1)))
  rw [correction_norm hd Q ε h p x w η i I b hw ha, SCStops.Sys.gate]
  simp only [Probe3LEVELS.ind, if_neg hneg]
  split_ifs <;> simp

theorem low_le (hw : (x.P.bareRun w).isSome) {a : D6.Label d}
    (ha : D6.physical x w i.1 = some a) (hc : b.ch = .stop)
    (r : ℕ) (hr : r < min N₁ ((X₀).R i)) :
    ‖E₁ r‖ ≤ if (X₀).rho i ≤ r then 2 * B₁ else 0 := by
  rw [low_eq hd Q ε h p x w η i I b hw ha r hr]
  split_ifs
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (at_depth_le hd Q ε h p x w η i I b hc _) (at_depth_le hd Q ε h p x w η i I b hc _))
  · exact le_rfl

lemma diff_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (B₀).short i.1 = false) (hc : b.ch = .stop)
    (r : ℕ) (hr : SCStops.Ng (L₀).M (D4.firstLevel L₀) g₀ ≤ r) :
    ‖A₁ r none - A₁ (r+1) none‖ ≤
      C_u6 hd ε h * thetaR2 hd ε ^ g₀ * ∑ z ∈ (X₀).obs i g₀, |(X₀).dt z r q₀| := by
  have hdiff := u6_diff_bound hd Q ε h p x ht w hw hs i.1 a ha (nonstat hd Q ε h p x w η i ha) g₀ r hr
  rw [← row_obs hd Q ε h p x w η i ha hlong]
  simp only [unitAtDepth, hc, D8.status, ha, union_idempotent]
  exact hdiff

theorem high_le (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (B₀).short i.1 = false) (hc : b.ch = .stop)
    (r : ℕ) (hr : SCStops.Ng (M_sh hd) (Nst_sh hd ε) g₀ ≤ r) :
    ‖E₁ r‖ ≤ C_u6 hd ε h * thetaR2 hd ε ^ g₀ * (X₀).Lsc i g₀ r q₀ := by
  have hr' : SCStops.Ng (L₀).M (D4.firstLevel L₀) g₀ ≤ r := by
    rw [firstLevel_plan_eq]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (stopSlope_le_M_sh hd)) _).trans hr
  rw [correction_norm hd Q ε h p x w η i I b hw ha, SCStops.Sys.Lsc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (diff_le hd Q ε h p x w η i I b ht hw hs ha hlong hc r hr') (abs_nonneg _)

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
