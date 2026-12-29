import CritFPTAS.CA1V2_P16K3_Norm_cx_Prices
import CritFPTAS.CA1V2_P16_alt_agy_U6Diff
import CritFPTAS.CA1V2_P16_alt_agy_ShiftedN15
import CritFPTAS.CA1V2_P16_alt_agy_OptCount

/-!
# Uniform prices for the stopped menu

The levels below the first test have a deterministic bound per issuer by K5.
By choosing the scale before the instance they cost zero in the logarithmic
budget. Only the levels above the test need the shifted observations.
See stops.md (U5) and placement.md §2.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 altAgyR2 altAgy.ShiftedN15 ConcreteD

set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "s₀" => (D0.small hd ε)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (D4.firstLevel L₀)
local notation "P₀" => (|D0.proj5 hd ε|)
local notation "q₁" => (Real.exp (-s₀))
local notation "C₀" => (C_u6 hd ε h)
variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (q : Score.View hd Q ε h p x) (i : Fin x.t) (g j : ℕ)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "R₀" => (depth hd Q ε h p x w q i)
local notation "e₀" => (increment hd Q ε h p x w q i)
local notation "I₀" => (idx x w i)
local notation "A₀" => (value hd Q ε h p x w q i g)
local notation "N₁" => (SCStops.Ng M₀ N₀)

theorem tilt_lt : D0.tube hd ε h < s₀ / 2 := by
  linarith only [tube_le_small_div_16 hd ε h,D0.small_pos hd h]

include h in
theorem rate_budget :
    s₀ * (M₀ : ℝ) ≤ Real.log d / 64 := by
  have hM := D0.stopSlope_pos hd
  have hl := ConcreteCA1.L.log_pos_of_two_le hd
  rw [← le_div_iff₀ hM, ← div_mul_eq_div_div]
  refine (D0.small_le_early hd h).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
  unfold ConcreteCA1.L.CmT
  push_cast
  gcongr
  linarith

lemma gate_norm (a b : Prop) [Decidable a] [Decidable b] (z : ℂ) :
    ‖(if a then z else 0) - (if b then z else 0)‖ =
      ‖z‖ * |Probe3LEVELS.ind a - Probe3LEVELS.ind b| := by
  by_cases ha : a <;> by_cases hb : b <;> simp [Probe3LEVELS.ind,ha,hb]

lemma increment_le_diff : ‖e₀ g j‖ ≤ ‖A₀ j - A₀ (j+1)‖ := by
  simp only [increment, SC.KID.RowSplitKind.termVal]
  split_ifs <;> simp [norm_sub_rev]

lemma increment_le :
    ‖e₀ g j‖ ≤ 2 * P₀ * Real.exp ((-Real.log d + D0.early hd ε) * g) := by
  have hb (k : ℕ) : ‖A₀ k‖ ≤ P₀ * ((d : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g :=
    link_norm_early hd Q ε h p x _ _ _ g
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine (increment_le_diff hd Q ε h p x w q i g j).trans
    ((norm_sub_le _ _).trans ((add_le_add (hb j) (hb (j+1))).trans_eq ?_))
  rw [mul_comm (-Real.log d + _), Real.exp_nat_mul, Real.exp_add, Real.exp_neg,
    Real.exp_log hd', ← two_mul, mul_assoc]

lemma low_level (hj : j < N₁ g) :
    Real.exp (s₀ * ((g:ℝ) + j)) * ‖e₀ g j‖ ^ 2 ≤
      (2 * P₀) ^ 2 * Real.exp (2 * s₀ * ((M₀ : ℝ) + N₀)) * q₁ ^ g * q₁ ^ j := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (increment_le hd Q ε h p x w q i g j) 2) (Real.exp_pos _).le).trans ?_
  rw [mul_pow, sq (Real.exp _), mul_left_comm, mul_assoc ((2 * P₀)^2),
    mul_assoc ((2 * P₀)^2), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
  have he : D0.early hd ε ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hr : (j:ℝ) ≤ (M₀ : ℝ) * (1 + (g:ℝ)) + N₀ := by
    unfold SCStops.Ng at hj
    exact_mod_cast hj.le
  have hs := D0.small_pos hd h
  have h1 := mul_le_mul_of_nonneg_left hr hs.le
  have h2 := mul_le_mul_of_nonneg_right (rate_budget hd ε h) (Nat.cast_nonneg (α := ℝ) g)
  have h3 := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) g)
  have h4 := mul_le_mul_of_nonneg_right ((D0.small_le_early hd h).trans he)
    (Nat.cast_nonneg (α := ℝ) g)
  linarith only [h1,h2,h3,h4,mul_nonneg (ConcreteCA1.L.log_pos_of_two_le hd).le
    (Nat.cast_nonneg (α := ℝ) g)]

def lowBound : ℝ :=
  (2 * P₀) ^ 2 * Real.exp (2 * s₀ * ((M₀ : ℝ) + N₀)) * (1 - q₁)⁻¹ * (1 - q₁)⁻¹

lemma lowBound_nn : 0 ≤ lowBound hd Q ε h := by
  have hq := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h)))
  unfold lowBound
  positivity

def upper : ℝ :=
  ∑ k ∈ Icc 1 (x.t + 1), ∑ r ∈ Ico (N₁ k) R₀,
    Real.exp (s₀ * ((k:ℝ) + r)) * ‖e₀ k r‖ ^ 2

lemma upper_nn : 0 ≤ upper hd Q ε h p x w q i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem split_load :
    load hd Q ε h p x w q i s₀ ≤ lowBound hd Q ε h + upper hd Q ε h p x w q i := by
  let A := (2 * P₀) ^ 2 * Real.exp (2 * s₀ * ((M₀ : ℝ) + N₀))
  let f (g j : ℕ) := Real.exp (s₀ * ((g:ℝ) + j)) * ‖e₀ g j‖ ^ 2
  have hA : 0 ≤ A := by unfold A; positivity
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (D0.small_pos hd h))
  have hge := geom_sum_le_inv (Real.exp_pos _).le hq
  have ht (k : ℕ) :
      ∑ j ∈ range R₀, f k j ≤ A * (1 - q₁)⁻¹ * q₁ ^ k + ∑ j ∈ Ico (N₁ k) R₀, f k j := by
    rw [← sum_filter_add_sum_filter_not (range R₀) (fun j => j < N₁ k),
      show (range R₀).filter (fun j => ¬ j < N₁ k) = Ico (N₁ k) R₀ by
        ext j; simp [and_comm]]
    refine add_le_add ?_ le_rfl
    refine (sum_le_sum (fun j hj => low_level hd Q ε h p x w q i k j
      (mem_filter.mp hj).2)).trans ?_
    rw [← Finset.mul_sum, mul_right_comm A (1 - q₁)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans (hge _)
  refine (sum_le_sum fun k _ => ht k).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ le_rfl
  have hpos := sub_pos.mpr hq
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (hge (x.t+2))
  exact sum_le_sum_of_subset_of_nonneg
    (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
    (fun _ _ _ => by positivity)


local notation "τ₀" => (D0.tolerance hd ε h)
local notation "o₀" => (D6.observed x L₀ p η)
local notation "σ₀" => (D6.Draw.status o₀)
local notation "r₀" => (D6.auxiliary x w L₀ σ₀)
local notation "Y₀" => (auxSrc hd Q ε h x w σ₀)
local notation "d₀" => (depth hd Q ε h p x w q₀ i)
local notation "n₀" => (increment hd Q ε h p x w q₀ i)
local notation "z₀" => (Prod.fst η,Prod.fst (Prod.snd η))
local notation "a₀" => (Fin.val i, AH.N.RD8S.slotL (AH.letterAt w i))

/-- Only the high levels contribute to log prices at an admissible scale. -/
theorem log_le_upper {α : ℝ} (ha : α^2 * lowBound hd Q ε h ≤ 1) :
    Real.log (price hd Q ε h p x w q i s₀ α) ≤ α^2 * upper hd Q ε h p x w q i := by
  let b := α * Real.sqrt (load hd Q ε h p x w q i s₀)
  unfold price
  rcases le_total b 1 with hb | hb
  · rw [max_eq_left hb, Real.log_one]
    exact mul_nonneg (sq_nonneg _) (upper_nn ..)
  rw [max_eq_right hb]
  refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)).trans ?_
  have h1 : b ≤ α^2 * load hd Q ε h p x w q i s₀ := by
    refine (le_self_pow₀ hb (by decide : (2:ℕ) ≠ 0)).trans_eq ?_
    unfold b
    rw [mul_pow, Real.sq_sqrt (load_nn ..)]
  have ht := h1.trans (mul_le_mul_of_nonneg_left
    (split_load hd Q ε h p x w q i) (sq_nonneg _))
  change b - 1 ≤ _
  rw [mul_add] at ht
  linarith only [ha,ht]

/-- Specialization of the shifted observation system to the departing
links, with zero padding and every gap through t+1. -/
def linkSys (s : D6.Status x) :
    SCStops.Sys (Finset x.V × Finset x.V) (auxSrc hd Q ε h x w s).ι
      ((auxSrc hd Q ε h x w s).ι × Fin (x.t + 1))
      ((auxSrc hd Q ε h x w s).ι × SCLevels.Wd d)
      Unit (Fin (x.t + 1)) (AuxKey x.t) :=
  let rp := D6.auxiliary x w L₀ s
  let base := auxRawSys hd Q ε h x w s
  { R := base.R
    H := base.H
    F := base.F
    ell := fun u k σ =>
      firstAux hd x w L₀ s (N₁ k) (k + 0) u.1 (bv σ.2)
    obs := fun u k =>
      if rp.short u.1 then ∅
      else (((rp.F.T u.1).S).filter (fun y => y.length ≤ k + 0)).image (fun y => (u, y))
    t := base.t
    slot := Prod.fst
    m := fun a => a.2.val
    A := fun _ _ _ => 0
    Φ := fun _ _ _ => 0
    gaps := fun _ => ∅
    U := fun _ _ _ _ _ => 0
    Ψ := fun _ _ _ _ _ => 0
    J := fun _ _ => ∅
    tr := base.tr
    ellR := base.ellR
    mW := base.mW
    short := base.short
    scal := base.scal
    bstar := fun _ => 0
    extra := fun _ => 0
    piv := base.piv
    win := base.win
    spanK := base.spanK }

local notation "X₀" => (linkSys hd Q ε h x w σ₀)
def issuer (hi : I₀ ∈ rowsL r₀) : (Y₀).ι := ⟨I₀,hi⟩

lemma zero_depth (hn : I₀ ∉ rowsL r₀) : d₀ = 0 := by
  have hv : I₀ ∈ rowsV d x.t 1 (D0.roles d) := by
    simp [idx, rowsV, Idx13.valid]
  have hs : (r₀).stat I₀ = true := Bool.eq_true_of_not_eq_false (fun hh => hn (mem_filter.mpr ⟨hv,hh⟩))
  have hw : D6.weight x w I₀ (some a₀) = 1 := of_decide_eq_true hs
  change SCTransport.rIdx d (D6.weight x w I₀ (some a₀)) = 0
  simp [SCTransport.rIdx,hw]

lemma change_le (hi : I₀ ∈ rowsL r₀) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hj : N₁ g ≤ j) :
    ‖value hd Q ε h p x w q₀ i g j - value hd Q ε h p x w q₀ i g (j+1)‖ ≤
      C₀ * thetaR2 hd ε ^ g * ∑ y ∈ (X₀).obs (issuer hd Q ε h p x w η i hi) g, |(X₀).dt y j z₀| := by
  have hwt : D6.weight x w I₀ (some a₀) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  have ht : 1 ≤ x.t := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have h6 := u6_diff_bound hd Q ε h p x ht w hw hs I₀ a₀ rfl hwt g j hj
  have ho : (X₀).obs (issuer hd Q ε h p x w η i hi) g =
      ((D6.cut x w I₀ (some a₀)).S.filter (fun y => y.length ≤ g)).image
        (fun y => ((issuer hd Q ε h p x w η i hi),y)) := by rfl
  dsimp only at h6
  simp only [value, union_idempotent, ho]
  refine h6.trans ?_
  rw [sum_image (by intro a _ b _ he; exact congrArg Prod.snd he)]
  refine le_of_eq (congrArg (_ * ·) (sum_congr rfl (fun y _ => ?_)))
  unfold SCLevels.rowS SCStops.Sys.dt
  dsimp only
  exact congrArg abs (SCLevels.chg3_sum x.P.GS d _ _ _ _ j _)

lemma high_increment (hi : I₀ ∈ rowsL r₀) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hj : N₁ g ≤ j) (hr : j < d₀) :
    ‖n₀ g j‖ ≤ C₀ * (X₀).Lsc (issuer hd Q ε h p x w η i hi) g j z₀ := by
  have hcap : D6.cap x w L₀ (D6.actual x w L₀ σ₀) I₀ = (X₀).rho (issuer hd Q ε h p x w η i hi) := by
    rw [D6.cap, D6.vertex_eq x w hw]
    rfl
  have hf : (X₀).ell (issuer hd Q ε h p x w η i hi) g z₀ = D8.first L₀ p x w (sample hd Q ε h p x q₀) I₀ g d₀ g :=
    by
      have hh := firstAux_eq_D8_first hd x w L₀ (p := p) (sample hd Q ε h p x q₀) g g I₀ a₀ rfl hi
      dsimp only at hh
      dsimp only [linkSys, Nat.add_zero, issuer]
      exact hh
  have hu := change_le hd Q ε h p x w η i g j hi hw hs hj
  simp only [increment, if_pos hr, SC.KID.RowSplitKind.termVal, gate_norm,
    SCStops.Sys.Lsc, SCStops.Sys.gate, hf, ← hcap]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hu.trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (C_u6_nonneg hd ε h)
      (pow_le_one₀ (thetaR2_pos hd ε).le (thetaR2_lt_one hd ε h).le))
    (sum_nonneg fun _ _ => abs_nonneg _)


/-- Inject the admissible gaps into the sizes of the shifted system.
There is a witness of each size at the very row being estimated. -/
theorem upper_le_hiSq (hi : I₀ ∈ rowsL r₀) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {κ : ℝ} (hk : 2 * s₀ ≤ κ) :
    upper hd Q ε h p x w q₀ i ≤ C₀^2 * (X₀).hiSq 0 M₀ N₀ κ (issuer hd Q ε h p x w η i hi) z₀ := by
  let J := Icc 1 (x.t + 1)
  let F (k : ℕ) :=
    ∑ j ∈ Ico (N₁ (SCStops.gOf 0 k)) d₀,
      Real.exp (κ * j) * (X₀).Lsc (issuer hd Q ε h p x w η i hi) (SCStops.gOf 0 k) j z₀ ^ 2
  have hsub : J.image (fun k => k-1) ⊆ (X₀).sizes := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    have hl' := mem_Icc.mp hl
    exact mem_image.mpr ⟨((issuer hd Q ε h p x w η i hi), ⟨l-1, by omega⟩), mem_univ _, rfl⟩
  have hinj : Set.InjOn (fun k : ℕ => k-1) J := by
    intro k hk l hl hkl
    have := (mem_Icc.mp hk).1
    have := (mem_Icc.mp hl).1
    dsimp at hkl
    omega
  have hg : ∑ g ∈ J, F (g-1) ≤ (X₀).hiSq 0 M₀ N₀ κ (issuer hd Q ε h p x w η i hi) z₀ := by
    rw [← sum_image hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
  rw [Finset.mul_sum]
  refine sum_le_sum fun k hJ => ?_
  have hkg : SCStops.gOf 0 (k-1) = k := by
    have := (mem_Icc.mp hJ).1
    unfold SCStops.gOf
    omega
  unfold F
  rw [hkg,Finset.mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl,hr'⟩ := mem_Ico.mp hr
  have hrk : k ≤ r := by
    have hM := D0.stopSlope_ge hd
    exact (show k ≤ N₁ k from (Nat.le_add_left k 1).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < M₀)).trans (Nat.le_add_right _ _))).trans hl
  have ht : s₀ * (k + (r:ℝ)) ≤ κ * r := by
    have hkr : (k:ℝ) ≤ r := by exact_mod_cast hrk
    linarith only [mul_le_mul_of_nonneg_left hkr (D0.small_pos hd h).le,
      mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) r)]
  rw [mul_left_comm (C₀^2), ← mul_pow]
  exact mul_le_mul (Real.exp_le_exp.mpr ht)
    (pow_le_pow_left₀ (norm_nonneg _) (high_increment hd Q ε h p x w η i k r hi hw hs hl hr') _)
    (sq_nonneg _) (Real.exp_pos _).le


/-- All long rows of window (0,0). This contains every nonstatic
directional issuer, irrespective of the status. -/
def directions (s : D6.Status x) : Finset (auxSrc hd Q ε h x w s).ι :=
  univ.filter fun v => v.1.len = 0 ∧ v.1.off = 0 ∧
    (D6.auxiliary x w L₀ s).short v.1 = false

def exposure (κ : ℝ) : Predict.Units hd Q ε h p x := fun b _ y =>
  let s := D6.statusOf x (D6.hidden x L₀ p) y.1.1
  ∑ v ∈ directions hd Q ε h x b s,
    (linkSys hd Q ε h x b s).hiSq 0 M₀ N₀ κ v (y.2.1,y.2.2)

lemma exposure_nn (κ : ℝ) : Predict.Nonneg hd Q ε h p x (exposure hd Q ε h p x κ) :=
  fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

section Shifted

variable (s : D6.Status x)
local notation "X₁" => (linkSys hd Q ε h x w s)
local notation "Y₁" => (auxSrc hd Q ε h x w s)
local notation "r₁" => (D6.auxiliary x w L₀ s)

lemma cg_log : Real.log ((d : ℝ) + 1) ≤ Cg_sh hd ∧ Real.log d ≤ Cg_sh hd := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ := Real.log_nonneg (show (1:ℝ) ≤ d + 1 by linarith)
  have h₂ := Real.log_nonneg (show (1:ℝ) ≤ d + 2 by linarith)
  have h₃ := ConcreteCA1.L.log_pos_of_two_le hd
  unfold Cg_sh
  constructor <;> linarith

lemma obs_card : (X₁).ObsCard 2 (Cg_sh hd) := by
  intro v k
  have hmax : ((X₁).obs v k).card ≤ (wordsLe d k).card := by
    dsimp only [linkSys]
    split
    · simp
    · exact card_image_le.trans (card_le_card fun y hy =>
        (mem_wordsLe_iff d k y).mpr (mem_filter.mp hy).2)
  have he : ((wordsLe d k).card : ℝ) ≤ 2 * ((d:ℝ) + 1)^k := by
    exact_mod_cast card_wordsLe_le (by omega : 1 ≤ d) k
  refine (Nat.cast_le.mpr hmax).trans (he.trans ?_)
  rw [mul_comm (Cg_sh hd), Real.exp_nat_mul]
  have hbase := Real.exp_le_exp.mpr (cg_log hd).1
  rw [Real.exp_log (by positivity : (0:ℝ) < d + 1)] at hbase
  gcongr

lemma row_price (v : (Y₁).ι) (y : SCLevels.Wd d) (σ : Finset x.V × Finset x.V) :
    (X₁).Ay v g (v,y) j σ ^ 2 + |(X₁).Ey v (v,y) j σ| =
      SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm { (r₁).F with y := fun _ => y } j
        (firstAux hd x w L₀ s (N₁ g) g) v.1 (bv σ.2) ^ 2 +
      |SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp
        { (r₁).F with y := fun _ => y } j v.1 (bv σ.2)| := by
  unfold SCStops.Sys.Ay SCStops.Sys.Ey SCStops.Sys.dt SCLevels.rowA SCLevels.rowE
    Probe3LEVELS.Aval Probe3LEVELS.Eval Probe3LEVELS.Dlev SCLevels.rowS
  dsimp only [linkSys, auxRawSys, ConcreteD.sysOf, apreY, auxSrc, SCLevels.LvRows.apre, SCLevels.LvRows.R,
    Nat.add_zero]
  rw [SCLevels.chg3_sum]

lemma obs_transfer (σ : Finset x.V × Finset x.V) (k : ℕ) :
    ∑ v ∈ directions hd Q ε h x w s, ∑ y ∈ (X₁).obs v k,
        ((X₁).Ay v k y j σ ^ 2 + |(X₁).Ey v y j σ|) =
      ∑ i ∈ SCLevelsN1518.winLongRows r₁ 0 0,
        ∑ y ∈ ((r₁).F.T i).S.filter (fun y => y.length ≤ k),
         (SCLevels.rowA x.P.GS (bbOf x.P w) (L₀).Cm { (r₁).F with y := fun _ => y } j
           (firstAux hd x w L₀ s (N₁ k) k) i (bv σ.2) ^ 2 +
          |SCLevels.rowE x.P.GS (bbOf x.P w) x.t (L₀).Cm (L₀).Cp
           { (r₁).F with y := fun _ => y } j i (bv σ.2)|) := by
  refine sum_bij (fun v _ => v.1) (fun v hv => mem_filter.mpr ⟨v.2,(mem_filter.mp hv).2⟩)
    (fun _ _ _ _ he => Subtype.ext he) ?_ ?_
  · intro i hi
    obtain ⟨hm,hh⟩ := mem_filter.mp hi
    exact ⟨⟨i,hm⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩
  · intro v hv
    have hs : (r₁).short v.1 = false := (mem_filter.mp hv).2.2.2
    have he : (X₁).obs v k =
        (((r₁).F.T v.1).S.filter (fun y => y.length ≤ k)).image (fun y => (v,y)) := by
      dsimp only [linkSys]
      simp only [hs,Bool.false_eq_true, ↓reduceIte,Nat.add_zero]
    rw [he, sum_image (by intro a _ b _ he; exact congrArg Prod.snd he)]
    exact sum_congr rfl (fun y _ => row_price hd Q ε h x w k j s v y σ)


local notation "X₂" => (D6.hidden x L₀ p)
local notation "Z₀" => (Probe2A5.zWord x.P (D0.path hd ε) w)
theorem observations (env : SCB26.PhiEnv K₀ (X₂).toV2)
    (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    let st := D6.readStatus x L₀ p env
    let X := linkSys hd Q ε h x w st
    X.N15Iface M₀ N₀ (directions hd Q ε h x w st) X.obs
      (SCB26.jointLaw2 K₀ (D7.PS x) (X₂).toV2 env)
      (C_sh hd) (Cg_sh hd) (κ_sh hd) Z₀ := by
  dsimp only
  intro k j _ hj ν hν
  let st := D6.readStatus x L₀ p env
  let rp := D6.auxiliary x w L₀ st
  have hstart : 4 * (1 + k) + D0.firstTest hd ≤ N₁ k :=
    four_mul_reach_le_Ng hd Q ε h (g := k) (pad := 0) (Nat.zero_le _)
  have ht' := shifted_n15_jointLaw2 hd Q ε h p x hδ ht w hw env 0 0 k
    (N₁ k) j hstart hj (fun i => (rp.F.T i).S.filter (fun y => y.length ≤ k))
      (fun _ _ _ hy => mem_filter.mp hy) ν hν
  dsimp only at ht'
  refine le_trans (le_of_eq ?_) ht'
  exact sum_congr rfl fun σ _ => congrArg (ν σ * ·) (obs_transfer hd Q ε h x w j st σ k)

/-- Scalar hypotheses on the mark loss and the stop slope used by shifted N15. -/
def ShiftCaps : Prop :=
  D0.markLoss hd ≤ δcapSh hd ∧ 4 * Cg_sh hd ≤ M₀ * κ_sh hd

local notation "λ₀" => (κ_sh hd / 8)
include h in
lemma rate_shifted (hc : ShiftCaps hd) : 2 * s₀ ≤ λ₀ := by
  have hs := rate_budget hd ε h
  have hM := D0.stopSlope_pos hd
  apply le_of_mul_le_mul_left _ hM
  linarith only [hs, hc.2, (cg_log hd).2, ConcreteCA1.L.log_pos_of_two_le hd]

/-- The stopped high-level score has a uniform moment for *every*
environment in Predict.Paid. No consistency of its status table is needed
for the shifted observations themselves. -/
theorem exposure_moment (hc : ShiftCaps hd) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (p : Par) (x : Instc d), 1 ≤ x.t →
        ∀ w : Word d x.t, (x.P.bareRun w).isSome →
          ∀ τ A,
            ∑ σ, SCB26.jointLaw2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2 τ σ *
              Real.exp (c * Predict.pay hd Q ε h p x (exposure hd Q ε h p x λ₀) w σ τ A) ≤
                Real.exp (C * Probe2A5.zWord x.P (D0.path hd ε) w) := by
  have hk := κ_sh_pos hd hc.1
  have hM : 1 ≤ M₀ := le_trans (by decide) (D0.stopSlope_ge hd)
  obtain ⟨c,C,hc',hC,hm⟩ := SCStops.Sys.u3_high 0 M₀ N₀ λ₀ (κ_sh hd)
    (C_sh hd) (Cg_sh hd) 2 hM (by positivity) (by linarith) (Cg_sh_nonneg hd)
    hc.2 (C_sh_nonneg hd) (by norm_num)
  refine ⟨c,C,hc',hC,?_⟩
  intro p x ht w hw τ A
  let s := D6.readStatus x L₀ p τ
  exact hm _ (linkSys hd Q ε h x w s) (directions hd Q ε h x w s) _
    (SCB26.N.jointLaw2_facts hd x.V (D6.Grid L₀ p x) (D7.PS x)
      (D6.hidden x L₀ p).toV2 τ).1 (Score.z_nonneg hd ε x w)
    (fun y r σ => SCLevels.fcCut_mem x.P.GS hd _ _ _)
    (obs_card hd Q ε h x w s) (observations hd Q ε h p x w τ hc.1 ht hw)
end Shifted


theorem upper_sum (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) {κ : ℝ} (hk : 2 * s₀ ≤ κ)
    (a : D7.Cover L₀ p x) :
    ∑ i : Fin x.t, upper hd Q ε h p x w q₀ i ≤
      C₀^2 * exposure hd Q ε h p x κ w a q₀ := by
  let U := univ.filter fun i : Fin x.t => idx x w i ∈ rowsL r₀
  let f := upper hd Q ε h p x w q₀
  let g := fun v : (Y₀).ι => (X₀).hiSq 0 M₀ N₀ κ v z₀
  let J := directions hd Q ε h x w σ₀
  let b : U → (Y₀).ι := fun i => issuer hd Q ε h p x w η i.1 (mem_filter.mp i.2).2
  have he : ∑ i, f i = ∑ i ∈ U, f i := by
    refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
    have hn : idx x w i ∉ rowsL r₀ := fun hv => hi (mem_filter.mpr ⟨mem_univ _, hv⟩)
    simp [f,upper,zero_depth hd Q ε h p x w η i hn]
  have hinj : Function.Injective b := by
    intro i k heq
    have hh : idx x w i.1 = idx x w k.1 := congrArg Subtype.val heq
    exact Subtype.ext (Fin.castSucc_injective _
      (congrArg Prod.fst (Sum.inr.inj hh)))
  have hJ : U.attach.image b ⊆ J := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,rfl,rfl,rfl⟩
  change ∑ i, f i ≤ C₀^2 * ∑ v ∈ J, g v
  rw [he, ← sum_attach U]
  have hd' : ∑ v ∈ U.attach.image b, g v ≤ ∑ v ∈ J, g v :=
    sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' (sq_nonneg _))
  rw [sum_image hinj.injOn, Finset.mul_sum]
  exact sum_le_sum fun i _ => upper_le_hiSq hd Q ε h p x w η i.1
    (mem_filter.mp i.2).2 hw hs hk


section Scale
variable (β α : ℝ)
local notation "λ₀" => (κ_sh hd / 8)
local notation "U₀" => (Predict.Units hd Q ε h p x)
local notation "F₀" => (exposure hd Q ε h p x λ₀)
local notation "G₀" => (logProposal hd Q ε h p x s₀ α)
local notation "χ₀" => (KBDTol.χ τ₀)

def correction : U₀ := fun b A y => β * F₀ b A y

theorem correction_nn (hβ : 0 ≤ β) : Predict.Nonneg hd Q ε h p x
    (correction hd Q ε h p x β) :=
  fun b a y => mul_nonneg hβ (exposure_nn hd Q ε h p x λ₀ b a y)

/-- One choice, independent of the instance, of the coefficient of the
shifted stop score. -/
theorem correction_exists (hc : ShiftCaps hd) :
    ∃ β : ℝ, 0 < β ∧ ∀ (p : Par) (x : Instc d), 1 ≤ x.t →
      Paid hd Q ε h p x (correction hd Q ε h p x β) := by
  obtain ⟨c,C,hc',hC,hm⟩ := exposure_moment hd Q ε h hc
  refine ⟨mixCoeff hd ε h c C, mixCoeff_pos hd ε h hc' hC,?_⟩
  intro p x ht
  have hp := mixUnits_paid hd ε h Q p x (f₂ := exposure hd Q ε h p x λ₀)
    hc' hC (vacancy_paid hd Q ε h p x)
    (fun b hb τ A => (hm p x ht b hb τ A).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Probe2A5.biasBare_nonneg x.P b)) hC)))
  refine paid_of_le hd Q ε h p x hp fun b A y => ?_
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (vacancy_nn hd Q ε h p x b A y))

def Calibrated : Prop :=
  0 < α ∧ α^2 * lowBound hd Q ε h ≤ 1 ∧
  (32 / χ₀) * α^2 * C₀^2 ≤ β

theorem calibrate (hβ : 0 < β) : ∃ α : ℝ, Calibrated hd Q ε h β α := by
  let D := 32 / χ₀ * C₀ ^ 2
  have hD : 0 ≤ D := mul_nonneg (div_nonneg (by norm_num)
    (D0.tolerance_pos hd ε h).1.le) (sq_nonneg _)
  let K := lowBound hd Q ε h
  have hK : 0 ≤ K := lowBound_nn hd Q ε h
  let z := min (1 / (1 + K)) (β / (1 + D))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨Real.sqrt z,Real.sqrt_pos_of_pos hz,?_⟩
  rw [Real.sq_sqrt hz.le]
  constructor
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hz.le).trans
      ((le_div_iff₀ (by positivity : 0 < 1 + K)).mp (min_le_left _ _))
  · rw [mul_comm _ z,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hz.le).trans
      ((le_div_iff₀ (by positivity : 0 < 1 + D)).mp (min_le_right _ _))

theorem logProposal_le_correction (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (a : D7.Cover L₀ p x) :
    G₀ w a q₀ ≤ correction hd Q ε h p x β w a q₀ := by
  have hu := upper_sum hd Q ε h p x w η hw hs (rate_shifted hd ε h hc) a
  have h1 := sum_le_sum (s := univ) fun i _ => log_le_upper hd Q ε h p x w q₀ i ha.2.1
  rw [← Finset.mul_sum] at h1
  refine (mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _)))
    (div_nonneg (by norm_num : (0:ℝ) ≤ 32) (D0.tolerance_pos hd ε h).1.le)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ha.2.2 (exposure_nn hd Q ε h p x λ₀ w a q₀)


/-- At a redraw outside the support of the conditional kernel the
entire proposed log price can be included for free. -/
def legal (q : Score.View hd Q ε h p x) : Prop :=
  q.2.2 ∈ indepSets x.P.G x.P.S ∧ q.2.2 \ q.1.2.2 = q.2.1 \ q.1.2.2

local notation "T₀" => (correction hd Q ε h p x β)

def reserve : U₀ := fun b A y =>
  if legal hd Q ε h p x y then T₀ b A y else G₀ b A y

local notation "R₁" => (reserve hd Q ε h p x β α)
local notation "f₁" => (enriched hd Q ε h p x R₁)
local notation "X₂" => (D6.hidden x L₀ p)
variable (a : D7.Cover (plan hd Q ε h) p x)
local notation "E₁" => (scoreEOf hd Q ε h p x f₁ w η a)
local notation "B₁" => (χ₀ * E₁ / 16)

lemma reserve_nn (hβ : 0 ≤ β) : Predict.Nonneg hd Q ε h p x R₁ :=
  fun b A y => ite_nonneg (correction_nn hd Q ε h p x β hβ b A y)
    (logProposal_nn hd Q ε h p x s₀ α b A y)

theorem reserve_paid (hp : Paid hd Q ε h p x T₀) : Paid hd Q ε h p x R₁ := by
  intro b hb τ A
  apply Eq.trans_le _ (hp b hb τ A)
  refine sum_congr rfl fun σ _ => ?_
  let y : Score.View hd Q ε h p x := (datOf (D7.PS x) K₀ (X₂).toV2 τ, σ)
  by_cases hσ : legal hd Q ε h p x y
  · unfold Predict.pay reserve
    rw [if_pos hσ]
  · have hz : SCB26.jointLaw2 K₀ (D7.PS x) (X₂).toV2 τ σ = 0 := by
      unfold SCB26.jointLaw2 Hid2.redrawK
      rw [D7.indepSets_PS]
      split
      next he => exact (hσ he).elim
      exact mul_zero _
    rw [hz,zero_mul,zero_mul]

/-- Full scale whenever the Bernoulli status table is supported.
A zero-weight redraw needs no compatibility assumption. -/
def StatusOK : Prop :=
  0 < Hid2.statusLaw (K₀).hProm (X₂).toV2.stDart
    (Hid2.cube K₀ (X₂).toV2 η) η.2.2.1

theorem covered (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hst : StatusOK hd Q ε h p x η) :
    G₀ w a q₀ ≤ R₁ w a q₀ := by
  unfold reserve
  split
  next hq =>
    exact logProposal_le_correction hd Q ε h p x w η β α hc ha hw
      ⟨hy,hq.1,hq.2,hst⟩ a
  exact le_rfl

/-- The K3 target includes samples whose Bernoulli status is impossible.
At those samples use the full rate too whenever the charge fits.
Otherwise the scale below makes all local prices one. -/
def localScale : ℝ :=
  if G₀ w a q₀ ≤ R₁ w a q₀ then α
  else Real.sqrt (1 / (1 + ∑ i : Fin x.t, load hd Q ε h p x w q₀ i s₀))

local notation "s₁" => (localScale hd Q ε h p x w η β α a)
local notation "H₁" => (charge hd Q ε h p x w η s₀ s₁)

theorem localScale_pos (ha : 0 < α) : 0 < s₁ := by
  unfold localScale
  split
  · exact ha
  · exact Real.sqrt_pos_of_pos (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos
      (sum_nonneg fun _ _ => load_nn ..)))

theorem localScale_eq (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hst : StatusOK hd Q ε h p x η) : s₁ = α :=
  if_pos (covered hd Q ε h p x w η β α a hc ha hw hy hst)

theorem local_budget (hβ : 0 ≤ β) (hp : Paid hd Q ε h p x T₀)
    (hw : (x.P.bareRun w).isSome) : (∑ l, H₁ l) ≤ B₁ := by
  rw [charge_sum]
  unfold localScale
  split
  next hg =>
    have hs := enriched_share hd Q ε h p x w a R₁ q₀
    rw [adjust_view hd Q ε h p x R₁ (reserve_nn hd Q ε h p x β α hβ)
      (reserve_paid hd Q ε h p x β α hp) w hw a η] at hs
    have hl : G₀ w a q₀ ≤ 2 * E₁ := hg.trans
      ((le_add_of_nonneg_left (euStatic_nonneg hd Q ε h p x w a q₀)).trans
        (hs.trans (mul_le_mul_of_nonneg_left (units_le_scoreEOf hd ε h Q p x f₁ w η a)
          (by norm_num))))
    unfold logProposal at hl
    rw [div_mul_eq_mul_div, div_le_iff₀ (D0.tolerance_pos hd ε h).1] at hl
    linarith only [hl]
  next =>
    have he : 0 ≤ E₁ := zero_le_one.trans (scoreB26_ge_one _ _ _ _
      (fun b _ _ A => enriched_nn hd Q ε h p x R₁ b A _) (obstacle_ge hd ε) w η a)
    refine le_trans ?_ (div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le he)
      (by norm_num : (0:ℝ) ≤ 16))
    refine sum_nonpos fun k _ => ?_
    let t := load hd Q ε h p x w q₀
    have ht : 0 ≤ ∑ i, t i s₀ := sum_nonneg fun _ _ => load_nn ..
    have ht' : t k s₀ ≤ 1 + ∑ i, t i s₀ :=
      (single_le_sum (f := fun i => t i s₀) (fun _ _ => load_nn ..) (mem_univ k)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hl : Real.sqrt (1 / (1 + ∑ i, t i s₀)) * Real.sqrt (t k s₀) ≤ 1 := by
      rw [← Real.sqrt_mul (by positivity), one_div, inv_mul_eq_div]
      exact Real.sqrt_le_one.mpr ((div_le_one (by positivity)).mpr ht')
    rw [price, max_eq_left hl, Real.log_one]


attribute [local irreducible] D0.tube D0.variation D0.envelope D0.tolerance in
set_option maxHeartbeats 480000 in
/-- The tilted stretch estimate at a single scale across all words and
all conditionally supported environments. The redraw may be arbitrary. -/
theorem uniform_stretch (hc : ShiftCaps hd) (ha : Calibrated hd Q ε h β α)
    (hp : Paid hd Q ε h p x T₀)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hst : StatusOK hd Q ε h p x η) (A : Finset (Fin x.t))
    (I : Fin x.t → IRec2 d) (G : Fin x.t → ℕ)
    (hgap : ∀ k ∈ A, D5.stopGap (I k).base k.val = G k)
    (hg : ∀ k ∈ A, 1 ≤ G k ∧ G k ≤ x.t + 1) :
    ∏ k ∈ A, menuWeight hd Q ε h p x w η k (G k) (I k) (D0.tube hd ε h) ≤
      Real.exp B₁ * ∏ k ∈ A,
        (Real.exp (D0.tube hd ε h) * ((d : ℝ) - 1)) *
          (Real.exp (-(s₀ * G k / 2)) / α / (1 - Real.exp (D0.tube hd ε h - s₀ / 2))) := by
  have hb := local_budget hd Q ε h p x w η β α a
    (le_trans (mul_nonneg (mul_nonneg
      (div_nonneg (by norm_num) (D0.tolerance_pos hd ε h).1.le) (sq_nonneg _))
        (sq_nonneg _)) ha.2.2) hp hw
  rw [localScale_eq hd Q ε h p x w η β α a hc ha hw hy hst] at hb
  exact stretch_at hd Q ε h p x w η s₀ α hb A I G hgap ha.1 hg (tilt_lt hd ε h)

/-- Uniform across instances. The coefficient and scale are selected
before any algorithm parameters, instances, covers or spin samples. -/
def Funding : Prop :=
  0 < β ∧ Calibrated hd Q ε h β α ∧ ∀ (p : Par) (x : Instc d), 1 ≤ x.t →
    Paid hd Q ε h p x (correction hd Q ε h p x β)

theorem funding_exists (hc : ShiftCaps hd) : ∃ β α, Funding hd Q ε h β α := by
  obtain ⟨b,hb,hp⟩ := correction_exists hd Q ε h hc
  obtain ⟨r,hr⟩ := calibrate hd Q ε h b hb
  exact ⟨b,r,hb,hr,hp⟩

end Scale
end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop
end
