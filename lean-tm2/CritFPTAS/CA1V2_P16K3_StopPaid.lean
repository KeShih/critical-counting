import CritFPTAS.CA1V2_P16K3_StopSource
import CritFPTAS.CA1V2_P16K3_StopPrice

/-! Amplify the sparse successor scalar by a gap-dependent factor before
applying U5. This pays a fixed four times the late loss on both gap and
depth, without requiring a quantitative lower bound on the U5 exponent. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "C₀" => (D0.stops hd ε h)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "s₀" => (D0.small hd ε)
local notation "e₀" => (D0.early hd ε)
local notation "c₁" => (Real.log d / 8)
local notation "c₂" => (Real.log d / (64 * ConcreteCA1.L.CmT * (M₀ : ℝ)))
local notation "b₀" => (3 * Real.log d / 97)

def loss := e₀ + 4 * s₀ * ((M₀ : ℝ) + 1)
def amplification (G : ℕ) := Real.exp (4 * s₀ * ((G : ℝ) + SCStops.Ng M₀ N₀ G))
def cAmp := ce hd ε h * Real.exp (4 * s₀ * ((M₀ : ℝ) + N₀))

local notation "A₀" => (amplification hd ε)
local notation "e₁" => (loss hd ε)
local notation "c₀" => (cAmp hd ε h)

lemma amplification_pos (G : ℕ) : 0 < A₀ G := Real.exp_pos _

lemma amp_eq (G : ℕ) :
    A₀ G * SCStops.Bm d (ce hd ε h) e₀ G = SCStops.Bm d c₀ e₁ G := by
  unfold SCStops.Bm amplification loss cAmp SCStops.Ng
  push_cast
  rw [mul_left_comm _ (_ * _), ← Real.exp_add, mul_right_comm (ce hd ε h) (Real.exp _),
    mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  ring_nf

include h in
lemma loss_le : e₁ ≤ 3 * e₀ / 2 := by
  have hb : D0.beta hd ε ≤ e₀ := min_le_left _ _
  have he : e₀ ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  have hp := D0.early_pos hd h
  have hc : 0 < (D0.cap hd ε : ℝ) := Nat.cast_pos.mpr (by have := D0.cap_ge hd ε; omega)
  have hM : (M₀ : ℝ) ≤ D0.cap hd ε := by
    have hu := D0.upperB_lt hd h
    rw [D0.upperB,div_mul_eq_mul_div,div_lt_iff₀ hc] at hu
    apply (mul_le_mul_iff_right₀ (D0.beta_pos hd h)).mp
    exact (mul_le_mul_of_nonneg_right (by linarith only [hb,he,hp]) (D0.stopSlope_pos hd).le).trans hu.le
  have h1 : s₀ * ((D0.cap hd ε : ℝ) + 1) = D0.beta hd ε / 64 := by
    unfold D0.small
    field_simp
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_left hM 1) (D0.small_pos hd h).le
  unfold loss
  linarith only [h1,h2,hb,hp]

set_option linter.defProp false in
def ampDyn (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = M₀) :=
  let h₀ := D0.stops_side hd h
  let h₁ := h₀.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let hCG : 2 * Cg_sh hd ≤ (M₀ : ℝ) * κ_sh hd := by
    rw [← hM]
    linarith only [Cg_sh_nonneg hd, four_Cg_le_M_sh_κ hd hδ]
  let he : e₀ ≤ Real.log d / 64 := (min_le_left _ _).trans (min_le_right _ _)
  let hp := D0.early_pos hd h
  let hx := loss_le hd ε h
  let hA : b₀ * ((4:ℕ):ℝ) + 2 * e₁ < 2 * Real.log d := by
    push_cast
    linarith only [he,hx,hp]
  let hB : b₀ * (M₀ : ℝ) / M₀ + 2 * e₁ < 2 * Real.log d := by
    rw [mul_div_cancel_right₀ _ (D0.stopSlope_pos hd).ne']
    linarith only [he,hx,hp]
  let hE : 2 * e₁ / ((4:ℕ):ℝ) < min (c₁ - b₀) c₂ := by
    have h2 : e₀ ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
    push_cast
    exact lt_min (by linarith only [he,hx,hp]) (by linarith only [h2,hx,hp])
  let hp' : 0 ≤ e₁ := add_nonneg hp.le (mul_nonneg (mul_nonneg (by norm_num)
    (D0.small_pos hd h).le) (by positivity))
  SCStops.Sys.u5_dyn d 4 M₀ N₀ M₀ c₀ e₁ (C₀).b (C₀).Crho
    (cj hd ε) (countSparse hd ε).choose c₁ c₂ (C15_sh hd 0) (Cg_sh hd) (κ_sh hd)
    hd (by decide) (D0.stopSlope_ge hd) h₀.1 (mul_nonneg (ce_nn hd ε h) (Real.exp_pos _).le)
    hp' h₁.1 hA hB h₁.2.2.2.1 h₁.2.2.2.2.1 hE (κ_sh_pos hd hδ) (Cg_sh_nonneg hd) hCG
    (D0.countRho hd ε).choose_spec.1 (Nat.cast_nonneg _) (countSparse hd ε).choose_spec.1
    (C15_sh_nonneg hd 0)

variable (Q : Quadrature d m) (p : Par) (x : Instc d) (w : Word d x.t) (s : D6.Status x)
local notation "X₀" => (sparseSys hd Q ε h p x w s)

def scaleU {Ω ι Λ Y Ex P K : Type} (X : SCStops.Sys Ω ι Λ Y Ex P K) (A : ℕ → ℝ) :=
  { X with U := fun i G r σ e => A G * X.U i G r σ e }

lemma n9_scale {Ω ι Λ Y Ex P K : Type} [Fintype Ω] (X : SCStops.Sys Ω ι Λ Y Ex P K)
    (A : ℕ → ℝ) {d A0 M Nst M1 : ℕ} {I : Finset ι} {μ : Ω → ℝ} {C9 c1 c2 : ℝ}
    (h₉ : X.N9pIface d A0 M Nst M1 I μ C9 c1 c2) :
    (scaleU X A).N9pIface d A0 M Nst M1 I μ C9 c1 c2 := h₉

def scaledSys := scaleU X₀ A₀

local notation "X₁" => (scaledSys hd ε h Q p x w s)

lemma amp_le :
    ∀ i, ∀ G ∈ (X₁).gaps i, ∀ r σ e,
      |(X₁).U i G r σ e| ≤ SCStops.Bm d c₀ e₁ G := by
  intro i G hG r σ e
  change |A₀ G * (X₀).U i G r σ e| ≤ _
  rw [abs_mul, abs_of_pos (amplification_pos hd ε G), ← amp_eq]
  exact mul_le_mul_of_nonneg_left (u_le hd Q ε h p x w s i G hG r σ e)
    (amplification_pos hd ε G).le

lemma amp_diff (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    (X₁).U6Diff d 4 c₀ e₁ := by
  intro i G hG r σ e hr hr'
  change |A₀ G * (X₀).U i G r σ e - A₀ G * (X₀).U i G (r+1) σ e| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos (amplification_pos hd ε G), ← amp_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (u_diff hd Q ε h p x w s ht hw i G hG r σ e hr hr')
    (amplification_pos hd ε G).le

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end

/-! Exponential moment for the sparse stopping score of all directional
rows at once. This uses the shifted retention test, the actual certified
row constants and the block shell count. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open private CritFPTAS.CA1V2J.P16.altAgy.shSrc_mult
  CritFPTAS.CA1V2J.P16.altAgy.shSys_n15 from CritFPTAS.CA1V2_P16_alt_agy_EuFull
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "B₀" => (D6.hidden x L₀ p)
local notation "M₀" => (D0.stopSlope hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "C₀" => (D0.stops hd ε h)
variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)

def dirKey (t : ℕ) : AuxKey t := ⟨(0,0), by simp⟩

def family (w : Word d x.t) (s : D6.Status x) : Finset (auxSrc hd Q ε h x w s).ι :=
  univ.filter fun i => (auxSrc hd Q ε h x w s).win i = dirKey x.t

section Constraints
variable (w : Word d x.t) (τ : D6.Env (plan hd Q ε h) p x)
local notation "s₀" => (D6.readStatus x L₀ p τ)
local notation "S₀" => (auxSrc hd Q ε h x w s₀)
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "S₁" => (sparseSrc hd Q ε h p x w s₀)
local notation "X₁" => (scaledSys hd ε h Q p x w s₀)
local notation "I₀" => (family hd Q ε h x w s₀)
local notation "Z₀" => (Probe2A5.zWord x.P (D0.path hd ε) w)
local notation "μ₀" => (SCB26.jointLaw2 K₀ (D7.PS x) (Hid3.HidIdx3.toV2 B₀) τ)

lemma count_rho (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    (X₁).RhoCount I₀ (C₀).b (C₀).Crho Z₀ := by
  have hl := (ConcreteCA1.L.log_pos_of_two_le hd).le
  have hcp : (97 : ℝ) ≤ D0.cap hd ε := by exact_mod_cast D0.cap_ge hd ε
  exact (D0.countRho hd ε).choose_spec.2 x.P w hw M₀ N₀ S₀ I₀ (D0.path hd ε) (C₀).b
    (D0.path_N5 hd ε) (by change 3 * Real.log d / ((97 : ℕ) : ℝ) ≤ 3 * Real.log d / 97; norm_num)
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hl) (by norm_num : (0:ℝ)<97) hcp)
    (fun i _ => ((P15.certified_rows hd x ht w hw L₀ s₀ (D0.cap hd ε)).1 i.1 i.2).pos_le)
    (CritFPTAS.CA1V2J.P16.altAgy.shSrc_mult hd Q ε h x w s₀ (dirKey x.t))

lemma n9_iface (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    (sparseSys hd Q ε h p x w s₀).N9pIface d 4 M₀ N₀ M₀ I₀ μ₀ (countSparse hd ε).choose (Real.log d / 8)
      (Real.log d / (64 * ConcreteCA1.L.CmT * (M₀ : ℝ))) := by
  have hw' : ((D7.PS x).bareRun w).isSome := by rw [D7.bareRun_PS]; exact hw
  have key := (countSparse hd ε).choose_spec.2 (D7.PS x) w hw' K₀ (B₀).toV2 τ M₀ N₀
    (D0.cap hd ε) S₁ I₀ (Real.log d / 8)
    (Real.log d / (64 * ConcreteCA1.L.CmT * (M₀ : ℝ))) (c1_le hd) (c2_le hd)
  simp only [D7.GS_PS,D7.bbOf_PS] at key
  refine key ?_ (CritFPTAS.CA1V2J.P16.altAgy.shSrc_mult hd Q ε h x w s₀ (dirKey x.t))
    ?_ (j_card hd Q ε h p x w s₀)
  · intro i _
    have hr := (P15.certified_rows hd x ht w hw L₀ s₀ (D0.cap hd ε)).1 i.1 i.2
    exact ⟨hr.pos_le,hr.adj,hr.fwd,hr.wlo,hr.whi,hr.adm,hr.ymem,hr.ylen⟩
  · intro i _ G _ y hy
    obtain ⟨he,ht',hl⟩ := j_mem hd Q ε h p x w s₀ i G y hy
    exact ⟨he,ht',hl.trans (Nat.le_add_right _ _)⟩

lemma n15_restrict {Ω ι Λ Y Ex P K : Type} [Fintype Ω] [DecidableEq Y]
    (X : SCStops.Sys Ω ι Λ Y Ex P K) (gaps : ι → Finset ℕ)
    (U : ι → ℕ → ℕ → Ω → Ex → ℝ) (J : ι → ℕ → Finset Y) (A : ℕ → ℝ)
    {M Nst : ℕ} {I : Finset ι} {μ : Ω → ℝ} {C15 Cg κN Z : ℝ}
    (hSub : ∀ i g, (scaleU { X with gaps := gaps, U := U, J := J } A).presU5 i g ⊆ X.obs i g)
    (h₁₅ : X.N15Iface M Nst I X.obs μ C15 Cg κN Z) :
    (scaleU { X with gaps := gaps, U := U, J := J } A).N15Iface M Nst I
      (scaleU { X with gaps := gaps, U := U, J := J } A).presU5 μ C15 Cg κN Z := by
  intro g r hg hr ν hν
  let S := scaleU { X with gaps := gaps, U := U, J := J } A
  let f := fun σ i y => X.Ay i g y r σ ^ 2 + |X.Ey i y r σ|
  have inner (σ : Ω) : ∑ i ∈ I, ∑ y ∈ S.presU5 i g, f σ i y ≤
      ∑ i ∈ I, ∑ y ∈ X.obs i g, f σ i y :=
    sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (f := f σ i)
      (hSub i g) (fun _ _ _ => add_nonneg (sq_nonneg _) (abs_nonneg _))
  exact (sum_le_sum (s := univ) fun σ _ => mul_le_mul_of_nonneg_left (inner σ) (hν.1 σ)).trans
    (h₁₅ g r hg hr ν hν)

include hδ hM in
lemma n15_iface (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    (X₁).N15Iface M₀ N₀ I₀ (X₁).presU5 μ₀ (C15_sh hd 0) (Cg_sh hd) (κ_sh hd) Z₀ := by
  have hfull := CritFPTAS.CA1V2J.P16.altAgy.shSys_n15 hd Q ε h p x hδ ht 0 x.t (Nat.zero_le _)
    w hw τ (dirKey x.t)
  dsimp only at hfull
  rw [hM] at hfull
  have hf : I₀ = univ.filter (fun i => (X₀).win i = dirKey x.t) := by
    ext i
    simp only [family,mem_filter]
    rfl
  rw [hf]
  exact n15_restrict X₀ (fun i => ((S₁).gapsRaw i).filter (fun G => 1 ≤ G))
    (S₁).U (S₁).J (amplification hd ε) (pres_sub hd Q ε h p x w s₀) hfull

end Constraints

local notation "dyn₀" => (ampDyn hd ε h hδ hM)

def rate := (dyn₀).choose

lemma rate_pos : 0 < rate hd ε h hδ hM := (dyn₀).choose_spec.1

local notation "κ₀" => (rate hd ε h hδ hM)
set_option linter.defProp false in
def coeff := (dyn₀).choose_spec.2 κ₀ (rate_pos hd ε h hδ hM) le_rfl

def cLow := (coeff hd ε h hδ hM).choose
def CLow := (coeff hd ε h hδ hM).choose_spec.choose
lemma cLow_pos : 0 < cLow hd ε h hδ hM := (coeff hd ε h hδ hM).choose_spec.choose_spec.1
lemma CLow_nn : 0 ≤ CLow hd ε h hδ hM := (coeff hd ε h hδ hM).choose_spec.choose_spec.2.1

def lowUnit : Predict.Units hd Q ε h p x := fun w _ q =>
  let s := D6.statusOf x B₀ q.1.1
  let X := scaledSys hd ε h Q p x w s
  ∑ i ∈ family hd Q ε h x w s, ∑ G ∈ X.gaps i, X.Tsq κ₀ i G q.2

theorem lowUnit_nn : Predict.Nonneg hd Q ε h p x (lowUnit hd Q ε h p x hδ hM) := by
  intro w a q
  refine sum_nonneg fun i _ => sum_nonneg fun G _ => sum_nonneg fun r _ => ?_
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact Real.iSup_nonneg fun _ => sq_nonneg _

set_option maxHeartbeats 1400000 in
theorem lowUnit_moment (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (τ : D6.Env L₀ p x) (a : D7.Cover L₀ p x) :
    ∑ q, SCB26.jointLaw2 K₀ (D7.PS x) (B₀).toV2 τ q *
        Real.exp (cLow hd ε h hδ hM *
          Predict.pay hd Q ε h p x (lowUnit hd Q ε h p x hδ hM) w q τ a) ≤
      Real.exp (CLow hd ε h hδ hM *
        (Probe2A5.zWord x.P (D0.path hd ε) w + Probe2A5.biasBare x.P w)) := by
  let s := D6.readStatus x L₀ p τ
  let X := scaledSys hd ε h Q p x w s
  let μ := SCB26.jointLaw2 K₀ (D7.PS x) (B₀).toV2 τ
  let Z := Probe2A5.zWord x.P (D0.path hd ε) w
  have hμ : SCStops.IsProb μ := (SCB26.N.jointLaw2_facts hd x.V K₀ (D7.PS x) (B₀).toV2 τ).1
  have hT : X.TUnit := fun y r σ => SCLevels.fcCut_mem x.P.GS hd _ _ _
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Probe2A5.biasBare_nonneg x.P w)) (CLow_nn hd ε h hδ hM)))
  change ∑ q, μ q * Real.exp (cLow hd ε h hδ hM *
      ∑ i ∈ family hd Q ε h x w s, ∑ G ∈ X.gaps i, X.Tsq κ₀ i G q) ≤ _
  refine (coeff hd ε h hδ hM).choose_spec.choose_spec.2.2 μ X (family hd Q ε h x w s) Z
    hμ (Score.z_nonneg hd ε x w) hT ?_ ?_ (amp_le hd ε h Q p x w s)
    (amp_diff hd ε h Q p x w s ht hw) ?_ ?_ ?_ ?_
  · exact ell_ok hd Q ε h p x w s
  · exact j_card hd Q ε h p x w s
  · exact count_rho hd Q ε h p x w τ ht hw
  · exact n9_scale _ (amplification hd ε) (n9_iface hd Q ε h p x w τ ht hw)
  · exact n15_iface hd Q ε h p x hδ hM w τ ht hw
  · exact gaps_pos hd Q ε h p x w s

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end

/-! A single paid score controls both the full EuFull energy and the
sum of low-level squares of every directional slot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2 altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
local notation "κ₀" => (rate hd ε h hδ hM)
local notation "p₀" => (shift hd ε)
local notation "a₀" => (cLow hd ε h hδ hM)
local notation "b₀" => (CLow hd ε h hδ hM)
local notation "ha₀" => (cLow_pos hd ε h hδ hM)
local notation "hb₀" => (CLow_nn hd ε h hδ hM)
local notation "F₀" => (euFull hd Q ε h p x hδ)
local notation "F₁" => (lowUnit hd Q ε h p x hδ hM)
local notation "hF₀" => (euFull_nonneg hd Q ε h p x hδ)
local notation "hF₁" => (lowUnit_nn hd Q ε h p x hδ hM)

def stopUnit : Predict.Units hd Q ε h p x :=
  mixUnits hd ε h Q p x a₀ b₀ F₀ F₁

local notation "F₂" => (stopUnit hd Q ε h p x hδ hM)

theorem stopUnit_nn : Predict.Nonneg hd Q ε h p x F₂ :=
  mixUnits_nonneg hd ε h Q p x ha₀ hb₀ hF₀ hF₁

theorem stopUnit_paid (ht : 1 ≤ x.t) : Predict.Paid hd Q ε h p x F₂ :=
  mixUnits_paid hd ε h Q p x ha₀ hb₀ (euFull_paid hd Q ε h p x hδ ht)
    (lowUnit_moment hd Q ε h p x hδ hM ht)

def lowCost : ℝ := (mixCoeff hd ε h a₀ b₀)⁻¹

lemma lowCost_pos : 0 < lowCost hd ε h hδ hM :=
  inv_pos.mpr (mixCoeff_pos hd ε h ha₀ hb₀)

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "q₀" => (Prod.fst η,Prod.fst (Prod.snd η))
local notation "X₁" => (scaledSys hd ε h Q p x w s₀)
local notation "ι₀" => (StopsSrc.ι (auxSrc hd Q ε h x w s₀))
local notation "I₀" => (family hd Q ε h x w s₀)
local notation "f₀" => (fun i : ι₀ => issuerTime (Subtype.val i))
local notation "E₂" => (scoreEOf hd Q ε h p x F₂ w η)

theorem cost_full (a : D7.Cover L₀ p x) : scoreEFull hd Q ε h p x hδ w η a ≤ 2 * E₂ a :=
  scoreEOf_mix_ge_left hd ε h Q p x ha₀ hb₀ hF₁ w η a

def lowCharge (i : ι₀) : ℝ :=
  if i ∈ I₀ then ∑ G ∈ (X₁).gaps i, (X₁).Tsq κ₀ i G q₀ else 0

local notation "D₁" => (lowCharge hd Q ε h p x hδ hM w η)

lemma tsq_nn (i : ι₀) (G : ℕ) : 0 ≤ (X₁).Tsq κ₀ i G q₀ := by
  refine sum_nonneg fun r _ => mul_nonneg (Real.exp_pos _).le ?_
  unfold SCStops.Sys.supE
  exact Real.iSup_nonneg fun _ => sq_nonneg _

lemma lowCharge_nn (i : ι₀) : 0 ≤ D₁ i := by
  unfold lowCharge
  split_ifs
  · exact sum_nonneg fun G _ => tsq_nn hd Q ε h p x hδ hM w η i G
  · exact le_rfl

lemma sum_lowCharge :
    ∑ i, D₁ i = ∑ i ∈ I₀, ∑ G ∈ (X₁).gaps i, (X₁).Tsq κ₀ i G q₀ := by
  unfold lowCharge
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem cost_low (a : D7.Cover L₀ p x) :
    ∑ i, D₁ i ≤ lowCost hd ε h hδ hM * E₂ a := by
  rw [sum_lowCharge]
  exact units_right_le_scoreEOf_mix hd ε h Q p x ha₀ hb₀ (f₂ := F₁) hF₀ w η a

variable (α : ℝ)
def lowMarker : Fin (x.t+1) → ℝ := siteBound f₀ D₁ α

local notation "H₁" => (lowMarker hd Q ε h p x hδ hM w η α)

lemma lowMarker_pos (hα : 0 < α) (j : Fin (x.t+1)) : 0 < H₁ j :=
  siteBound_pos f₀ D₁ α (lowCharge_nn hd Q ε h p x hδ hM w η) hα j

theorem lowMarker_sq (a : D7.Cover L₀ p x) :
    ∑ j, H₁ j ^ 2 ≤ α ^ 2 * (1 + lowCost hd ε h hδ hM) * E₂ a := by
  unfold lowMarker
  rw [siteBound_sq_sum f₀ D₁ α (lowCharge_nn hd Q ε h p x hδ hM w η), mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (score_one hd Q ε h p x w η _ (stopUnit_nn hd Q ε h p x hδ hM) a)
      (cost_low hd Q ε h p x hδ hM w η a)) (sq_nonneg _)

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end


/-! U4 at small and moderate depths. Shifting the U5 gap by a fixed
amount preserves the early gate exactly. This prices the entire
pre-threshold interval using one positive radius per issuing time. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2 altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
local notation "κ₀" => (rate hd ε h hδ hM)
local notation "p₀" => (shift hd ε)

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "q₀" => (Prod.fst η,Prod.fst (Prod.snd η))
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "X₁" => (scaledSys hd ε h Q p x w s₀)
local notation "ι₀" => (StopsSrc.ι (auxSrc hd Q ε h x w s₀))
local notation "I₀" => (family hd Q ε h x w s₀)
local notation "f₀" => (fun i : ι₀ => issuerTime (Subtype.val i))
local notation "U₀" => (linkAt hd Q ε h p x w s₀)
local notation "D₁" => (lowCharge hd Q ε h p x hδ hM w η)
variable (i : (auxSrc hd Q ε h x w (D6.observed x (plan hd Q ε h) p η).status).ι)
variable (I : IRec2 d) (b : RowD)
local notation "g₀" => (D5.stopGap I.base b.pos)
local notation "G₁" => (g₀ + p₀)
local notation "N₁" => (SCStops.Ng (D0.stopSlope hd) (Nst_sh hd ε) g₀)
local notation "R₁" => (SCStops.Sys.R X₁ i)
local notation "E₁" => (correction hd Q ε h p x w η i I b)

lemma gate_shift_aux {Ω ι Λ Y Ex P K : Type} (X : SCStops.Sys Ω ι Λ Y Ex P K)
    (gaps : ι → Finset ℕ) (U : ι → ℕ → ℕ → Ω → Ex → ℝ) (J : ι → ℕ → Finset Y)
    (A : ℕ → ℝ) (i : ι) (σ : Ω) {M N g r c : ℕ}
    (hl : ({ X with gaps := gaps, U := U, J := J } : SCStops.Sys Ω ι Λ Y Ex P K).EllOK M N)
    (hr : r < min (SCStops.Ng M N g) ((scaleU { X with gaps := gaps, U := U, J := J } A).R i)) :
    (scaleU { X with gaps := gaps, U := U, J := J } A).gate i (g+c) r σ = X.gate i g r σ := by
  have hn : SCStops.Ng M N g ≤ SCStops.Ng M N (g+c) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)) _
  have ha : ¬ X.ell i (g+c) σ ≤ r :=
    not_le.mpr (hr.trans_le ((min_le_min hn le_rfl).trans (hl i _ σ).1))
  have hb : ¬ X.ell i g σ ≤ r := not_le.mpr (hr.trans_le (hl i g σ).1)
  change X.gate i (g+c) r σ = _
  simp only [SCStops.Sys.gate,Probe3LEVELS.ind,if_neg ha,if_neg hb]

lemma gate_shift {g r : ℕ}
    (hr : r < min (SCStops.Ng (D0.stopSlope hd) (Nst_sh hd ε) g) R₁) :
    (X₁).gate i (g + p₀) r q₀ = (X₀).gate i g r q₀ := by
  let T := sparseSrc hd Q ε h p x w s₀
  exact gate_shift_aux X₀ (fun i => (T.gapsRaw i).filter (fun G => 1 ≤ G))
    T.U T.J (amplification hd ε) i q₀ (c := p₀) (ell_ok hd Q ε h p x w s₀) hr

lemma esucc_eq (hs : SampleGood hd Q ε h p x η) (hc : b.ch = .stop) (r : ℕ) :
    (sparseSys hd Q ε h p x w s₀).U i G₁ r q₀ () = (unitAtDepth L₀ p x w η I b i.1 r none).re := by
  have hv : visible hd Q ε h p x s₀ q₀ := ⟨η,hs,rfl,rfl⟩
  simp only [sparseSys,sparseSrc,if_pos hv,Nat.add_sub_cancel,unitAtDepth,hc,
    D8.status,union_idempotent,linkAt]
  rfl

lemma supE_eq (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    {a : D6.Label d} (ha : D6.physical x w i.1 = some a) (hc : b.ch = .stop)
    (r : ℕ) (hr : r < min N₁ R₁) :
    (X₁).supE i G₁ r q₀ = (amplification hd ε G₁ * ‖E₁ r‖) ^ 2 := by
  let A := fun k => unitAtDepth L₀ p x w η I b i.1 k none
  have hre (k : ℕ) : ((A k).re : ℂ) = A k := by
    simp only [A,unitAtDepth,hc,D8.link,SCShort.z4UOrig,Complex.ofReal_re]
  have hn : |(A r).re - (A (r+1)).re| = ‖A r - A (r+1)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hre, hre]
  change (⨆ e : Unit, ((X₁).Esucc i G₁ r q₀ e) ^ 2) = _
  rw [ciSup_unique]
  change ((X₁).Esucc i G₁ r q₀ ()) ^ 2 = _
  let Y := sparseSys hd Q ε h p x w s₀
  let wgt := amplification hd ε G₁
  have hu : (X₁).Esucc i G₁ r q₀ () =
      wgt * ((X₀).gate i g₀ r q₀ * ((A r).re - (A (r+1)).re)) := by
    change (X₁).gate i G₁ r q₀ * (wgt * Y.U i G₁ r q₀ () - wgt * Y.U i G₁ (r+1) q₀ ()) = _
    rw [← mul_sub, gate_shift hd Q ε h p x w η i hr, mul_left_comm _ wgt]
    dsimp only [Y]
    rw [esucc_eq hd Q ε h p x w η i I b hs hc, esucc_eq hd Q ε h p x w η i I b hs hc]
  rw [hu, correction_norm hd Q ε h p x w η i I b hw ha, ← sq_abs, abs_mul,
    abs_of_pos (amplification_pos hd ε G₁), abs_mul, hn, mul_comm |(X₀).gate i g₀ r q₀|]

local notation "μ₀" => (tilt hd ε)

lemma gap_low (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hi : i ∈ I₀) {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (D6.auxiliary x w L₀ s₀).short i.1 = false) (hc : b.ch = .stop)
    (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) (hS : S ⊆ range (min N₁ R₁)) :
    Real.exp (μ₀ * g₀) * (∑ r ∈ S, Real.exp (μ₀ * r) * ‖E₁ r‖) ≤
      SCStops.cKap 0 κ₀ * Real.sqrt (D₁ i) := by
  have hm : 2 * 0 < κ₀ := by rw [mul_zero]; exact rate_pos hd ε h hδ hM
  have hG : G₁ ∈ (X₁).gaps i :=
    (gap_mem hd Q ε h p x w s₀ i G₁).mpr
      ⟨⟨⟨a,ha⟩,hlong⟩, Nat.add_le_add_right hg _, Nat.add_le_add_right hgt _⟩
  have hGle : (X₁).Tsq κ₀ i G₁ q₀ ≤ D₁ i := by
    rw [lowCharge, if_pos hi]
    exact single_le_sum (f := fun G => (X₁).Tsq κ₀ i G q₀)
      (fun G _ => tsq_nn hd Q ε h p x hδ hM w η i G) hG
  let f := fun r : ℕ => Real.exp (μ₀ * g₀) * (Real.exp (μ₀ * r) * ‖E₁ r‖)
  have he : ∑ r ∈ S, Real.exp (κ₀ * r) * f r ^ 2 ≤ (X₁).Tsq κ₀ i G₁ q₀ := by
    have hsub : S ⊆ range R₁ := fun r hr =>
      mem_range.mpr ((mem_range.mp (hS hr)).trans_le (min_le_right _ _))
    unfold SCStops.Sys.Tsq
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => ?_))
    · refine sum_le_sum fun r hr => ?_
      rw [supE_eq hd Q ε h p x w η i I b hw hs ha hc r (mem_range.mp (hS hr))]
      have hr₀ : r < N₁ := (mem_range.mp (hS hr)).trans_le (min_le_left _ _)
      have hg₁ : g₀ ≤ G₁ := Nat.le_add_right _ _
      have hr₁ : r ≤ SCStops.Ng (D0.stopSlope hd) (Nst_sh hd ε) G₁ :=
        hr₀.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hg₁ _)) _)
      have hf : 0 ≤ f r := mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      apply mul_le_mul _ _ (sq_nonneg _) (Real.exp_pos _).le
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
          (Nat.cast_nonneg _)) (rate_pos hd ε h hδ hM).le)
      · apply pow_le_pow_left₀ hf _ 2
        rw [show f r = Real.exp (μ₀ * (g₀ + (r : ℝ))) * ‖E₁ r‖ by
              rw [mul_add,Real.exp_add,mul_assoc]]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hg₁)
            (Nat.cast_le.mpr hr₁)) (tilt_pos hd ε h).le)) (norm_nonneg _)
    · exact mul_nonneg (Real.exp_pos _).le (Real.iSup_nonneg fun _ => sq_nonneg _)
  have hwcs := SCStops.wcs_exp S f (fun r => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))) hm
  simp only [zero_mul,Real.exp_zero,one_mul] at hwcs
  rw [mul_sum]
  exact hwcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he.trans hGle))
    (SCStops.cKap_nonneg _ _))

variable (α : ℝ)
local notation "H₁" => (lowMarker hd Q ε h p x hδ hM w η α)

theorem low_sum_marker (hα : 0 ≤ α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hi : i ∈ I₀)
    {a : D6.Label d} (ha : D6.physical x w i.1 = some a)
    (hlong : (D6.auxiliary x w L₀ s₀).short i.1 = false) (hc : b.ch = .stop)
    (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) (hS : S ⊆ range (min N₁ R₁)) :
    α * (Real.exp (μ₀ * g₀) * (∑ r ∈ S, Real.exp (μ₀ * r) * ‖E₁ r‖)) ≤
      SCStops.cKap 0 κ₀ * H₁ (issuerTime i.1) := by
  refine (mul_le_mul_of_nonneg_left
    (gap_low hd Q ε h p x hδ hM w η i I b hw hs hi ha hlong hc hg hgt S hS) hα).trans ?_
  rw [mul_left_comm α]
  exact mul_le_mul_of_nonneg_left
    (sqrt_le_siteBound f₀ D₁ α (lowCharge_nn hd Q ε h p x hδ hM w η) hα i)
    (SCStops.cKap_nonneg _ _)

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end


/-! Summed U4 corrections for a preceding stop at its actual issuing
time. One radius per time pays both parts of the level sum. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2 altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
variable (hδ : D0.markLoss hd ≤ δcapSh hd) (hM : M_sh hd = D0.stopSlope hd)
local notation "μ₀" => (tilt hd ε)
local notation "K₁" => (SCStops.cKap 0 (rate hd ε h hδ hM))
local notation "K₂" => (SCStops.cKap (κ_sh_in hd) (κ₁_sh hd))

def prefactor := max K₁ (C_u6 hd ε h * K₂)
def budget := 2 * ((1 + lowCost hd ε h hδ hM) + (1 + C_stopHi hd ε h hδ) * 2)
local notation "θ₀" => (price hd ε)
local notation "K₀" => (prefactor hd ε h hδ hM)

theorem prefactor_nn : 0 ≤ K₀ := (SCStops.cKap_nonneg _ _).trans (le_max_left _ _)
theorem budget_pos : 0 < budget hd ε h hδ hM := by
  have := lowCost_pos hd ε h hδ hM
  have := C_stopHi_pos hd ε h hδ
  unfold budget
  positivity

variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "A₀" => (D6.actual x w L₀ s₀)
local notation "H₁" => (lowMarker hd Q ε h p x hδ hM w η α)
local notation "H₂" => (timeMarker hd Q ε h p x w η α)
local notation "E₂" => (scoreEOf hd Q ε h p x (stopUnit hd Q ε h p x hδ hM) w η)

def marker (j : Fin (x.t+1)) := H₁ j + H₂ j
local notation "H₀" => (marker hd Q ε h p x hδ hM w η α)

theorem marker_pos (hα : 0 < α) (j : Fin (x.t+1)) : 0 < H₀ j :=
  add_pos (lowMarker_pos hd Q ε h p x hδ hM w η α hα j)
    (timeMarker_pos hd Q ε h p x w η α hα j)

theorem marker_sq (a : D7.Cover L₀ p x) :
    ∑ j, H₀ j ^ 2 ≤ α ^ 2 * budget hd ε h hδ hM * E₂ a := by
  have ht := (timeMarker_sq hd Q ε h p x w η α hδ a).trans
    (mul_le_mul_of_nonneg_left (cost_full hd Q ε h p x hδ hM w η a)
      (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (C_stopHi_pos hd ε h hδ).le)))
  calc
    _ ≤ ∑ j, 2 * (H₁ j ^ 2 + H₂ j ^ 2) := by
      refine sum_le_sum fun j _ => ?_
      unfold marker
      nlinarith only [sq_nonneg (H₁ j - H₂ j)]
    _ = 2 * (∑ j, H₁ j ^ 2 + ∑ j, H₂ j ^ 2) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (add_le_add (lowMarker_sq hd Q ε h p x hδ hM w η α a) ht)
          (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
      unfold budget
      ring

variable (I : IRec2 d) (q : D4.Inc d) (j : Fin (x.t+1)) (k : Fin d)
local notation "g₀" => (D5.stopGap I.base (RowD.pos (Prod.fst q)))
local notation "N₁" => (SCStops.Ng (M_sh hd) (Nst_sh hd ε) g₀)
local notation "i₁" => (Sum.inr (j,k) : D6.Index d x.t)
local notation "R₀" => (LvRows.R (RowRep.F A₀) i₁)
local notation "D₁" => (‖D8.multiplier x w q‖)
local notation "B₁" => (fun r : ℕ => ‖unitFixedRow L₀ p x w hd η (I,atLevel q g₀ r)‖)

theorem fixed_low (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hc : q.1.ch = .stop) (hn : q.2.nm = none) (hj : q.1.pos = j.val)
    (hk : q.1.slot = some k.val) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) (hS : S ⊆ range (min N₁ R₀)) :
    α * (∑ r ∈ S, Real.exp (μ₀ * r) * B₁ r) ≤
      D₁ * (K₁ * Real.exp (-(μ₀ * g₀)) * H₁ j) := by
  by_cases hS0 : S = ∅
  · rw [hS0,sum_empty,mul_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg
      (mul_nonneg (SCStops.cKap_nonneg _ _) (Real.exp_pos _).le)
      (lowMarker_pos hd Q ε h p x hδ hM w η α hα j).le)
  obtain ⟨r₁,hr₁⟩ := nonempty_iff_ne_empty.mpr hS0
  have hi := directional_mem hd Q ε h p x w η j k
    (lt_of_le_of_lt (Nat.zero_le _) ((mem_range.mp (hS hr₁)).trans_le (min_le_right _ _)))
  let i : (auxSrc hd Q ε h x w s₀).ι := ⟨i₁,hi⟩
  have hI : i ∈ family hd Q ε h x w s₀ := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> simp [auxSrc,i,dirKey,Idx13.len,Idx13.off]
  let E := correction hd Q ε h p x w η i I q.1
  have ha := low_sum_marker hd Q ε h p x hδ hM w η i I q.1 α hα.le hw hs hI
    (a := (j.val,k)) rfl rfl hc hg hgt S (by rw [hM] at hS; exact hS)
  have hb : α * (∑ r ∈ S, Real.exp (μ₀ * r) * ‖E r‖) ≤ K₁ * Real.exp (-(μ₀ * g₀)) * H₁ j := by
    rw [mul_comm K₁ (Real.exp _), mul_assoc (Real.exp _), Real.exp_neg, inv_mul_eq_div,
      le_div_iff₀ (Real.exp_pos _), mul_assoc α, mul_comm _ (Real.exp _)]
    exact ha
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [mul_left_comm D₁]
  apply congrArg (α * ·)
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  change Real.exp (μ₀ * r) * ‖unitFixedRow L₀ p x w hd η (I,atLevel q g₀ r)‖ = _
  rw [fixed_eq hd Q ε h p x w η I q j k hc hn hj hk hi r
      ((mem_range.mp (hS hr)).trans_le (min_le_right _ _)),norm_mul]
  exact mul_left_comm _ _ _

/-- The positive issued marker is the same for all gaps and levels in the slot.
Both original and endpoint levels use the actual D6 index. -/
theorem fixed_all (hα : 0 < α) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η)
    (hc : q.1.ch = .stop) (hn : q.2.nm = none) (hj : q.1.pos = j.val)
    (hk : q.1.slot = some k.val) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) (hS : S ⊆ range R₀) :
    α * (∑ r ∈ S, Real.exp (μ₀ * r) * B₁ r) ≤
      D₁ * (K₀ * θ₀ ^ g₀ * H₀ j) := by
  let F := fun r : ℕ => Real.exp (μ₀ * r) * B₁ r
  let P := fun r : ℕ => r < N₁
  let Slo := S.filter P
  let Shi := S.filter (fun r => ¬ P r)
  have hlo : Slo ⊆ range (min N₁ R₀) := fun r hr => mem_range.mpr
    (lt_min (mem_filter.mp hr).2 (mem_range.mp (hS (mem_filter.mp hr).1)))
  have hhi : Shi ⊆ Ico N₁ R₀ := fun r hr => mem_Ico.mpr
    ⟨le_of_not_gt (mem_filter.mp hr).2, mem_range.mp (hS (mem_filter.mp hr).1)⟩
  have hK := prefactor_nn hd ε h hδ hM
  have h₁ : α * ∑ r ∈ Slo, F r ≤ D₁ * (K₀ * θ₀ ^ g₀ * H₁ j) := by
    refine (fixed_low hd Q ε h p x hδ hM w η α I q j k hα hw hs hc hn hj hk hg hgt Slo hlo).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (lowMarker_pos hd Q ε h p x hδ hM w η α hα j).le
    rw [show -(μ₀ * (g₀ : ℝ)) = g₀ * -μ₀ by ring, Real.exp_nat_mul]
    exact mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left _ _) _) (by positivity) hK
  have h₂ : α * ∑ r ∈ Shi, F r ≤ D₁ * (K₀ * θ₀ ^ g₀ * H₂ j) := by
    have hle : ∑ r ∈ Shi, F r ≤ ∑ r ∈ Shi, Real.exp (κ_sh_in hd * r) * B₁ r := by
      exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (tilt_le hd ε h hδ hM) (Nat.cast_nonneg _))) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left hle hα.le).trans
      ((fixed_sum hd Q ε h p x w η α I q j k hα hδ ht hw hs hc hn hj hk hg hgt Shi hhi).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (timeMarker_pos hd Q ε h p x w η α hα j).le
    rw [mul_right_comm (C_u6 hd ε h)]
    exact mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (thetaR2_pos hd ε).le (le_max_right _ _) _)
      (pow_nonneg (thetaR2_pos hd ε).le _) hK
  change α * (∑ r ∈ S, F r) ≤ D₁ * (K₀ * θ₀ ^ g₀ * (H₁ j + H₂ j))
  rw [← sum_filter_add_sum_filter_not S P F, mul_add α, mul_add (K₀ * _), mul_add D₁]
  exact add_le_add h₁ h₂

lemma fixed_zero (hc : q.1.ch = .stop) (hn : q.2.nm = none)
    (hj : q.1.pos = j.val) (hk : q.1.slot = some k.val) (r : ℕ) (hr : ¬ r < R₀) :
    unitFixedRow L₀ p x w hd η (I,atLevel q g₀ r) = 0 := by
  have hu : unitBefore L₀ p x w η I (atLevel q g₀ r).1 i₁ = 0 := by
    simp only [unitBefore,atLevel,hc,hr,and_false,if_false]
  simp only [unitFixedRow,index_time x I q j k hn hj hk,hu] <;> simp [atLevel]

/-- The menu may include any levels, even above the actual depth. -/
theorem fixed_menu (hα : 0 < α) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η)
    (hc : q.1.ch = .stop) (hn : q.2.nm = none) (hj : q.1.pos = j.val)
    (hk : q.1.slot = some k.val) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) :
    α * (∑ r ∈ S, Real.exp (μ₀ * r) * B₁ r) ≤
      D₁ * (K₀ * θ₀ ^ g₀ * H₀ j) := by
  refine le_trans (le_of_eq ?_) (fixed_all hd Q ε h p x hδ hM w η α I q j k
    hα ht hw hs hc hn hj hk hg hgt (S ∩ range R₀) inter_subset_right)
  apply congrArg (α * ·)
  symm
  refine sum_subset inter_subset_left ?_
  intro r hr hn'
  have hr' : ¬ r < R₀ := fun h => hn' (mem_inter.mpr ⟨hr,mem_range.mpr h⟩)
  simp only [fixed_zero hd Q ε h p x w η I q j k hc hn hj hk r hr',norm_zero,mul_zero]

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
