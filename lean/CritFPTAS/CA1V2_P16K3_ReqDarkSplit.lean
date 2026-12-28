import CritFPTAS.CA1V2_P16K3_ReqDarkPick
import CritFPTAS.CA1V2_P16K3_ReqArmSlot

/-! Sum over a selected change by channel and physical incidence. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m t : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "F₀" => (canonPart L₀ p)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "E₀" => (selfEdge hd Q ε h p x w G)
local notation "P₀" => (selfPaid hd Q ε h p x w η a v H₀ G)
local notation "S₀" => (stamp hd Q ε h p x w η)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "I₀" => (incidence hd Q ε h p x w G)
local notation "Z₀" => (Pick d x.t)
local notation "R₀" => (rawSlot L₀ x w)
local notation "K₀" => (qualified hd Q ε h p x w η)
local notation "D₀" => (matData hd Q ε h p x w η)
local notation "U₀" => (CanonPart d x.t)
local notation "Y₀" => (CanonComp d x.t)

local notation "OK₀" => (PlacedRoot hd Q ε h p x w η a v α G)

local notation "SC₀" => (stopCoeff hd Q ε h p x w η a α)
local notation "TC₀" => (terminalCoeff hd Q ε h p x w η a α)

/-- Four constants to be fixed independently of the input. -/
structure Factors where
  stop : ℝ
  fore : ℝ
  mat : ℝ
  arm : ℝ
  stop_nn : 0 ≤ stop
  fore_nn : 0 ≤ fore
  mat_nn : 0 ≤ mat
  arm_nn : 0 ≤ arm

variable (rates : Factors)

variable (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)

include hx ht hw in
theorem pick_family (hη : η.1 ∈ indepSets x.P.G x.P.S) (hv : v ∈ dom L₀)
    (hne : S.Nonempty) (hn : ∀ γ ∈ S, P₀ γ ≠ 0) (hdark : ∀ γ ∈ S, ¬ Trim.main γ) :
    ∃ f : Y₀ → Z₀, ∀ γ ∈ S, OK₀ γ (f γ) := by
  have hγ (γ) (hγ : γ ∈ S) := pick_exists hd Q ε h p x w η a v α G hx ht hw
    hη hv (hn γ hγ) (hdark γ hγ)
  obtain ⟨γ,h⟩ := hne
  let f := fun u => if hu : u ∈ S then (hγ u hu).choose else (hγ γ h).choose
  refine ⟨f,fun u hu => ?_⟩
  dsimp only [f]
  rw [dif_pos hu]
  exact (hγ u hu).choose_spec

def stops := S.filter (fun γ => (z γ).stop ≠ none)
def forecasts := S.filter (fun γ => (z γ).stop = none ∧ (z γ).row.1.ch = .fore)
def matrices := S.filter (fun γ => (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
def scalars := S.filter (fun γ => (z γ).stop = none ∧ D4.demand (z γ).row.1)

theorem four_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) :
    (∑ γ ∈ S, P₀ γ) =
      (∑ γ ∈ stops x S z, P₀ γ) + (∑ γ ∈ forecasts x S z, P₀ γ) +
      (∑ γ ∈ matrices x S z, P₀ γ) + ∑ γ ∈ scalars x S z, P₀ γ := by
  simp only [stops,forecasts,matrices,scalars,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun γ hγ => ?_
  by_cases he : (z γ).stop = none
  · have ht := (terminal_channel hd Q ε h p x w η a v α G (hz γ hγ) he).2.2
    cases hc : (z γ).row.1.ch <;> simp [he,D4.demand,hc] at ht ⊢
  · simp [he]

local notation "E₁" => (fun γ => Pick.entry (z γ))
local notation "A₁" => (fun γ => ReqRead.Kernel.atom hd Q ε h p x w (E₁ γ))
local notation "U₁" => (fun γ => P7K.S2w.unw (Pick.row (z γ)))
local notation "F₁" => (fun γ => TC₀ γ (z γ))
local notation "M₁" => (fun γ => (F₁ γ) / matTilt hd ε h (Prod.fst (Pick.row (z γ))))
local notation "V₁" => (fun γ => SC₀ γ (z γ))

variable (b : ℕ → ℝ)
include hx ht hw in
theorem fore_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u) (hj : ∀ γ ∈ S, (z γ).stop = none)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image A₁, ∑ γ ∈ S.filter (fun γ => A₁ γ = r), F₁ γ ≤ K * atomWeight hd ε r) :
    (∑ γ ∈ S, P₀ γ) ≤ K * (ReqRead.Kernel.total hd ε h * d * G.card) := by
  refine le_trans ?_ (grouped_linear_of_sum hd Q ε h p x ht w
    (x.P.sdl_bareLive_of_live w hw) η b hb G hG S E₁
    (fun γ hγ => (hz γ hγ).admissible) F₁ (fun γ _ => terminalCoeff_nn ..) hK hf)
  exact sum_le_sum fun γ hγ =>
    paid_terminal hd Q ε h p x w η a v α G hx (hz γ hγ) (hj γ hγ)

include hx ht hw in
theorem mat_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u)
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ r ∈ S.image A₁, ∀ u ∈ (S.filter fun γ => A₁ γ = r).image U₁,
      ∑ γ ∈ (S.filter fun γ => A₁ γ = r).filter (fun γ => U₁ γ = u), M₁ γ ≤ K) :
    (∑ γ ∈ S, P₀ γ) ≤
      matMultiplicity d * K * matFactor hd ε * (ReqRead.Kernel.total hd ε h * d * G.card) := by
  refine le_trans ?_ (grouped_mat_le hd Q ε h p x ht w
    (x.P.sdl_bareLive_of_live w hw) η b hb G hG S E₁ U₁
    (fun γ hγ => (hz γ hγ).matrix (hj γ hγ).2) M₁
    (fun γ _ => div_nonneg (terminalCoeff_nn ..) (Real.exp_pos _).le) hK hf)
  refine sum_le_sum fun γ hγ => ?_
  have hm : 0 < matTilt hd ε h (z γ).row.1 := Real.exp_pos _
  change P₀ γ ≤ F₁ γ / _ * matTilt hd ε h (z γ).row.1 * _
  rw [div_mul_cancel₀ _ hm.ne']
  exact paid_terminal hd Q ε h p x w η a v α G hx (hz γ hγ) (hj γ hγ).1

include hx ht hw in
theorem scalar_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u)
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1) :
    (∑ γ ∈ S, P₀ γ) ^ 2 ≤ scalarTotal hd ε h * G.card * armSquare hd ε S E₁ F₁ := by
  have h₁ := grouped_scalar_sq hd Q ε h p x ht w (x.P.sdl_bareLive_of_live w hw)
    η b hb G hG S E₁ (fun γ hγ => (hz γ hγ).admissible) (fun γ hγ => (hj γ hγ).2)
    F₁ (fun γ _ => terminalCoeff_nn ..)
  exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => selfPaid_nn ..)
    (sum_le_sum fun γ hγ =>
      paid_terminal hd Q ε h p x w η a v α G hx (hz γ hγ) (hj γ hγ).1) 2).trans h₁

open ReqStop
local notation "s₀" => (D0.small hd ε)
local notation "B₀" => (prefixRate hd ε h α)
local notation "O₀" => (fun γ => Pick.home (z γ))
local notation "p₀" => (fun γ => ReqLayout.front (Pick.home (z γ)))
def Pick.mark (u : Pick d t) := u.home.recd.base.tmark
local notation "t₀" => (fun γ => Pick.mark (z γ))

include hx hw in
theorem stop_cell (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hα : 0 < α)
    (hs : SampleGood hd Q ε h p x η) {V : ℕ → ℝ} (hV : StopColumn hd Q ε h p x w η G V)
    {K : ℝ} (hK : 0 ≤ K) (j m₀ : ℕ)
    {k l H : ℕ} {u : P12.Profile d} (hu : u ∈ P12.profiles hd ε h k l H)
    (hS : ∀ γ ∈ S, (z γ).stop = some j ∧ t₀ γ = m₀ ∧ P12.FitsProfile (O₀ γ) u)
    (hf : ∀ t ∈ S.image p₀, (∑ γ ∈ S.filter (fun γ => p₀ γ = t), V₁ γ) ≤ K) :
    (∑ γ ∈ S, P₀ γ) ≤ K * (B₀ ^ k * Real.exp (-4 * s₀ * H)) * shiftedBid V u j m₀ := by
  have hn := shiftedBid_nn hd Q ε h p x w η G hV u j m₀
  rcases S.eq_empty_or_nonempty with rfl|⟨γ₀,hγ₀⟩
  · rw [sum_empty]
    exact mul_nonneg (mul_nonneg hK (mul_nonneg
      (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _) (Real.exp_pos _).le)) hn
  let i := (z γ₀).row.1.pos
  have hp (γ) (hγ : γ ∈ S) : prefixOK hd Q ε h x w (O₀ γ) :=
    prefix_ok hd Q ε h p x w η a v α G hx (hz γ hγ) (hz γ hγ).mem
  have hm (γ) (hγ : γ ∈ S) :=
    ((hz γ hγ).marked j (hS γ hγ).1).2
  have he (γ) (hγ : γ ∈ S) : (z γ).row.1.pos + stopLag u j = m₀ :=
    (stopLag_eq hd Q ε h p x w η j _ (hp γ hγ) (hm γ hγ) (hS γ hγ).2.2).trans
      (hS γ hγ).2.1
  have hd' (γ) (hγ : γ ∈ S) : stopSelected hd Q ε h p x w η j i (O₀ γ) := by
    rw [show i = (z γ).row.1.pos from Nat.add_right_cancel ((he γ₀ hγ₀).trans (he γ hγ).symm)]
    exact hm γ hγ
  have hc : shiftedBid V u j m₀ = V i := by
    rw [← (hS γ₀ hγ₀).2.1]
    exact shiftedBid_eq hd Q ε h p x w η j i (hp γ₀ hγ₀) (hd' γ₀ hγ₀) (hS γ₀ hγ₀).2.2
  rw [hc,mul_assoc K,mul_comm _ (V i)]
  refine le_trans ?_ (maskedWeightedProfile hd Q ε h p x w η α G j i hV hα
    (x.P.sdl_bareLive_of_live w hw) hs S O₀ V₁
    (fun γ _ => stopCoeff_nn ..) hK m₀ hu
    (fun γ hγ => ⟨hp γ hγ,(hS γ hγ).2⟩) hd' hf)
  exact sum_le_sum fun γ hγ =>
    paid_stop hd Q ε h p x w η a v α G hx (hz γ hγ) (hS γ hγ).1

structure Pattern (d : ℕ) where
  slot : ℕ
  degree : ℕ
  len : ℕ
  gap : ℕ
  profile : P12.Profile d

def modeFee (m : Pattern d) (K : ℕ → ℝ) (i : ℕ) : ℝ :=
  K i * (B₀ ^ m.degree * Real.exp (-4 * s₀ * m.gap))
local notation "L₁" => (modeFee hd ε h α)

def modeNorm (m : Pattern d) (K : ℕ → ℝ) :=
  Real.sqrt (∑ i ∈ range (x.t+1), (L₁ m K i)^2)

def ModeData (r : Pattern d) (K : ℕ → ℝ) : Prop :=
  r.profile ∈ P12.profiles hd ε h r.degree r.len r.gap ∧
  (∀ γ ∈ S, (z γ).stop = some r.slot ∧ P12.FitsProfile (O₀ γ) r.profile) ∧
  ∀ i ∈ range (x.t+1), 0 ≤ K i ∧
    let T := S.filter fun γ => t₀ γ = i
    ∀ t ∈ T.image p₀, (∑ γ ∈ T.filter (fun γ => p₀ γ = t), V₁ γ) ≤ K i

local notation "MD" => (ModeData hd Q ε h p x w η a α)
local notation "MN" => (modeNorm hd ε h x α)

include hx hw in
theorem stop_mode (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hα : 0 < α)
    (hs : SampleGood hd Q ε h p x η) {V : ℕ → ℝ} (hV : StopColumn hd Q ε h p x w η G V)
    {r : Pattern d} {K : ℕ → ℝ} (hr : MD S z r K) :
    (∑ γ ∈ S, P₀ γ) ≤ MN r K * Real.sqrt (stopCoef hd ε h * G.card) := by
  have hm (γ) (hγ : γ ∈ S) : t₀ γ ∈ range (x.t+1) :=
    mem_range.mpr (Nat.lt_succ_of_le
      (prefix_ok hd Q ε h p x w η a v α G hx (hz γ hγ) (hz γ hγ).mem).2.2)
  have hf := sum_fiberwise_of_maps_to (s := S) (t := range (x.t+1)) (g := t₀) hm P₀
  rw [← hf]
  refine le_trans (b := ∑ i ∈ range (x.t+1), L₁ r K i * shiftedBid V r.profile r.slot i)
    (sum_le_sum fun i hi => ?_) ?_
  · refine stop_cell hd Q ε h p x w η a v α G hx hw _ z
      (fun γ hγ => hz γ (mem_filter.mp hγ).1) hα hs hV (hr.2.2 i hi).1
      r.slot i hr.1 ?_ (hr.2.2 i hi).2
    intro γ hγ
    obtain ⟨hγ,hmark⟩ := mem_filter.mp hγ
    exact ⟨(hr.2.1 γ hγ).1,hmark,(hr.2.1 γ hγ).2⟩
  · let X := L₁ r K
    let Y := shiftedBid V r.profile r.slot
    have hh := sum_mul_sq_le_sq_mul_sq (range (x.t+1)) X Y
    have ht₁ : 0 ≤ ∑ i ∈ range (x.t+1), (X i)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have ht₂ : 0 ≤ stopCoef hd ε h * G.card :=
      mul_nonneg (stopCoef_nn ..) (Nat.cast_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt ht₁,Real.sq_sqrt ht₂]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (shiftedBid_sq hd Q ε h p x w η G hV r.profile r.slot) ht₁)

/-- Modes may retain further geometry. Their sums are taken separately
before translating the column back from each marked stop. -/
def StopBudget (A : ℝ) : Prop :=
  ∃ (ι : Type) (mode : CanonComp d x.t → ι) (r : ι → Pattern d) (K : ι → ℕ → ℝ),
    (∀ i ∈ S.image mode, MD (S.filter (fun γ => mode γ = i)) z (r i) (K i)) ∧
    ∑ i ∈ S.image mode, MN (r i) (K i) ≤ A

local notation "SB" => (StopBudget hd Q ε h p x w η a α)

include hx ht hw in
theorem stop_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u) (hα : 0 < α) (hs : SampleGood hd Q ε h p x η)
    {A : ℝ} (hA : SB S z A) :
    (∑ γ ∈ S, P₀ γ) ≤ A * Real.sqrt (stopCoef hd ε h * G.card) := by
  obtain ⟨V,hV⟩ := stopColumn_exists hd Q ε h p x ht w (x.P.sdl_bareLive_of_live w hw)
    η b G hb hG
  obtain ⟨ι,mode,r,K,hK,hb⟩ := hA
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))
  rw [sum_mul,← sum_fiberwise_of_maps_to (s := S) (t := S.image mode) (g := mode)
    (fun _ hu => mem_image_of_mem _ hu) P₀]
  exact sum_le_sum fun i hi => stop_mode hd Q ε h p x w η a v α G hx hw _ z
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hα hs hV (hK i hi)

def ArmBudget (C E : ℝ) : Prop :=
  ∃ (K : Finset (ℕ × List ℕ)) (f : ℕ × List ℕ → ℝ),
    (∀ γ ∈ S, armKey (E₁ γ) ∈ K) ∧
    (∀ k ∈ S.image (fun γ => armKey (E₁ γ)),
      ∑ γ ∈ S.filter (fun γ => armKey (E₁ γ) = k), armTail hd ε (E₁ γ) * F₁ γ ≤
        C * Real.exp (D0.tube hd ε h * ((k.2.length - 1 : ℕ) : ℝ)) * f k) ∧
    armNorm hd ε K f ≤ E

local notation "AB" => (ArmBudget hd Q ε h p x w η a α)

include hx ht hw in
theorem arm_sum (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u)
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hb' : AB S z C E) :
    (∑ γ ∈ S, P₀ γ) ≤ C * Real.sqrt E * Real.sqrt (scalarTotal hd ε h * G.card) := by
  obtain ⟨K,f,hK,hf,hE'⟩ := hb'
  have hn := (armSquare_le hd ε h S E₁ F₁ (fun _ _ => terminalCoeff_nn ..)
    K f C hK hf).trans (mul_le_mul_of_nonneg_left hE' (sq_nonneg _))
  have ht₁ : 0 ≤ scalarTotal hd ε h * G.card :=
    mul_nonneg (scalarTotal_nn ..) (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hE,Real.sq_sqrt ht₁,mul_comm (C^2 * E)]
  exact (scalar_sum hd Q ε h p x w η a v α G hx ht hw S z b hz hb hG hj).trans
    (mul_le_mul_of_nonneg_left hn ht₁)

def ForeBudget (C : ℝ) : Prop :=
  ∀ r ∈ S.image A₁, ∑ γ ∈ S.filter (fun γ => A₁ γ = r), F₁ γ ≤ C * atomWeight hd ε r

def MatBudget (C : ℝ) : Prop :=
  ∀ r ∈ S.image A₁, ∀ u ∈ (S.filter fun γ => A₁ γ = r).image U₁,
    ∑ γ ∈ (S.filter fun γ => A₁ γ = r).filter (fun γ => U₁ γ = u), M₁ γ ≤ C

local notation "ν₀" => (D0.tube hd ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "eu₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "Y₁" => (scoreEOf hd Q ε h p x eu₀ w η a)
local notation "B₁" => (ReqRead.Kernel.total hd ε h * (d : ℝ))

def linear (C : Factors) : ℝ :=
  B₁ * (C.fore + matMultiplicity d * C.mat * matFactor hd ε)
def mixed (C : Factors) : ℝ :=
  C.stop * Real.sqrt (stopCoef hd ε h) + C.arm * Real.sqrt (scalarTotal hd ε h)


/-- Sufficient numerical cap for the two final comparisons. -/
def payment (C : Factors) : ℝ :=
  min (χ₀ / 32 / (1 + |mixed hd ε h C|))
    (1 / (1 + |linear hd ε h C + mixed hd ε h C / 2|))

theorem payment_pos (C : Factors) : 0 < payment hd ε h C := by
  have hc := (D0.tolerance_pos hd ε h).1
  unfold payment
  exact lt_min (div_pos (div_pos hc (by norm_num)) (by positivity))
    (div_pos one_pos (by positivity))

private theorem paid_bound (a b ν : ℝ) (hn : 0 ≤ ν)
    (h : ν ≤ b / (1 + |a|)) : ν * a ≤ b :=
  (mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_left zero_le_one)) hn).trans
    ((le_div_iff₀ (by positivity : (0:ℝ) < 1 + |a|)).mp h)

theorem payment_spec (C : Factors) (hp : ν₀ ≤ payment hd ε h C) :
    ν₀ * mixed hd ε h C ≤ χ₀ / 32 ∧
    ν₀ * (linear hd ε h C + mixed hd ε h C / 2) ≤ 1 :=
  ⟨paid_bound _ _ _ (D0.tube_pos hd ε h).le (hp.trans (min_le_left _ _)),
   paid_bound _ _ _ (D0.tube_pos hd ε h).le (hp.trans (min_le_right _ _))⟩

private theorem combine_real (E J c ν L D : ℝ)
    (hE : 0 ≤ E) (hJ : 0 ≤ J) (hD : 0 ≤ ν * D)
    (ha : ν * D ≤ c / 32) (hb : ν * (L + D / 2) ≤ 1) :
    ν * (L * J + D * Real.sqrt E * Real.sqrt J) ≤ c * E / 64 + J := by
  have hsq : 2 * Real.sqrt E * Real.sqrt J ≤ E + J := by
    have hs := sq_nonneg (Real.sqrt E - Real.sqrt J)
    rw [sub_sq, Real.sq_sqrt hE, Real.sq_sqrt hJ] at hs
    linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_left hsq hD,
    mul_le_mul_of_nonneg_right ha hE,mul_le_mul_of_nonneg_right hb hJ]

private theorem combine_channels (C : Factors) (E J : ℝ) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (ha : ν₀ * mixed hd ε h C ≤ χ₀ / 32)
    (hb : ν₀ * (linear hd ε h C + mixed hd ε h C / 2) ≤ 1) :
    C.stop * ν₀ * Real.sqrt E * Real.sqrt (stopCoef hd ε h * J) +
    C.fore * ν₀ * (B₁ * J) +
    matMultiplicity d * (C.mat * ν₀) * matFactor hd ε * (B₁ * J) +
    C.arm * ν₀ * Real.sqrt E * Real.sqrt (scalarTotal hd ε h * J) ≤ χ₀ * E / 64 + J := by
  have hD : 0 ≤ ν₀ * mixed hd ε h C := mul_nonneg (D0.tube_pos hd ε h).le
    (add_nonneg (mul_nonneg C.stop_nn (Real.sqrt_nonneg _))
      (mul_nonneg C.arm_nn (Real.sqrt_nonneg _)))
  refine le_trans (le_of_eq ?_) (combine_real E J χ₀ ν₀ _ _ hE hJ hD ha hb)
  rw [Real.sqrt_mul (stopCoef_nn hd ε h),Real.sqrt_mul (scalarTotal_nn hd ε h)]
  unfold linear mixed
  ring

/-- The four geometric estimates needed after removing the selected change.
The stopping estimate is the sum of the separate translated profile norms.
The matrix estimate is taken at fixed label and fixed unconnected row. -/
def Estimates (C : Factors) : Prop :=
  SB (stops x S z) z (C.stop * ν₀ * Real.sqrt Y₁) ∧
  ForeBudget hd Q ε h p x w η a α (forecasts x S z) z (C.fore * ν₀) ∧
  MatBudget hd Q ε h p x w η a α (matrices x S z) z (C.mat * ν₀) ∧
  AB (scalars x S z) z (C.arm * ν₀) Y₁

include hx ht hw in
theorem sum_estimates (hz : ∀ γ ∈ S, OK₀ γ (z γ)) (hb : Fits hd Q ε h x w b)
    (hG : ∀ u ∈ G, emission x u) (hα : 0 < α) (hs : SampleGood hd Q ε h p x η)
    (hE : 0 ≤ Y₁) (C : Factors) (he : Estimates hd Q ε h p x w η a α S z C)
    (ha : ν₀ * mixed hd ε h C ≤ χ₀ / 32)
    (hl : ν₀ * (linear hd ε h C + mixed hd ε h C / 2) ≤ 1) :
    (∑ γ ∈ S, P₀ γ) ≤ χ₀ * Y₁ / 64 + G.card := by
  have hn := (D0.tube_pos hd ε h).le
  rw [four_sum hd Q ε h p x w η a v α G S z hz]
  have h₁ := stop_sum hd Q ε h p x w η a v α G hx ht hw (stops x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG hα hs he.1
  have h₂ := fore_sum hd Q ε h p x w η a v α G hx ht hw (forecasts x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2.1)
    (mul_nonneg C.fore_nn hn) he.2.1
  have h₃ := mat_sum hd Q ε h p x w η a v α G hx ht hw (matrices x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2)
    (mul_nonneg C.mat_nn hn) he.2.2.1
  have h₄ := arm_sum hd Q ε h p x w η a v α G hx ht hw (scalars x S z) z b
    (fun γ hγ => hz γ (mem_filter.mp hγ).1) hb hG (fun _ hγ => (mem_filter.mp hγ).2)
    (mul_nonneg C.arm_nn hn) hE he.2.2.2
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans
    (combine_channels hd ε h C Y₁ _ hE (Nat.cast_nonneg _) ha hl)

open P16K2 P16K2S P16K.P3acx

attribute [local irreducible] allReqComps validChoices reqCompCount reqCompVal liftToIdx siteCls

local notation "Y₂" => (allReqComps hd Q ε h p x w η)
local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)
local notation "H₁" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "P₂" => (selfPaid hd Q ε h p x w η a v H₁)
local notation "mk₁" => (mkComp hd Q ε h p x w)

def darkSupport (V : Finset (CanonPart d x.t)) :=
  ((Y₂ \ S).filter (fun γ => ¬ Trim.main γ)).filter (fun γ => P₂ V γ ≠ 0)

local notation "T₁" => (darkSupport hd Q ε h p x w η a v S)

include hx ht hw in
/-- For the actual delivery set and the joint discount, the four
coefficient estimates and two numerical tube conditions suffice for
the non-retained term of the level decomposition. -/
theorem dark_sum
    (ha : ν₀ * mixed hd ε h rates ≤ χ₀ / 32)
    (hl : ν₀ * (linear hd ε h rates + mixed hd ε h rates / 2) ≤ 1)
    (hs : SampleGood hd Q ε h p x η) (hv : v ∈ InterpLog.tube (L₀).K.rv)
    (he : ∀ r : PlacedReq hd Q ε h p x w, let G := trimTargets (mk₁ r (f₀ r))
      ∀ f : CanonComp d x.t → Pick d x.t,
        (∀ γ ∈ T₁ G, PlacedRoot hd Q ε h p x w η a v α₀ G γ (f γ)) →
        Estimates hd Q ε h p x w η a α₀ (T₁ G) f rates) :
    ∀ r : PlacedReq hd Q ε h p x w, let G := trimTargets (mk₁ r (f₀ r))
      (∑ γ ∈ Y₂ \ S with ¬ Trim.main γ, P₂ G γ) ≤ χ₀ * Y₁ / 64 + G.card := by
  intro r G
  have hE : 0 ≤ Y₁ := by
    have hf := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
    exact zero_le_one.trans (scoreB26_ge_one _ _ _ _ (fun b _ _ A => hf b A _)
      (obstacle_ge hd ε) w η a)
  have hf : (∑ γ ∈ T₁ G, P₂ G γ) = ∑ γ ∈ Y₂ \ S with ¬ Trim.main γ, P₂ G γ := by
    refine sum_subset (filter_subset _ _) fun γ hγ he => ?_
    exact Classical.byContradiction fun h => he (mem_filter.mpr ⟨hγ,h⟩)
  rw [← hf]
  rcases (T₁ G).eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty]
    exact add_nonneg (div_nonneg (mul_nonneg (D0.tolerance_pos hd ε h).1.le hE)
      (by norm_num)) (Nat.cast_nonneg _)
  have hc : r.1.1.2 ∈ D8.placements L₀ p x w := by
    rw [← P21.Occurrence.placed_map]
    exact List.mem_map.mpr ⟨_,r.1.2,rfl⟩
  have hG := target_emission hd Q ε h p x w hx.1 hc
    (trimTargets_sub hd Q ε h p x w r (f₀ r))
  obtain ⟨g,hg⟩ := pick_family hd Q ε h p x w η a v α₀ G hx ht hw (T₁ G) hs.1
    ((P8.dom_tube hd Q ε h).2 hv) hn (fun _ hγ => (mem_filter.mp hγ).2)
    (fun _ hγ => (mem_filter.mp (mem_filter.mp hγ).1).2)
  obtain ⟨b,_,_,hb⟩ := exists_fits hd Q ε h p x ht w (x.P.sdl_bareLive_of_live w hw) η a
  exact sum_estimates hd Q ε h p x w η a v α₀ G hx ht hw (T₁ G) g b hg hb hG
    (LinkSum.alpha_pos hd ε h) hs hE rates (he r g hg) ha hl
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
