import CritFPTAS.CA1V2_P16K3_ReqDarkFore
import CritFPTAS.CA1V2_P16K3_ReqLandRole
import CritFPTAS.CA1V2_P16K3_ReqCodeMass
import CritFPTAS.CA1V2_P16K3_MatPaid

/-! Compare the actual role dimensions at a selected forecast with the
degree, continuation and stretch budget of its physical record. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))

variable {j k l G' : ℕ}

include hx in
theorem primary_span {I : Part d x.t} (ha : ReqWord.Actual L₀ p x w j k l G' I) :
    (primary (F₀ I)).span + ReqLand.stretchWidth (primary (F₀ I)) ≤ markPad hd ε I := by
  obtain ⟨c,hc,hi⟩ := ha.decorate
  have ht := ha.long hd Q ε h p x w hx.1
  have hs := (ha.bounds hd Q ε h p x w hx.1 ht).2.2.2
  rw [ReqLand.primary_width hc hi,markPad,ha.gap,ha.degree,ha.cont]
  change I.recd.base.term.span + G' ≤ _
  unfold ReqWord.padB
  omega

variable {γ : CanonComp d x.t} {b : Pick d x.t}
theorem forecast_dimensions (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .fore) :
    MatJoint.length (clip b.row).1 = 0 ∧ (clip b.row).1.suppWin.card = 0 ∧
    (clip b.row).1.ch = .fore := by
  rw [forecast_row hd Q ε h p x w η a v G hz hj]
  exact ⟨rfl,rfl,rfl⟩

include hx in
theorem forecast_root (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .fore)
    (hA : ∀ q : D4.Inc d, (primary b.owner).row = some q →
      A (primary b.owner) ≤ σ₀ * (1 + ((primary b.owner).span : ℝ) +
        ReqLand.stretchWidth (primary b.owner) + MatJoint.length q.1 +
        q.1.suppWin.card + ((if q.1.ch = .fore then 0 else ReqRead.depth q.1 : ℕ):ℝ))) :
    A (primary b.owner) ≤ σ₀ * (1 + 2 * (markPad hd ε b.home:ℝ) + b.row.1.rho) := by
  have hu := hA _ (root_row hd Q ε h p x w η a v G hz hj.1)
  obtain ⟨h₁,h₂,h₃⟩ := forecast_dimensions hd Q ε h p x w η a v G hz hj
  rw [h₁,h₂,if_pos h₃,Nat.cast_zero,add_zero,add_zero,add_zero] at hu
  have hi := forecast_actual hd Q ε h p x w η a v G hz hj.1 rfl
    (k := b.home.recd.base.kDeg) (l := b.home.recd.base.lCont)
    (g := b.home.recd.base.Gst) rfl
  have hv := primary_span hd Q ε h p x w hx hi
  rw [show F₀ b.home = b.owner from hz.canon _ hz.mem] at hv
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (D0.small_pos hd h).le (by norm_num)))
  have he : ((primary b.owner).span:ℝ) + ReqLand.stretchWidth (primary b.owner) ≤
      (markPad hd ε b.home:ℝ) := by exact_mod_cast hv
  linarith only [he,Nat.cast_nonneg (α := ℝ) (markPad hd ε b.home),
    Nat.cast_nonneg (α := ℝ) b.row.1.rho]

/- Apply the common role budget just to the subfamily whose designated
change is a forecast. All other channels are left out of this sum. -/
include hx hw in
theorem forecasts_bound (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, ∀ q : D4.Inc d, y.row = some q →
      A y ≤ σ₀ * (1 + (y.span : ℝ) + ReqLand.stretchWidth y + MatJoint.length q.1 +
        q.1.suppWin.card + ((if q.1.ch = .fore then 0 else ReqRead.depth q.1 : ℕ):ℝ)))
    (hs : SampleGood hd Q ε h p x η) (ht : ν₀ ≤ gradesCap hd ε h) :
    ForeBudget hd Q ε h p x w η a α₀ (forecasts x S z) z (forePrice hd ε h * ν₀) := by
  have hT (γ) (hγ : γ ∈ forecasts x S z) : γ ∈ S := (mem_filter.mp hγ).1
  refine fore_budget hd Q ε h p x w η a v G hx hw D R W A (forecasts x S z) z hn hl
    (fun γ hy => hz γ (hT γ hy)) (fun _ hy => (mem_filter.mp hy).2)
    (fun γ hy => hc γ (hT γ hy)) (fun γ hy => hdm γ (hT γ hy))
    (fun γ hy => hr γ (hT γ hy)) (fun γ hy => hf γ (hT γ hy)) ?_ hs
    (gradesCap_le hd ε h ht)
  intro γ hy
  have hγ := hz γ (hT γ hy)
  exact forecast_root hd Q ε h p x w η a v G hx A hγ (mem_filter.mp hy).2
    (hA _ (hdm γ (hT γ hy) (root_in hd Q ε h p x w η a v G hγ)))
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
