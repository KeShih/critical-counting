import CritFPTAS.CA1V2_P16K3_MultiBound
import CritFPTAS.CA1V2_P16K3_InwardArchive
import CritFPTAS.CA1V2_P16K3_InwardResidual

/-! The empty-table and the actual-placement tests have the same
normalization. Their domains differ because a prefix may not have a
legal completion. The required sum uses a separate estimate on legal samples. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx NormCX

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "δ₀" => (δK hd ε h)
local notation "f₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x f₀)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "D₀" => (discard hd Q ε h p x)
local notation "M₀" => (Signal.divisor hd Q ε h p x)
local notation "C₀" => (Inward.selected hd Q ε h p x Arrow.wired)
local notation "r₀" => (issueRate hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "B₀" => (D0.base0 hd ε h)

theorem selected_eq : retained hd Q ε h p x D₀ = C₀ := by
  funext w
  exact retained_eq hd Q ε h p x w

theorem wired_invariant {t : ℕ} : Inward.ByArrow (d := d) (t := t) Arrow.wired := by
  intro c c' he
  unfold Arrow.wired
  rw [he]

variable (q : ℝ)

def actual (w : W₀) (η : H₀) : ℝ :=
  Arrow.psi hd Q ε h x (blocks hd Q ε h p x w)
    (Arrow.major hd Q ε h p x w η (M₀ w η)) q

def emptyTable (w : W₀) (η : H₀) : ℝ :=
  Arrow.psi hd Q ε h x (Inward.archived L₀ p x w)
    (Arrow.major hd Q ε h p x w η (M₀ w η)) q

local notation "T₀" => (emptyTable hd Q ε h p x q)
local notation "V₀" => (actual hd Q ε h p x q)

include hx in
theorem empty_le (hq : 1 ≤ q) (w : W₀) (η : H₀) (a : A₀) :
    (∑ i : Fin (x.t+1), Inward.load hd Q ε h p x Arrow.wired w η a i.val ^ 2) ≤
      (((L₀).block.g : ℝ)+1)^2 * T₀ w η := by
  refine (Inward.squares_le hd Q ε h p x Arrow.wired hx.1 w η a).trans
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Inward.timeSquare_le_psi hd Q ε h p x w η a (M₀ w η)
    (Inward.archived L₀ p x w) q hx (Signal.divisor_pos hd Q ε h p x w η) hq Subset.rfl

include hx in
theorem actual_le (hq : 1 ≤ q) (w : W₀) (η : H₀) (a : A₀) :
    Inward.square hd Q ε h p x Arrow.wired w η a ≤ V₀ w η := by
  have he := clean_bound hd Q ε h p x w η a q hx hq
  rw [retainedSq, selected_eq] at he
  exact he

include hx in
theorem body (hq : 1 < q)
    (archive : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ w : W₀, Good x w → ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        (((L₀).block.g : ℝ)+1)^2 * T₀ w η ≤ r₀ * E₀ w η a)
    (present : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        V₀ w η ≤ r₀ * E₀ w η a ∧
        (1 + 2 / (q - 1)^2) * V₀ w η ≤ χ₀ * E₀ w η a / 64 ∧
        SCCube.b20C δ₀ * V₀ w η ≤ χ₀ * E₀ w η a / 64)
    (required : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        JointPrices hd Q ε h p x f₀ v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  have hn := Stop.jointUnits_nonneg hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
  refine kbd_of_family hd Q ε h p x f₀ D₀ hn
    (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
    (Stop.jointUnits_paid hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) hx ?_ ?_ required
  · intro ht hc hr u _ hu z _ hz η hy a
    rw [selected_eq]
    refine Inward.residual hd Q ε h p x Arrow.wired f₀ hx wired_invariant hn u hu z hz η a ?_ ?_
    · intro w hw
      exact (empty_le hd Q ε h p x hx q hq.le w η a).trans (archive ht hc hr w hw η hy a)
    · intro w hw hm
      exact (actual_le hd Q ε h p x hx q hq.le w η a).trans (present ht hc w hw hm η hy a).1
  · intro ht hc w hw hm hf η hy a
    obtain ⟨_,h1,h2⟩ := present ht hc w hw hm η hy a
    exact tests_of_psi hd Q ε h p x w η a q hx hw hy hf hq h1 h2

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
