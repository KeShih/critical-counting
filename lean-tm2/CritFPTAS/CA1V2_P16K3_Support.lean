import CritFPTAS.CA1V2_P16K3_I
import CritFPTAS.CA1V2_P16_alt_agy_SampleGood

/-! Apply the same logarithmic peeling estimate to the actual probability law.
The existing sample-law theorem discards the null complement of SampleGood.
The exponential moment and policy variation still hold on the full domain. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2
open Classical

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)

theorem kbd_of_supported (hx : OK (plan hd Q ε h).K ε p x)
    (hc : (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
      (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
      ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
      ∃ f : Units hd Q ε h p x, Nonneg hd Q ε h p x f ∧ Paid hd Q ε h p x f ∧
      ∃ r : Input hd Q ε h p x, ∀ w : Word d x.t, x.P.live w →
        maskBare x.P x.n x.T w ≠ 0 → ∀ η, altAgy.SampleGood hd Q ε h p x η →
        ∀ a θ, NormAt hd Q ε h p x f r u z v w η a θ) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (plan hd Q ε h).K.ρu (plan hd Q ε h).K.ν (plan hd Q ε h).K.rv (plan hd Q ε h).K.CB
        x.n x.T := by
  by_cases ht : x.t ≤ (plan hd Q ε h).block.g
  · exact Short.kbd_short hd Q ε h p x hx ht
  by_cases hn : x.P.S.card ≤ x.t
  · exact kbd_long hd Q ε h p x hx hn
  by_cases hm : ∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0
  · intro u hu z hz v hv
    by_cases hz' : z = 0
    · subst z
      exact zero_cost_bound hd Q ε h p x hx u hv
    by_cases hu' : u = 0
    · subst u
      exact zero_input_bound hd Q ε h p x hx z hv
    obtain ⟨f, hf, hp, r, hr⟩ :=
      hc (lt_of_not_ge ht) (lt_of_not_ge hn) hm u hu' hu z hz' hz v hv
    apply altAgy.square_of_live_charge_sampleGood hd Q ε h p x hx
      (data hd Q ε h p x f r hf hp) hu hz hv
    intro w η a hw hmask
    refine ⟨variation_paid hd Q ε h p x f r hf hp u z v w ⟨hw, hmask⟩ η a,
      fun hl hη θ D => ?_⟩
    obtain ⟨ι, iF, iD, Zn, Rn, δ, E, S, hsb, hj⟩ := hr w hl hmask η hη a θ
    have hB := zero_lt_one.trans_le (D0.base0_ge hd ε h)
    have hρ := (D0.tolerance_pos hd ε h).2.2.2.2.1
    rw [mul_assoc 2 (D0.tolerance hd ε h).χ]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
    exact LogPeel.paired_le_log S hd Q hB hρ (Copies.names hd Q ε h p x w) D _
      (fun k _ => hsb D k) hj
  · exact kbd_zero_mask hd Q ε h p x hx fun w hw => by_contra fun he => hm ⟨w, hw, he⟩

end CritFPTAS.CA1V2J.P16.P16K3
