import CritFPTAS.CA1V2_P16K3_ReqMatTail
import CritFPTAS.CA1V2_P16K3_ReqRoleTree

/-! Specialization of the matrix-ring estimate to the attained row prices. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open altAgy altAgy.W2 P16K2Skeptic.DartCX ReqLand Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (hs : SampleGood hd Q ε h p x η)
    {D : Finset (Atom d x.t)} {f : Atom d x.t → Part d x.t}
    {W V A : Atom d x.t → ℝ}
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (quote hd Q ε h p x w η a v)

include hx hw hs in
theorem columns
    (he : ∀ y ∈ D, Eligible L₀ p x w W₀ (f y) y ∧ V y = Q₀ (f y) y)
    (hw₀ : ∀ y ∈ D, 0 ≤ W y) (hV : ∀ y ∈ D, W y ≤ V y)
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ)) :
    Columns hd ε h x D f (fun y => W y * Real.exp (A y)) P₀ ν₀ B₀ := by
  refine ⟨fun y hy => mul_nonneg (hw₀ y hy) (Real.exp_pos _).le,?_,?_⟩
  · intro y hy q hq _
    obtain ⟨⟨c,hc,hi⟩,_,ha⟩ := (he y hy).1
    exact (tree_span_size hd Q ε h p x w hx.1 hc hi ha hq).1
  · intro S hS j q M hm hj hq hM
    have hrow := quote_tree_fibre hd Q ε h p x w η a v hx hw hs V S f j q M
      (fun y hy => he y (hS hy)) hj hq hM
    have hc : (core q).1.ch = .mat := hm
    rw [ReqFine.vtx,hc,if_neg (by decide),mul_one] at hrow
    refine le_trans (sum_le_sum fun y hy => ?_) hrow
    exact mul_le_mul (hV y (hS hy)) (Real.exp_le_exp.mpr (hA y (hS hy)))
      (Real.exp_pos _).le ((hw₀ y (hS hy)).trans (hV y (hS hy)))

include hx hw hs in
theorem columns_removeTilt
    (he : ∀ y ∈ D, Eligible L₀ p x w W₀ (f y) y ∧ V y = Q₀ (f y) y)
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ)) :
    Columns hd ε h x D f
      (fun y => removeTilt L₀ σ₀ V y * Real.exp (A y)) P₀ ν₀ B₀ := by
  have hv (y) (hy : y ∈ D) : 0 ≤ V y :=
    (he y hy).2.symm ▸ quote_nn hd Q ε h p x w η a v (f y) y
  refine columns hd Q ε h p x w η a v hx hw hs he
    (fun y hy => div_nonneg (hv _ hy) (Real.exp_pos _).le) ?_ hA
  intro y hy
  have := D0.small_pos hd h
  exact div_le_self (hv y hy) (Real.one_le_exp (by positivity))

include hx hw in
theorem rows_lt {H : Fin (x.t+1) → ℝ}
    (he : ∀ y ∈ D, Eligible L₀ p x w (ReqRead.partW hd Q ε h p x w η a v H) (f y) y) :
    ∀ q ∈ Pool.rows D, q.1.pos < x.t := by
  refine Pool.rows_lt (w := w) ?_
  intro y hy q hq
  obtain ⟨⟨c,hc,hi⟩,hp,ha⟩ := he y hy
  exact role_supported hd Q ε h p x w η v a H hx.1
    (x.P.sdl_bareLive_of_live w hw) hc hi hp ha hq

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
end
