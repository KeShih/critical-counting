import CritFPTAS.CA1V2_P16K3_ReqParts

/-! The forecast value of a required row has both its fixed cap and
the local square price of the actual issuing site. The latter is
uniform across all the ordinary side windows at that site. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFore
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open private NormCX.PredSq.timeDist from CritFPTAS.CA1V2_P16K3_PredSqDist
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (H : Fin (x.t+1) → ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "s₀" => (D0.small hd ε)
local notation "r₀" => (ReqRead.rate hd ε h)
local notation "b₀" => (geomStar hd Q ε h x w)
local notation "B₀" => (ReqRead.energy hd Q ε h p x w η b₀)
local notation "N₀" => (P4cx.name hd Q ε h p x w η)
local notation "F₀" => (D6.auxiliary x w L₀ (D6.Draw.status (D6.observed x L₀ p η)))
local notation "P₀" => (offPrice hd Q ε h p x w η H)
local notation "Z₀" => (edgeCap hd Q ε h p x w)

def root (i : Fin (x.t+1)) : ℝ := min 1 (r₀ * Real.sqrt (B₀ i))
local notation "V₀" => (root hd Q ε h p x w η)

theorem root_nn (i : Fin (x.t+1)) : 0 ≤ V₀ i :=
  le_min zero_le_one (mul_nonneg (rate_pos hd ε h).le (Real.sqrt_nonneg _))

theorem root_one (i : Fin (x.t+1)) : V₀ i ≤ 1 := min_le_left _ _

theorem root_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ i, V₀ i ^ 2 ≤ r₀^2 * ReqRead.coef hd ε h * E₁ := by
  have hB := energy_sum hd Q ε h p x w η a b₀ ht hw (geomStar_sq hd Q ε h p x w η a ht hw)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (root_nn ..) (min_le_right _ _) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (energy_nn ..)]

private theorem root_le {y z : ℝ} (i : Fin (x.t+1)) (hy : y ≤ z)
    (hb : y ≤ z * (r₀ * Real.sqrt (B₀ i))) : y ≤ z * V₀ i := by
  unfold root
  rcases le_total 1 (r₀ * Real.sqrt (B₀ i)) with hi|hi
  · rwa [min_eq_left hi,mul_one]
  · rwa [min_eq_right hi]

theorem name_le (i : Fin (x.t+1)) (j : Fin x.t) (k : ℕ)
    (hk : j.val ≤ i.val ∧ i.val ≤ j.val + k) :
    N₀ (Fin.rev j) ≤ Real.exp (s₀ * k / 2) * Real.sqrt (B₀ i) := by
  have ht : NormCX.PredSq.timeDist j.val i.val ≤ k := by
    unfold NormCX.PredSq.timeDist
    omega
  have hh : (Real.exp (-(s₀ * k / 2)) * N₀ (Fin.rev j)) ^ 2 ≤ B₀ i := by
    unfold ReqRead.energy
    refine le_add_of_nonneg_of_le (sq_nonneg _) (le_trans ?_
      (single_le_sum (f := fun l : Fin x.t => Real.exp (-s₀ *
        (NormCX.PredSq.timeDist l.val i.val : ℝ)) * N₀ (Fin.rev l) ^ 2)
        (fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mem_univ j)))
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    have ht' : (NormCX.PredSq.timeDist j.val i.val : ℝ) ≤ k := by exact_mod_cast ht
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left ht' (D0.small_pos hd h).le]
  have hn := Real.le_sqrt_of_sq_le hh
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hn

theorem edge_le (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ C₀)
    {e : P7.Entry d} (he : e ∈ P7.ordered x c) (hf : e.2.1.ch = .fore) :
    Z₀ e ≤ zRadius hd ε h e.2.1.rho * r₀⁻¹ * V₀ (ReqStop.issuer x e) := by
  let i := ReqStop.issuer x e
  have hu := (zRestricted_le hd Q ε h p x w e).trans (zEnvelope_le hd Q ε h p x w e)
  have hp := rate_pos hd ε h
  refine root_le hd Q ε h p x w η i ?_ ?_
  · have hm : e.2.1.ch ≠ .mat := by rw [hf]; decide
    simp only [edgeCap,if_neg hm]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_right hu (inv_nonneg.mpr hp.le))
  · have hb : b₀ e.2.1.pos ≤ Real.sqrt (B₀ i) := by
      rw [← (issue_pos hd Q ε h p x w hr hc he).1]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
        (sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    refine (edgeCap_fore hd Q ε h p x w e hf).trans
      ((mul_le_mul hu hb (geomStar_nn ..) (zRadius_nn ..)).trans_eq ?_)
    rw [mul_assoc,← mul_assoc r₀⁻¹,inv_mul_cancel₀ hp.ne',one_mul]

theorem fixed_le (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    {c : List (Part d x.t)} (hc : c ∈ C₀) (o : P7.Occ x c)
    (hf : ((P7.ordered x c).get o).2.1.ch = .fore)
    (hz : ((P7.ordered x c).get o).2.1.term ≠ .z4) :
    P₀ ((P7.ordered x c).get o) ≤ fixedForecast hd Q ε h p x w η c o *
      V₀ (ReqStop.issuer x ((P7.ordered x c).get o)) := by
  refine root_le hd Q ε h p x w η _ ?_ ?_
  · have hs : ((P7.ordered x c).get o).2.1.ch ≠ .stop := by rw [hf]; decide
    simp only [offPrice,if_neg hz,if_neg hs,if_pos hf,offFore]
    exact min_le_right _ _
  · refine (offPrice_fore_le hd Q ε h p x w η H _ hf hz).trans
      ((fore_price hd Q ε h p x w η c hr ht hw hc o hf hz).trans ?_)
    unfold forePrice fixedForecast
    dsimp only
    cases hi : D6.index x ((P7.ordered x c).get o).1 ((P7.ordered x c).get o).2 with
    | none => simp
    | some k =>
      have hp := aux_lt hd Q ε h p x w η c hr hc (List.get_mem _ o) hi
      have ho := forecast_offset hd Q ε h p x w η hr hc (List.get_mem _ o) hi
      simp only [dif_pos hp]
      rw [mul_assoc (P4cx.rootPrice ..),mul_assoc (C_chan ..),
        mul_assoc (Real.exp _) r₀⁻¹,← mul_assoc r₀⁻¹,inv_mul_cancel₀ (rate_pos hd ε h).ne',one_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (name_le hd Q ε h p x w η _ ⟨(F₀).F.pos k,hp⟩ k.len ho)
        (C_chan_pos hd ε h).le) (P4cx.rootPrice_nonneg ..)
end CritFPTAS.CA1V2J.P16.P16K3.ReqFore
end
