import CritFPTAS.CA1V2_P16K3_ReqPrefixActual
import CritFPTAS.CA1V2_P16K3_ReqNodeRows
import CritFPTAS.CA1V2_P16K3_ReqRoleRows

/-! A wall has no terminal rows. Its whole row product, including the
kappa charges and the cap on each active change, is its stop prefix. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "C₀" => (D8.placements L₀ p x w)
local notation "F₀" => (canonPart L₀ p)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "P₀" => (offPrice hd Q ε h p x w η H₀)
local notation "U₀" => (baseOuter hd Q ε h p x w η a)
local notation "R₀" => (ReqStop.prefixPrice hd Q ε h p x w η α₀)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))

private theorem stamp_product (u : CanonPart d x.t) :
    nodeWeight W₀ (fun e _ => K₀ e) (S₀ u) =
      W₀ u * ∏ q : Fin (D4.rows u.core.recd).length,
        let e := (u.core.recd,(D4.rows u.core.recd).get q)
        if A₀ e then K₀ e else 1 := by
  unfold nodeWeight ReqSelf.stamp
  dsimp only
  congr 1
  rw [← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k _ _ => ?_
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_finRange,List.getElem_ofFn,Fin.cast_mk]
  split_ifs <;> rfl

/-- The wall node pays the base cost once. Each stop absorbs its own
kappa factor, and only an active change contributes an edge price. -/
theorem node_bound (hx : OK (L₀).K ε p x) {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    nodeWeight W₀ (fun e _ => K₀ e) (S₀ (F₀ I)) ≤
      ν₀ ^ degTotal I.intrinsic * Real.exp (ν₀ * ReqStop.basePart L₀ I) *
        ‖D9.replay L₀ p x w Y₀ false I * D8.coverFactor L₀ p x w Y₀ I‖ * R₀ I := by
  have he (k : ℕ) : Real.exp (ν₀ * k) = Real.exp ν₀ ^ k := by
    rw [mul_comm,Real.exp_nat_mul]
  rw [he]
  change nodeWeight W₀ (fun e _ => K₀ e) (S₀ (F₀ I)) ≤ U₀ I * R₀ I
  rw [stamp_product hd Q ε h p x w η a v]
  by_cases hp : W₀ (F₀ I) = 0
  · rw [hp,zero_mul]
    exact mul_nonneg (baseOuter_nn ..) (ReqStop.prefixPrice_nn ..)
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hb := (ReqRole.back_empty hdec hi).mpr hk
  have hf : ReqLayout.front I ++ ReqLayout.back I = D4.rows I.recd := by
    rw [ReqLayout.front,ReqLayout.back,List.take_append_drop]
  rw [hb,List.append_nil] at hf
  have hpre := ReqStop.prefixPrice_prod hd Q ε h p x w η α₀ I
    (ReqStop.prefixOK_of_placed hd Q ε h p x w hx.1 hc hi)
  rw [hf] at hpre
  have hrow := partW_splive hd Q ε h p x w η a v H₀ hp
  have hpart : W₀ (F₀ I) = partOuter hd Q ε h p x w η a I *
      ∏ j : Fin (D4.rows I.recd).length, P₀ (I.recd,(D4.rows I.recd).get j) := by
    rw [partW,outerValue_eq hd Q ε h p x w η a (outer_invariant hd Q ε h p x w η a hx) hc hi,
      if_pos (show ∀ q ∈ D4.rows (F₀ I).core.recd, rowUsed hd Q ε h p x w η v
        ((F₀ I).core.recd,q) from hrow)]
    rfl
  rw [hpart,partOuter_rows hd Q ε h p x w η a hc hi,hpre,
    mul_assoc (U₀ I),mul_assoc (U₀ I),← prod_mul_distrib,
    show (F₀ I).core.recd = I.recd from rfl,← prod_mul_distrib]
  apply le_of_eq
  refine congrArg (fun z : ℝ => U₀ I * z) (prod_congr rfl fun i _ => ?_)
  let q := (D4.rows I.recd).get i
  let e := (I.recd,q)
  have ha : A₀ e ↔ q.1.term = .z4 :=
    active_iff hd Q ε h p x w η (hrow q (List.get_mem _ i)).1
  change Real.exp (ν₀ * q.1.kappa) * P₀ e * (if A₀ e then K₀ e else 1) =
    Real.exp (ν₀ * q.1.kappa) * P₀ e * (if q.1.term = .z4 then K₀ e else 1)
  simp only [ha]


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
