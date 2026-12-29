import CritFPTAS.CA1V2_P16K3_ReqDarkPick

/-! The exact row product when every active occurrence pays the full cap. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "P₀" => (offPrice hd Q ε h p x w η H₀)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "U₀" => (CanonPart d x.t)
local notation "ν₀" => (D0.tube hd ε h)
local notation "B₀" => (baseOuter hd Q ε h p x w η a)
local notation "D₀" => (plain hd Q ε h p x w η a α)
local notation "N₀" => (nodeWeight W₀ (fun e _ => K₀ e))

theorem stamp_product (W : U₀ → ℝ) (E : P7.Entry d → U₀ → ℝ) (u : U₀) :
    nodeWeight W E (S₀ u) = W u * ∏ j : Fin (D4.rows u.core.recd).length,
      let e := (u.core.recd,(D4.rows u.core.recd).get j)
      if A₀ e then E e u else 1 := by
  unfold nodeWeight ReqSelf.stamp
  dsimp only
  congr 1
  rw [← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_finRange,List.getElem_ofFn,Fin.cast_mk]
  split_ifs <;> rfl

include hx in
theorem plain_rows {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c) :
    D₀ I = B₀ I * ∏ j : Fin (D4.rows I.recd).length,
      let q := (D4.rows I.recd).get j
      Real.exp (ν₀ * q.1.kappa) * P₀ (I.recd,q) *
        (if q.1.term = .z4 then K₀ (I.recd,q) else 1) := by
  let f := fun q : D4.Inc d =>
    Real.exp (ν₀ * q.1.kappa) * P₀ (I.recd,q) * (if q.1.term = .z4 then K₀ (I.recd,q) else 1)
  have hp (l : List (D4.Inc d)) : (∏ j : Fin l.length, f (l.get j)) = (l.map f).prod := by
    rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
    rfl
  have ho := ReqStop.prefixOK_of_placed hd Q ε h p x w hx.1 hc hI
  rw [plain,ReqStop.prefixPrice_prod hd Q ε h p x w η α I ho,terminalProduct_none,mul_assoc]
  change B₀ I * ((∏ j : Fin (ReqLayout.front I).length, f ((ReqLayout.front I).get j)) *
      ∏ j : Fin (ReqLayout.back I).length, f ((ReqLayout.back I).get j)) =
    B₀ I * ∏ j : Fin (D4.rows I.recd).length, f ((D4.rows I.recd).get j)
  rw [hp,hp,hp,← List.prod_append,← List.map_append,
    ReqLayout.front,ReqLayout.back,List.take_append_drop]

include hx in
/-- A nonzero actual part has exactly the advertised saturated price. -/
theorem cap_eq_plain {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hI : I ∈ c) (hp : W₀ (F₀ I) ≠ 0) :
    N₀ (S₀ (F₀ I)) = D₀ I := by
  have hrow := partW_splive hd Q ε h p x w η a v H₀ hp
  have hpart : W₀ (F₀ I) = partOuter hd Q ε h p x w η a I *
      ∏ j : Fin (D4.rows I.recd).length, P₀ (I.recd,(D4.rows I.recd).get j) := by
    rw [partW,outerValue_eq hd Q ε h p x w η a (outer_invariant hd Q ε h p x w η a hx) hc hI,
      if_pos (show ∀ q ∈ D4.rows (F₀ I).core.recd, rowUsed hd Q ε h p x w η v
        ((F₀ I).core.recd,q) from hrow)]
    rfl
  rw [stamp_product hd Q ε h p x w η,hpart,partOuter_rows hd Q ε h p x w η a hc hI,
    plain_rows hd Q ε h p x w η a α hx hc hI,
    mul_assoc (B₀ I),mul_assoc (B₀ I),← prod_mul_distrib,
    show (F₀ I).core.recd = I.recd from rfl,← prod_mul_distrib]
  refine congrArg (fun y : ℝ => B₀ I * y) (prod_congr rfl fun j _ => ?_)
  let q := (D4.rows I.recd).get j
  let e := (I.recd,q)
  have ha : A₀ e ↔ q.1.term = .z4 :=
    active_iff hd Q ε h p x w η (hrow q (List.get_mem _ j)).1
  change Real.exp (ν₀ * q.1.kappa) * P₀ e * (if A₀ e then K₀ e else 1) =
    Real.exp (ν₀ * q.1.kappa) * P₀ e * (if q.1.term = .z4 then K₀ e else 1)
  simp only [ha]

include hx in
theorem cap_le_plain {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c) :
    N₀ (S₀ (F₀ I)) ≤ D₀ I := by
  by_cases hp : W₀ (F₀ I) = 0
  · rw [stamp_product hd Q ε h p x w η,hp,zero_mul]
    exact plain_nn ..
  exact (cap_eq_plain hd Q ε h p x w η a v α hx hc hI hp).le

/-- Any nonnegative edge weights dominated by the full edge cap are
dominated at the stamped node as well. -/
theorem stamp_le_cap (u : U₀) (E : P7.Entry d → U₀ → ℝ)
    (he : ∀ e, 0 ≤ E e u ∧ E e u ≤ K₀ e) :
    nodeWeight W₀ E (S₀ u) ≤ N₀ (S₀ u) := by
  rw [stamp_product hd Q ε h p x w η,stamp_product hd Q ε h p x w η]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (partW_nn ..)
  · intro j _
    exact ite_nonneg (he _).1 zero_le_one
  · intro j _
    dsimp only
    split
    · exact (he _).2
    · exact le_rfl
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
