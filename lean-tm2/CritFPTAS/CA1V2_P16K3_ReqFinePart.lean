import CritFPTAS.CA1V2_P16K3_ReqFineProject
import CritFPTAS.CA1V2_P16K3_ReqFineSplit
import CritFPTAS.CA1V2_P16K3_ReqForeSum
import CritFPTAS.CA1V2_P16K3_ReqRolePair
import CritFPTAS.CA1V2_P16K3_ReqWordCut
import CritFPTAS.CA1V2_P16K3_ReqDarkCap

/-! Pricing each terminal row of an actual part, including the cost of its window. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqFine
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words SCProb Predict P16 P16K
open altAgy altAgy.W2 altAgyR2 ConcreteD ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "F₀" => (canonPart L₀ p)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "D₀" => (nodeRow hd Q ε h p x w η α₀ ∅ False)
local notation "T₀" => (terminalProduct hd Q ε h p x w η α₀ ∅ none)
local notation "M₀" => (ReqFore.total hd ε h)
local notation "V₀" => (ReqFore.root hd Q ε h p x w η)
local notation "C₀" => (D8.placements L₀ p x w)

def pivot (q : D4.Inc d) : Fin (x.t+1) :=
  (D6.atFin (x.t+1) q.1.pos).getD (Fin.last x.t)

def linePrice (H : ℕ) (q : D4.Inc d) : ℝ :=
  if q.1.ch = .fore then
    ReqFore.factor hd ε h H * M₀ * ReqFore.μ hd ε h q * V₀ (pivot x q)
  else shortPay hd ε h H q
local notation "U₀" => (linePrice hd Q ε h p x w η)

theorem linePrice_nn (H : ℕ) (q : D4.Inc d) : 0 ≤ U₀ H q :=
  ite_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (ReqFore.factor_pos hd ε h H).le
    (ReqFore.total_pos hd ε h).le) (ReqFore.μ_nn ..)) (ReqFore.root_nn ..))
      (shortPay_nn ..)

theorem linePrice_core (H : ℕ) (q : D4.Inc d) :
    U₀ H (ReqRole.core (ReqRole.clip q)) = U₀ H q := rfl

variable {c : List (Part d x.t)} {I : Part d x.t}

def winFee (q : D4.Inc d) : ℝ :=
  Real.exp (8 * σ₀ * ((q.1.suppWin.card : ℝ) + 2))
local notation "Z₀" => (winFee hd ε)
local notation "E₀" => (ReqWord.endFee hd ε h)

theorem row_price (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ C₀) (hI : I ∈ c)
    (hp : W₀ (F₀ I) ≠ 0) {q : D4.Inc d} (hq : q ∈ ReqLayout.back I) :
    E₀ q * Z₀ q * D₀ (I.recd,q) ≤ U₀ I.recd.base.term.span (ReqRole.clip q) := by
  have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  have hq' : q ∈ D4.rows I.recd := List.mem_of_mem_drop hq
  have htlt : E₀ q * Z₀ q = residual hd ε h q.1 := by
    rw [residual_factor hd ε h q,(short_indices hd ε h q).1]
    rfl
  rw [htlt,linePrice]
  by_cases hf : q.1.ch = .fore
  · rw [if_pos (show (ReqRole.clip q).1.ch = .fore from hf)]
    have hem : (I.recd,q) ∈ P7.ordered x c :=
      List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq',rfl⟩⟩
    have hp₀ := ReqFore.actual hd Q ε h p x w η H₀ hr ht hw hc hdc hem hf
    refine (saturated hd Q ε h p x w η α₀ ∅ (I.recd,q)).le.trans (hp₀.trans_eq ?_)
    rw [mul_assoc _ M₀,mul_comm M₀,ReqFore.μ_apply]
    rfl
  · rw [if_neg (show (ReqRole.clip q).1.ch ≠ .fore from hf)]
    have hstop := (ReqRole.back_fields hdc hI hq).1
    have hchShort : D4.short q.1 := by
      cases hch : q.1.ch <;> simp [D4.short,hch] at hf hstop ⊢
    exact short_node hd Q ε h p x w η a v α₀ ∅ hr ht hw hs hc hI hq' hchShort hp

theorem terminal_price (hr : 1 ≤ p.R) (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hc : c ∈ C₀) (hI : I ∈ c)
    (hp : W₀ (F₀ I) ≠ 0) :
    ((ReqLayout.back I).map E₀).prod * ((ReqLayout.back I).map Z₀).prod * T₀ I ≤
      ((ReqLayout.back I).map (fun q => U₀ I.recd.base.term.span (ReqRole.clip q))).prod := by
  have ht₀ : T₀ I = ((ReqLayout.back I).map (fun q => D₀ (I.recd,q))).prod := by
    rw [terminalProduct,← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
    refine prod_congr rfl fun i _ => ?_
    simp only [nodeRow,reduceCtorEq,if_false,List.get_eq_getElem]
  rw [ht₀]
  simp only [← List.ofFn_getElem_eq_map, Fin.prod_ofFn, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (nodeRow_nn ..))
    (fun i _ => row_price hd Q ε h p x w η a v hr ht hw hs hc hI hp (List.get_mem _ i))

end CritFPTAS.CA1V2J.P16.P16K3.ReqFine
end
