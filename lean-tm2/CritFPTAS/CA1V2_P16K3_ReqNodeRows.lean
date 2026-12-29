import CritFPTAS.CA1V2_P16K3_ReqStopMasked
import CritFPTAS.CA1V2_P16K3_ReqSelfPrice
import CritFPTAS.CA1V2_P16K3_ReqStopFibre

/-! Split a self-priced node into its outer coefficient, one stop
prefix and the terminal rows. Retain the actual incidence at any
one designated stop or terminal index. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgy.W2 altAgyR2 ConcreteD
open scoped Classical
open private ReqStop.part_cost from CritFPTAS.CA1V2_P16K3_ReqStopFibre
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (α : ℝ) (G : Finset (CanonPart d x.t))
local notation "L₀" => (plan hd Q ε h)
local notation "Y₀" => (Readers.atTail L₀ p x η a (Prod.snd (Prod.snd (Prod.snd (P8.basePoint L₀ p x)))))
local notation "ν₀" => (D0.tube hd ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α)
local notation "F₀" => (canonPart L₀ p)
local notation "O₀" => (partOuter hd Q ε h p x w η a)
local notation "P₀" => (offPrice hd Q ε h p x w η H₀)
local notation "W₀" => (partW hd Q ε h p x w η a v H₀)
local notation "E₀" => (selfEdge hd Q ε h p x w G)
local notation "S₀" => (ReqSelf.stamp hd Q ε h p x w η)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "I₀" => (Kernel.incidence hd Q ε h p x w G)
local notation "K₀" => (edgeCap hd Q ε h p x w)
local notation "V₀" => (ReqStop.prefixFee hd Q ε h p x w η α)
local notation "R₀" => (ReqStop.prefixPrice hd Q ε h p x w η α)
local notation "M₀" => (ReqStop.stopMasked hd Q ε h p x w η α G)

/-- The contribution after assigning each kappa factor to its own row. -/
def baseOuter (I : Part d x.t) : ℝ :=
  ν₀ ^ degTotal I.intrinsic * Real.exp ν₀ ^ ReqStop.basePart L₀ I *
    ‖D9.replay L₀ p x w Y₀ false I * D8.coverFactor L₀ p x w Y₀ I‖
local notation "U₀" => (baseOuter hd Q ε h p x w η a)

theorem baseOuter_nn (I : Part d x.t) : 0 ≤ U₀ I :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (pow_nonneg (Real.exp_pos _).le _)) (norm_nonneg _)

theorem partOuter_rows {c : List (Part d x.t)} (hc : c ∈ C₀) {I : Part d x.t} (hI : I ∈ c) :
    O₀ I = U₀ I * ∏ j : Fin (D4.rows I.recd).length,
      Real.exp (ν₀ * ((D4.rows I.recd).get j).1.kappa) := by
  have hsum : ((D4.rows I.recd).map fun q => q.1.kappa).sum =
      ∑ j : Fin (D4.rows I.recd).length, ((D4.rows I.recd).get j).1.kappa := by
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  have he (k : ℕ) : Real.exp (ν₀ * k) = Real.exp ν₀ ^ k := by
    rw [mul_comm,Real.exp_nat_mul]
  simp only [partOuter,baseOuter,ReqStop.part_cost p x w L₀ hc hI,hsum,pow_add,he,
    prod_pow_eq_pow_sum]
  rw [← mul_assoc, mul_right_comm]

/-- Only a specified occurrence retains the actual column incidence. -/
def nodeRow (keep : Prop) (e : P7.Entry d) : ℝ :=
  Real.exp (ν₀ * e.2.1.kappa) * P₀ e *
    (if e.2.1.term = .z4 then (if keep then I₀ e else K₀ e) else 1)
local notation "D₀" => (nodeRow hd Q ε h p x w η α G)

def terminalProduct (k : Option ℕ) (I : Part d x.t) : ℝ :=
  ∏ j : Fin (ReqLayout.back I).length, D₀ (k = some j.val) (I.recd,(ReqLayout.back I).get j)
local notation "T₀" => (terminalProduct hd Q ε h p x w η α G)

theorem nodeRow_nn (keep : Prop) (e : P7.Entry d) : 0 ≤ D₀ keep e :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (offPrice_nn ..)) (ite_nonneg
    (ite_nonneg (sum_nonneg fun _ _ => edgePrice_nn ..) (edgeCap_nn ..)) zero_le_one)

theorem terminalProduct_nn (k : Option ℕ) (I : Part d x.t) : 0 ≤ T₀ k I :=
  prod_nonneg fun _ _ => nodeRow_nn ..

theorem nodeRow_le (keep : Prop) (e : P7.Entry d) : D₀ True e ≤ D₀ keep e := by
  unfold nodeRow
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (offPrice_nn ..))
  split
  · rw [if_pos trivial]
    split
    · exact le_rfl
    · rw [Kernel.incidence,edgePrice_sum]
      exact min_le_right _ _
  · exact le_rfl

theorem nodeRow_change (e : P7.Entry d) (hz : e.2.1.term = .z4) :
    D₀ True e = Real.exp (ν₀ * e.2.1.kappa) * I₀ e := by
  simp only [nodeRow,offPrice,hz,if_true,mul_one]

theorem nodeRow_stop (J : IRec2 d) (q : D4.Inc d) (hq : q.1.ch = .stop) :
    D₀ False (J,q) = V₀ J q := by
  rw [ReqStop.prefixFee_eq hd Q ε h p x w η α J q hq]
  simp only [nodeRow,if_false]

theorem nodeRow_saturated (e : P7.Entry d) :
    D₀ False e = Real.exp (ν₀ * e.2.1.kappa) * P₀ e *
      (if e.2.1.term = .z4 then K₀ e else 1) := by
  simp only [nodeRow,if_false]

theorem terminalProduct_none (I : Part d x.t) :
    T₀ none I = ∏ j : Fin (ReqLayout.back I).length,
      let e := (I.recd,(ReqLayout.back I).get j)
      Real.exp (ν₀ * e.2.1.kappa) * P₀ e * (if e.2.1.term = .z4 then K₀ e else 1) := by
  refine prod_congr rfl fun i _ => ?_
  simp only [nodeRow,reduceCtorEq,if_false]

def directRows (I : Part d x.t) (l : List (D4.Inc d)) : ℝ :=
  (l.map (fun q => D₀ True (I.recd,q))).prod
local notation "D₁" => (directRows hd Q ε h p x w η α G)

theorem directRows_prod (I : Part d x.t) (l : List (D4.Inc d)) :
    D₁ I l = ∏ j : Fin l.length, D₀ True (I.recd,l.get j) := by
  rw [directRows,← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  rfl

theorem directRows_nn (I : Part d x.t) (l : List (D4.Inc d)) : 0 ≤ D₁ I l := by
  rw [directRows_prod]
  exact prod_nonneg fun _ _ => nodeRow_nn ..

theorem directRows_back (I : Part d x.t) (k : Option ℕ) :
    D₁ I (ReqLayout.back I) ≤ T₀ k I := by
  rw [directRows_prod]
  exact prod_le_prod₀ (fun _ _ => nodeRow_nn ..) (fun _ _ => nodeRow_le ..)

theorem directRows_front (I : Part d x.t) (ho : ReqStop.prefixOK hd Q ε h x w I) :
    D₁ I (ReqLayout.front I) ≤ R₀ I := by
  rw [directRows_prod,ReqStop.prefixPrice_prod hd Q ε h p x w η α I ho]
  refine prod_le_prod₀ (fun _ _ => nodeRow_nn ..) fun i _ => ?_
  refine (nodeRow_le hd Q ε h p x w η α G False _).trans_eq ?_
  exact nodeRow_saturated ..

theorem directRows_masked (I : Part d x.t) (ho : ReqStop.prefixOK hd Q ε h x w I)
    (j : ℕ) (hz : ∀ q, (ReqLayout.front I)[j]? = some q → q.1.term = .z4) :
    D₁ I (ReqLayout.front I) ≤ M₀ j I := by
  rw [directRows_prod,ReqStop.stopMasked]
  refine prod_le_prod₀ (fun _ _ => nodeRow_nn ..) fun i _ => ?_
  dsimp only
  split
  · rename_i hi
    refine (nodeRow_change hd Q ε h p x w η α G _ ?_).le
    exact hz _ (List.getElem?_eq_some_iff.mpr ⟨hi ▸ i.isLt,by subst j; rfl⟩)
  · obtain ⟨ij,_,hq⟩ := P7K.S3w.forall₂_mem ho.1 (List.get_mem (ReqLayout.front I) i)
    obtain ⟨_,_,_,hch,_⟩ := P7K.S4c.stopped_data L₀ x w hq
    exact (nodeRow_le hd Q ε h p x w η α G False _).trans_eq
      (nodeRow_stop hd Q ε h p x w η α G I.recd _ hch)

variable (hx : OK (plan hd Q ε h).K ε p x)
local notation "N₀" => (fun I : Part d x.t => nodeWeight W₀ E₀ (S₀ (F₀ I)))

include hx in
theorem self_rows {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hI : I ∈ c) (hp : W₀ (F₀ I) ≠ 0) :
    N₀ I = U₀ I * D₁ I (ReqLayout.front I) * D₁ I (ReqLayout.back I) := by
  have hrow := partW_splive hd Q ε h p x w η a v H₀ hp
  have hpart : W₀ (F₀ I) = O₀ I *
      ∏ j : Fin (D4.rows I.recd).length, P₀ (I.recd,(D4.rows I.recd).get j) := by
    rw [partW,outerValue_eq hd Q ε h p x w η a (outer_invariant hd Q ε h p x w η a hx) hc hI,
      if_pos (show ∀ q ∈ D4.rows (F₀ I).core.recd, rowUsed hd Q ε h p x w η v
        ((F₀ I).core.recd,q) from hrow)]
    rfl
  have he : D₁ I (ReqLayout.front I) * D₁ I (ReqLayout.back I) = D₁ I (D4.rows I.recd) := by
    rw [directRows,directRows,← List.prod_append,← List.map_append,ReqLayout.front,
      ReqLayout.back,List.take_append_drop]
    rfl
  dsimp only
  rw [self_node hd Q ε h p x w η,hpart,partOuter_rows hd Q ε h p x w η a hc hI,
    mul_assoc (U₀ I) (D₁ I _),he,directRows_prod,
    mul_assoc (U₀ I),mul_assoc (U₀ I),← prod_mul_distrib,
    show (F₀ I).core.recd = I.recd from rfl,← prod_mul_distrib]
  refine congrArg (fun z : ℝ => U₀ I * z) (prod_congr rfl fun i _ => ?_)
  let q := (D4.rows I.recd).get i
  let e := (I.recd,q)
  change Real.exp (ν₀ * q.1.kappa) * P₀ e * (if A₀ e then E₀ e (F₀ I) else 1) =
    D₀ True e
  rw [nodeRow,if_pos trivial]
  have ha : A₀ e ↔ e.2.1.term = .z4 :=
    active_iff hd Q ε h p x w η (hrow q (List.get_mem _ i)).1
  have hact : E₀ e (F₀ I) = I₀ e := by
    rw [Kernel.incidence,edgePrice_sum,selfEdge,if_pos (show (F₀ I).core.recd = e.1 from rfl)]
  simp only [ha,hact]
  rfl

include hx in
private theorem node_le {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hI : I ∈ c) (k : Option ℕ) (B : ℝ)
    (hb : D₁ I (ReqLayout.front I) ≤ B) :
    N₀ I ≤ U₀ I * B * T₀ k I := by
  have h₁ : 0 ≤ B := (directRows_nn ..).trans hb
  by_cases hp : W₀ (F₀ I) = 0
  · dsimp only
    rw [self_node hd Q ε h p x w η,hp,zero_mul]
    exact mul_nonneg (mul_nonneg (baseOuter_nn ..) h₁) (terminalProduct_nn ..)
  rw [self_rows hd Q ε h p x w η a v α G hx hc hI hp]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (baseOuter_nn ..))
    (directRows_back ..) (directRows_nn ..) (mul_nonneg (baseOuter_nn ..) h₁)

include hx in
/-- With k = none, every change pays edgeCap. With k = some j, the
jth terminal occurrence retains its actual incidence if it changes. -/
theorem self_terminal_le {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hI : I ∈ c) (k : Option ℕ) :
    N₀ I ≤ U₀ I * R₀ I * T₀ k I :=
  node_le hd Q ε h p x w η a v α G hx hc hI k _
    (directRows_front hd Q ε h p x w η α G I
      (ReqStop.prefixOK_of_placed hd Q ε h p x w hx.1 hc hI))

include hx in
/-- The specified stop retains its actual incidence. Every other
change, including both possible terminal roles, pays edgeCap. -/
theorem self_masked_le {c : List (Part d x.t)} (hc : c ∈ C₀)
    {I : Part d x.t} (hI : I ∈ c) (j : ℕ) {q : D4.Inc d}
    (hj : (ReqLayout.front I)[j]? = some q) (hz : q.1.term = .z4) :
    N₀ I ≤ U₀ I * M₀ j I * T₀ none I :=
  node_le hd Q ε h p x w η a v α G hx hc hI none _
    (directRows_masked hd Q ε h p x w η α G I
      (ReqStop.prefixOK_of_placed hd Q ε h p x w hx.1 hc hI)
      j (fun _ hr => (Option.some.inj (hj.symm.trans hr)) ▸ hz))

/-- Pull the designated terminal out of the product, even when the
actual occurrence has another terminal with the same row data. -/
theorem terminalProduct_at (I : Part d x.t) (j : Fin (ReqLayout.back I).length)
    (hz : ((ReqLayout.back I).get j).1.term = .z4) :
    T₀ (some j.val) I =
      (Real.exp (ν₀ * ((ReqLayout.back I).get j).1.kappa) *
        I₀ (I.recd,(ReqLayout.back I).get j)) *
      ∏ i ∈ univ.erase j, D₀ False (I.recd,(ReqLayout.back I).get i) := by
  rw [terminalProduct,← mul_prod_erase _ _ (mem_univ j)]
  apply congrArg₂ (· * ·)
  · simp only [nodeRow,offPrice,hz,if_true,mul_one]
  · refine prod_congr rfl fun i hi => ?_
    have hne : some j.val ≠ some i.val :=
      fun h => (mem_erase.mp hi).1 (Fin.ext (Option.some.inj h).symm)
    simp only [nodeRow,if_neg hne,if_false]
end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
