import CritFPTAS.CA1V2_P16K3_ReqDom
import CritFPTAS.CA1V2_P16K3_ReqSelfQuiet
import CritFPTAS.CA1V2_P16K3_ReqSelf
import CritFPTAS.CA1V2_P16K3_TrimClass

/-! A loop records the activity of a row. Its price uses all actual emitters
in the retained components. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open Classical altAgy altAgy.W2 altAgyR2 ConcreteD Principal.Mixed
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (CanonComp d x.t)
local notation "T₀" => (CanonPart d x.t)
local notation "F₀" => (canonPart L₀ p)
local notation "Z₀" => (ReqRich.edgeW hd Q ε h p x w)
local notation "B₀" => (edgeCap hd Q ε h p x w)
local notation "W₀" => (partW hd Q ε h p x w η a)
local notation "δ₀" => (δK hd ε h)
local notation "R₀" => (PlacedReq hd Q ε h p x w)
local notation "f₀" => (ReqSelf.loop hd Q ε h p x w η)
local notation "Γ₀" => (mkComp hd Q ε h p x w)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))

def trimTargets (Γ : Finset (CanonComp d t)) : Finset (CanonPart d t) :=
  (Γ.filter Trim.main).biUnion fun γ => γ.image Prod.fst

def selfEdge (G : Finset T₀) (e : P7.Entry d) (u : T₀) : ℝ :=
  if u.core.recd = e.1 then min (∑ j ∈ G, Z₀ e j) (B₀ e) else 0

local notation "E₀" => (selfEdge hd Q ε h p x w)

def selfPaid (v : ℂ) (H : Fin (x.t+1) → ℝ) (G : Finset T₀) (γ : C₀) : ℝ :=
  if ReqSelf.goodSelf hd Q ε h p x w η γ then
    W2Dom.paid L₀ x (W₀ v H) (fun _ => E₀ G) δ₀ (good hd Q ε h p x w) γ
  else 0

local notation "P₀" => (selfPaid hd Q ε h p x w η a)

theorem selfEdge_nn (G : Finset T₀) (e : P7.Entry d) (u : T₀) : 0 ≤ E₀ G e u :=
  ite_nonneg (le_min (sum_nonneg fun _ _ => ReqRich.edgeW_nonneg ..) (edgeCap_nn ..)) le_rfl

theorem selfPaid_nn (v : ℂ) (H : Fin (x.t+1) → ℝ) (G : Finset T₀) (γ : C₀) :
    0 ≤ P₀ v H G γ :=
  ite_nonneg (W2Dom.paid_nn hd Q ε h x (W₀ v H) (fun _ => E₀ G)
    (partW_nn hd Q ε h p x w η a v H) (fun _ => selfEdge_nn hd Q ε h p x w G)
    δ₀ (good hd Q ε h p x w) γ) le_rfl

theorem trimTargets_sub (r : R₀) (f : ChoiceMap hd Q ε h p x w r) :
    trimTargets (Γ₀ r f) ⊆ targets hd Q ε h p x r.1.1.2 := by
  intro u hu
  obtain ⟨γ,hγ,hr⟩ := mem_biUnion.mp hu
  exact W2Dom.parts_sub hd Q ε h p x w r f (mem_filter.mp hγ).1 hr

theorem trim_missed (r : R₀) (f : ChoiceMap hd Q ε h p x w r)
    {u : T₀} (hu : u ∈ targets hd Q ε h p x r.1.1.2)
    (hmiss : u ∉ trimTargets (Γ₀ r f)) : canonDeliveries x w u = ∅ := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  apply D_quiet hd Q ε h p x w r (List.get_mem _ j)
  by_contra hne
  apply hmiss
  have hmem : mkNode hd Q ε h p x w r f j ∈ (Γ₀ r f).biUnion id := by
    rw [mkComp_biUnion_eq]
    exact mem_image_of_mem _ (mem_univ j)
  obtain ⟨γ,hγ,hn⟩ := mem_biUnion.mp hmem
  exact mem_biUnion.mpr ⟨γ,mem_filter.mpr ⟨hγ,_,hn,Or.inl hne⟩,mem_image_of_mem _ hn⟩

theorem sum_trim (r : R₀) (f : ChoiceMap hd Q ε h p x w r) (e : P7.Entry d) :
    ∑ u ∈ trimTargets (Γ₀ r f), Z₀ e u =
      ∑ u ∈ targets hd Q ε h p x r.1.1.2, Z₀ e u := by
  refine sum_subset (trimTargets_sub hd Q ε h p x w r f) ?_
  intro u hu hn
  have hzero := trim_missed hd Q ε h p x w r f hu hn
  unfold ReqRich.edgeW
  dsimp only
  split <;> simp [hzero]

theorem selfEdge_eq (hx : OK (L₀).K ε p x) (r : R₀) (f : ChoiceMap hd Q ε h p x w r)
    (e : P7.Entry d) (u : T₀) (he : u.core.recd = e.1) :
    E₀ (trimTargets (Γ₀ r f)) e u =
      ∑ i : Fin r.1.1.2.length, edgePrice hd Q ε h p x w (targets hd Q ε h p x r.1.1.2)
        e (F₀ (r.1.1.2.get i)) := by
  have hi := placed_canon_get_injective hd Q ε h p x w hx r.1
  rw [selfEdge,if_pos he, sum_trim,← edgePrice_sum,
      edgePrice_sum_eq hd Q ε h p x w _ hi,edgePrice_sum_get hd Q ε h p x w _ hi]

theorem self_node (W : T₀ → ℝ) (G : Finset T₀) (u : T₀) :
    nodeWeight W (E₀ G) (ReqSelf.stamp hd Q ε h p x w η u) =
      W u * ∏ q : Fin (D4.rows u.core.recd).length,
        let e := (u.core.recd,(D4.rows u.core.recd).get q)
        if A₀ e then E₀ G e u else 1 := by
  unfold nodeWeight ReqSelf.stamp
  dsimp only
  congr 1
  rw [← Fin.prod_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
  simp only [List.getElem_zipWith,List.getElem_map,List.getElem_finRange,List.getElem_ofFn,Fin.cast_mk]
  split_ifs <;> rfl

theorem self_product (hx : OK (L₀).K ε p x) (r : R₀) (W : T₀ → ℝ) :
    componentRows hd Q ε h p x w η W r.1.1.2 =
      ∏ γ ∈ Γ₀ r (f₀ r), compWeight W (E₀ (trimTargets (Γ₀ r (f₀ r)))) γ := by
  rw [mkComp_prod hd Q ε h p x w hx]
  refine prod_congr rfl fun i _ => ?_
  rw [ReqSelf.node, self_node]
  refine congrArg (fun v : ℝ => W (F₀ (r.1.1.2.get i)) * v) ?_
  refine prod_congr rfl fun q _ => ?_
  dsimp only
  let e : P7.Entry d := ((r.1.1.2.get i).recd,(D4.rows (r.1.1.2.get i).recd).get q)
  let u := F₀ (r.1.1.2.get i)
  change edgeRow hd Q ε h p x w η r.1.1.2 e =
    if A₀ e then E₀ (trimTargets (Γ₀ r (f₀ r))) e u else 1
  unfold edgeRow
  split
  · exact (selfEdge_eq hd Q ε h p x w hx r (f₀ r) e u rfl).symm
  · rfl

theorem self_product_paid (hx : OK (L₀).K ε p x) (hw : x.P.live w)
    (r : R₀) (v : ℂ) (H : Fin (x.t+1) → ℝ) :
    let c := r.1.1.2
    let Γ := Γ₀ r (f₀ r)
    ‖if (P7.Matrix.darts x (P7.matrixRows x c)).Nodup then (1 : ℂ) else 0‖ *
      Real.exp (δ₀ * (footprint' L₀ x c).card) *
      componentRows hd Q ε h p x w η (W₀ v H) c ≤
    ∏ γ ∈ Γ, P₀ v H (trimTargets Γ) γ := by
  intro c Γ
  by_cases hdart : (P7.Matrix.darts x (P7.matrixRows x c)).Nodup
  · rw [if_pos hdart,norm_one,one_mul]
    have hcard : (Γ.biUnion (W2Dom.fp L₀ x)).card ≤
        ∑ γ ∈ Γ, (W2Dom.fp L₀ x γ).card := card_biUnion_le
    have hfoot : Γ.biUnion (W2Dom.fp L₀ x) = footprint' L₀ x c :=
      W2Dom.fp_mkComp hd Q ε h p x w r (f₀ r)
    rw [hfoot] at hcard
    have hex : Real.exp (δ₀ * ((footprint' L₀ x c).card : ℝ)) ≤
        ∏ γ ∈ Γ, Real.exp (δ₀ * ((W2Dom.fp L₀ x γ).card : ℝ)) := by
      rw [← Real.exp_sum, ← mul_sum]
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (δK_pos hd ε h).le)
    have hprod : 0 ≤ componentRows hd Q ε h p x w η (W₀ v H) c :=
      prod_nonneg fun i _ => mul_nonneg (partW_nn ..) (prod_nonneg fun _ _ => edgeRow_nn ..)
    refine (mul_le_mul_of_nonneg_right hex hprod).trans_eq ?_
    rw [self_product hd Q ε h p x w η hx r, ← prod_mul_distrib]
    refine prod_congr rfl fun γ hγ => ?_
    have hg : ReqSelf.goodSelf hd Q ε h p x w η γ := ⟨r,hγ⟩
    rw [selfPaid,if_pos hg,W2Dom.paid,
      if_pos (good_of_mkComp hd Q ε h p x w hx hw r (f₀ r) γ hγ hdart)]
  · rw [if_neg hdart,norm_zero,zero_mul,zero_mul]
    exact prod_nonneg fun _ _ => selfPaid_nn ..

local notation "r₀" => (D0.tube hd ε h)
local notation "t₀" => (Fin (x.t+1))
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₁" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
theorem raw_self (hx : OK (L₀).K ε p x) (ht : 1 ≤ x.t) (hw : x.P.live w)
    (hη : η.1 ∈ indepSets x.P.G x.P.S) :
    ∃ X : t₀ → ℝ, (∀ i, 0 ≤ X i) ∧ (∑ i, X i ≤ χ₀ * E₁ / 64) ∧
      ∀ H : t₀ → ℝ, (∀ i, 0 ≤ H i) → ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ (u : U3), (∀ j, ‖u j‖ ≤ r₀) → ∀ z : ℂ, ‖z‖ ≤ Real.exp r₀ → ∀ (θ : Fin x.t → Fin m),
      ∀ r : R₀, let c := r.1.1.2
      let Γ := Γ₀ r (f₀ r)
      Real.exp (-(∑ i, (H + X) i)) *
        (‖rawExact hd Q ε h p x w η a u z v θ c‖ * Real.exp (δ₀ * (footprint' L₀ x c).card)) ≤
        ∏ γ ∈ Γ, P₀ v H (trimTargets Γ) γ := by
  obtain ⟨X,hX,hXS,hprod⟩ := raw_product hd Q ε h p x w η a hx ht (x.P.sdl_bareLive_of_live w hw) hη
  refine ⟨X,hX,hXS,?_⟩
  intro H hH v hv u hu z hz θ r c Γ
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    (hprod H hH v hv u hu z hz θ r) (Real.exp_pos _).le).trans ?_
  rw [mul_right_comm]
  exact self_product_paid hd Q ε h p x w η a hx hw r v H

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
