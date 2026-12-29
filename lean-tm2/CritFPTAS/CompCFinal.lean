import CritFPTAS.CompCSem
import CritFPTAS.CompCN_mixQ_spec
import CritFPTAS.CompCN_prR_contr
import CritFPTAS.CompCN_cutsQ_ok
import CritFPTAS.CompCN_cut_cov_err
import CritFPTAS.CompCN_selHS_spec
import CritFPTAS.CompCN_blk_close
import CritFPTAS.CompCN_compressWith_size
import CritFPTAS.citnFinal
import CritFPTAS.SpecV3Prop
import CritFPTAS.SpecV3NonVac
import Mathlib.Data.List.GetD

/-!
# COMP-C: final assembly (all nodes proved, sorry-free)

Design log `formalization/reports/COMPC-design.md` (section "agy assembly"). Restates every frozen
node of `CompCNodes.lean` and every target, consumer, and non-vacuity declaration of `CompC.lean`
verbatim without importing either skeleton. Seven node files (`CompCN_*`) are imported directly;
`compcN_selCut_gamma.lean` cannot be imported alongside `CompCN_blk_close.lean` because both declare
`CritFPTAS.CompC.ratOp_add` (unused in `compcN_selCut_gamma.lean`), so its sorry-free proof of
`selCut_gamma` is placed in the private namespace `SelCutGammaAux` here (reusing `norm_echain_le`,
`cutsQ_ok`, `prR_contr`, `selHS_spec`, `cut_cov_err`, `N.selInv_symm_idem`, `N.selHS_inv`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC

open Finset Matrix
open scoped RealInnerProductSpace
open CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Ising.Cost (sizeQ)

variable {d : ℕ}

/-! ## MIX-Q -/

/-- MIX-Q (`CompCNodes.lean:41`; compress.md:240), from `CompCN_mixQ_spec.lean:59`. -/
theorem mixQ_spec {V : Type} [DecidableEq V] (m : MixRepT V d) (hm : m.Admissible)
    (hg : m.gauge ≤ 1) (τ : ℚ) (hτ : 0 < τ) :
    (∀ κ, IsContrQ ((mixQ m τ).A κ)) ∧ ‖ratVec (mixQ m τ).u‖ ≤ 1 ∧ ‖ratVec (mixQ m τ).v‖ ≤ 1 ∧
      ∀ (P : DirectedProblem V d) (𝔗 : PublicTable V d) (t : ℕ) (w : Word d t),
        |m.eval P 𝔗 t w - readFn P 𝔗 (ratVec (mixQ m τ).u) (ratVec (mixQ m τ).v)
          (fun κ => ratOp ((mixQ m τ).A κ)) t w| ≤ 2 * (τ : ℝ) * m.len :=
  N.mixQ_spec m hm hg τ hτ

/-! ## REAL-GEN -/

/-- Frozen helper (`CompCNodes.lean:53`). -/
theorem echain_succ_lt {V : Type} [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TableMats V d 𝔗.k E)
    (Pr : ℕ → E →L[ℝ] E) (u : E) (s : ℕ) :
    ∀ j, j < s → ∀ w : Word d j, I5.echain P 𝔗 M Pr u (s + 1) j w = I5.echain P 𝔗 M Pr u s j w
  | 0, h, w => by simp only [I5.echain, if_pos h, if_pos (Nat.lt_succ_of_lt h)]
  | j + 1, h, w => by
    simp only [I5.echain, if_pos h, if_pos (Nat.lt_succ_of_lt h)]
    rw [echain_succ_lt P 𝔗 M Pr u s j (by omega) (Fin.tail w)]

/-- Frozen helper (`CompCNodes.lean:64`). -/
theorem echain_succ_self {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : TableMats V d 𝔗.k E) (Pr : ℕ → E →L[ℝ] E) (u : E) :
    ∀ (s : ℕ) (w : Word d s),
      I5.echain P 𝔗 M Pr u (s + 1) s w = Pr s (I5.echain P 𝔗 M Pr u s s w)
  | 0, w => by simp [I5.echain]
  | s + 1, w => by
    simp only [I5.echain, if_pos (Nat.lt_succ_self (s + 1)), lt_irrefl, if_false,
      ContinuousLinearMap.id_apply]
    rw [echain_succ_lt P 𝔗 M Pr u (s + 1) s (Nat.lt_succ_self s) (Fin.tail w)]

/-- Frozen helper (`CompCNodes.lean:76`). -/
theorem norm_echain_le {V : Type} [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : TableMats V d 𝔗.k E}
    (hM : ∀ j p c ℓ o, ‖M j p c ℓ o‖ ≤ 1) {Pr : ℕ → E →L[ℝ] E} (hPr : ∀ j x, ‖Pr j x‖ ≤ ‖x‖)
    {u : E} (hu : ‖u‖ ≤ 1) (s : ℕ) : ∀ (j : ℕ) (w : Word d j), ‖I5.echain P 𝔗 M Pr u s j w‖ ≤ 1
  | 0, w => by
    simp only [I5.echain]
    split_ifs
    · exact (hPr 0 u).trans hu
    · exact hu
  | j + 1, w => by
    have ih := norm_echain_le P 𝔗 hM hPr hu s j (Fin.tail w)
    have hst : ‖tableStep P 𝔗 M (Fin.tail w) (w 0) (I5.echain P 𝔗 M Pr u s j (Fin.tail w))‖ ≤ 1 :=
      calc _ ≤ 1 * ‖I5.echain P 𝔗 M Pr u s j (Fin.tail w)‖ :=
            (tableStep P 𝔗 M (Fin.tail w) (w 0)).le_of_opNorm_le (tableStep_norm_le P 𝔗 hM _ _) _
        _ ≤ 1 := by rw [one_mul]; exact ih
    simp only [I5.echain]
    split_ifs
    · exact (hPr _ _).trans hst
    · exact hst

open Classical in
/-- REAL-GEN (`CompCNodes.lean:102`; compress.md:455), frozen proof. -/
theorem compress_real_gen (hd : 2 ≤ d) {a CJ : ℝ} {k₀ C : ℕ} (hC : CutSqAt hd a CJ k₀ C)
    {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (htc : TabConst a CJ k₀ 𝔗) {r : ℕ} (A : TKey V d → Matrix (Fin r) (Fin r) ℚ)
    (hA : ∀ κ, IsContrQ (A κ)) (u v : EuclideanSpace ℝ (Fin r)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (Pr : ℕ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (hPr : ∀ j x, ‖Pr j x‖ ≤ ‖x‖) (hPr' : ∀ j x, ‖x - Pr j x‖ ≤ ‖x‖) (t : ℕ) (ε γ e : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : 0 ≤ γ) (he : 0 ≤ e)
    (heγ : ((Fintype.card V : ℝ) + 1) ^ 2 * (ε + (((Fintype.card V : ℝ) + 2) / ε) ^ C * γ) ≤
      e ^ 2)
    (hΓ : ∀ s < t, ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) *
        ⟪I5.echain P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) Pr u s s p -
            Pr s (I5.echain P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) Pr u s s p),
          I5.echain P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) Pr u s s p' -
            Pr s (I5.echain P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) Pr u s s p')⟫ ^ 2 ≤ γ ^ 4) :
    (P.toTree hd).levelNormSq (fun t' w =>
      ⟪v, tableAgg P 𝔗 u (toTM (fun κ => ratOp (A κ)) 𝔗.k) t' w⟫ -
        ⟪v, I5.echain P 𝔗 (toTM (fun κ => ratOp (A κ)) 𝔗.k) Pr u t t' w⟫) t ≤
      ((t : ℝ) * e) ^ 2 := by
  set M := toTM (fun κ => ratOp (A κ)) 𝔗.k with hMdef
  have hMn : ∀ j p c ℓ o, ‖M j p c ℓ o‖ ≤ 1 := fun _ _ _ _ _ => (hA _).norm_le
  have hcut : ∀ s < t, ∑ w : Word d t, (if P.live w then mass d t else 0) *
      ⟪v, I5.echain P 𝔗 M Pr u s t w - I5.echain P 𝔗 M Pr u (s + 1) t w⟫ ^ 2 ≤ e ^ 2 := by
    intro s hs
    set Y : (j : ℕ) → Word d j → EuclideanSpace ℝ (Fin r) :=
      fun j w => I5.echain P 𝔗 M Pr u s j w - I5.echain P 𝔗 M Pr u (s + 1) j w with hY
    have hYstep : ∀ j, s ≤ j → ∀ w : Word d (j + 1),
        Y (j + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (Y j (Fin.tail w)) := by
      intro j hj w
      simp only [hY, I5.echain, if_neg (show ¬ (j + 1 < s) by omega),
        if_neg (show ¬ (j + 1 < s + 1) by omega), ContinuousLinearMap.id_apply, map_sub]
    have hYs : ∀ p, Y s p = I5.echain P 𝔗 M Pr u s s p - Pr s (I5.echain P 𝔗 M Pr u s s p) := by
      intro p
      simp only [hY]
      rw [echain_succ_self P 𝔗 M Pr u s p]
    have hY1 : ∀ p, ‖Y s p‖ ≤ 1 := by
      intro p
      rw [hYs]
      exact (hPr' _ _).trans (norm_echain_le P 𝔗 hMn hPr hu s s p)
    have hΓ' : ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2 ≤ γ ^ 4 := by
      have := hΓ s hs
      simp only [hYs]
      exact this
    have h := hC V P 𝔗 htc r A hA v hv s Y hYstep hY1 ε γ hε hε1 hγ hΓ' (t - s)
    rw [Nat.add_sub_cancel' hs.le] at h
    exact h.trans heγ
  have htele := I5.echain_tele hd P 𝔗 M Pr u v t (fun _ => e) (fun _ => he) hcut
  refine htele.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## SEL-HS -/

/-- Theorem SEL (`CompCNodes.lean:158`; compress.md:395), from `CompCN_selHS_spec.lean:1108`. -/
theorem selHS_spec {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (hsym : ∀ i j, C i j = C j i)
    (hpsd : ∀ x : Fin r → ℚ, 0 ≤ x ⬝ᵥ (C *ᵥ x)) (T₀ θ : ℚ) (hT : 0 < T₀) (htr : trace C ≤ T₀)
    (hθ : 0 < θ) (N : ℕ) (hN1 : 8 * ((r : ℚ) + 1) ≤ N) (hN2 : 8 * T₀ ^ 2 * ((r : ℚ) + 1) ≤ θ * N)
    (F : ℕ) (hF : 2 * T₀ ^ 2 / θ < F) :
    trSq ((selHS C θ N F 1 []).1 * C * (selHS C θ N F 1 []).1) ≤ θ :=
  CritFPTAS.CompC.N.selHS_spec C hsym hpsd T₀ θ hT htr hθ N hN1 hN2 F hF

/-- Cut structure (`CompCNodes.lean:167`; compress.md:381), from `CompCN_cutsQ_ok.lean:236`. -/
theorem cutsQ_ok (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d)
    (j : ℕ) : CutsOK (cutsQ cit kc P 𝔗 sE X f j) :=
  N.cutsQ_ok cit kc P 𝔗 sE X f j

/-- Cut projections contract (`CompCNodes.lean:174`; compress.md:381), from `CompCN_prR_contr.lean:132`. -/
theorem prR_contr {r : ℕ} {cs : List (CutQ r)} (hcs : CutsOK cs) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin r)) : ‖PrR cs j x‖ ≤ ‖x‖ ∧ ‖x - PrR cs j x‖ ≤ ‖x‖ :=
  N.prR_contr hcs j x

/-! ## COV-EVAL and the per-cut guarantee -/

/-- COV-EVAL (`CompCNodes.lean:183`; compress.md:286), from `CompCN_cut_cov_err.lean:514`. -/
theorem cut_cov_err (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (htc : TabConst a CJ k₀ 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ) (ηc : ℚ)
    (hηc : 0 < ηc) :
    hsSq (covQ cit P 𝔗 sE f cs s ηc) (covR P 𝔗 f cs s) ≤ (ηc : ℝ) ^ 2 :=
  N.cut_cov_err_proof hd hcit P 𝔗 sE htc f hA hu cs hcs s ηc hηc

/-! Private proof helpers for `selCut_gamma`, adapted from `compcN_selCut_gamma.lean:167-1445`
(omitting the unused `CritFPTAS.CompC.ratOp_add` that collides with `CompCN_blk_close.lean:361`). -/
namespace SelCutGammaAux

open CritFPTAS.CITN

private theorem ratOp_sub {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ) :
    ratOp (A - B) = ratOp A - ratOp B := by
  unfold ratOp
  rw [show (A - B).map (fun q : ℚ => (q : ℝ)) =
      A.map (fun q => (q : ℝ)) - B.map (fun q => (q : ℝ)) by
    ext i j; simp [Matrix.map_apply], map_sub, map_sub]

private theorem ofLp_ratOp_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (x : EuclideanSpace ℝ (Fin r)) (a : Fin r) :
    (ratOp A x).ofLp a = ∑ b, (A a b : ℝ) * x.ofLp b :=
  I4.ratOp_apply' A x a

private theorem aggQ_congr_lt {V : Type} [DecidableEq V] (o : ObjRepT V d) {w : ℕ}
    (A A' : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ) (t : ℕ)
    (h : ∀ i, (o.ent.get i).1.1 < t → A i = A' i) :
    ∀ j, j ≤ t → aggQ o A u j = aggQ o A' u j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih' := ih (by omega)
    funext p k
    simp only [aggQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (o.ent.get i).1.1 = j
    · rw [h i (by omega), ih']
    · simp only [coreQ, if_neg hi, zero_mul, Finset.sum_const_zero]

private theorem valQ_congr_lt {V : Type} [DecidableEq V] (o : ObjRepT V d) {w : ℕ}
    (A A' : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ) (t : ℕ)
    (h : ∀ i, (o.ent.get i).1.1 < t → A i = A' i) :
    valQ o t A u v = valQ o t A' u v := by
  unfold valQ
  rw [aggQ_congr_lt o A A' u t h t le_rfl]

private theorem cutsQ_length (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d) :
    ∀ j, (cutsQ cit kc P 𝔗 sE X f j).length = j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => simp only [cutsQ, List.length_append, List.length_singleton, ih]

private theorem cutsQ_getD (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ) (f : RProd V d)
    {j s : ℕ} (hs1 : 1 ≤ s) (hsj : s ≤ j) :
    (cutsQ cit kc P 𝔗 sE X f j).getD (s - 1) (CutQ.none f.r) =
      cutStep cit kc P 𝔗 sE X f (cutsQ cit kc P 𝔗 sE X f (s - 1)) s := by
  induction j generalizing s with
  | zero => omega
  | succ j ih =>
    by_cases h : s = j + 1
    · subst s
      simp only [cutsQ, Nat.add_sub_cancel]
      rw [List.getD_append_right _ _ _ _ (by rw [cutsQ_length])]
      simp only [cutsQ_length, Nat.sub_self]
      rfl
    · have hsj' : s ≤ j := by omega
      simp only [cutsQ]
      rw [List.getD_append _ _ _ _ (by rw [cutsQ_length]; omega)]
      exact ih hs1 hsj'

private theorem cutsQ_getD_prefix (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) {j s k : ℕ} (hsj : s ≤ j) (hk : k < s - 1) :
    (cutsQ cit kc P 𝔗 sE X f j).getD k (CutQ.none f.r) =
      (cutsQ cit kc P 𝔗 sE X f (s - 1)).getD k (CutQ.none f.r) := by
  have h1 := cutsQ_getD cit kc P 𝔗 sE X f (j := j) (s := k + 1) (by omega) (by omega)
  have h2 := cutsQ_getD cit kc P 𝔗 sE X f (j := s - 1) (s := k + 1) (by omega) (by omega)
  simpa only [Nat.add_sub_cancel] using h1.trans h2.symm

private theorem projAtQ_cutsQ_prefix (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) {j s k : ℕ} (hsj : s ≤ j) (hk : k < s) :
    projAtQ (cutsQ cit kc P 𝔗 sE X f j) k = projAtQ (cutsQ cit kc P 𝔗 sE X f (s - 1)) k := by
  unfold projAtQ
  by_cases hk0 : k = 0
  · simp only [if_pos hk0]
  · rw [if_neg hk0, if_neg hk0,
      cutsQ_getD_prefix cit kc P 𝔗 sE X f hsj (show k - 1 < s - 1 by omega)]

private theorem chainR_cutsQ_prefix (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) {j s : ℕ} (hsj : s ≤ j) : ∀ t, t ≤ s →
      chainR P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s t =
        chainR P 𝔗 f (cutsQ cit kc P 𝔗 sE X f (s - 1)) s t := by
  intro t ht
  induction t with
  | zero =>
    funext w
    simp only [chainR, I5.echain]
    split_ifs with h
    · rw [show PrR (cutsQ cit kc P 𝔗 sE X f j) 0 =
          PrR (cutsQ cit kc P 𝔗 sE X f (s - 1)) 0 from
        congrArg ratOp (projAtQ_cutsQ_prefix cit kc P 𝔗 sE X f hsj h)]
    · rfl
  | succ t ih =>
    have ih' := ih (by omega)
    simp only [chainR] at ih'
    funext w
    simp only [chainR, I5.echain]
    rw [ih']
    split_ifs with h
    · rw [show PrR (cutsQ cit kc P 𝔗 sE X f j) (t + 1) =
          PrR (cutsQ cit kc P 𝔗 sE X f (s - 1)) (t + 1) from
        congrArg ratOp (projAtQ_cutsQ_prefix cit kc P 𝔗 sE X f hsj h)]
    · rfl

private theorem covR_cutsQ_prefix (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) {j s : ℕ} (hsj : s ≤ j) :
    covR P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s =
      covR P 𝔗 f (cutsQ cit kc P 𝔗 sE X f (s - 1)) s := by
  unfold covR
  rw [chainR_cutsQ_prefix cit kc P 𝔗 sE X f hsj s le_rfl]

private theorem covQ_cutsQ_prefix (cit : CITN.CITProc d) (kc : ℕ) {V : Type} [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (X : ℕ)
    (f : RProd V d) (ηc : ℚ) {j s : ℕ} (hsj : s ≤ j) :
    covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s ηc =
      covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f (s - 1)) s ηc := by
  unfold covQ
  funext a b
  apply valQ_congr_lt
  intro i hi
  have hp := projAtQ_cutsQ_prefix cit kc P 𝔗 sE X f hsj hi
  simp only [dblMat, projMat, keyDrop, keyTake]
  rw [hp]

private theorem trCov_bound {V : Type} [Fintype V] [DecidableEq V] (hd : 1 ≤ d)
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (f : RProd V d)
    (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1) (cs : List (CutQ f.r)) (s : ℕ)
    (hPrR : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin f.r)), ‖PrR cs j x‖ ≤ ‖x‖) :
    trace (covR P 𝔗 f cs s) ≤ 1 := by
  have hpt : ∀ p : Word d s, ‖chainR P 𝔗 f cs s s p‖ ≤ 1 := fun p =>
    norm_echain_le P 𝔗 (fun j p' c ℓ o => (hA (j, p', c, ℓ, List.ofFn o)).norm_le) hPrR hu s s p
  have htr : trace (covR P 𝔗 f cs s) =
      ∑ p : Word d s, I5.liveμ P s p * ‖chainR P 𝔗 f cs s s p‖ ^ 2 := by
    show ∑ a, covR P 𝔗 f cs s a a = _
    unfold covR
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have heq : ∀ a, I5.liveμ P s p * (chainR P 𝔗 f cs s s p).ofLp a *
        (chainR P 𝔗 f cs s s p).ofLp a =
        I5.liveμ P s p * (chainR P 𝔗 f cs s s p).ofLp a ^ 2 := fun a => by ring
    simp_rw [heq]
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    refine congrArg (I5.liveμ P s p * ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]
  rw [htr]
  calc ∑ p : Word d s, I5.liveμ P s p * ‖chainR P 𝔗 f cs s s p‖ ^ 2
      ≤ ∑ p : Word d s, I5.liveμ P s p * 1 := by
        refine Finset.sum_le_sum fun p _ => ?_
        have h1 : ‖chainR P 𝔗 f cs s s p‖ ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2
        exact mul_le_mul_of_nonneg_left (by simpa using h1) (I5.liveμ_nonneg P s p)
    _ = ∑ p : Word d s, I5.liveμ P s p := by simp
    _ ≤ 1 := I5.sum_liveμ_le hd P s

private theorem dsum_mul_sq_le_sq_mul_sq {r : ℕ} (x y : Fin r → Fin r → ℝ) :
    (∑ a, ∑ b, x a b * y a b) ^ 2 ≤ (∑ a, ∑ b, x a b ^ 2) * ∑ a, ∑ b, y a b ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
      (fun p => x p.1 p.2) (fun p => y p.1 p.2)
  simpa [Fintype.sum_prod_type] using h

private theorem dsum_sq_add_le {r : ℕ} (x y : Fin r → Fin r → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∑ i, ∑ j, x i j ^ 2 ≤ a ^ 2) (hy : ∑ i, ∑ j, y i j ^ 2 ≤ b ^ 2) :
    ∑ i, ∑ j, (x i j + y i j) ^ 2 ≤ (a + b) ^ 2 := by
  have hcs := dsum_mul_sq_le_sq_mul_sq x y
  have hxy : ∑ i, ∑ j, x i j * y i j ≤ a * b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    calc (∑ i, ∑ j, x i j * y i j) ^ 2
        ≤ (∑ i, ∑ j, x i j ^ 2) * ∑ i, ∑ j, y i j ^ 2 := hcs
      _ ≤ a ^ 2 * b ^ 2 :=
          mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have hexp : ∑ i, ∑ j, (x i j + y i j) ^ 2 =
      (∑ i, ∑ j, x i j ^ 2) + 2 * (∑ i, ∑ j, x i j * y i j) + ∑ i, ∑ j, y i j ^ 2 := by
    have heach : ∀ i j, (x i j + y i j) ^ 2 = x i j ^ 2 + 2 * (x i j * y i j) + y i j ^ 2 := by
      intros; ring
    simp_rw [heach, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hexp]
  nlinarith [hx, hy, hxy]

private theorem dsum_sq_symm_avg_le {r : ℕ} (w : Fin r → Fin r → ℝ) :
    ∑ a, ∑ b, ((w a b + w b a) / 2) ^ 2 ≤ ∑ a, ∑ b, (w a b) ^ 2 := by
  have hswapsq : ∑ a, ∑ b, (w b a) ^ 2 = ∑ a, ∑ b, (w a b) ^ 2 := Finset.sum_comm
  have hcross : ∑ a, ∑ b, w a b * w b a ≤ ∑ a, ∑ b, (w a b) ^ 2 := by
    have hpt : ∀ a b, w a b * w b a ≤ ((w a b) ^ 2 + (w b a) ^ 2) / 2 := by
      intro a b; nlinarith [sq_nonneg (w a b - w b a)]
    have hsplit : ∑ a, ∑ b, ((w a b) ^ 2 + (w b a) ^ 2) =
        (∑ a, ∑ b, (w a b) ^ 2) + ∑ a, ∑ b, (w b a) ^ 2 := by
      rw [show (∑ a : Fin r, ∑ b, ((w a b) ^ 2 + (w b a) ^ 2))
          = ∑ a : Fin r, (∑ b, (w a b) ^ 2 + ∑ b, (w b a) ^ 2) from
          Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib]
      exact Finset.sum_add_distrib
    calc ∑ a, ∑ b, w a b * w b a
        ≤ ∑ a, ∑ b, ((w a b) ^ 2 + (w b a) ^ 2) / 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (∑ a, ∑ b, (w a b) ^ 2 + ∑ a, ∑ b, (w b a) ^ 2) / 2 := by
          simp_rw [← Finset.sum_div]
          rw [hsplit]
      _ = ∑ a, ∑ b, (w a b) ^ 2 := by rw [hswapsq]; ring
  have hexp : ∀ a b, ((w a b + w b a) / 2) ^ 2 =
      ((w a b) ^ 2 + 2 * (w a b * w b a) + (w b a) ^ 2) / 4 := by
    intro a b; ring
  calc ∑ a, ∑ b, ((w a b + w b a) / 2) ^ 2
      = ∑ a, ∑ b, ((w a b) ^ 2 + 2 * (w a b * w b a) + (w b a) ^ 2) / 4 := by
        simp_rw [hexp]
    _ = ((∑ a, ∑ b, (w a b) ^ 2) + 2 * (∑ a, ∑ b, w a b * w b a) + ∑ a, ∑ b, (w b a) ^ 2) / 4 := by
        simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((∑ a, ∑ b, (w a b) ^ 2) + 2 * (∑ a, ∑ b, (w a b) ^ 2) + ∑ a, ∑ b, (w a b) ^ 2) / 4 := by
        rw [hswapsq]
        gcongr
    _ = ∑ a, ∑ b, (w a b) ^ 2 := by ring

private theorem gridRound_err_le {N : ℕ} (hN : 0 < N) (y : ℚ) :
    |(⌊(N : ℚ) * y⌋ : ℚ) / N - y| ≤ 1 / N := by
  have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  have h1 : (⌊(N : ℚ) * y⌋ : ℚ) ≤ (N : ℚ) * y := Int.floor_le _
  have h2 : (N : ℚ) * y < (⌊(N : ℚ) * y⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have heq : (⌊(N : ℚ) * y⌋ : ℚ) / N - y = ((⌊(N : ℚ) * y⌋ : ℚ) - (N : ℚ) * y) / (N : ℚ) :=
    div_sub' (ne_of_gt hNpos)
  rw [heq, abs_le]
  constructor
  · rw [show (-(1 / (N : ℚ))) = (-1) / (N : ℚ) by ring, div_le_div_iff_of_pos_right hNpos]
    linarith
  · rw [div_le_div_iff_of_pos_right hNpos]
    linarith

private theorem symRound_entry_err_le {r : ℕ} {N : ℕ} (hN : 0 < N) (C : Matrix (Fin r) (Fin r) ℚ)
    (a b : Fin r) :
    |((symRound N C a b : ℚ) : ℝ) - (((C a b + C b a) / 2 : ℚ) : ℝ)| ≤ ((1 : ℚ) / N : ℝ) := by
  have h := gridRound_err_le hN ((C a b + C b a) / 2)
  unfold symRound
  exact_mod_cast h

private theorem shiftQ_hsSq_margin {r : ℕ} {N : ℕ} (hN : 0 < N) {ηc η₁ : ℚ} (hηc_nonneg : 0 ≤ ηc)
    (hη : η₁ = 2 * ηc) (htight : (r : ℚ) ≤ ηc * N) (C : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (hYsymm : ∀ a b, Y a b = Y b a)
    (hCov : hsSq C Y ≤ (ηc : ℝ) ^ 2) :
    hsSq (shiftQ N η₁ C) (fun a b => Y a b + if a = b then (η₁ : ℝ) else 0) ≤ (η₁ : ℝ) ^ 2 := by
  classical
  set w : Fin r → Fin r → ℝ := fun a b => (C a b : ℝ) - Y a b with hw_def
  have hw_sq : ∑ a, ∑ b, w a b ^ 2 ≤ (ηc : ℝ) ^ 2 := hCov
  set v : Fin r → Fin r → ℝ := fun a b => ((symRound N C a b : ℚ) : ℝ) -
      (((C a b + C b a) / 2 : ℚ) : ℝ) with hv_def
  have hv_entry : ∀ a b, |v a b| ≤ ((1 : ℚ) / N : ℝ) := fun a b => symRound_entry_err_le hN C a b
  have hv_sq : ∑ a, ∑ b, v a b ^ 2 ≤ ((r : ℝ) / N) ^ 2 := by
    have hpt : ∀ a b, v a b ^ 2 ≤ (((1 : ℚ) / N : ℝ)) ^ 2 := fun a b => by
      have := hv_entry a b
      nlinarith [abs_nonneg (v a b), sq_abs (v a b)]
    calc ∑ a, ∑ b, v a b ^ 2 ≤ ∑ a : Fin r, ∑ _b : Fin r, (((1 : ℚ) / N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (r : ℝ) * (r : ℝ) * (((1 : ℚ) / N : ℝ)) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ = ((r : ℝ) / N) ^ 2 := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          push_cast
          field_simp
  have hm_sq : ∑ a, ∑ b, (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b) ^ 2 ≤ (ηc : ℝ) ^ 2 := by
    have heach : ∀ a b, (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b) = (w a b + w b a) / 2 := by
      intro a b
      have : Y a b = Y b a := hYsymm a b
      simp only [hw_def]
      push_cast
      rw [this]
      ring
    simp_rw [heach]
    exact le_trans (dsum_sq_symm_avg_le w) hw_sq
  have hdecomp : ∀ a b, ((shiftQ N η₁ C a b : ℚ) : ℝ) -
      (Y a b + if a = b then (η₁ : ℝ) else 0) =
      v a b + (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b) := by
    intro a b
    rw [show shiftQ N η₁ C a b = matA (symRound N C) a b + if a = b then η₁ else 0 from rfl,
        matA_eq]
    simp only [hv_def]
    split_ifs <;> push_cast <;> ring
  have hsum : hsSq (shiftQ N η₁ C) (fun a b => Y a b + if a = b then (η₁ : ℝ) else 0) =
      ∑ a, ∑ b, (v a b + (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b)) ^ 2 := by
    unfold hsSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hdecomp a b]
  rw [hsum]
  have hr_div_nonneg : (0 : ℝ) ≤ (r : ℝ) / N := by positivity
  have hηc_nonneg' : (0 : ℝ) ≤ (ηc : ℝ) := by exact_mod_cast hηc_nonneg
  have hmink := dsum_sq_add_le v (fun a b => (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b))
      hr_div_nonneg hηc_nonneg' hv_sq hm_sq
  have hle : (r : ℝ) / N ≤ (ηc : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hNpos]
    exact_mod_cast htight
  have hfinal : (r : ℝ) / N + (ηc : ℝ) ≤ (η₁ : ℝ) := by
    rw [hη]; push_cast; linarith
  calc ∑ a, ∑ b, (v a b + (((C a b + C b a : ℚ) : ℝ) / 2 - Y a b)) ^ 2
      ≤ ((r : ℝ) / N + (ηc : ℝ)) ^ 2 := hmink
    _ ≤ (η₁ : ℝ) ^ 2 := by nlinarith [hfinal, hr_div_nonneg, hηc_nonneg]

private theorem etaC_eq_half_eta1 (kc X r : ℕ) : eta1 kc X r = 2 * etaC kc X r := by
  unfold etaC; ring

private theorem etaC_nonneg (kc X r : ℕ) : 0 ≤ etaC kc X r := by
  unfold etaC eta1 gam
  positivity

private theorem etaC_mul_nCov_eq (kc X r : ℕ) (hX : 1 ≤ X) :
    (etaC kc X r : ℚ) * (nCov kc X r : ℚ) = (r : ℚ) + 1 := by
  have hX0 : (X : ℚ) ≠ 0 := by
    have : (0 : ℚ) < X := by exact_mod_cast (by omega : 0 < X)
    exact ne_of_gt this
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  unfold etaC eta1 gam nCov
  push_cast
  field_simp
  ring

private theorem etaC_mul_nCov_ge (kc X r : ℕ) (hX : 1 ≤ X) :
    (r : ℚ) ≤ etaC kc X r * nCov kc X r := by
  rw [etaC_mul_nCov_eq kc X r hX]; linarith

private theorem nCov_pos (kc X r : ℕ) (hX : 1 ≤ X) : 0 < nCov kc X r := by
  have hXpos : 0 < X := by omega
  unfold nCov
  positivity

private theorem covR_symm {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ) (a b : Fin f.r) :
    covR P 𝔗 f cs s a b = covR P 𝔗 f cs s b a := by
  unfold covR
  apply Finset.sum_congr rfl
  intro p _
  ring

private theorem colContr {r : ℕ} (Q : Fin r → Fin r → ℝ) (hsym : ∀ a b, Q a b = Q b a)
    (hidem : ∀ a b, ∑ c, Q a c * Q c b = Q a b) (w : Fin r → ℝ) :
    ∑ a, (∑ c, Q a c * w c) ^ 2 ≤ ∑ c, (w c) ^ 2 := by
  classical
  have hQv : ∀ a : Fin r, ∑ c, Q a c * (∑ e, Q c e * w e) = ∑ e, Q a e * w e := by
    intro a
    calc ∑ c, Q a c * (∑ e, Q c e * w e)
        = ∑ c, ∑ e, Q a c * (Q c e * w e) := by
          refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.mul_sum]
      _ = ∑ e, ∑ c, Q a c * (Q c e * w e) := Finset.sum_comm
      _ = ∑ e, ∑ c, (Q a c * Q c e) * w e := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_; ring
      _ = ∑ e, (∑ c, Q a c * Q c e) * w e := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [← Finset.sum_mul]
      _ = ∑ e, Q a e * w e := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [hidem]
  have hkey : ∑ a, (∑ c, Q a c * w c) * (∑ c, Q a c * w c)
      = ∑ a, (∑ c, Q a c * w c) * w a := by
    calc ∑ a, (∑ c, Q a c * w c) * (∑ c, Q a c * w c)
        = ∑ a, ∑ c, (∑ e, Q a e * w e) * (Q a c * w c) := by
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
      _ = ∑ c, ∑ a, (∑ e, Q a e * w e) * (Q a c * w c) := Finset.sum_comm
      _ = ∑ c, w c * ∑ a, Q a c * (∑ e, Q a e * w e) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; ring
      _ = ∑ c, w c * ∑ a, Q c a * (∑ e, Q a e * w e) := by
          refine Finset.sum_congr rfl fun c _ => ?_; congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [hsym a c]
      _ = ∑ c, w c * (∑ e, Q c e * w e) := by
          refine Finset.sum_congr rfl fun c _ => ?_; rw [hQv c]
      _ = ∑ a, (∑ c, Q a c * w c) * w a := by
          refine Finset.sum_congr rfl fun c _ => ?_; rw [mul_comm]
  have hSnn : 0 ≤ ∑ a, (∑ c, Q a c * w c) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hTnn : 0 ≤ ∑ a, (w a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hvw : ∑ a, (∑ c, Q a c * w c) * w a = ∑ a, (∑ c, Q a c * w c) ^ 2 := by
    rw [← hkey]; exact Finset.sum_congr rfl fun a _ => (sq (∑ c, Q a c * w c)).symm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
    (fun a => ∑ c, Q a c * w c) w
  rw [hvw] at hCS
  nlinarith [hCS, hSnn, hTnn]

private theorem matContr {r : ℕ} (Q D : Fin r → Fin r → ℝ) (hsym : ∀ a b, Q a b = Q b a)
    (hidem : ∀ a b, ∑ c, Q a c * Q c b = Q a b) :
    ∑ a, ∑ b, (∑ c, ∑ e, Q a c * D c e * Q e b) ^ 2 ≤ ∑ a, ∑ b, (D a b) ^ 2 := by
  classical
  set N : Fin r → Fin r → ℝ := fun a b => ∑ c, Q a c * D c b with hN_def
  have hA : ∀ b : Fin r, ∑ a, (N a b) ^ 2 ≤ ∑ c, (D c b) ^ 2 := by
    intro b
    simpa [hN_def] using colContr Q hsym hidem (fun c => D c b)
  have hAsum : ∑ a, ∑ b, (N a b) ^ 2 ≤ ∑ a, ∑ b, (D a b) ^ 2 := by
    calc ∑ a, ∑ b, (N a b) ^ 2 = ∑ b, ∑ a, (N a b) ^ 2 := Finset.sum_comm
      _ ≤ ∑ b, ∑ c, (D c b) ^ 2 := Finset.sum_le_sum fun b _ => hA b
      _ = ∑ a, ∑ b, (D a b) ^ 2 := Finset.sum_comm
  have hMeq : ∀ a b : Fin r, ∑ e, Q b e * N a e = ∑ c, ∑ e, Q a c * D c e * Q e b := by
    intro a b
    calc ∑ e, Q b e * N a e = ∑ e, Q b e * ∑ c, Q a c * D c e := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [hN_def]
      _ = ∑ e, ∑ c, Q b e * (Q a c * D c e) := by
          refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.mul_sum]
      _ = ∑ e, ∑ c, Q a c * D c e * Q e b := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hsym b e]; ring
      _ = ∑ c, ∑ e, Q a c * D c e * Q e b := Finset.sum_comm
  have hB : ∀ a : Fin r, ∑ b, (∑ c, ∑ e, Q a c * D c e * Q e b) ^ 2 ≤ ∑ e, (N a e) ^ 2 := by
    intro a
    have := colContr Q hsym hidem (fun e => N a e)
    refine le_trans (le_of_eq ?_) this
    exact Finset.sum_congr rfl fun b _ => by rw [hMeq a b]
  calc ∑ a, ∑ b, (∑ c, ∑ e, Q a c * D c e * Q e b) ^ 2
      ≤ ∑ a, ∑ e, (N a e) ^ 2 := Finset.sum_le_sum fun a _ => hB a
    _ = ∑ a, ∑ b, (N a b) ^ 2 := rfl
    _ ≤ ∑ a, ∑ b, (D a b) ^ 2 := hAsum

private theorem real_inner_ofLp {r : ℕ} (x y : EuclideanSpace ℝ (Fin r)) :
    ⟪x, y⟫ = ∑ a, x.ofLp a * y.ofLp a := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by simp [RCLike.inner_apply, mul_comm]

private theorem sum_comm4 {ι : Type} [Fintype ι] {r : ℕ} (F : ι → ι → Fin r → Fin r → ℝ) :
    ∑ p, ∑ p', ∑ a, ∑ b, F p p' a b = ∑ a, ∑ b, ∑ p, ∑ p', F p p' a b := by
  calc ∑ p, ∑ p', ∑ a, ∑ b, F p p' a b
      = ∑ p, ∑ a, ∑ p', ∑ b, F p p' a b :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a, ∑ p, ∑ p', ∑ b, F p p' a b := Finset.sum_comm
    _ = ∑ a, ∑ p, ∑ b, ∑ p', F p p' a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ p, ∑ p', F p p' a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

private theorem sum_comm3 {ι : Type} [Fintype ι] {r : ℕ} (F : ι → Fin r → Fin r → ℝ) :
    ∑ p, ∑ c, ∑ e, F p c e = ∑ c, ∑ e, ∑ p, F p c e := by
  calc ∑ p, ∑ c, ∑ e, F p c e = ∑ c, ∑ p, ∑ e, F p c e := Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ p, F p c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

private theorem gamma_eq_trSq_proved {r : ℕ} {ι : Type} [Fintype ι] (Q : Matrix (Fin r) (Fin r) ℚ)
    (hQs : ∀ a b, Q a b = Q b a) (μ : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin r)) :
    ∑ p, ∑ p', μ p * μ p' * ⟪ratOp Q (x p), ratOp Q (x p')⟫ ^ 2 =
      ∑ a, ∑ b,
        (∑ c, ∑ e, (Q a c : ℝ) * (∑ i, μ i * (x i).ofLp c * (x i).ofLp e) * (Q e b : ℝ)) ^ 2 := by
  classical
  set A : Fin r → ι → ℝ := fun a p => ∑ c, (Q a c : ℝ) * (x p).ofLp c with hA_def
  have hinner : ∀ p p' : ι, ⟪ratOp Q (x p), ratOp Q (x p')⟫ = ∑ a, A a p * A a p' := by
    intro p p'
    rw [real_inner_ofLp]
    exact Finset.sum_congr rfl fun a _ => by
      show (ratOp Q (x p)).ofLp a * (ratOp Q (x p')).ofLp a =
        (∑ c, (Q a c : ℝ) * (x p).ofLp c) * (∑ c, (Q a c : ℝ) * (x p').ofLp c)
      rw [ofLp_ratOp_apply, ofLp_ratOp_apply]
  have hsq : ∀ p p' : ι, ⟪ratOp Q (x p), ratOp Q (x p')⟫ ^ 2
      = ∑ a, ∑ b, (A a p * A a p') * (A b p * A b p') := by
    intro p p'
    rw [hinner p p', sq, Finset.sum_mul_sum]
  have hS : ∀ a b : Fin r, ∑ p, μ p * (A a p * A b p) =
      ∑ c, ∑ e, (Q a c : ℝ) * (∑ i, μ i * (x i).ofLp c * (x i).ofLp e) * (Q e b : ℝ) := by
    intro a b
    have hexpand : ∀ p : ι, μ p * (A a p * A b p) =
        ∑ c, ∑ e, (Q a c : ℝ) * (μ p * (x p).ofLp c * (x p).ofLp e) * (Q e b : ℝ) := by
      intro p
      have hAab : A a p * A b p =
          ∑ c, ∑ e, (Q a c : ℝ) * (x p).ofLp c * ((Q b e : ℝ) * (x p).ofLp e) := by
        show (∑ c, (Q a c : ℝ) * (x p).ofLp c) * (∑ e, (Q b e : ℝ) * (x p).ofLp e) = _
        rw [Finset.sum_mul_sum]
      rw [hAab, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hQs b e]; ring
    calc ∑ p, μ p * (A a p * A b p)
        = ∑ p, ∑ c, ∑ e, (Q a c : ℝ) * (μ p * (x p).ofLp c * (x p).ofLp e) * (Q e b : ℝ) :=
          Finset.sum_congr rfl fun p _ => hexpand p
      _ = ∑ c, ∑ e, ∑ p, (Q a c : ℝ) * (μ p * (x p).ofLp c * (x p).ofLp e) * (Q e b : ℝ) :=
          sum_comm3 fun p c e => (Q a c : ℝ) * (μ p * (x p).ofLp c * (x p).ofLp e) * (Q e b : ℝ)
      _ = ∑ c, ∑ e, (Q a c : ℝ) * (∑ i, μ i * (x i).ofLp c * (x i).ofLp e) * (Q e b : ℝ) := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hStep : ∀ a b : Fin r, ∑ p, ∑ p', μ p * μ p' * ((A a p * A a p') * (A b p * A b p'))
      = (∑ p, μ p * (A a p * A b p)) ^ 2 := by
    intro a b
    have hterm : ∀ p p' : ι, μ p * μ p' * ((A a p * A a p') * (A b p * A b p'))
        = (μ p * (A a p * A b p)) * (μ p' * (A a p' * A b p')) := by intro p p'; ring
    calc ∑ p, ∑ p', μ p * μ p' * ((A a p * A a p') * (A b p * A b p'))
        = ∑ p, ∑ p', (μ p * (A a p * A b p)) * (μ p' * (A a p' * A b p')) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => hterm p p'
      _ = (∑ p, μ p * (A a p * A b p)) * (∑ p', μ p' * (A a p' * A b p')) :=
          (Finset.sum_mul_sum _ _ _ _).symm
      _ = (∑ p, μ p * (A a p * A b p)) ^ 2 := (sq _).symm
  calc ∑ p, ∑ p', μ p * μ p' * ⟪ratOp Q (x p), ratOp Q (x p')⟫ ^ 2
      = ∑ p, ∑ p', ∑ a, ∑ b, μ p * μ p' * ((A a p * A a p') * (A b p * A b p')) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
        rw [hsq p p', Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ p, ∑ p', μ p * μ p' * ((A a p * A a p') * (A b p * A b p')) :=
        sum_comm4 fun p p' a b => μ p * μ p' * ((A a p * A a p') * (A b p * A b p'))
    _ = ∑ a, ∑ b, (∑ p, μ p * (A a p * A b p)) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hStep a b
    _ = ∑ a, ∑ b,
          (∑ c, ∑ e, (Q a c : ℝ) * (∑ i, μ i * (x i).ofLp c * (x i).ofLp e) * (Q e b : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hS a b]

private theorem symRound_hsSq_of_shiftQ {r N : ℕ} (C : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (η : ℚ)
    (h : hsSq (shiftQ N η C) (fun a b => Y a b + if a = b then (η : ℝ) else 0) ≤
      (η : ℝ) ^ 2) :
    hsSq (symRound N C) Y ≤ (η : ℝ) ^ 2 := by
  refine (le_of_eq ?_).trans h
  unfold hsSq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [shiftQ, matA_eq]
  split_ifs <;> push_cast <;> ring

private theorem hsSq_raw_of_shifted {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (η : ℚ) (hη : 0 ≤ η)
    (h : hsSq C (fun a b => Y a b + if a = b then (η : ℝ) else 0) ≤ (η : ℝ) ^ 2) :
    hsSq C Y ≤ ((((r : ℚ) + 2) * η : ℚ) : ℝ) ^ 2 := by
  set X : Fin r → Fin r → ℝ := fun a b => (C a b : ℝ) -
    (Y a b + if a = b then (η : ℝ) else 0)
  have hX : ∑ a, ∑ b, (X a b) ^ 2 ≤ (η : ℝ) ^ 2 := h
  have hηr : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hZ : ∑ a : Fin r, ∑ b : Fin r, ((if a = b then (η : ℝ) else 0) ^ 2) ≤
      ((((r : ℚ) + 1) * η : ℚ) : ℝ) ^ 2 := by
    calc ∑ a : Fin r, ∑ b : Fin r, ((if a = b then (η : ℝ) else 0) ^ 2)
        ≤ ∑ _a : Fin r, ∑ _b : Fin r, (η : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs <;> simp [sq_nonneg]
      _ = (r : ℝ) * (r : ℝ) * (η : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ((((r : ℚ) + 1) * η : ℚ) : ℝ) ^ 2 := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg r : (0 : ℝ) ≤ r) (sq_nonneg (η : ℝ)),
            sq_nonneg (η : ℝ)]
  have hb : (0 : ℝ) ≤ ((((r : ℚ) + 1) * η : ℚ) : ℝ) := by positivity
  have hm := dsum_sq_add_le X (fun a b => if a = b then (η : ℝ) else 0) hηr hb hX hZ
  calc hsSq C Y = ∑ a, ∑ b, (X a b + (if a = b then (η : ℝ) else 0)) ^ 2 := by
        unfold hsSq
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [X]
        ring
    _ ≤ ((η : ℝ) + (((r : ℚ) + 1) * η : ℝ)) ^ 2 := by
      simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one] using hm
    _ = ((((r : ℚ) + 2) * η : ℚ) : ℝ) ^ 2 := by push_cast; ring

private theorem covR_quad_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r))
    (s : ℕ) (x : Fin f.r → ℝ) :
    0 ≤ ∑ a, ∑ b, x a * covR P 𝔗 f cs s a b * x b := by
  unfold covR
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [← sum_comm3 (fun p a b =>
    x a * (I5.liveμ P s p * (chainR P 𝔗 f cs s s p).ofLp a *
      (chainR P 𝔗 f cs s s p).ofLp b) * x b)]
  refine Finset.sum_nonneg fun p _ => ?_
  have heq : (∑ a, ∑ b, x a * (I5.liveμ P s p * (chainR P 𝔗 f cs s s p).ofLp a *
      (chainR P 𝔗 f cs s s p).ofLp b) * x b) =
      I5.liveμ P s p * (∑ a, x a * (chainR P 𝔗 f cs s s p).ofLp a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [heq]
  exact mul_nonneg (I5.liveμ_nonneg P s p) (sq_nonneg _)

private theorem rat_quad_cast {r : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (x : Fin r → ℚ) :
    ((x ⬝ᵥ (C *ᵥ x) : ℚ) : ℝ) = ∑ a, ∑ b, (x a : ℝ) * (C a b : ℝ) * (x b : ℝ) := by
  simp only [dotProduct, Matrix.mulVec]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem abs_quad_error_le {r : ℕ} (S : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (η : ℚ) (hη : 0 ≤ η)
    (hS : hsSq S Y ≤ (η : ℝ) ^ 2) (x : Fin r → ℚ) :
    |∑ a, ∑ b, (x a : ℝ) * ((S a b : ℝ) - Y a b) * (x b : ℝ)| ≤
      (η : ℝ) * ∑ a, (x a : ℝ) ^ 2 := by
  let B : ℝ := ∑ a, ∑ b, (x a : ℝ) * ((S a b : ℝ) - Y a b) * (x b : ℝ)
  let n : ℝ := ∑ a, (x a : ℝ) ^ 2
  have hn : 0 ≤ n := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hprod : (∑ a, ∑ b, ((x a : ℝ) * (x b : ℝ)) ^ 2) = n ^ 2 := by
    calc (∑ a, ∑ b, ((x a : ℝ) * (x b : ℝ)) ^ 2)
        = (∑ a, (x a : ℝ) ^ 2) * ∑ b, (x b : ℝ) ^ 2 := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = n * n := rfl
      _ = n ^ 2 := (sq n).symm
  have hcs := dsum_mul_sq_le_sq_mul_sq
    (fun a b => ((S a b : ℝ) - Y a b)) (fun a b => (x a : ℝ) * (x b : ℝ))
  have hterm : (∑ a, ∑ b, ((S a b : ℝ) - Y a b) * ((x a : ℝ) * (x b : ℝ))) = B := by
    simp only [B]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hterm, hprod] at hcs
  have hmul : (∑ a, ∑ b, ((S a b : ℝ) - Y a b) ^ 2) * n ^ 2 ≤ (η : ℝ) ^ 2 * n ^ 2 :=
    mul_le_mul_of_nonneg_right hS (sq_nonneg n)
  have hsquare : B ^ 2 ≤ ((η : ℝ) * n) ^ 2 := by
    calc B ^ 2 ≤ (∑ a, ∑ b, ((S a b : ℝ) - Y a b) ^ 2) * n ^ 2 := hcs
      _ ≤ (η : ℝ) ^ 2 * n ^ 2 := hmul
      _ = ((η : ℝ) * n) ^ 2 := by ring
  change |B| ≤ (η : ℝ) * n
  apply le_of_sq_le_sq _ (mul_nonneg (by exact_mod_cast hη) hn)
  rwa [sq_abs]

private theorem shiftQ_symm {r N : ℕ} (C : Matrix (Fin r) (Fin r) ℚ) (η : ℚ) :
    ∀ a b, shiftQ N η C a b = shiftQ N η C b a := by
  intro a b
  simp only [shiftQ, matA_eq, symRound]
  rw [add_comm (C a b) (C b a)]
  by_cases h : a = b
  · simp [h]
  · simp [h, Ne.symm h]

private theorem shiftQ_psd {r N : ℕ} (C : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (η : ℚ) (hη : 0 ≤ η)
    (hY : ∀ x : Fin r → ℝ, 0 ≤ ∑ a, ∑ b, x a * Y a b * x b)
    (hS : hsSq (symRound N C) Y ≤ (η : ℝ) ^ 2) (x : Fin r → ℚ) :
    0 ≤ x ⬝ᵥ ((shiftQ N η C) *ᵥ x) := by
  have hYx := hY (fun a => (x a : ℝ))
  have hE := abs_quad_error_le (symRound N C) Y η hη hS x
  have hreal : 0 ≤ ((x ⬝ᵥ ((shiftQ N η C) *ᵥ x) : ℚ) : ℝ) := by
    rw [rat_quad_cast]
    have hentry : ∀ a b, (x a : ℝ) * (shiftQ N η C a b : ℝ) * (x b : ℝ) =
        (x a : ℝ) * Y a b * (x b : ℝ) +
          (x a : ℝ) * ((symRound N C a b : ℝ) - Y a b) * (x b : ℝ) +
          (if a = b then (η : ℝ) * (x a : ℝ) ^ 2 else 0) := by
      intro a b
      simp only [shiftQ, matA_eq]
      split_ifs with h
      · subst b
        push_cast
        ring
      · push_cast
        ring
    simp_rw [hentry, Finset.sum_add_distrib]
    have hdiag : (∑ a, ∑ b, (if a = b then (η : ℝ) * (x a : ℝ) ^ 2 else 0)) =
        (η : ℝ) * ∑ a, (x a : ℝ) ^ 2 := by simp; rw [Finset.mul_sum]
    rw [hdiag]
    have hlower := (abs_le.mp hE).1
    linarith
  exact_mod_cast hreal

private theorem shiftQ_trace_le {r N : ℕ} (C : Matrix (Fin r) (Fin r) ℚ)
    (Y : Matrix (Fin r) (Fin r) ℝ) (η : ℚ) (hη : 0 ≤ η)
    (hYtr : trace Y ≤ 1) (hS : hsSq (symRound N C) Y ≤ (η : ℝ) ^ 2)
    (hsmall : 2 * (r : ℚ) * η ≤ 1 / 2) : trace (shiftQ N η C) ≤ 3 / 2 := by
  have hdiag : ∀ a, ((symRound N C a a : ℚ) : ℝ) - Y a a ≤ (η : ℝ) := by
    intro a
    have hsq : (((symRound N C a a : ℚ) : ℝ) - Y a a) ^ 2 ≤ (η : ℝ) ^ 2 := by
      calc (((symRound N C a a : ℚ) : ℝ) - Y a a) ^ 2
          ≤ ∑ b, (((symRound N C a b : ℚ) : ℝ) - Y a b) ^ 2 :=
            Finset.single_le_sum (fun b _ =>
              sq_nonneg (((symRound N C a b : ℚ) : ℝ) - Y a b)) (Finset.mem_univ a)
        _ ≤ ∑ a, ∑ b, (((symRound N C a b : ℚ) : ℝ) - Y a b) ^ 2 :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ =>
              sq_nonneg (((symRound N C a b : ℚ) : ℝ) - Y a b)) (Finset.mem_univ a)
        _ ≤ (η : ℝ) ^ 2 := hS
    exact le_of_sq_le_sq hsq (by exact_mod_cast hη)
  have htrS : ((trace (symRound N C) : ℚ) : ℝ) ≤ trace Y + (r : ℝ) * (η : ℝ) := by
    have hcast : ((trace (symRound N C) : ℚ) : ℝ) =
        ∑ a, ((symRound N C a a : ℚ) : ℝ) := by
      simp only [trace, Matrix.diag]
      push_cast
      rfl
    rw [hcast]
    calc (∑ a, ((symRound N C a a : ℚ) : ℝ))
        ≤ ∑ a, (Y a a + (η : ℝ)) := Finset.sum_le_sum fun a _ => by linarith [hdiag a]
      _ = trace Y + (r : ℝ) * (η : ℝ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, trace, Matrix.diag]
  have hreal : ((trace (shiftQ N η C) : ℚ) : ℝ) ≤ 3 / 2 := by
    have heq : ((trace (shiftQ N η C) : ℚ) : ℝ) =
        ((trace (symRound N C) : ℚ) : ℝ) + (r : ℝ) * (η : ℝ) := by
      simp only [trace, Matrix.diag, shiftQ, matA_eq, if_pos, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hsmallr : 2 * (r : ℝ) * (η : ℝ) ≤ 1 / 2 := by
      have hsmall' : (((2 * (r : ℚ) * η : ℚ) : ℝ)) ≤ ((1 / 2 : ℚ) : ℝ) :=
        (Rat.cast_le (K := ℝ)).2 hsmall
      push_cast at hsmall'
      exact hsmall'
    rw [heq]
    linarith
  have h32 : (((3 / 2 : ℚ) : ℝ)) = 3 / 2 := by norm_num
  rw [← h32] at hreal
  exact (Rat.cast_le (K := ℝ)).1 hreal

private theorem gam_le_one (kc X : ℕ) (hX : 1 ≤ X) : gam kc X ≤ 1 := by
  have hXpos : (0 : ℚ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXone : (1 : ℚ) ≤ X := by exact_mod_cast hX
  unfold gam
  rw [div_le_one (by positivity)]
  have hp : (1 : ℚ) ≤ (X : ℚ) ^ (6 * kc + 4) := one_le_pow₀ hXone
  linarith

private theorem two_mul_nat_mul_eta1_le (kc X r : ℕ) (hX : 1 ≤ X) :
    2 * (r : ℚ) * eta1 kc X r ≤ 1 / 2 := by
  have hg0 : (0 : ℚ) ≤ gam kc X := by unfold gam; positivity
  have hg1 := gam_le_one kc X hX
  have hg2 : gam kc X ^ 2 ≤ 1 := by nlinarith
  have hr : (0 : ℚ) ≤ r := by positivity
  have hmul : (r : ℚ) * gam kc X ^ 2 ≤ r := by nlinarith [mul_le_mul_of_nonneg_left hg2 hr]
  have heq : 2 * (r : ℚ) * eta1 kc X r = ((r : ℚ) * gam kc X ^ 2) / (2 * ((r : ℚ) + 1)) := by
    have hden : 4 * ((r : ℚ) + 1) ≠ 0 := by positivity
    have hden' : 2 * ((r : ℚ) + 1) ≠ 0 := by positivity
    unfold eta1
    field_simp [hden, hden']
    ring
  rw [heq, div_le_iff₀ (by positivity : (0 : ℚ) < 2 * ((r : ℚ) + 1))]
  linarith

private theorem nSel_grid_one (kc X r : ℕ) : 8 * ((r : ℚ) + 1) ≤ (nSel kc X r : ℚ) := by
  unfold nSel
  push_cast
  have hA : (0 : ℚ) ≤ 8 * ((r : ℚ) + 1) := by positivity
  have hB : (0 : ℚ) ≤ 1152 * (X : ℚ) ^ (24 * kc + 16) := by positivity
  nlinarith [mul_nonneg hA hB]

private theorem theta_mul_nSel (kc X r : ℕ) (hX : 1 ≤ X) :
    theta kc X * (nSel kc X r : ℚ) =
      ((r : ℚ) + 1) * (144 + 1 / (X : ℚ) ^ (24 * kc + 16)) := by
  have hXpos : (0 : ℚ) < X := by exact_mod_cast (by omega : 0 < X)
  have hZ : (X : ℚ) ^ (24 * kc + 16) ≠ 0 := by positivity
  unfold theta nSel gam
  push_cast
  field_simp
  ring

private theorem nSel_grid_two (kc X r : ℕ) (hX : 1 ≤ X) :
    8 * (3 / 2 : ℚ) ^ 2 * ((r : ℚ) + 1) ≤ theta kc X * (nSel kc X r : ℚ) := by
  rw [theta_mul_nSel kc X r hX]
  have hr : (0 : ℚ) ≤ (r : ℚ) + 1 := by positivity
  have hi : (0 : ℚ) ≤ 1 / (X : ℚ) ^ (24 * kc + 16) := by positivity
  nlinarith [mul_nonneg hr hi]

private theorem fuel_eq (kc X : ℕ) (hX : 1 ≤ X) :
    2 * (3 / 2 : ℚ) ^ 2 / theta kc X = 288 * (X : ℚ) ^ (24 * kc + 16) := by
  have hXpos : (0 : ℚ) < X := by exact_mod_cast (by omega : 0 < X)
  have hZ : (X : ℚ) ^ (24 * kc + 16) ≠ 0 := by positivity
  unfold theta gam
  field_simp
  ring

private theorem fuel_gt (kc X : ℕ) (hX : 1 ≤ X) :
    2 * (3 / 2 : ℚ) ^ 2 / theta kc X < (fuel kc X : ℚ) := by
  rw [fuel_eq kc X hX]
  unfold fuel
  push_cast
  linarith

open Classical in
private theorem closing_step (_hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (_hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (_htc : TabConst a CJ k₀ 𝔗) (f : RProd V d) (_hA : ∀ κ, IsContrQ (f.A κ))
    (_hu : ‖ratVec f.u‖ ≤ 1) (X : ℕ) (_hX : 1 ≤ X) (j s : ℕ) (hs1 : 1 ≤ s) (_hsj : s ≤ j)
    (hSel : trSq
        ((selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 *
          shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)) *
          (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1) ≤ theta kc X)
    (hQeq : ((cutsQ cit kc P 𝔗 sE X f j).getD (s - 1) (CutQ.none f.r)).Q =
        (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1)
    (hQsym : ∀ i₁ i₂, (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 i₁ i₂ =
        (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 i₂ i₁)
    (hQidem : (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 *
          (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 =
        (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
            (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1)
    (hHS : hsSq (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
              (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
        (covR P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s) ≤
      ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) ^ 2) :
    ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) *
        ⟪cutY P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s p,
          cutY P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s p'⟫ ^ 2 ≤ ((gam kc X : ℚ) : ℝ) ^ 4 := by
  classical
  set cs := cutsQ cit kc P 𝔗 sE X f j with hcs_def
  set ηc := etaC kc X f.r with hηc_def
  set C' := shiftQ (nCov kc X f.r) (eta1 kc X f.r) (covQ cit P 𝔗 sE f cs s ηc) with hC'_def
  set Qsel := (selHS C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 with hQsel_def
  have hs0 : s ≠ 0 := by omega
  have hPr : PrR cs s = ContinuousLinearMap.id ℝ _ - ratOp Qsel := by
    show ratOp (projAtQ cs s) = _
    rw [projAtQ, if_neg hs0, hQeq, ratOp_sub, ratOp_one]
  have hY : ∀ p, cutY P 𝔗 f cs s p = ratOp Qsel (chainR P 𝔗 f cs s s p) := by
    intro p
    show chainR P 𝔗 f cs s s p - PrR cs s (chainR P 𝔗 f cs s s p) = _
    rw [hPr]
    simp
  have htarget : ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
      (if P.live p' then mass d s else 0) *
      ⟪cutY P 𝔗 f cs s p, cutY P 𝔗 f cs s p'⟫ ^ 2 =
      ∑ a, ∑ b, (∑ c, ∑ e, (Qsel a c : ℝ) * (covR P 𝔗 f cs s c e) * (Qsel e b : ℝ)) ^ 2 := by
    have hμ : ∀ p : Word d s, (if P.live p then mass d s else 0) = I5.liveμ P s p := fun _ => rfl
    calc ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) *
        ⟪cutY P 𝔗 f cs s p, cutY P 𝔗 f cs s p'⟫ ^ 2
        = ∑ p : Word d s, ∑ p' : Word d s, I5.liveμ P s p * I5.liveμ P s p' *
            ⟪ratOp Qsel (chainR P 𝔗 f cs s s p), ratOp Qsel (chainR P 𝔗 f cs s s p')⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
          rw [hμ p, hμ p', hY p, hY p']
      _ = ∑ a, ∑ b,
            (∑ c, ∑ e, (Qsel a c : ℝ) *
                (∑ i : Word d s, I5.liveμ P s i * (chainR P 𝔗 f cs s s i).ofLp c *
                  (chainR P 𝔗 f cs s s i).ofLp e) * (Qsel e b : ℝ)) ^ 2 :=
          gamma_eq_trSq_proved Qsel hQsym (I5.liveμ P s) (chainR P 𝔗 f cs s s)
      _ = ∑ a, ∑ b, (∑ c, ∑ e, (Qsel a c : ℝ) * (covR P 𝔗 f cs s c e) * (Qsel e b : ℝ)) ^ 2 := rfl
  rw [htarget]
  set C'R : Fin f.r → Fin f.r → ℝ := fun a b => (C' a b : ℝ) with hC'R_def
  set Diff : Fin f.r → Fin f.r → ℝ := fun a b => covR P 𝔗 f cs s a b - C'R a b with hDiff_def
  set QselR : Fin f.r → Fin f.r → ℝ := fun a b => (Qsel a b : ℝ) with hQselR_def
  have hQselR_sym : ∀ a b, QselR a b = QselR b a := by
    intro a b; show (Qsel a b : ℝ) = (Qsel b a : ℝ); rw [hQsym a b]
  have hQselR_idem : ∀ a b, ∑ c, QselR a c * QselR c b = QselR a b := by
    intro a b
    show ∑ c, (Qsel a c : ℝ) * (Qsel c b : ℝ) = (Qsel a b : ℝ)
    have h1 : (Qsel * Qsel) a b = Qsel a b := congrFun (congrFun hQidem a) b
    rw [Matrix.mul_apply] at h1
    have h2 : ((∑ c, Qsel a c * Qsel c b : ℚ) : ℝ) = (Qsel a b : ℝ) := by exact_mod_cast h1
    rw [← h2]; push_cast; ring
  set Mp : Fin f.r → Fin f.r → ℝ := fun a b => ∑ c, ∑ e, QselR a c * covR P 𝔗 f cs s c e * QselR e b
    with hMp_def
  set M'p : Fin f.r → Fin f.r → ℝ := fun a b => ∑ c, ∑ e, QselR a c * C'R c e * QselR e b
    with hM'p_def
  set Ep : Fin f.r → Fin f.r → ℝ := fun a b => ∑ c, ∑ e, QselR a c * Diff c e * QselR e b
    with hEp_def
  have hlin : ∀ a b, Mp a b = M'p a b + Ep a b := by
    intro a b
    rw [hMp_def, hM'p_def, hEp_def]
    simp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hDiff_def]; simp only; ring
  have hCsym : ∀ a b : Fin f.r, C' a b = C' b a := shiftQ_symm _ _
  have hQsel_transpose : Qselᵀ = Qsel := by
    ext a b; show Qsel b a = Qsel a b; exact hQsym b a
  have hC'_transpose : C'ᵀ = C' := by
    ext a b; show C' b a = C' a b; exact hCsym b a
  have hprod_transpose : (Qsel * C' * Qsel)ᵀ = Qsel * C' * Qsel := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hQsel_transpose, hC'_transpose,
      Matrix.mul_assoc]
  have hprodsym : ∀ a b : Fin f.r, (Qsel * C' * Qsel) a b = (Qsel * C' * Qsel) b a := by
    intro a b
    have hh : (Qsel * C' * Qsel) b a = (Qsel * C' * Qsel) a b :=
      congrFun (congrFun hprod_transpose a) b
    exact hh.symm
  have hSel' : ∑ a, ∑ b, (M'p a b) ^ 2 ≤ (theta kc X : ℝ) := by
    have htrSq_eq : trSq (Qsel * C' * Qsel) = ∑ a, ∑ b, ((Qsel * C' * Qsel) a b) ^ 2 := by
      unfold trSq
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hprodsym a b, sq]
    have hQprod : ∀ a b : Fin f.r,
        (Qsel * C' * Qsel) a b = ∑ c, ∑ e, Qsel a c * C' c e * Qsel e b := by
      intro a b
      rw [Matrix.mul_apply]
      calc ∑ e, (Qsel * C') a e * Qsel e b
          = ∑ e, ∑ c, Qsel a c * C' c e * Qsel e b := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Matrix.mul_apply, Finset.sum_mul]
        _ = ∑ c, ∑ e, Qsel a c * C' c e * Qsel e b := Finset.sum_comm
    have hM'eq : ∀ a b, M'p a b = ((Qsel * C' * Qsel) a b : ℝ) := by
      intro a b
      show (∑ c, ∑ e, (Qsel a c : ℝ) * (C' c e : ℝ) * (Qsel e b : ℝ)) =
        ((Qsel * C' * Qsel) a b : ℝ)
      rw [hQprod a b]
      push_cast
      ring
    have hcast : ((trSq (Qsel * C' * Qsel) : ℚ) : ℝ) = ∑ a, ∑ b, (M'p a b) ^ 2 := by
      rw [htrSq_eq]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hM'eq a b]
    rw [← hcast]
    exact_mod_cast hSel
  have hEp' : ∑ a, ∑ b, (Ep a b) ^ 2 ≤ ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) ^ 2 := by
    have hM := matContr QselR Diff hQselR_sym hQselR_idem
    refine le_trans hM ?_
    have heq : ∑ a, ∑ b, (Diff a b) ^ 2 = hsSq C' (covR P 𝔗 f cs s) := by
      rw [hDiff_def]
      unfold hsSq
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only
      rw [hC'R_def]
      ring_nf
    rw [heq]
    exact hHS
  have hSnn : 0 ≤ (theta kc X : ℝ) := by
    have : (0 : ℚ) ≤ theta kc X := by unfold theta gam; positivity
    exact_mod_cast this
  set B : ℝ := ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) with hB_def
  have hBnn : 0 ≤ B := by
    have hBq : (0 : ℚ) ≤ ((f.r : ℚ) + 2) * eta1 kc X f.r := by unfold eta1 gam; positivity
    rw [hB_def]
    exact_mod_cast hBq
  have hsqrt_theta : Real.sqrt (theta kc X : ℝ) = (gam kc X : ℝ) ^ 2 / 2 := by
    rw [show (theta kc X : ℝ) = ((gam kc X : ℝ) ^ 2 / 2) ^ 2 from by
      have heq2 : (theta kc X : ℚ) = ((gam kc X) ^ 2 / 2) ^ 2 := by unfold theta; ring
      exact_mod_cast heq2]
    exact Real.sqrt_sq (by positivity)
  have hB_le : B ≤ Real.sqrt (theta kc X) := by
    rw [hsqrt_theta, hB_def]
    have hcast : ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) =
        (((f.r : ℝ) + 2) * (gam kc X : ℝ) ^ 2) / (4 * ((f.r : ℝ) + 1)) := by
      have heq : (((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) =
          (((f.r : ℚ) + 2) * gam kc X ^ 2) / (4 * ((f.r : ℚ) + 1)) := by
        unfold eta1
        ring
      exact_mod_cast heq
    rw [hcast]
    have hr : (0 : ℝ) ≤ f.r := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right
      (show (f.r : ℝ) + 2 ≤ 2 * ((f.r : ℝ) + 1) by linarith) (sq_nonneg (gam kc X : ℝ))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((f.r : ℝ) + 1))]
    nlinarith
  have hSelSqrt : ∑ a, ∑ b, (M'p a b) ^ 2 ≤ (Real.sqrt (theta kc X)) ^ 2 := by
    rw [Real.sq_sqrt hSnn]
    exact hSel'
  have hEpB : ∑ a, ∑ b, (Ep a b) ^ 2 ≤ B ^ 2 := by rw [hB_def]; exact hEp'
  have hmink := dsum_sq_add_le M'p Ep (Real.sqrt_nonneg _) hBnn hSelSqrt hEpB
  have hdecomp : ∑ a, ∑ b, (Mp a b) ^ 2 = ∑ a, ∑ b, (M'p a b + Ep a b) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hlin a b]
  have hfinal : ∑ a, ∑ b, (Mp a b) ^ 2 ≤ 4 * (theta kc X : ℝ) := by
    rw [hdecomp]
    calc ∑ a, ∑ b, (M'p a b + Ep a b) ^ 2
        ≤ (Real.sqrt (theta kc X) + B) ^ 2 := hmink
      _ ≤ 4 * (theta kc X : ℝ) := by
        nlinarith [Real.sq_sqrt hSnn, hB_le, hBnn, Real.sqrt_nonneg (theta kc X : ℝ)]
  have hgam : ((gam kc X : ℚ) : ℝ) ^ 4 = 4 * (theta kc X : ℝ) := by
    have heq4 : (gam kc X) ^ 4 = 4 * theta kc X := by unfold theta; ring
    exact_mod_cast heq4
  rw [hgam]
  exact hfinal

end SelCutGammaAux

open Classical in
/-- Per-cut guarantee (`CompCNodes.lean:196`; compress.md:444), from `compcN_selCut_gamma.lean:1324`
composing `cut_cov_err`, `selHS_spec`, `cutsQ_ok`, `prR_contr`. -/
theorem selCut_gamma (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) (kc : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (htc : TabConst a CJ k₀ 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (j s : ℕ) (hs1 : 1 ≤ s) (hsj : s ≤ j) :
    ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) *
        ⟪cutY P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s p,
          cutY P 𝔗 f (cutsQ cit kc P 𝔗 sE X f j) s p'⟫ ^ 2 ≤ ((gam kc X : ℚ) : ℝ) ^ 4 := by
  classical
  set cs := cutsQ cit kc P 𝔗 sE X f j with hcs_def
  set cs0 := cutsQ cit kc P 𝔗 sE X f (s - 1) with hcs0_def
  set C := covQ cit P 𝔗 sE f cs0 s (etaC kc X f.r) with hC_def
  set Y := covR P 𝔗 f cs0 s with hY_def
  set C' := shiftQ (nCov kc X f.r) (eta1 kc X f.r) C with hC'_def
  have hcs0 : CutsOK cs0 := by rw [hcs0_def]; exact cutsQ_ok cit kc P 𝔗 sE X f (s - 1)
  have hηc : 0 < etaC kc X f.r := by unfold etaC eta1 gam; positivity
  have hCov0 : hsSq C Y ≤ (etaC kc X f.r : ℝ) ^ 2 := by
    rw [hC_def, hY_def]
    exact cut_cov_err hd hcit P 𝔗 sE htc f hA hu cs0 hcs0 s (etaC kc X f.r) hηc
  have hShift : hsSq C' (fun a b => Y a b + if a = b then (eta1 kc X f.r : ℝ) else 0) ≤
      (eta1 kc X f.r : ℝ) ^ 2 := by
    rw [hC'_def, hC_def, hY_def]
    exact SelCutGammaAux.shiftQ_hsSq_margin (SelCutGammaAux.nCov_pos kc X f.r hX)
      (SelCutGammaAux.etaC_nonneg kc X f.r) (SelCutGammaAux.etaC_eq_half_eta1 kc X f.r)
      (SelCutGammaAux.etaC_mul_nCov_ge kc X f.r hX) _ _
      (fun a b => SelCutGammaAux.covR_symm P 𝔗 f cs0 s a b) hCov0
  have hS : hsSq (symRound (nCov kc X f.r) C) Y ≤ (eta1 kc X f.r : ℝ) ^ 2 :=
    SelCutGammaAux.symRound_hsSq_of_shiftQ C Y (eta1 kc X f.r) hShift
  have hPrR : ∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin f.r)), ‖PrR cs0 t x‖ ≤ ‖x‖ :=
    fun t x => (prR_contr hcs0 t x).1
  have hYtr : trace Y ≤ 1 := by
    rw [hY_def]
    exact SelCutGammaAux.trCov_bound (by omega) P 𝔗 f hA hu cs0 s hPrR
  have hYpsd : ∀ x : Fin f.r → ℝ, 0 ≤ ∑ a, ∑ b, x a * Y a b * x b := by
    intro x
    rw [hY_def]
    exact SelCutGammaAux.covR_quad_nonneg P 𝔗 f cs0 s x
  have hCsym : ∀ a b, C' a b = C' b a := by
    rw [hC'_def]; exact SelCutGammaAux.shiftQ_symm C (eta1 kc X f.r)
  have hCpsd : ∀ x : Fin f.r → ℚ, 0 ≤ x ⬝ᵥ (C' *ᵥ x) := by
    intro x
    rw [hC'_def]
    exact SelCutGammaAux.shiftQ_psd C Y (eta1 kc X f.r) (by unfold eta1 gam; positivity) hYpsd hS x
  have hCtr : trace C' ≤ 3 / 2 := by
    rw [hC'_def]
    exact SelCutGammaAux.shiftQ_trace_le C Y (eta1 kc X f.r) (by unfold eta1 gam; positivity)
      hYtr hS (SelCutGammaAux.two_mul_nat_mul_eta1_le kc X f.r hX)
  have hθ : 0 < theta kc X := by unfold theta gam; positivity
  have hSel0 : trSq ((selHS C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 * C' *
      (selHS C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1) ≤ theta kc X :=
    selHS_spec C' hCsym hCpsd (3 / 2) (theta kc X) (by norm_num) hCtr hθ
      (nSel kc X f.r) (SelCutGammaAux.nSel_grid_one kc X f.r)
      (SelCutGammaAux.nSel_grid_two kc X f.r hX) (fuel kc X) (SelCutGammaAux.fuel_gt kc X hX)
  have hI0 : N.SelInv (1 : Matrix (Fin f.r) (Fin f.r) ℚ) [] :=
    ⟨by simp, List.Pairwise.nil, by simp⟩
  have hQSI := N.selInv_symm_idem
    (N.selHS_inv C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 [] hI0)
  have hSel : trSq
      ((selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 *
        shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)) *
        (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1) ≤ theta kc X := by
    rw [hcs_def, SelCutGammaAux.covQ_cutsQ_prefix cit kc P 𝔗 sE X f (etaC kc X f.r) hsj]
    exact hSel0
  have hQeq : (cs.getD (s - 1) (CutQ.none f.r)).Q =
      (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 := by
    rw [hcs_def, SelCutGammaAux.cutsQ_getD cit kc P 𝔗 sE X f hs1 hsj]
    change (selHS C' (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 =
      (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
          (covQ cit P 𝔗 sE f (cutsQ cit kc P 𝔗 sE X f j) s (etaC kc X f.r)))
        (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1
    rw [SelCutGammaAux.covQ_cutsQ_prefix cit kc P 𝔗 sE X f (etaC kc X f.r) hsj]
  have hQsym : ∀ i₁ i₂, (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 i₁ i₂ =
      (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 i₂ i₁ := by
    rw [hcs_def, SelCutGammaAux.covQ_cutsQ_prefix cit kc P 𝔗 sE X f (etaC kc X f.r) hsj]
    exact hQSI.1
  have hQidem : (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 *
      (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 =
      (selHS (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
          (theta kc X) (nSel kc X f.r) (fuel kc X) 1 []).1 := by
    rw [hcs_def, SelCutGammaAux.covQ_cutsQ_prefix cit kc P 𝔗 sE X f (etaC kc X f.r) hsj]
    exact hQSI.2
  have hRaw : hsSq C' Y ≤ ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) ^ 2 :=
    SelCutGammaAux.hsSq_raw_of_shifted C' Y (eta1 kc X f.r) (by unfold eta1 gam; positivity) hShift
  have hHS : hsSq (shiftQ (nCov kc X f.r) (eta1 kc X f.r)
            (covQ cit P 𝔗 sE f cs s (etaC kc X f.r)))
      (covR P 𝔗 f cs s) ≤ ((((f.r : ℚ) + 2) * eta1 kc X f.r : ℚ) : ℝ) ^ 2 := by
    rw [hcs_def, SelCutGammaAux.covQ_cutsQ_prefix cit kc P 𝔗 sE X f (etaC kc X f.r) hsj,
      SelCutGammaAux.covR_cutsQ_prefix cit kc P 𝔗 sE X f hsj]
    exact hRaw
  simpa only [hcs_def] using
    SelCutGammaAux.closing_step hd hcit kc P 𝔗 sE htc f hA hu X hX j s hs1 hsj
      hSel hQeq hQsym hQidem hHS

/-! ## Blocks and rounding -/

/-- Blocks, normalization, rounding (`CompCNodes.lean:212`; compress.md:500), from `CompCN_blk_close.lean:1894`. -/
theorem blk_close (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (hv : ‖ratVec f.v‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs)
    (t : ℕ) (ht : 1 ≤ t) (η : ℚ) (hη : 0 < η) (w : Word d t) (hw : P.live w) :
    |(outRep P sE f cs t η).eval P 𝔗 t w - ⟪ratVec f.v, chainR P 𝔗 f cs t t w⟫| ≤
      1 / (8 * (c0 η : ℝ)) :=
  blk_close_proof hd P 𝔗 sE f hA hu hv cs hcs t ht η hη w hw

/-- Level-0 output (`CompCNodes.lean:222`; compress.md:777), frozen proof. -/
theorem rootVal_close {V : Type*} (f : RProd V d) (hu : ‖ratVec f.u‖ ≤ 1)
    (hv : ‖ratVec f.v‖ ≤ 1) (η : ℚ) :
    |(rootVal f η : ℝ) - ⟪ratVec f.v, ratVec f.u⟫| ≤ 1 / (8 * (c0 η : ℝ)) := by
  set x : ℚ := ∑ a, f.v a * f.u a with hx
  have hxr : ⟪ratVec f.v, ratVec f.u⟫ = (x : ℝ) := by rw [inner_ratVec]
  rw [hxr]
  have hx1 : |(x : ℝ)| ≤ 1 := by
    rw [← hxr]
    have h0u := norm_nonneg (ratVec f.u)
    have h0v := norm_nonneg (ratVec f.v)
    have hm : ‖ratVec f.v‖ * ‖ratVec f.u‖ ≤ 1 := by nlinarith
    exact (abs_real_inner_le_norm _ _).trans hm
  set c := c0 η with hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast one_le_c0 η
  set κ₀ : ℚ := kap0 0 η with hκ
  set N : ℕ := nOut 0 η 1 with hN
  have hκr : (κ₀ : ℝ) = 1 / (16 * (c : ℝ)) := by
    rw [hκ, kap0]; push_cast; ring
  have hNr : (N : ℝ) = 256 * (c : ℝ) := by
    rw [hN, nOut]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by rw [hNr]; positivity
  set y : ℚ := (⌊(1 - κ₀) * x * (N : ℚ)⌋ : ℚ) / (N : ℚ) with hy
  have hry : rootVal f η = max (-1) (min 1 y) := rfl
  have hy1 : |(y : ℝ) - (1 - (κ₀ : ℝ)) * x| ≤ 1 / N := by
    have h1 := Int.floor_le ((1 - κ₀) * x * (N : ℚ))
    have h2 := Int.lt_floor_add_one ((1 - κ₀) * x * (N : ℚ))
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN0
    have e : y - (1 - κ₀) * x = ((⌊(1 - κ₀) * x * (N : ℚ)⌋ : ℚ) - (1 - κ₀) * x * N) / N := by
      rw [hy]; field_simp
    have hq : |y - (1 - κ₀) * x| ≤ 1 / N := by
      rw [e, abs_div, abs_of_pos hNq]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have hq' := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at hq'
    exact hq'
  have hy2 : |(y : ℝ) - x| ≤ 1 / N + κ₀ := by
    have e : (y : ℝ) - x = ((y : ℝ) - (1 - (κ₀ : ℝ)) * x) - κ₀ * x := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add hy1 ?_)
    rw [abs_mul]
    have : (0 : ℝ) ≤ κ₀ := by rw [hκr]; positivity
    rw [abs_of_nonneg this]
    nlinarith [abs_nonneg (x : ℝ)]
  have hcl : |((max (-1) (min 1 y) : ℚ) : ℝ) - x| ≤ |(y : ℝ) - x| := by
    have hx1' := abs_le.1 hx1
    push_cast
    rcases le_total (y : ℝ) 1 with h | h
    · rw [min_eq_right h]
      rcases le_total (-1 : ℝ) y with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h']
        rw [abs_of_nonpos (by linarith [hx1'.1]), abs_of_nonpos (by linarith [hx1'.1])]
        linarith
    · rw [min_eq_left h, max_eq_right (by norm_num)]
      rw [abs_of_nonneg (by linarith [hx1'.2]), abs_of_nonneg (by linarith [hx1'.2])]
      linarith
  rw [hry]
  refine hcl.trans (hy2.trans ?_)
  rw [hNr, hκr]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith

/-! ## Admissibility and size -/

/-- (M1) admissible, gauge `≤ 1` (`CompCNodes.lean:292`; COMPUTABLE-SIMPLIFIED.md:351), frozen proof. -/
theorem compressWith_adm (cit : CITN.CITProc d) (kc : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t : ℕ) (m : MixRepT V d)
    (η : ℚ) : (compressWith cit kc V P 𝔗 sE t m η).Admissible ∧
      (compressWith cit kc V P 𝔗 sE t m η).gauge ≤ 1 := by
  have hg : ∀ c : CPRepT V d, (MixRepT.single 1 c).gauge ≤ 1 := fun c => by
    rw [MixRepT.gauge_single]; norm_num
  by_cases ht : t = 0
  · subst ht
    rw [compressWith_zero]
    refine ⟨MixRepT.single_admissible 1 ⟨?_, ?_, fun e he => absurd he List.not_mem_nil⟩, hg _⟩
    · show ∑ _i : Fin 1, rootVal (mixQ m (tauMix η m.len)) η ^ 2 ≤ 1
      have h1 : -1 ≤ rootVal (mixQ m (tauMix η m.len)) η := le_max_left _ _
      have h2 : rootVal (mixQ m (tauMix η m.len)) η ≤ 1 :=
        max_le (by norm_num) (min_le_left _ _)
      simp only [Finset.univ_unique, Finset.sum_singleton]
      nlinarith
    · show ∑ _i : Fin 1, (1 : ℚ) ^ 2 ≤ 1
      simp
  · rw [compressWith_pos cit kc V P 𝔗 sE ht m η]
    refine ⟨MixRepT.single_admissible 1 ?_, hg _⟩
    exact LOT.admissible_repOfKeys _ _ _ _ _ _ _ (blkUnit_sq_le _ _ _) (blkUnit_sq_le _ _ _)
      fun κ => outEnt_cert _ _ _ _ κ

/-- (M3) output size (`CompCNodes.lean:318`; COMPUTABLE-SIMPLIFIED.md:353), from `CompCN_compressWith_size.lean:494`. -/
theorem compressWith_size (kc : ℕ) : ∃ C : ℕ, ∀ (cit : CITN.CITProc d) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (t : ℕ)
    (m : MixRepT V d) (η : ℚ), 0 < η → ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
      (compressWith cit kc V P 𝔗 sE t m η).size ≤
        (Fintype.card V + tabW d K Ns mm B + t + ⌈η⁻¹⌉₊ + 2) ^ C :=
  N.compressWith_size_proof kc

/-! ## Glue (`CompC.lean`) -/

open Classical in
/-- Live-word bound to level norm (`CompC.lean:62`). -/
theorem levelNormSq_le_of_live (hd : 2 ≤ d) {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (g : Fn d) (t : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hg : ∀ w : Word d t, P.live w → |g t w| ≤ ε) :
    (P.toTree hd).levelNormSq g t ≤ ε ^ 2 := by
  set g' : Fn d := fun t' w => if P.live w then g t' w else 0 with hg'
  have heq : (P.toTree hd).levelNormSq g t = (P.toTree hd).levelNormSq g' t := by
    unfold DeletionTree.levelNormSq
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : P.live w
    · have h' : (P.toTree hd).live w := h
      rw [if_pos h', if_pos h']
      simp only [hg', if_pos h]
    · have h' : ¬ (P.toTree hd).live w := h
      rw [if_neg h', if_neg h']
  rw [heq]
  refine AH.levelNormSq_le_sq_of_abs_le (P.toTree hd) g' t fun w => ?_
  simp only [hg']
  split_ifs with h
  · exact hg w h
  · simpa using hε

/-- Square root of level norm bound (`CompC.lean:83`). -/
theorem sqrt_levelNormSq_le {N : ℕ} (T : DeletionTree d N) (g : Fn d) (t : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (h : T.levelNormSq g t ≤ ε ^ 2) : Real.sqrt (T.levelNormSq g t) ≤ ε := by
  have := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq hε] at this

/-- Error budget arithmetic (`CompC.lean:89`). -/
theorem budget_arith (n t c : ℕ) (hc : 1 ≤ c) :
    1 / (4 * (c : ℝ)) + (t : ℝ) * (1 / ((4 * (n + t + 2) * c : ℕ) : ℝ)) + 1 / (8 * (c : ℝ)) ≤
      1 / (c : ℝ) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hX : ((4 * (n + t + 2) * c : ℕ) : ℝ) = 4 * ((n : ℝ) + t + 2) * c := by push_cast; ring
  rw [hX]
  have h2 : (t : ℝ) * (1 / (4 * ((n : ℝ) + t + 2) * c)) ≤ 1 / (4 * (c : ℝ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : 1 / (4 * (c : ℝ)) + 1 / (4 * c) + 1 / (8 * c) ≤ 1 / c := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity)
      (by positivity), div_le_div_iff₀ (by positivity) hc0]
    nlinarith
  linarith

/-! ## The accuracy clause -/

open Classical in
/-- Accuracy clause (M2) (`CompC.lean:115`; compress.md §4), frozen proof over the proved nodes. -/
theorem compressWith_acc (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) {kc : ℕ} (hkc : CutSqAt hd a CJ k₀ kc)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (t : ℕ) (m : MixRepT V d) (η : ℚ) (hη : 0 < η)
    (htc : TabConst a CJ k₀ 𝔗) (hm : m.Admissible) (hg : m.gauge ≤ 1) :
    (P.toTree hd).levelNormSq (m.eval P 𝔗 - (compressWith cit kc V P 𝔗 sE t m η).eval P 𝔗) t ≤
      (η : ℝ) ^ 2 := by
  set n := Fintype.card V with hn
  set c := c0 η with hcdef
  have hc1 : 1 ≤ c := one_le_c0 η
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  set τ := tauMix η m.len with hτdef
  have hτ : 0 < τ := by
    rw [hτdef, tauMix]
    have : (0 : ℚ) < c0 η := by exact_mod_cast c0_pos η
    positivity
  set f := mixQ m τ with hf
  obtain ⟨hA, hu, hv, hmix⟩ := mixQ_spec m hm hg τ hτ
  set X := bigX n t η with hX
  set cs := cutsQ cit kc P 𝔗 sE X f (t - 1) with hcsdef
  have hcs : CutsOK cs := cutsQ_ok cit kc P 𝔗 sE X f (t - 1)
  set T := P.toTree hd with hT
  set g1 : Fn d := m.eval P 𝔗 with hg1
  set g2 : Fn d := readFn P 𝔗 (ratVec f.u) (ratVec f.v) (fun κ => ratOp (f.A κ)) with hg2
  set g3 : Fn d := fun t' w => ⟪ratVec f.v, chainR P 𝔗 f cs t t' w⟫ with hg3
  set g4 : Fn d := (compressWith cit kc V P 𝔗 sE t m η).eval P 𝔗 with hg4
  have hX1 : (X : ℝ) = 4 * ((n : ℝ) + t + 2) * c := by
    rw [hX, bigX]; push_cast; ring
  have hX2 : (2 : ℝ) ≤ X := by
    rw [hX1]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    nlinarith
  have hXn : (n : ℝ) + 2 ≤ X := by
    rw [hX1]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    nlinarith
  have hX0 : (0 : ℝ) < X := by linarith
  have hXN : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by linarith)
  have e1 : Real.sqrt (T.levelNormSq (g1 - g2) t) ≤ 1 / (4 * (c : ℝ)) := by
    refine sqrt_levelNormSq_le T _ t (by positivity) ?_
    refine AH.levelNormSq_le_sq_of_abs_le T _ t fun w => ?_
    refine (hmix P 𝔗 t w).trans ?_
    have hτr : (τ : ℝ) = 1 / (8 * (c : ℝ) * ((m.len : ℝ) + 1)) := by
      rw [hτdef, tauMix]; push_cast; rfl
    rw [hτr]
    have hl : (0 : ℝ) ≤ m.len := Nat.cast_nonneg _
    rw [show 2 * (1 / (8 * (c : ℝ) * ((m.len : ℝ) + 1))) * (m.len : ℝ) =
      (m.len : ℝ) / (4 * c * ((m.len : ℝ) + 1)) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e2 : Real.sqrt (T.levelNormSq (g2 - g3) t) ≤ (t : ℝ) * (1 / (X : ℝ)) := by
    have hγ : ((gam kc X : ℚ) : ℝ) = 1 / (2 * (X : ℝ) ^ (6 * kc + 4)) := by
      rw [gam]; push_cast; rfl
    have hΓ : ∀ s < t, ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
        (if P.live p' then mass d s else 0) *
        ⟪I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u) s s p -
            PrR cs s (I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u)
              s s p),
          I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u) s s p' -
            PrR cs s (I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u)
              s s p')⟫ ^ 2 ≤ ((gam kc X : ℚ) : ℝ) ^ 4 := by
      intro s hs
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0
        have hz : ∀ p : Word d 0,
            I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u) 0 0 p -
              PrR cs 0 (I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs)
                (ratVec f.u) 0 0 p) = 0 := by
          intro p
          simp [PrR, projAtQ, ratOp_one]
        simp only [hz, inner_zero_left]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Finset.sum_const_zero]
        positivity
      · exact selCut_gamma hd hcit kc P 𝔗 sE htc f hA hu X hXN (t - 1) s h0 (by omega)
    have hreal := compress_real_gen hd hkc P 𝔗 htc f.A hA (ratVec f.u) (ratVec f.v) hu hv
      (PrR cs) (fun j x => (prR_contr hcs j x).1)
      (fun j x => (prR_contr hcs j x).2) t
      (1 / (2 * (X : ℝ) ^ 4)) ((gam kc X : ℚ) : ℝ) (1 / (X : ℝ)) (by positivity)
      (by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        linarith)
      (by rw [hγ]; positivity) (by positivity)
      (by rw [hγ]; exact I5.cut_arith hX2 hXn) hΓ
    refine sqrt_levelNormSq_le T _ t (by positivity) ?_
    have heq : g2 - g3 = fun t' w =>
        ⟪ratVec f.v, tableAgg P 𝔗 (ratVec f.u) (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) t' w⟫ -
          ⟪ratVec f.v, I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs) (ratVec f.u)
            t t' w⟫ := by
      funext t' w
      rfl
    rw [heq]
    exact hreal
  have e3 : Real.sqrt (T.levelNormSq (g3 - g4) t) ≤ 1 / (8 * (c : ℝ)) := by
    refine sqrt_levelNormSq_le T _ t (by positivity) ?_
    refine levelNormSq_le_of_live hd P _ t (by positivity) fun w hw => ?_
    simp only [Pi.sub_apply]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have h4 : g4 0 w = (rootVal f η : ℝ) := by
        rw [hg4, compressWith_zero, I5.eval_single_one]
        show ⟪ratVec (fun _ : Fin 1 => (1 : ℚ)), ratVec (fun _ : Fin 1 => rootVal f η)⟫ = _
        rw [inner_ratVec]
        simp
      have h3 : g3 0 w = ⟪ratVec f.v, ratVec f.u⟫ := by
        simp only [hg3, chainR, I5.echain, lt_irrefl, if_false]
      rw [h3, h4, abs_sub_comm]
      exact rootVal_close f hu hv η
    · have h4 : g4 t w = (outRep P sE f cs t η).eval P 𝔗 t w := by
        rw [hg4, compressWith_pos cit kc V P 𝔗 sE (by omega) m η, I5.eval_single_one]
      rw [h4, abs_sub_comm]
      exact blk_close hd P 𝔗 sE f hA hu hv cs hcs t h0 η hη w hw
  have hsum : g1 - g4 = (g1 - g2) + ((g2 - g3) + (g3 - g4)) := by abel
  have htot : Real.sqrt (T.levelNormSq (g1 - g4) t) ≤ (η : ℝ) := by
    rw [hsum]
    have hb := budget_arith n t c hc1
    have hXc : ((4 * (n + t + 2) * c : ℕ) : ℝ) = (X : ℝ) := by rw [hX1]; push_cast; ring
    rw [hXc] at hb
    have hηc : 1 / (c : ℝ) ≤ (η : ℝ) := by
      have := inv_c0_le hη
      have h' : ((1 / (c0 η : ℚ) : ℚ) : ℝ) ≤ (η : ℝ) := by exact_mod_cast this
      simpa using h'
    calc Real.sqrt (T.levelNormSq ((g1 - g2) + ((g2 - g3) + (g3 - g4))) t)
        ≤ Real.sqrt (T.levelNormSq (g1 - g2) t) +
            Real.sqrt (T.levelNormSq ((g2 - g3) + (g3 - g4)) t) := AH.levelNorm_add_le T _ _ t
      _ ≤ Real.sqrt (T.levelNormSq (g1 - g2) t) + (Real.sqrt (T.levelNormSq (g2 - g3) t) +
            Real.sqrt (T.levelNormSq (g3 - g4) t)) := by
          gcongr; exact AH.levelNorm_add_le T _ _ t
      _ ≤ 1 / (4 * (c : ℝ)) + ((t : ℝ) * (1 / (X : ℝ)) + 1 / (8 * (c : ℝ))) := by gcongr
      _ ≤ (η : ℝ) := by linarith
  have h0 : 0 ≤ T.levelNormSq (g1 - g4) t := AH.levelNormSq_nonneg' T _ t
  calc T.levelNormSq (g1 - g4) t = Real.sqrt (T.levelNormSq (g1 - g4) t) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ (η : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2

/-! ## The target -/

/-- TARGET `compressSpecTAtS_compressQS` (`CompC.lean:248`; COMPUTABLE-SIMPLIFIED.md §3 Step 7). -/
theorem compressSpecTAtS_compressQS (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ kc₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp → kc₀ ≤ kc →
        CompressSpecTAtS hd a CJ k₀ (compressQS ⟨kθ, kp, kc⟩) := by
  obtain ⟨kθ₀, hspec⟩ := CITN.citN_spec hd
  refine ⟨kθ₀, fun kθ hkθ a CJ k₀ ha hCJ => ?_⟩
  obtain ⟨kp₀, hkp⟩ := hspec kθ hkθ a (CJ + CJ) (k₀ + k₀) ha (by linarith)
  obtain ⟨C₁, hC₁⟩ := exists_cutSqAt hd a CJ k₀ ha hCJ
  refine ⟨kp₀, C₁, fun kp kc hkp' hkc => ?_⟩
  obtain ⟨Cc, hCc⟩ := hkp kp kc hkp'
  have hcit : CITAcc a (CJ + CJ) (k₀ + k₀) (CITN.citN (d := d) ⟨kθ, kp, kc⟩) :=
    fun V _ _ P 𝔗 sE h η hη ht => (hCc V P 𝔗 sE h η hη ht).1
  have hcut : CutSqAt hd a CJ k₀ kc := cutSqAt_mono hC₁ hkc
  obtain ⟨Cs, hCs⟩ := compressWith_size (d := d) kc
  refine ⟨Cs, fun V _ _ P 𝔗 sE t m η hη htc hm hg => ?_⟩
  obtain ⟨hadm, hgau⟩ := compressWith_adm (CITN.citN ⟨kθ, kp, kc⟩) kc V P 𝔗 sE t m η
  exact ⟨hadm, hgau, fun K Ns mm B hTB => hCs _ V P 𝔗 sE t m η hη K Ns mm B hTB,
    compressWith_acc hd hcit hcut V P 𝔗 sE t m η hη htc hm hg⟩

/-! ## Consumer forms -/

/-- Proof-only `CompressProcT` family (`CompC.lean:273`; COMPUTABLE-SIMPLIFIED.md §3 Step 7). -/
noncomputable def compressQ (p : Prec) : CompressProcT d :=
  fun V _ _ P 𝔗 => compressQS p V P 𝔗 (CITN.suppEnumOf 𝔗)

/-- `CompressFamAt` of SPEC-V3 (`CompC.lean:277`; SpecV3Defs.lean:234). -/
theorem compressFamAt_compressQ (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → CompressFamAt hd kθ (compressQ (d := d)) := by
  obtain ⟨kθ₀, h⟩ := compressSpecTAtS_compressQS (d := d) hd
  refine ⟨kθ₀, fun kθ hkθ a CJ k₀ ha hCJ => ?_⟩
  obtain ⟨kp₀, kc₀, h'⟩ := h kθ hkθ a CJ k₀ ha hCJ
  exact ⟨kp₀, kc₀, fun kp kc hkp hkc =>
    compressSpecTAt_of_S hd (fun V _ _ 𝔗 => CITN.suppEnumOf 𝔗) (h' kp kc hkp hkc)⟩

/-- `PrecFamSpecV3` (`CompC.lean:287`; SpecV3Defs.lean:243). -/
theorem precFamSpecV3_compressQ (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {contactF : Prec → ContactIntProcT d}
    (h : ∃ kθ₁ : ℕ, ∀ kθ : ℕ, kθ₁ ≤ kθ → ContactFamAt hd tab kθ contactF) :
    PrecFamSpecV3 hd tab compressQ contactF := by
  obtain ⟨kθ₀, hC⟩ := compressFamAt_compressQ (d := d) hd
  obtain ⟨kθ₁, hI⟩ := h
  exact ⟨max kθ₀ kθ₁, hI _ (le_max_right _ _), hC _ (le_max_left _ _)⟩

/-- Composition with the V3 Proposition (`CompC.lean:297`; SpecV3Prop.lean:462). -/
theorem proposition_accuracy_v3_compressQ (hd : 2 ≤ d) (hAH : ApproxHypT d hd) :
    ∃ (r : ℕ) (tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts),
      ∀ (linOracle : LinOracleProcT d) (contactF : Prec → ContactIntProcT d)
        (dampP : DampProcT d),
      (∃ kθ₁ : ℕ, ∀ kθ : ℕ, kθ₁ ≤ kθ → ContactFamAt hd tab kθ contactF) →
      LinOracleSpecCCP linOracle → DampSpecT dampP →
      ∃ p : Prec,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF dampP (compressQ p) linOracle (contactF p) G nbl hnbl hnodup hdeg
            order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨r, tab, tabsF, c, h⟩ := proposition_accuracy_v3_prec hd hAH
  exact ⟨r, tab, tabsF, c, fun lo contactF dampP hI hlo hD =>
    h compressQ lo contactF dampP (precFamSpecV3_compressQ hd tab hI) hlo hD⟩

/-! ## Non-vacuity (P16 rule 5) -/

/-- Non-vacuity: identity is not an S-compression (`CompC.lean:321`; SpecV3NonVac.lean:134). -/
theorem not_compressSpecTAtS_id (hd : 2 ≤ d) (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ CompressSpecTAtS hd a CJ k₀ (fun _ _ _ _ _ _ _ m _ => m) := fun h =>
  SpecV3.not_compressSpecTAt_id hd a hCJ k₀
    (compressSpecTAt_of_S hd (fun _ _ _ 𝔗 => CITN.suppEnumOf 𝔗) h)

/-- Non-vacuity: zero is not an S-compression (`CompC.lean:328`; SpecV3NonVac.lean:151). -/
theorem not_compressSpecTAtS_zero (hd : 2 ≤ d) (a : ℝ) {CJ : ℝ} (hCJ : 0 ≤ CJ) (k₀ : ℕ) :
    ¬ CompressSpecTAtS hd a CJ k₀ (fun _ _ _ _ _ _ _ _ _ => MixRepT.zero) := fun h =>
  SpecV3.not_compressSpecTAt_zero hd a hCJ k₀
    (compressSpecTAt_of_S hd (fun _ _ _ 𝔗 => CITN.suppEnumOf 𝔗) h)

end CritFPTAS.CompC
