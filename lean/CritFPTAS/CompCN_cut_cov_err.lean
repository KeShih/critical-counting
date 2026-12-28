import CritFPTAS.CompCSem
import CritFPTAS.CompCN_prR_contr

/-!
# COMP-C node `cut_cov_err` (proof)

Proves the frozen statement from `CompCNodes.lean` (source: compress.md §4.2 Steps 1–3).
The doubled-table identity reuses `I4.readFn_joint`, `I4.tableAgg_MU_le`,
`I4.norm_tensorOp_le`, `LOT.valT_intertwine`, `I5.readFn_intertwine`, `KLA.valQ_cast`, and
`CompC.N.prR_contr`.  Mathlib's `LinearIsometryEquiv.piLpCurry` and `piLpCongrLeft` flatten
`I4.TSp` to the `finProdFinEquiv`-indexed Euclidean space.  The final estimate applies CIT at
the normalized Hilbert–Schmidt error terminal, using terminal-linearity and Kronecker-basis
expansion.  Searches in `CritFPTAS`, `CriticalCounting`, and Mathlib found no existing flattened
self-covariance identity or `ratOp` multiplication lemma, so those small bridges are proved here.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CompC.N

open Finset Matrix
open scoped RealInnerProductSpace
open CritFPTAS.KLA CritFPTAS.KEnum

variable {d : ℕ}

/-! ## Step 3: closing the HS-norm bound from a pointwise bound on every entry -/

/-- If every squared entry error is at most `β`, the squared HS error is at most `r² * β`. -/
theorem hsSq_le_card_mul {r : ℕ} {X : Matrix (Fin r) (Fin r) ℚ} {Y : Matrix (Fin r) (Fin r) ℝ}
    {β : ℝ} (h : ∀ a b, (((X a b : ℚ) : ℝ) - Y a b) ^ 2 ≤ β) : hsSq X Y ≤ (r : ℝ) ^ 2 * β := by
  unfold hsSq
  calc ∑ a : Fin r, ∑ b : Fin r, (((X a b : ℚ) : ℝ) - Y a b) ^ 2
      ≤ ∑ _a : Fin r, ∑ _b : Fin r, β := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = (r : ℝ) ^ 2 * β := by
        simp [Finset.sum_const, Finset.card_univ, sq]
        ring

/-! ## Step 1–2: CIT accuracy at unit Kronecker data -/

/-- `kronV y z` has `‖·‖² = ‖y‖² · ‖z‖²` in the rational dot-product sense (so `‖y‖, ‖z‖ ≤ 1`
gives a unit Kronecker vector): compress.md §4.2 Step 1, "the Kronecker start `u ⊗ u` is unit
since `u` is unit". -/
theorem kronV_dotSelf {r : ℕ} (y z : Fin r → ℚ) :
    kronV y z ⬝ᵥ kronV y z = (y ⬝ᵥ y) * (z ⬝ᵥ z) := by
  have h : kronV y z ⬝ᵥ kronV y z =
      ∑ p : Fin r × Fin r, y p.1 * z p.2 * (y p.1 * z p.2) := by
    simp only [kronV, dotProduct]
    exact Equiv.sum_comp finProdFinEquiv.symm fun p : Fin r × Fin r =>
      y p.1 * z p.2 * (y p.1 * z p.2)
  rw [h, Fintype.sum_prod_type]
  have e : ∀ i j : Fin r, (y (i, j).1 * z (i, j).2 * (y (i, j).1 * z (i, j).2)) =
      (y i * y i) * (z j * z j) := fun i j => by dsimp only; ring
  simp only [e]
  unfold dotProduct
  rw [Finset.sum_mul_sum]

/-- `kronUnit a b` is a unit vector of the doubled key space. -/
theorem kronUnit_dotSelf {r : ℕ} (a b : Fin r) : kronUnit a b ⬝ᵥ kronUnit a b = 1 := by
  unfold kronUnit dotProduct
  rw [Finset.sum_eq_single (finProdFinEquiv (a, b))]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Flattening the tensor square -/

/-- The tensor square is isometric to the `finProdFinEquiv`-indexed Euclidean space (compress.md §4.2). -/
noncomputable def kronIso (r : ℕ) :
    I4.TSp (EuclideanSpace ℝ (Fin r)) r ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r * r)) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun _ : Fin r => fun _ : Fin r => ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      ((Equiv.sigmaEquivProd (Fin r) (Fin r)).trans finProdFinEquiv))

/-- Coordinates of `kronIso` use the same outer/inner convention as `kronQ` (CompCDefs.lean:204). -/
theorem kronIso_apply (r : ℕ) (y : I4.TSp (EuclideanSpace ℝ (Fin r)) r) (a b : Fin r) :
    kronIso r y (finProdFinEquiv (a, b)) = y a b := by
  have hdiv : (finProdFinEquiv (a, b)).divNat = a := by
    have h := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
    rwa [finProdFinEquiv_symm_apply] at h
  have hmod : (finProdFinEquiv (a, b)).modNat = b := by
    have h := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
    rwa [finProdFinEquiv_symm_apply] at h
  simp [kronIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', hdiv, hmod]
  rfl

/-- The flattening isometry as a continuous linear map (IntegT5Sub.lean:72). -/
noncomputable def kronFlatten (r : ℕ) :
    I4.TSp (EuclideanSpace ℝ (Fin r)) r →L[ℝ] EuclideanSpace ℝ (Fin (r * r)) :=
  (kronIso r).toContinuousLinearEquiv.toContinuousLinearMap

/-- The continuous flattening map has the same coordinates as `kronIso`. -/
theorem kronFlatten_apply (r : ℕ) (y : I4.TSp (EuclideanSpace ℝ (Fin r)) r) (a b : Fin r) :
    kronFlatten r y (finProdFinEquiv (a, b)) = y a b :=
  kronIso_apply r y a b

/-- Flattening transports `tensorOp` to `ratOp (kronQ …)` (IntegT4Base.lean:102). -/
theorem kronFlatten_tensorOp {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ)
    (y : I4.TSp (EuclideanSpace ℝ (Fin r)) r) :
    kronFlatten r (I4.tensorOp (ratOp A) B y) =
      ratOp (kronQ B A) (kronFlatten r y) := by
  ext x
  obtain ⟨⟨p, q⟩, rfl⟩ := (finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r)).surjective x
  rw [kronFlatten_apply, I4.tensorOp_apply, I4.ratOp_apply']
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, I4.ratOp_apply',
    kronQ, Equiv.symm_apply_apply, Rat.cast_mul, smul_eq_mul, Finset.mul_sum]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, kronFlatten_apply]
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  ring

/-- Matrix multiplication becomes composition under `ratOp` (AlgRep.lean:203). -/
theorem ratOp_mul_apply {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℚ)
    (x : EuclideanSpace ℝ (Fin r)) : ratOp (A * B) x = ratOp A (ratOp B x) := by
  ext p
  simp only [I4.ratOp_apply', Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Flattening an elementary tensor gives `ratVec (kronV …)` (IntegT4Base.lean:98). -/
theorem kronFlatten_tvec {r : ℕ} (x y : Fin r → ℚ) :
    kronFlatten r (I4.tvec (ratVec y) x) = ratVec (kronV x y) := by
  ext z
  obtain ⟨a, b, rfl⟩ := (finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r)).surjective z
  rw [kronFlatten_apply]
  change (x a.1 : ℝ) * (y a.2 : ℝ) = ((kronV x y (finProdFinEquiv a) : ℚ) : ℝ)
  unfold kronV
  rw [Equiv.symm_apply_apply]
  simp

/-- The projected key matrices are contractions (CompCDefs.lean:200). -/
theorem projMat_isContr {V : Type} [DecidableEq V] (f : RProd V d)
    (hA : ∀ κ, IsContrQ (f.A κ)) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (κ : TKey V d) :
    IsContrQ (projMat f cs κ) := by
  intro x
  rw [projMat, ratOp_mul_apply]
  exact (hA κ _).trans ((prR_contr hcs κ.1 x).1)

/-- On a live prefix, `projMat` acts by projecting before the original table step (CompCDefs.lean:200). -/
theorem tableStep_projMat {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) {t : ℕ}
    (w : Word d t) (hw : P.live w) (ℓ : Letter d) (x : EuclideanSpace ℝ (Fin f.r)) :
    tableStep P 𝔗 (toTM (fun κ => ratOp (projMat f cs κ)) 𝔗.k) w ℓ x =
      tableStep P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) w ℓ (PrR cs t x) := by
  unfold tableStep
  cases hr : P.run w with
  | none => simp [DirectedProblem.live, hr] at hw
  | some st =>
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
      map_smul, toTM, projMat, ratOp_mul_apply, PrR]

/-- Below the cut, the projected chain is the projected `projMat` aggregate on live words (CompCSem.lean:151). -/
theorem chainR_eq_tableAgg {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ) :
    ∀ (j : ℕ), j ≤ s → ∀ w : Word d j, P.live w →
      chainR P 𝔗 f cs s j w =
        (if j < s then PrR cs j else ContinuousLinearMap.id ℝ _)
          (tableAgg P 𝔗 (ratVec f.u) (toTM (fun κ => ratOp (projMat f cs κ)) 𝔗.k) j w) := by
  intro j
  induction j with
  | zero =>
      intro _ w _
      simp [chainR, I5.echain, tableAgg, PrR, projAtQ, ratOp_one]
  | succ j ih =>
      intro hj w hw
      have htail : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by
        rwa [show ext (Fin.tail w) (w 0) = w from Fin.cons_self_tail w])
      have ih' := ih (by omega) (Fin.tail w) htail
      have hjs : j < s := by omega
      have ih'' : I5.echain P 𝔗 (toTM (fun κ => ratOp (f.A κ)) 𝔗.k) (PrR cs)
          (ratVec f.u) s j (Fin.tail w) =
          PrR cs j (tableAgg P 𝔗 (ratVec f.u)
            (toTM (fun κ => ratOp (projMat f cs κ)) 𝔗.k) j (Fin.tail w)) := by
        change chainR P 𝔗 f cs s j (Fin.tail w) = _
        simpa only [if_pos hjs] using ih'
      simp only [chainR, I5.echain, tableAgg, ih'']
      rw [tableStep_projMat P 𝔗 f cs (Fin.tail w) htail]

/-- The known-side matrices for the covariance factorization (IntegT4KFac.lean:152). -/
abbrev covAR {V : Type} (f : RProd V d) (cs : List (CutQ f.r)) : I4.KMats V d f.r :=
  fun j p c ℓ L => projMat f cs (j, p, c, ℓ, L)

/-- The unknown-side operators for the covariance factorization (IntegT4KFac.lean:167). -/
noncomputable def covM {V : Type} (f : RProd V d) (cs : List (CutQ f.r)) :
    TKey V d → EuclideanSpace ℝ (Fin f.r) →L[ℝ] EuclideanSpace ℝ (Fin f.r) :=
  fun κ => ratOp (projMat f cs κ)

/-- Flattening intertwines `jops` with `dblMat` (CompCDefs.lean:224). -/
theorem kronFlatten_jops {V : Type} [DecidableEq V] (𝔗 : PublicTable V d)
    (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ) (κ : TKey V d)
    (y : I4.TSp (EuclideanSpace ℝ (Fin f.r)) f.r) :
    kronFlatten f.r (I4.jops 𝔗.k s (covAR f cs) (covM f cs) κ y) =
      ratOp (dblMat f cs 𝔗.k s κ) (kronFlatten f.r y) := by
  by_cases h : κ.1 < s
  · simpa only [I4.jops, dblMat, covAR, covM, keyTake, keyDrop, h, if_true] using
      (kronFlatten_tensorOp (r := f.r) (projMat f cs (keyTake 𝔗.k κ))
        (projMat f cs (keyDrop 𝔗.k κ)) y)
  · simpa only [I4.jops, dblMat, covAR, covM, keyTake, keyDrop, h, if_false, ratOp_one] using
      (kronFlatten_tensorOp (r := f.r) (1 : Matrix (Fin f.r) (Fin f.r) ℚ)
        (projMat f cs (keyDrop 𝔗.k κ)) y)

/-- Objective values are invariant under flattening the doubled data (LinOracleTBasic.lean:59). -/
theorem valT_dbl_intertwine {V : Type} [DecidableEq V] (o : ObjRepT V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (s t : ℕ)
    (v : EuclideanSpace ℝ (Fin (f.r * f.r))) :
    o.valT t (I4.jops 𝔗.k s (covAR f cs) (covM f cs)) (I4.tvec (ratVec f.u) f.u)
        ((kronIso f.r).symm v) =
      o.valT t (fun κ => ratOp (dblMat f cs 𝔗.k s κ)) (ratVec (kronV f.u f.u)) v := by
  refine LOT.valT_intertwine o t (kronFlatten f.r) ?_ ?_ ?_
  · intro κ
    ext y : 1
    exact kronFlatten_jops 𝔗 f cs s κ y
  · exact kronFlatten_tvec f.u f.u
  · intro y
    have hi := (kronIso f.r).inner_map_map ((kronIso f.r).symm v) y
    simpa [kronFlatten] using hi.symm

/-- Table readings are invariant under flattening the doubled data (IntegT5Sub.lean:82). -/
theorem readFn_dbl_intertwine {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin (f.r * f.r))) :
    readFn P (𝔗.append 𝔗) (I4.tvec (ratVec f.u) f.u) ((kronIso f.r).symm v)
        (I4.jops 𝔗.k s (covAR f cs) (covM f cs)) =
      readFn P (𝔗.append 𝔗) (ratVec (kronV f.u f.u)) v
        (fun κ => ratOp (dblMat f cs 𝔗.k s κ)) := by
  refine I5.readFn_intertwine P (𝔗.append 𝔗) (kronFlatten f.r) ?_ ?_ ?_
  · intro κ
    ext y : 1
    exact kronFlatten_jops 𝔗 f cs s κ y
  · exact kronFlatten_tvec f.u f.u
  · intro y
    have hi := (kronIso f.r).inner_map_map ((kronIso f.r).symm v) y
    simpa [kronFlatten] using hi.symm

/-- Live integrals are invariant under flattening the doubled terminal (IntegT4Base.lean:34). -/
theorem liveInt_dbl_intertwine {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin (f.r * f.r))) :
    I4.liveInt P (𝔗.append 𝔗) s (I4.tvec (ratVec f.u) f.u) ((kronIso f.r).symm v)
        (I4.jops 𝔗.k s (covAR f cs) (covM f cs)) =
      I4.liveInt P (𝔗.append 𝔗) s (ratVec (kronV f.u f.u)) v
        (fun κ => ratOp (dblMat f cs 𝔗.k s κ)) := by
  unfold I4.liveInt
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [congrFun (congrFun (readFn_dbl_intertwine P 𝔗 f cs s v) s) w]

/-- `KLA.unitQ` is the standard Euclidean basis vector (KLADefs.lean:109). -/
theorem ratVec_unitQ {r : ℕ} (a : Fin r) :
    ratVec (KLA.unitQ r a) = EuclideanSpace.basisFun (Fin r) ℝ a := by
  rw [EuclideanSpace.basisFun_apply]
  ext b
  simp [ratVec, KLA.unitQ, EuclideanSpace.single, Pi.single, Fin.val_inj, eq_comm]
  split_ifs <;> simp_all

/-- `kronUnit` is the Kronecker product of two standard basis vectors (CompCDefs.lean:229). -/
theorem kronUnit_eq_kronV {r : ℕ} (a b : Fin r) :
    kronUnit a b = kronV (KLA.unitQ r a) (KLA.unitQ r b) := by
  funext x
  obtain ⟨⟨p, q⟩, rfl⟩ := (finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r)).surjective x
  by_cases h : (p, q) = (a, b)
  · have hp : p = a := congrArg Prod.fst h
    have hq : q = b := congrArg Prod.snd h
    subst p
    subst q
    simp [kronUnit, kronV, KLA.unitQ]
  · have h' : finProdFinEquiv (p, q) ≠ finProdFinEquiv (a, b) := by
      intro he
      exact h (finProdFinEquiv.injective he)
    have hpq : p ≠ a ∨ q ≠ b := by
      by_contra hn
      push_neg at hn
      exact h (Prod.ext hn.1 hn.2)
    rw [kronUnit, if_neg h']
    simp only [kronV, Equiv.symm_apply_apply]
    rcases hpq with hp | hq
    · have hp' : (p : ℕ) ≠ (a : ℕ) := by
        intro he
        exact hp (Fin.ext he)
      simp [KLA.unitQ, hp']
    · have hq' : (q : ℕ) ≠ (b : ℕ) := by
        intro he
        exact hq (Fin.ext he)
      simp [KLA.unitQ, hq']

/-- The inverse flattening of `kronUnit` is an elementary tensor (CompCDefs.lean:229). -/
theorem kronIso_symm_kronUnit {r : ℕ} (a b : Fin r) :
    (kronIso r).symm (ratVec (kronUnit a b)) =
      I4.tvec (ratVec (KLA.unitQ r b)) (KLA.unitQ r a) := by
  apply (kronIso r).injective
  rw [(kronIso r).apply_symm_apply]
  symm
  change kronFlatten r (I4.tvec (ratVec (KLA.unitQ r b)) (KLA.unitQ r a)) = _
  rw [kronFlatten_tvec, kronUnit_eq_kronV]

/-- A Kronecker-basis reading factors into the two prefix aggregates (IntegT4KFac.lean:245). -/
theorem readFn_joint_entry {V : Type} [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (cs : List (CutQ f.r)) (s : ℕ)
    (a b : Fin f.r) (w : Word d s) :
    readFn P (𝔗.append 𝔗) (ratVec (kronV f.u f.u)) (ratVec (kronUnit a b))
        (fun κ => ratOp (dblMat f cs 𝔗.k s κ)) s w =
      ⟪ratVec (KLA.unitQ f.r b),
          tableAgg P 𝔗 (ratVec f.u) (toTM (covM f cs) 𝔗.k) s w⟫ *
        ⟪ratVec (KLA.unitQ f.r a),
          tableAgg P 𝔗 (ratVec f.u) (toTM (covM f cs) 𝔗.k) s w⟫ := by
  rw [← readFn_dbl_intertwine P 𝔗 f cs s (ratVec (kronUnit a b)),
    kronIso_symm_kronUnit]
  rw [I4.readFn_joint P 𝔗 𝔗 s (covAR f cs) f.u (KLA.unitQ f.r a) (covM f cs)
    (ratVec f.u) (ratVec (KLA.unitQ f.r b)) s w]
  have hK : I4.kMatsE (covAR f cs) = toTM (covM f cs) 𝔗.k := by
    funext j p c ℓ o
    rfl
  rw [hK, I4.tableAgg_MU_le P 𝔗 (covM f cs) s (ratVec f.u) s le_rfl w]

/-! ## Covariance transport -/

/-- COV-EVAL's doubled-table entry is the live prefix covariance entry (compress.md §4.2 Step 2). -/
theorem joint_agg_eq_cov {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (𝔗 : PublicTable V d) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ) (a b : Fin f.r) :
    I4.liveInt P (𝔗.append 𝔗) s (ratVec (kronV f.u f.u)) (ratVec (kronUnit a b))
        (fun κ => ratOp (dblMat f cs 𝔗.k s κ)) = (covR P 𝔗 f cs s) a b := by
  unfold I4.liveInt covR I5.liveμ
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · simp only [if_pos hw]
    rw [readFn_joint_entry P 𝔗 f cs s a b w]
    have hc := chainR_eq_tableAgg P 𝔗 f cs hcs s s le_rfl w hw
    simp only [lt_self_iff_false, if_false, ContinuousLinearMap.id_apply] at hc
    have hc' : chainR P 𝔗 f cs s s w =
        tableAgg P 𝔗 (ratVec f.u) (toTM (covM f cs) 𝔗.k) s w := hc
    rw [← hc']
    simp only [ratVec_unitQ, EuclideanSpace.basisFun_inner]
    ring
  · simp [hw]

/-- A unit `ratVec` has rational sum of squares at most one (AlgTRep.lean:421). -/
theorem sum_sq_le_one_of_norm_ratVec {r : ℕ} {x : Fin r → ℚ} (h : ‖ratVec x‖ ≤ 1) :
    ∑ i, x i ^ 2 ≤ 1 := by
  have h2 : ‖ratVec x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h2
  have hc : ((∑ i, x i ^ 2 : ℚ) : ℝ) ≤ 1 := by
    simpa [ratVec, Real.norm_eq_abs, sq_abs] using h2
  exact_mod_cast hc

/-- The doubled tensor data satisfy CIT's unit-data premise (IntegT4Tensor.lean:96). -/
theorem joint_unitData {V : Type} [DecidableEq V] (𝔗 : PublicTable V d)
    (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ)) (hu : ‖ratVec f.u‖ ≤ 1)
    (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ)
    (v : I4.TSp (EuclideanSpace ℝ (Fin f.r)) f.r) (hv : ‖v‖ ≤ 1) :
    UnitData (I4.tvec (ratVec f.u) f.u) v (I4.jops 𝔗.k s (covAR f cs) (covM f cs)) := by
  refine ⟨I4.norm_tvec_le hu (sum_sq_le_one_of_norm_ratVec hu), hv, fun κ => ?_⟩
  unfold I4.jops
  refine I4.norm_tensorOp_le ?_ (projMat_isContr f hA cs hcs _)
  split_ifs
  · exact (projMat_isContr f hA cs hcs _).norm_le
  · exact ContinuousLinearMap.norm_id_le

/-- A linear functional is determined by its values on the Kronecker basis (CompCDefs.lean:229). -/
theorem linear_apply_kron {r : ℕ} (L : EuclideanSpace ℝ (Fin (r * r)) →ₗ[ℝ] ℝ)
    (C : Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ a b, L (ratVec (kronUnit a b)) = C a b)
    (Y : EuclideanSpace ℝ (Fin (r * r))) :
    L Y = ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) * C a b := by
  have hY : Y = ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) • ratVec (kronUnit a b) := by
    ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin r × Fin r ≃ Fin (r * r)).surjective x
    simp [ratVec, kronUnit, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, Equiv.apply_eq_iff_eq]
    simp only [apply_ite, Rat.cast_one, Rat.cast_zero]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        simp [hb', eq_comm]
        intro he
        exact (hb' he.symm).elim
      · simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [ha', eq_comm]
      intro he
      exact (ha' he.symm).elim
    · simp
  calc
    L Y = L (∑ a, ∑ b, Y (finProdFinEquiv (a, b)) • ratVec (kronUnit a b)) := congrArg L hY
    _ = ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) * C a b := by
      simp only [map_sum, map_smul, h, smul_eq_mul]

/-! ## The node -/

/-- **Node `cut_cov_err`** (verbatim frozen statement; compress.md §4.2 Steps 1–3).  After
`joint_agg_eq_cov`, linearity in the terminal identifies `valT` at every real terminal with the HS
pairing against `covQ`; applying `hcit` to the normalized difference gives the HS error bound. -/
theorem cut_cov_err (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (htc : TabConst a CJ k₀ 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ) (ηc : ℚ)
    (hηc : 0 < ηc) :
    hsSq (covQ cit P 𝔗 sE f cs s ηc) (covR P 𝔗 f cs s) ≤ (ηc : ℝ) ^ 2 := by
  classical
  let o := cit V P (𝔗.append 𝔗) (suppAppend sE sE) s ηc
  let M₂ := I4.jops 𝔗.k s (covAR f cs) (covM f cs)
  let u₂ := I4.tvec (ratVec f.u) f.u
  let C : Matrix (Fin f.r) (Fin f.r) ℝ := fun a b => (covQ cit P 𝔗 sE f cs s ηc a b : ℝ)
  let R : Matrix (Fin f.r) (Fin f.r) ℝ := covR P 𝔗 f cs s
  let D : EuclideanSpace ℝ (Fin (f.r * f.r)) := WithLp.toLp 2 (fun x =>
    C (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2 -
      R (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2)
  have hvalEntry : ∀ a b, o.valT s M₂ u₂ ((kronIso f.r).symm (ratVec (kronUnit a b))) = C a b := by
    intro a b
    dsimp only [M₂, u₂]
    rw [valT_dbl_intertwine]
    simpa only [C, covQ, o] using
      (KLA.valQ_cast o s (fun κ => dblMat f cs 𝔗.k s κ) (kronV f.u f.u) (kronUnit a b)).symm
  have hliveEntry : ∀ a b, I4.liveInt P (𝔗.append 𝔗) s u₂
      ((kronIso f.r).symm (ratVec (kronUnit a b))) M₂ = R a b := by
    intro a b
    dsimp only [M₂, u₂, R]
    rw [liveInt_dbl_intertwine]
    exact joint_agg_eq_cov P 𝔗 f hA hu cs hcs s a b
  let valLin : EuclideanSpace ℝ (Fin (f.r * f.r)) →ₗ[ℝ] ℝ :=
    { toFun := fun Y => o.valT s M₂ u₂ ((kronIso f.r).symm Y)
      map_add' := by
        intro X Y
        simp only [map_add, ObjRepT.valT, mpObjective, inner_add_left]
      map_smul' := by
        intro c X
        simp only [map_smul, ObjRepT.valT, mpObjective, inner_smul_left, RingHom.id_apply,
          star_trivial, conj_trivial, smul_eq_mul] }
  let liveLin : EuclideanSpace ℝ (Fin (f.r * f.r)) →ₗ[ℝ] ℝ :=
    { toFun := fun Y => I4.liveInt P (𝔗.append 𝔗) s u₂ ((kronIso f.r).symm Y) M₂
      map_add' := by
        intro X Y
        simp [I4.liveInt, readFn, inner_add_left, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c X
        simp [I4.liveInt, readFn, inner_smul_left, Finset.mul_sum, mul_assoc]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring }
  have hval (Y : EuclideanSpace ℝ (Fin (f.r * f.r))) :
      o.valT s M₂ u₂ ((kronIso f.r).symm Y) =
        ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) * C a b := by
    change valLin Y = _
    exact linear_apply_kron valLin C hvalEntry Y
  have hlive (Y : EuclideanSpace ℝ (Fin (f.r * f.r))) :
      I4.liveInt P (𝔗.append 𝔗) s u₂ ((kronIso f.r).symm Y) M₂ =
        ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) * R a b := by
    change liveLin Y = _
    exact linear_apply_kron liveLin R hliveEntry Y
  have hD : ‖D‖ ^ 2 = hsSq (covQ cit P 𝔗 sE f cs s ηc) (covR P 𝔗 f cs s) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold hsSq
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [D, C, R, PiLp.toLp_apply, Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]
  by_cases hD0 : D = 0
  · have hz : hsSq (covQ cit P 𝔗 sE f cs s ηc) (covR P 𝔗 f cs s) = 0 := by
      rw [← hD, hD0]
      simp
    rw [hz]
    positivity
  · have hnpos : 0 < ‖D‖ := norm_pos_iff.mpr hD0
    let Y : EuclideanSpace ℝ (Fin (f.r * f.r)) := ‖D‖⁻¹ • D
    have hYnorm : ‖Y‖ ≤ 1 := by
      simp [Y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg D), hnpos.ne']
    have hYnorm' : ‖(kronIso f.r).symm Y‖ ≤ 1 := by
      rw [(kronIso f.r).symm.norm_map]
      exact hYnorm
    have hc : |o.valT s M₂ u₂ ((kronIso f.r).symm Y) -
        I4.liveInt P (𝔗.append 𝔗) s u₂ ((kronIso f.r).symm Y) M₂| ≤ (ηc : ℝ) := by
      exact hcit V P (𝔗.append 𝔗) (suppAppend sE sE) s ηc hηc (I5.tabConst_double htc)
        (I4.TSp (EuclideanSpace ℝ (Fin f.r)) f.r) u₂ ((kronIso f.r).symm Y) M₂
        (joint_unitData 𝔗 f hA hu cs hcs s ((kronIso f.r).symm Y) hYnorm')
    have hdiff0 : o.valT s M₂ u₂ ((kronIso f.r).symm Y) -
        I4.liveInt P (𝔗.append 𝔗) s u₂ ((kronIso f.r).symm Y) M₂ =
        ∑ a, ∑ b, Y (finProdFinEquiv (a, b)) * (C a b - R a b) := by
      rw [hval, hlive, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hdiff : o.valT s M₂ u₂ ((kronIso f.r).symm Y) -
        I4.liveInt P (𝔗.append 𝔗) s u₂ ((kronIso f.r).symm Y) M₂ = ‖D‖ := by
      rw [hdiff0]
      have hcoords : ∀ a b, Y (finProdFinEquiv (a, b)) = ‖D‖⁻¹ * (C a b - R a b) := by
        intro a b
        have hdiv : (finProdFinEquiv (a, b)).divNat = a := by
          have h := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
          rwa [finProdFinEquiv_symm_apply] at h
        have hmod : (finProdFinEquiv (a, b)).modNat = b := by
          have h := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))
          rwa [finProdFinEquiv_symm_apply] at h
        simp only [Y, D, PiLp.smul_apply, smul_eq_mul, hdiv, hmod, Equiv.symm_apply_apply]
      simp_rw [hcoords]
      calc
        (∑ a, ∑ b, ‖D‖⁻¹ * (C a b - R a b) * (C a b - R a b)) =
            ‖D‖⁻¹ * ∑ a, ∑ b, (C a b - R a b) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
        _ = ‖D‖⁻¹ * ‖D‖ ^ 2 := by rw [hD]; rfl
        _ = ‖D‖ := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hnpos.ne', one_mul]
    rw [hdiff, abs_of_nonneg (norm_nonneg D)] at hc
    rw [← hD]
    exact pow_le_pow_left₀ (norm_nonneg _) hc 2

/-- Alias of `cut_cov_err`, same verbatim frozen type, for the node-naming convention
(`<name>_proof`). -/
theorem cut_cov_err_proof (hd : 2 ≤ d) {a CJ : ℝ} {k₀ : ℕ} {cit : CITN.CITProc d}
    (hcit : CITAcc a (CJ + CJ) (k₀ + k₀) cit) {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗)
    (htc : TabConst a CJ k₀ 𝔗) (f : RProd V d) (hA : ∀ κ, IsContrQ (f.A κ))
    (hu : ‖ratVec f.u‖ ≤ 1) (cs : List (CutQ f.r)) (hcs : CutsOK cs) (s : ℕ) (ηc : ℚ)
    (hηc : 0 < ηc) :
    hsSq (covQ cit P 𝔗 sE f cs s ηc) (covR P 𝔗 f cs s) ≤ (ηc : ℝ) ^ 2 :=
  cut_cov_err hd hcit P 𝔗 sE htc f hA hu cs hcs s ηc hηc

end CritFPTAS.CompC.N
