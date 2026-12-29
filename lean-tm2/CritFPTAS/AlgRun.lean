import CritFPTAS.AlgSpec
import CritFPTAS.AlgLearner

/-!
# Milestone A, layer 3b: the representation-level learner run and the oracle bridges

The computational object of Milestone A is a **fixed definition built from the three procedures**,
acting on finite rational data only:

* `linPair contactInt linOracle V P x η` — integrate the (A5) objective at the represented state
  `x` (`contactInt`), then maximize both negated components over the unit radius-`ρ` ball
  (`linOracle`);
* `compressPair compress V P m η` — compress both components;
* `repStep … R γ ηL ηC p = compressPair (mixPair γ p (linPair (scalePair R p) ηL)) ηC` — one
  Frank–Wolfe step on the unit-ball representation `p` of the learner state `R • eval p`;
* `repIter … j` — `j` steps from the empty pair.

There is no classical choice of representation and no fallback branch: every step runs the
procedures (this replaces the function-level wrappers `linW`/`compW` of the previous version, whose
classical branches were the ones reached under irrational parameters).  All parameters `R, γ, ηL,
ηC` are rational.

## The bridges (proved)

* `linStep_of_specs`: `LinOracleSpec ∧ ContactIntSpec ⇒` at every admissible represented state
  `x = R • eval p`, the output `R • eval y` is a `δ/8`-near minimizer of (A5) over the radius-`ρ`
  ball `feasKAt P ρ R` (`LinStep`), for `ηL ≤ δ/(48R)`.  Uses `abs_sub_le_of_inGaugeAt` (an error
  uniform over radius-`ρ` readings extends to the radius-`ρ` gauge ball with factor `N`), the
  componentwise split of (A5) and gauge scaling.
* `compStep_of_spec`: `CompressSpec ⇒` for every good pair `m`, `R • eval (compressPair m ηC)` lies
  in `feasKAt P ρ R` within `ξ` of `R • eval m` (`CompStep`), for `ηC ≤ ξ/(2R)`.
* `repIter_good`: every iterate is a good pair (uses the gauge/admissibility clauses).
* **`repRun_near_minimizer`**: with `γ = fwGamma δ K B` (as a real number) and the §4.2 bounds, the
  `k`-th iterate of the representation-level run has fitting loss within `δ` of every point of the
  radius-`ρ` ball (from `traj_near_minimizer`).
* **`repRun_sizes`**: one constant `C` (before every input) bounding the size of **every**
  representation built during the run — iterates, contact objectives, oracle outputs — by explicit
  expressions in `n`, `⌈1/ηC⌉`, `⌈1/ηL⌉` and `sizeQ R`, **independent of the step index** (the
  compression bound makes the iterates' size independent of the history).  This is where the size
  clauses of the three specs are consumed.
-/

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos)

/-! ## Live norms of scaled states -/

namespace DeletionTree

variable {d N : ℕ} (T : DeletionTree d N)

theorem levelNormSq_smul (c : ℝ) (f : Fn d) (t : ℕ) :
    T.levelNormSq (c • f) t = c ^ 2 * T.levelNormSq f t := by
  classical
  unfold levelNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp

theorem liveNormSq_smul (c : ℝ) (x : LState d) :
    T.liveNormSq (c • x) = c ^ 2 * T.liveNormSq x := by
  unfold liveNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Prod.smul_fst, Prod.smul_snd, T.levelNormSq_smul, T.levelNormSq_smul]
  ring

theorem liveNormSq_eq_split (x : LState d) :
    T.liveNormSq x = ∑ t ∈ Finset.range N, T.levelNormSq x.1 t +
      ∑ t ∈ Finset.range N, T.levelNormSq x.2 t := by
  unfold liveNormSq
  rw [Finset.sum_add_distrib]

end DeletionTree

/-! ## Linear functionals: from radius-`ρ` readings to radius-`ρ` gauge balls -/

section Lin

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- An approximation error uniform over radius-`ρ` contact readings extends to radius-`ρ`
gauge-`N` functions, with factor `N` (both functionals linear). -/
theorem abs_sub_le_of_inGaugeAt {P : DirectedProblem V d} {ρ : ℕ} (Φ Ψ : Fn d →ₗ[ℝ] ℝ) {η N : ℝ}
    (hη : 0 ≤ η) (h : ∀ g, IsContactReadingAt P ρ g → |Φ g - Ψ g| ≤ η) {f : Fn d}
    (hf : InGaugeAt P ρ N f) : |Φ f - Ψ f| ≤ N * η := by
  obtain ⟨ι, _, c, g, hc, hg, hfe⟩ := hf
  have hf' : f = ∑ i, c i • g i := by
    funext t w
    rw [hfe t w]
    simp [Finset.sum_apply]
  rw [hf', map_sum, map_sum, ← Finset.sum_sub_distrib]
  calc |∑ i, (Φ (c i • g i) - Ψ (c i • g i))| ≤ ∑ i, |Φ (c i • g i) - Ψ (c i • g i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |c i| * |Φ (g i) - Ψ (g i)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul]
    _ ≤ ∑ i, |c i| * η :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hg i)) (abs_nonneg _)
    _ = (∑ i, |c i|) * η := by rw [Finset.sum_mul]
    _ ≤ N * η := mul_le_mul_of_nonneg_right hc hη

/-- The first (negated) (A5) component as a linear functional. -/
noncomputable def a5FstL (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d) :
    Fn d →ₗ[ℝ] ℝ :=
  (-2 : ℝ) • ((innerₛₗ ℝ ((P.toTree hd).resLin b (pinRoot x))) ∘ₗ ((P.toTree hd).resLin b) ∘ₗ
    freeLin ∘ₗ LinearMap.inl ℝ (Fn d) (Fn d))

/-- The second (negated) (A5) component as a linear functional. -/
noncomputable def a5SndL (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d) :
    Fn d →ₗ[ℝ] ℝ :=
  (-2 : ℝ) • ((innerₛₗ ℝ ((P.toTree hd).resLin b (pinRoot x))) ∘ₗ ((P.toTree hd).resLin b) ∘ₗ
    freeLin ∘ₗ LinearMap.inr ℝ (Fn d) (Fn d))

theorem a5FstL_apply (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d)
    (g : Fn d) : a5FstL hd P b x g = a5Fst hd P b x g := by
  simp only [a5FstL, a5Fst, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.inl_apply, smul_eq_mul]
  rw [← (P.toTree hd).inner_resLin, innerₛₗ_apply_apply]
  ring

theorem a5SndL_apply (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d) (x : LState d)
    (g : Fn d) : a5SndL hd P b x g = a5Snd hd P b x g := by
  simp only [a5SndL, a5Snd, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.inr_apply, smul_eq_mul]
  rw [← (P.toTree hd).inner_resLin, innerₛₗ_apply_apply]
  ring

/-- The (A5) objective splits into the two negated components. -/
theorem two_lossInner_split (hd : 2 ≤ d) (P : DirectedProblem V d) (b : Factor d)
    (x y : LState d) :
    2 * (P.toTree hd).lossInner b (pinRoot x) (freeLin y) =
      -(a5Fst hd P b x y.1 + a5Snd hd P b x y.2) := by
  set T := P.toTree hd
  have hy : y = (y.1, 0) + (0, y.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  unfold a5Fst a5Snd
  conv_lhs => rw [hy]
  rw [map_add, ← T.inner_resLin, map_add, inner_add_right, T.inner_resLin, T.inner_resLin]
  ring

end Lin

/-! ## The representation-level run -/

section Run

variable {d ρ k ρo : ℕ}

/-- The linear-oracle step on a represented state `x`: integrate (A5) at `x`, maximize both negated
components over the unit radius-`ρ` ball. -/
def linPair (contactInt : ContactIntProc d ρ k ρo) (linOracle : LinOracleProc d ρ k ρo)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (x : RepPair d ρ k) (η : ℚ) :
    RepPair d ρ k :=
  (linOracle V P (contactInt V P x η).1 η, linOracle V P (contactInt V P x η).2 η)

/-- Compression of both components. -/
def compressPair (compress : CompressProc d ρ k) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (m : RepPair d ρ k) (η : ℚ) : RepPair d ρ k :=
  (compress V P m.1 η, compress V P m.2 η)

/-- **One step of the representation-level learner.**  `p` represents the unit-ball state; the
learner state is `R • eval p`, represented by `scalePair R p`. -/
def repStep (compress : CompressProc d ρ k) (linOracle : LinOracleProc d ρ k ρo)
    (contactInt : ContactIntProc d ρ k ρo) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (R γ ηL ηC : ℚ) (p : RepPair d ρ k) : RepPair d ρ k :=
  compressPair compress V P (mixPair γ p (linPair contactInt linOracle V P (scalePair R p) ηL)) ηC

/-- **The representation-level iterates** from the empty pair. -/
def repIter (compress : CompressProc d ρ k) (linOracle : LinOracleProc d ρ k ρo)
    (contactInt : ContactIntProc d ρ k ρo) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (R γ ηL ηC : ℚ) : ℕ → RepPair d ρ k
  | 0 => (MixRep.zero, MixRep.zero)
  | j + 1 => repStep compress linOracle contactInt V P R γ ηL ηC
      (repIter compress linOracle contactInt V P R γ ηL ηC j)

/-- **Bridge 1 (linear oracle).**  `LinOracleSpec ∧ ContactIntSpec ⇒` at the represented state
`x = R • eval p` (any admissible `p`), the oracle output is a good pair and `R • eval y` is a
`δ/8`-near minimizer of (A5) over the radius-`ρ` ball `feasKAt P ρ R`, for `ηL ≤ δ/(48R)`. -/
theorem linStep_of_specs (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {linOracle : LinOracleProc d ρ k ρo} {contactInt : ContactIntProc d ρ k ρo}
    (hL : LinOracleSpec linOracle) (hI : ContactIntSpec hd tab contactInt) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {R ηL : ℚ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (hη : 0 < ηL) (hηle : (ηL : ℝ) ≤ δ / (48 * R)) (p : RepPair d ρ k) (hp1 : p.1.Admissible)
    (hp2 : p.2.Admissible) :
    GoodPair (linPair contactInt linOracle V P (scalePair R p) ηL) ∧
      LinStep P hd (P.tableFactor tab) (feasKAt P ρ R) δ ((R : ℝ) • evalPair P p)
        ((R : ℝ) • evalPair P (linPair contactInt linOracle V P (scalePair R p) ηL)) := by
  obtain ⟨CL, hL⟩ := hL
  obtain ⟨CI, hI⟩ := hI
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set b := P.tableFactor tab
  set x : LState d := (R : ℝ) • evalPair P p with hxdef
  set q := scalePair R p
  have hq : evalPair P q = x := evalPair_scale P R p
  have hη0 : (0 : ℝ) ≤ ηL := by exact_mod_cast hη.le
  set o := contactInt V P q ηL
  obtain ⟨hI1, -⟩ := hI V P q ηL hη (MixRep.admissible_scale _ hp1) (MixRep.admissible_scale _ hp2)
  rw [hq] at hI1
  obtain ⟨a1, g1, opt1, -⟩ := hL V P o.1 ηL hη
  obtain ⟨a2, g2, opt2, -⟩ := hL V P o.2 ηL hη
  set y1 := linOracle V P o.1 ηL
  set y2 := linOracle V P o.2 ηL
  have hgood : GoodPair (linPair contactInt linOracle V P q ηL) := ⟨a1, a2, g1, g2⟩
  refine ⟨hgood, smul_mem_feasKAt hRr (hgood.mem_feasKAt P), fun z hz => ?_⟩
  have hY1 : InGaugeAt P ρ 1 (y1.eval P) := y1.inGaugeAt_eval P a1 (by exact_mod_cast g1)
  have hY2 : InGaugeAt P ρ 1 (y2.eval P) := y2.inGaugeAt_eval P a2 (by exact_mod_cast g2)
  -- error bounds over the unit radius-`ρ` ball
  have herr1 : ∀ g, InGaugeAt P ρ 1 g → |o.1.val P g - a5Fst hd P b x g| ≤ ηL := by
    intro g hg
    have := abs_sub_le_of_inGaugeAt (o.1.valL P) (a5FstL hd P b x) hη0
      (fun g' hg' => by rw [ObjRep.valL_apply, a5FstL_apply]; exact (hI1 g' hg').1) hg
    rwa [ObjRep.valL_apply, a5FstL_apply, one_mul] at this
  have herr2 : ∀ g, InGaugeAt P ρ 1 g → |o.2.val P g - a5Snd hd P b x g| ≤ ηL := by
    intro g hg
    have := abs_sub_le_of_inGaugeAt (o.2.valL P) (a5SndL hd P b x) hη0
      (fun g' hg' => by rw [ObjRep.valL_apply, a5SndL_apply]; exact (hI1 g' hg').2) hg
    rwa [ObjRep.valL_apply, a5SndL_apply, one_mul] at this
  -- the competitor, rescaled to the unit ball
  have hz1 : InGaugeAt P ρ 1 ((R : ℝ)⁻¹ • z.1) := (inGaugeAt_iff_inv_smul hRr).1 hz.1
  have hz2 : InGaugeAt P ρ 1 ((R : ℝ)⁻¹ • z.2) := (inGaugeAt_iff_inv_smul hRr).1 hz.2
  have c1 : a5Fst hd P b x ((R : ℝ)⁻¹ • z.1) ≤ a5Fst hd P b x (y1.eval P) + 3 * ηL := by
    have e1 := abs_le.1 (herr1 _ hz1)
    have e2 := abs_le.1 (herr1 _ hY1)
    have e3 := ObjRep.val_le_optAt P o.1 hz1
    have e4 : o.1.optAt P ρ - ηL ≤ o.1.val P (y1.eval P) := opt1
    linarith [e1.1, e1.2, e2.1, e2.2]
  have c2 : a5Snd hd P b x ((R : ℝ)⁻¹ • z.2) ≤ a5Snd hd P b x (y2.eval P) + 3 * ηL := by
    have e1 := abs_le.1 (herr2 _ hz2)
    have e2 := abs_le.1 (herr2 _ hY2)
    have e3 := ObjRep.val_le_optAt P o.2 hz2
    have e4 : o.2.optAt P ρ - ηL ≤ o.2.val P (y2.eval P) := opt2
    linarith [e1.1, e1.2, e2.1, e2.2]
  -- homogeneity
  have hom1 : ∀ (c : ℝ) (g : Fn d), a5Fst hd P b x (c • g) = c * a5Fst hd P b x g := by
    intro c g; rw [← a5FstL_apply, ← a5FstL_apply, map_smul, smul_eq_mul]
  have hom2 : ∀ (c : ℝ) (g : Fn d), a5Snd hd P b x (c • g) = c * a5Snd hd P b x g := by
    intro c g; rw [← a5SndL_apply, ← a5SndL_apply, map_smul, smul_eq_mul]
  have hzR1 : z.1 = (R : ℝ) • ((R : ℝ)⁻¹ • z.1) := by
    rw [smul_smul, mul_inv_cancel₀ hRr.ne', one_smul]
  have hzR2 : z.2 = (R : ℝ) • ((R : ℝ)⁻¹ • z.2) := by
    rw [smul_smul, mul_inv_cancel₀ hRr.ne', one_smul]
  rw [two_lossInner_split, two_lossInner_split]
  simp only [linPair, evalPair, Prod.smul_fst, Prod.smul_snd]
  rw [hom1, hom2, hzR1, hzR2, hom1, hom2]
  have h6 : (R : ℝ) * (6 * (ηL : ℝ)) ≤ δ / 8 := by
    have := mul_le_mul_of_nonneg_left hηle (show (0 : ℝ) ≤ 6 * R by positivity)
    calc (R : ℝ) * (6 * (ηL : ℝ)) = 6 * R * ηL := by ring
      _ ≤ 6 * R * (δ / (48 * R)) := this
      _ = δ / 8 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add c1 c2) hRr.le]

/-- **Bridge 2 (compression).**  `CompressSpec ⇒` for every good pair `m`, the compressed pair is
good and `R • eval (compressPair m ηC)` lies in `feasKAt P ρ R` within live distance `ξ` of
`R • eval m` (`CompStep`), for `ηC ≤ ξ/(2R)`. -/
theorem compStep_of_spec (hd : 2 ≤ d) {compress : CompressProc d ρ k}
    (hC : CompressSpec hd compress) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) {R ηC : ℚ} (hR : 0 < R) {ξ : ℝ} (hξ : 0 < ξ) (hη : 0 < ηC)
    (hηle : (ηC : ℝ) ≤ ξ / (2 * R)) (m : RepPair d ρ k) (hm : GoodPair m) :
    GoodPair (compressPair compress V P m ηC) ∧
      CompStep P hd (feasKAt P ρ R) ξ ((R : ℝ) • evalPair P m)
        ((R : ℝ) • evalPair P (compressPair compress V P m ηC)) := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨h1a, h2a, h1g, h2g⟩ := hm
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨a1, g1, -, e1⟩ := hC V P m.1 ηC hη h1a h1g
  obtain ⟨a2, g2, -, e2⟩ := hC V P m.2 ηC hη h2a h2g
  have hgood : GoodPair (compressPair compress V P m ηC) := ⟨a1, a2, g1, g2⟩
  refine ⟨hgood, smul_mem_feasKAt hRr (hgood.mem_feasKAt P), ?_⟩
  rw [← smul_sub, DeletionTree.liveNormSq_smul, DeletionTree.liveNormSq_eq_split]
  simp only [evalPair, compressPair, Prod.fst_sub, Prod.snd_sub]
  have hη0 : (0 : ℝ) ≤ ηC := by exact_mod_cast hη.le
  have hsq : (ηC : ℝ) ^ 2 ≤ (ξ / (2 * R)) ^ 2 := pow_le_pow_left₀ hη0 hηle 2
  have hR2 : (R : ℝ) ^ 2 * (2 * (ξ / (2 * R)) ^ 2) = ξ ^ 2 / 2 := by
    field_simp
  calc (R : ℝ) ^ 2 * (∑ t ∈ Finset.range P.S.card,
          (P.toTree hd).levelNormSq (m.1.eval P - (compress V P m.1 ηC).eval P) t +
        ∑ t ∈ Finset.range P.S.card,
          (P.toTree hd).levelNormSq (m.2.eval P - (compress V P m.2 ηC).eval P) t)
      ≤ (R : ℝ) ^ 2 * ((ηC : ℝ) ^ 2 + (ηC : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) (sq_nonneg _)
    _ ≤ (R : ℝ) ^ 2 * (2 * (ξ / (2 * R)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); linarith
    _ = ξ ^ 2 / 2 := hR2
    _ ≤ ξ ^ 2 := by linarith [sq_nonneg ξ]

/-- **Every iterate is a good pair** (rational `γ ∈ [0, 1]`, positive accuracies). -/
theorem repIter_good (hd : 2 ≤ d) {compress : CompressProc d ρ k}
    {linOracle : LinOracleProc d ρ k ρo} {contactInt : ContactIntProc d ρ k ρo}
    (hC : CompressSpec hd compress) (hL : LinOracleSpec linOracle) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (R : ℚ) {γ ηL ηC : ℚ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hηL : 0 < ηL) (hηC : 0 < ηC) :
    ∀ j, GoodPair (repIter compress linOracle contactInt V P R γ ηL ηC j) := by
  obtain ⟨CC, hCs⟩ := hC
  obtain ⟨CL, hLs⟩ := hL
  intro j
  induction j with
  | zero => exact goodPair_zero
  | succ j ih =>
    set p := repIter compress linOracle contactInt V P R γ ηL ηC j
    set o := contactInt V P (scalePair R p) ηL
    obtain ⟨a1, g1, -, -⟩ := hLs V P o.1 ηL hηL
    obtain ⟨a2, g2, -, -⟩ := hLs V P o.2 ηL hηL
    have hy : GoodPair (linPair contactInt linOracle V P (scalePair R p) ηL) := ⟨a1, a2, g1, g2⟩
    obtain ⟨m1, m2, mg1, mg2⟩ := goodPair_mix hγ0 hγ1 ih hy
    obtain ⟨b1, bg1, -, -⟩ := hCs V P _ ηC hηC m1 mg1
    obtain ⟨b2, bg2, -, -⟩ := hCs V P _ ηC hηC m2 mg2
    exact ⟨b1, b2, bg1, bg2⟩

/-- **Correctness of the representation-level run.**  With `γ = fwGamma δ K B` (as a real number),
the §4.2 bounds on `feasKAt P ρ R`, `ηL ≤ δ/(48R)` and `ηC ≤ fwXi δ K B/(2R)`, the learner state
`R • eval (repIter … k)` after `k ≥ γ⁻¹ log(8B²/(5δ))` steps has fitting loss within `δ` of every
point of the radius-`ρ` ball. -/
theorem repRun_near_minimizer (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {compress : CompressProc d ρ k} {linOracle : LinOracleProc d ρ k ρo}
    {contactInt : ContactIntProc d ρ k ρo} (hC : CompressSpec hd compress)
    (hL : LinOracleSpec linOracle) (hI : ContactIntSpec hd tab contactInt) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) {R γ ηL ηC : ℚ} {K B δ : ℝ} (hR : 0 < R)
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : (γ : ℝ) = fwGamma δ K B)
    (hop : ∀ x : LState d, (P.toTree hd).loss (P.tableFactor tab) x.1 x.2 ≤
      K ^ 2 * (P.toTree hd).liveNormSq x)
    (hdiam : ∀ x ∈ feasKAt P ρ R, ∀ y ∈ feasKAt P ρ R, (P.toTree hd).liveNormSq (y - x) ≤ B ^ 2)
    (hbd : ∀ x ∈ feasKAt P ρ R, (P.toTree hd).fitLoss (P.tableFactor tab) x ≤ B ^ 2)
    (hηL : 0 < ηL) (hηLle : (ηL : ℝ) ≤ δ / (48 * R))
    (hηC : 0 < ηC) (hηCle : (ηC : ℝ) ≤ fwXi δ K B / (2 * R))
    (steps : ℕ) (hk : Real.log (8 * B ^ 2 / (5 * δ)) / fwGamma δ K B ≤ steps) :
    ∀ z ∈ feasKAt P ρ (R : ℝ),
      (P.toTree hd).fitLoss (P.tableFactor tab)
          ((R : ℝ) • evalPair P (repIter compress linOracle contactInt V P R γ ηL ηC steps)) ≤
        (P.toTree hd).fitLoss (P.tableFactor tab) z + δ := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have hγ0r : 0 ≤ fwGamma δ K B := by unfold fwGamma; positivity
  have hγ1r : fwGamma δ K B ≤ 1 := by
    unfold fwGamma
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    have h2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
    nlinarith
  have hγ0 : 0 ≤ γ := by exact_mod_cast (hγ ▸ hγ0r : (0 : ℝ) ≤ γ)
  have hγ1 : γ ≤ 1 := by exact_mod_cast (hγ ▸ hγ1r : (γ : ℝ) ≤ 1)
  have hξ : 0 < fwXi δ K B := by unfold fwXi fwGamma; positivity
  set p := repIter compress linOracle contactInt V P R γ ηL ηC with hpdef
  set y : ℕ → RepPair d ρ k := fun j => linPair contactInt linOracle V P (scalePair R (p j)) ηL
  have hgood := repIter_good (contactInt := contactInt) hd hC hL V P R hγ0 hγ1 hηL hηC
  have hlin : ∀ j, GoodPair (y j) ∧ LinStep P hd (P.tableFactor tab) (feasKAt P ρ R) δ
      ((R : ℝ) • evalPair P (p j)) ((R : ℝ) • evalPair P (y j)) := fun j =>
    linStep_of_specs hd tab hL hI V P hR hδ hηL hηLle (p j) (hgood j).1 (hgood j).2.1
  have hmixEq : ∀ j, (1 - fwGamma δ K B) • ((R : ℝ) • evalPair P (p j)) +
      fwGamma δ K B • ((R : ℝ) • evalPair P (y j)) =
      (R : ℝ) • evalPair P (mixPair γ (p j) (y j)) := by
    intro j
    rw [evalPair_mix, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← hγ]
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hmixGood : ∀ j, GoodPair (mixPair γ (p j) (y j)) := fun j =>
    goodPair_mix hγ0 hγ1 (hgood j) (hlin j).1
  refine traj_near_minimizer hd P (P.tableFactor tab) hK hB hδ hδ1 hop (feasKAt P ρ R) hdiam hbd
    (fun j => (R : ℝ) • evalPair P (p j)) (fun j => (R : ℝ) • evalPair P (y j))
    (smul_mem_feasKAt hRr ((hgood 0).mem_feasKAt P)) (fun j => (hlin j).2) ?_ ?_ steps hk
  · intro j
    rw [hmixEq j]
    exact smul_mem_feasKAt hRr ((hmixGood j).mem_feasKAt P)
  · intro j
    rw [hmixEq j]
    have hstep : p (j + 1) = compressPair compress V P (mixPair γ (p j) (y j)) ηC := rfl
    rw [hstep]
    exact (compStep_of_spec hd hC V P hR hξ hηC hηCle _ (hmixGood j)).2

/-- `b^c ≤ b'^C` for `1 ≤ b ≤ b'`, `c ≤ C`. -/
theorem pow_le_pow_of_le_le {b b' c C : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b') (hc : c ≤ C) :
    b ^ c ≤ b' ^ C :=
  (Nat.pow_le_pow_right hb hc).trans (Nat.pow_le_pow_left hbb C)

/-- **The size clauses of the specs, consumed: every representation built during the run is
small.**  One constant `C` (before every input) such that on every problem, for all rational
parameters (`γ ∈ [0,1]`, positive accuracies) and **every step `j`**: the iterate has total size
`≤ S = 2 (n + ⌈1/ηC⌉ + 2)^C` (independent of `j`: compression makes the iterates' size independent
of the history), the contact objectives built at that step have total size
`≤ O = (n + S (1 + sizeQ R) + ⌈1/ηL⌉ + 2)^C`, and the oracle outputs have total size
`≤ 2 (n + O + ⌈1/ηL⌉ + 2)^C`. -/
theorem repRun_sizes (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {compress : CompressProc d ρ k} {linOracle : LinOracleProc d ρ k ρo}
    {contactInt : ContactIntProc d ρ k ρo} (hC : CompressSpec hd compress)
    (hL : LinOracleSpec linOracle) (hI : ContactIntSpec hd tab contactInt) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (R γ ηL ηC : ℚ),
      0 ≤ γ → γ ≤ 1 → 0 < ηL → 0 < ηC → ∀ j : ℕ,
      (repIter compress linOracle contactInt V P R γ ηL ηC j).1.size +
          (repIter compress linOracle contactInt V P R γ ηL ηC j).2.size ≤
        2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ C ∧
      (contactInt V P (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).1.size +
          (contactInt V P (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j))
            ηL).2.size ≤
        (Fintype.card V + 2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ C * (1 + sizeQ R) +
          ⌈ηL⁻¹⌉₊ + 2) ^ C ∧
      (linPair contactInt linOracle V P
          (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).1.size +
        (linPair contactInt linOracle V P
          (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).2.size ≤
        2 * (Fintype.card V + (Fintype.card V + 2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ C *
          (1 + sizeQ R) + ⌈ηL⁻¹⌉₊ + 2) ^ C + ⌈ηL⁻¹⌉₊ + 2) ^ C := by
  have hC' := hC
  have hL' := hL
  obtain ⟨CC, hCs⟩ := hC
  obtain ⟨CL, hLs⟩ := hL
  obtain ⟨CI, hIs⟩ := hI
  refine ⟨max CC (max CI CL), ?_⟩
  intro V _ _ P R γ ηL ηC hγ0 hγ1 hηL hηC j
  have hCC : CC ≤ max CC (max CI CL) := le_max_left _ _
  have hCI : CI ≤ max CC (max CI CL) := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : CL ≤ max CC (max CI CL) := (le_max_right _ _).trans (le_max_right _ _)
  have hgood := repIter_good (contactInt := contactInt) hd hC' hL' V P R hγ0 hγ1 hηL hηC
  -- the iterate
  have hpS : ∀ j, (repIter compress linOracle contactInt V P R γ ηL ηC j).1.size +
      (repIter compress linOracle contactInt V P R γ ηL ηC j).2.size ≤
      2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ max CC (max CI CL) := by
    intro j
    cases j with
    | zero => simp [repIter]
    | succ j =>
      obtain ⟨a1, g1, -, -⟩ := hLs V P (contactInt V P (scalePair R
        (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).1 ηL hηL
      obtain ⟨a2, g2, -, -⟩ := hLs V P (contactInt V P (scalePair R
        (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).2 ηL hηL
      have hy : GoodPair (linPair contactInt linOracle V P
          (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL) :=
        ⟨a1, a2, g1, g2⟩
      obtain ⟨m1, m2, mg1, mg2⟩ := goodPair_mix hγ0 hγ1 (hgood j) hy
      obtain ⟨-, -, s1, -⟩ := hCs V P _ ηC hηC m1 mg1
      obtain ⟨-, -, s2, -⟩ := hCs V P _ ηC hηC m2 mg2
      have e1 : (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ CC ≤
          (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ max CC (max CI CL) :=
        pow_le_pow_of_le_le (by omega) le_rfl hCC
      exact (add_le_add s1 s2).trans (by omega)
  have hp := hpS j
  -- the scaled state
  have hx : ∀ m : MixRep d ρ k, (MixRep.scale R m).size ≤ m.size * (1 + sizeQ R) := by
    intro m
    have h1 := MixRep.size_scale_le R m
    have h2 : m.len * sizeQ R ≤ m.size * sizeQ R := Nat.mul_le_mul_right _ m.len_le_size
    nlinarith
  have hxS : (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)).1.size +
      (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)).2.size ≤
      2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ max CC (max CI CL) * (1 + sizeQ R) := by
    have h1 := hx (repIter compress linOracle contactInt V P R γ ηL ηC j).1
    have h2 := hx (repIter compress linOracle contactInt V P R γ ηL ηC j).2
    have h3 := Nat.mul_le_mul_right (1 + sizeQ R) hp
    simp only [scalePair]
    nlinarith
  -- the contact objectives
  obtain ⟨-, hsz⟩ := hIs V P (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j))
    ηL hηL (MixRep.admissible_scale _ (hgood j).1) (MixRep.admissible_scale _ (hgood j).2.1)
  have hO : (contactInt V P (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j))
      ηL).1.size + (contactInt V P (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC
      j)) ηL).2.size ≤ (Fintype.card V + 2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^ max CC (max CI CL) *
        (1 + sizeQ R) + ⌈ηL⁻¹⌉₊ + 2) ^ max CC (max CI CL) :=
    hsz.trans (pow_le_pow_of_le_le (by omega) (by omega) hCI)
  refine ⟨hp, hO, ?_⟩
  -- the oracle outputs
  obtain ⟨-, -, -, s1⟩ := hLs V P (contactInt V P
    (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).1 ηL hηL
  obtain ⟨-, -, -, s2⟩ := hLs V P (contactInt V P
    (scalePair R (repIter compress linOracle contactInt V P R γ ηL ηC j)) ηL).2 ηL hηL
  have t1 := s1.trans (pow_le_pow_of_le_le (by omega)
    (show _ ≤ Fintype.card V + (Fintype.card V + 2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^
      max CC (max CI CL) * (1 + sizeQ R) + ⌈ηL⁻¹⌉₊ + 2) ^ max CC (max CI CL) + ⌈ηL⁻¹⌉₊ + 2
      by omega) hCL)
  have t2 := s2.trans (pow_le_pow_of_le_le (by omega)
    (show _ ≤ Fintype.card V + (Fintype.card V + 2 * (Fintype.card V + ⌈ηC⁻¹⌉₊ + 2) ^
      max CC (max CI CL) * (1 + sizeQ R) + ⌈ηL⁻¹⌉₊ + 2) ^ max CC (max CI CL) + ⌈ηL⁻¹⌉₊ + 2
      by omega) hCL)
  exact (add_le_add t1 t2).trans (by omega)

end Run

end CritFPTAS
