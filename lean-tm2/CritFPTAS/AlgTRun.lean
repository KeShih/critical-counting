import CritFPTAS.AlgTSpec

/-!
# Algorithm layer v2, part 3: the per-level representation run and the oracle bridges

The computational object is a **fixed definition built from the procedures**, acting on finite
rational data (and the level tables, which come from the table construction of the hypothesis):

* `linPairT` — at each level `t < Lv`: integrate the (A5) objective at the represented state
  (`contactInt`), then maximize both components over the unit ball (`linOracle`);
* `compressPairT` — compress every level of both components (on its level table);
* `repStepT … R γ ηL ηC p = compressPairT (mixPairL γ p (linPairT (scalePairL R p) ηL)) ηC`;
* `repIterT … j` — `j` steps from the empty pair.

No classical choice, no fallback branch; all parameters rational (as in v1's `AlgRun`).

## The bridges (proved)

* `slice_le_of_inGaugeT`, `abs_slice_eval_sub_valRep_le`: a contact error uniform over real unit
  key-space data controls the (A5) slice on the whole table gauge ball (factor `N`), and on the
  oracle's rational output (factor its gauge).
* `linStepT_of_specs`: `LinOracleSpecT ∧ ContactIntSpecT ⇒` the output is a `δ/8`-near minimizer of
  (A5) over `feasT P tabs Lv R` (`LinStep`), for `ηL ≤ δ/(48 R (Lv+1))`.  The objective is split
  into the `Lv` level slices (`map_eq_sum_slice`); each slice of a competitor is a mixture of table
  readings, i.e. of key-space data, against which the layered objective is within `ηL`.
* `compStepT_of_spec`: `CompressSpecT ⇒` `CompStep` with `ξ`, for `ηC ≤ ξ/(2R(Lv+1))` and
  `|S| ≤ Lv`.
* `repIterT_good`, **`repRunT_near_minimizer`** (from `AlgLearner.traj_near_minimizer` on the set
  `feasT`), **`repRunT_sizes`** (one constant before all inputs; sizes independent of the step).

All of these take fixed table constants `(a, CJ, k₀)` with `∀ t, TabConst a CJ k₀ (tabs t)` (the
specs are stated for such tables).  The contact integrator is always called on the known state
`scalePairL R p` with `p` good, whose radius is `⌈|R|⌉` (`GoodPairL.gauge_scale_le`); this radius
enters the contact sizes polynomially.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

open Finset
open scoped RealInnerProductSpace
open CriticalCounting.Ising.Cost (sizeQ sizeQ_pos)

/-! ## Uniform contact errors on gauge balls -/

section Lin

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- **Upper bound over a table gauge ball.**  If the layered objective `o` is within `η` of the
functional `Φ ∘ slice t` on every real unit key-space reading of `𝔗`, then on the gauge ball
`InGaugeT P 𝔗 N` the functional is at most `N (optT o t + η)`. -/
theorem slice_le_of_inGaugeT {P : DirectedProblem V d} {𝔗 : PublicTable V d} (Φ : Fn d →ₗ[ℝ] ℝ)
    (o : ObjRepT V d) (t : ℕ) {η N : ℝ} (hη : 0 ≤ η)
    (herr : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |o.valT t M u v - Φ (slice t (readFn P 𝔗 u v M))| ≤ η)
    {g : Fn d} (hg : InGaugeT P 𝔗 N g) : Φ (slice t g) ≤ N * (o.optT t + η) := by
  obtain ⟨ι, _, c, h, hc, hh, hgf⟩ := hg
  have hgeq : g = ∑ i, c i • h i := by
    funext t' w
    rw [hgf t' w, Finset.sum_apply, Finset.sum_apply]
    rfl
  have hbound : ∀ i, |Φ (slice t (h i))| ≤ o.optT t + η := by
    intro i
    obtain ⟨E, hE, hI, u, v, M, hU, hhi⟩ := (hh i).exists_readFn
    rw [hhi]
    have h1 := herr E u v M hU
    have h2 := o.abs_le_optT t (o.valT_mem_unitVals t hU)
    calc |Φ (slice t (readFn P 𝔗 u v M))|
        = |o.valT t M u v - (o.valT t M u v - Φ (slice t (readFn P 𝔗 u v M)))| := by ring_nf
      _ ≤ |o.valT t M u v| + |o.valT t M u v - Φ (slice t (readFn P 𝔗 u v M))| := abs_sub _ _
      _ ≤ o.optT t + η := add_le_add h2 h1
  have hO : 0 ≤ o.optT t + η := add_nonneg (o.optT_nonneg t) hη
  rw [hgeq, map_sum, map_sum]
  calc ∑ i, Φ (slice t (c i • h i)) = ∑ i, c i * Φ (slice t (h i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_smul, smul_eq_mul]
    _ ≤ ∑ i, |c i| * (o.optT t + η) := Finset.sum_le_sum fun i _ => by
        calc c i * Φ (slice t (h i)) ≤ |c i * Φ (slice t (h i))| := le_abs_self _
          _ = |c i| * |Φ (slice t (h i))| := abs_mul _ _
          _ ≤ |c i| * (o.optT t + η) := mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg _)
    _ = (∑ i, |c i|) * (o.optT t + η) := by rw [Finset.sum_mul]
    _ ≤ N * (o.optT t + η) := mul_le_mul_of_nonneg_right hc hO

/-- **The oracle's rational output**: the functional on its slice is within `gauge · η` of the
objective's value on its rational data. -/
theorem abs_slice_eval_sub_valRep_le {P : DirectedProblem V d} {𝔗 : PublicTable V d}
    (Φ : Fn d →ₗ[ℝ] ℝ) (o : ObjRepT V d) (t : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |o.valT t M u v - Φ (slice t (readFn P 𝔗 u v M))| ≤ η)
    {y : MixRepT V d} (hy : y.Admissible) :
    |Φ (slice t (y.eval P 𝔗)) - o.valRep t y| ≤ (y.gauge : ℝ) * η := by
  have hyeq : y.eval P 𝔗 = ∑ j, (y.coef j : ℝ) • (y.comp j).eval P 𝔗 := by
    funext t' w
    rw [Finset.sum_apply, Finset.sum_apply]
    rfl
  have hg : (y.gauge : ℝ) = ∑ j, |(y.coef j : ℝ)| := by
    simp [MixRepT.gauge]
  rw [hyeq, map_sum, map_sum, ObjRepT.valRep, ← Finset.sum_sub_distrib, hg, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul, map_smul, smul_eq_mul, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_sub_comm]
  exact herr _ _ _ _ ((y.comp j).unitData (hy j))

/-- **`optT` is the optimum over the real public-table unit ball, up to the contact error.**  If
the layered objective is within `η` of `Φ ∘ slice t` on every real unit key-space reading of `𝔗`,
then `Φ ∘ slice t` is at most `optT + η` on the real unit table ball `InGaugeT P 𝔗 1`, and exceeds
`optT − η − ε` somewhere on it, for every `ε > 0`. -/
theorem sup_ball_near_optT {P : DirectedProblem V d} {𝔗 : PublicTable V d} (Φ : Fn d →ₗ[ℝ] ℝ)
    (o : ObjRepT V d) (t : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
        |o.valT t M u v - Φ (slice t (readFn P 𝔗 u v M))| ≤ η) :
    (∀ g, InGaugeT P 𝔗 1 g → Φ (slice t g) ≤ o.optT t + η) ∧
      ∀ ε > 0, ∃ g, InGaugeT P 𝔗 1 g ∧ o.optT t - η - ε < Φ (slice t g) := by
  refine ⟨fun g hg => by simpa using slice_le_of_inGaugeT Φ o t hη herr hg, fun ε hε => ?_⟩
  obtain ⟨x, ⟨E, hE, hI, u, v, M, hU, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    ⟨0, o.zero_mem_unitVals t⟩ (show o.optT t - ε < sSup (o.unitVals t) by
      unfold ObjRepT.optT; linarith)
  refine ⟨readFn P 𝔗 u v M, (isTableReading_readFn P 𝔗 hU).inGaugeT_one, ?_⟩
  have h := herr E u v M hU
  have := (abs_le.1 h).2
  linarith

end Lin

/-! ## The representation-level run -/

section Run

variable {d : ℕ}

/-- The linear-oracle step at every level of a represented state. -/
def linPairT (contactInt : ContactIntProcT d) (linOracle : LinOracleProcT d) (V : Type)
    [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ}
    (x : LPair V d Lv) (η : ℚ) : LPair V d Lv :=
  (fun t => linOracle V (contactInt V P tabs Lv x t η).1 t η,
    fun t => linOracle V (contactInt V P tabs Lv x t η).2 t η)

/-- Compression of every level of both components. -/
def compressPairT (compress : CompressProcT d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ} (m : LPair V d Lv) (η : ℚ) :
    LPair V d Lv :=
  (fun t => compress V P (tabs t) t (m.1 t) η, fun t => compress V P (tabs t) t (m.2 t) η)

/-- **One Frank–Wolfe step on per-level representations**: `p` represents the unit-ball state, the
learner state is `R • eval p`. -/
def repStepT (compress : CompressProcT d) (linOracle : LinOracleProcT d)
    (contactInt : ContactIntProcT d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ} (R γ ηL ηC : ℚ)
    (p : LPair V d Lv) : LPair V d Lv :=
  compressPairT compress V P tabs
    (mixPairL γ p (linPairT contactInt linOracle V P tabs (scalePairL R p) ηL)) ηC

/-- **The representation-level iterates** from the empty pair. -/
def repIterT (compress : CompressProcT d) (linOracle : LinOracleProcT d)
    (contactInt : ContactIntProcT d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) (Lv : ℕ) (R γ ηL ηC : ℚ) :
    ℕ → LPair V d Lv
  | 0 => (LRep.zero, LRep.zero)
  | j + 1 => repStepT compress linOracle contactInt V P tabs R γ ηL ηC
      (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j)

/-- The level-`t` slice of a per-level representation is the slice of its level-`t` mixture. -/
theorem LRep.slice_eval {V : Type*} [DecidableEq V] {Lv : ℕ} (P : DirectedProblem V d)
    (tabs : ℕ → PublicTable V d) (x : LRep V d Lv) (t : Fin Lv) :
    slice (t : ℕ) (x.eval P tabs) = slice (t : ℕ) ((x t).eval P (tabs t)) :=
  slice_congr fun w => by simp [LRep.eval, t.2]

/-- **The known radius of the represented state**: if `p` is good, every level mixture of
`scalePairL R p` has gauge `≤ ⌈|R|⌉`. -/
theorem GoodPairL.gauge_scale_le {V : Type*} [DecidableEq V] {Lv : ℕ} {p : LPair V d Lv}
    (hp : GoodPairL p) (R : ℚ) (t : Fin Lv) :
    ((scalePairL R p).1 t).gauge ≤ (⌈|R|⌉₊ : ℚ) ∧ ((scalePairL R p).2 t).gauge ≤ (⌈|R|⌉₊ : ℚ) := by
  have key : ∀ m : MixRepT V d, m.gauge ≤ 1 → (m.scale R).gauge ≤ (⌈|R|⌉₊ : ℚ) := fun m hm => by
    rw [MixRepT.gauge_scale]
    calc |R| * m.gauge ≤ |R| * 1 := mul_le_mul_of_nonneg_left hm (abs_nonneg R)
      _ = |R| := mul_one _
      _ ≤ ⌈|R|⌉₊ := Nat.le_ceil _
  exact ⟨key _ (hp.1 t).2, key _ (hp.2 t).2⟩

/-- **Bridge 1 (linear oracle).**  `LinOracleSpecT ∧ ContactIntSpecT ⇒` at the represented state
`x = R • eval p` (any admissible `p`), the output is a good pair and `R • eval y` is a
`δ/8`-near minimizer of (A5) over `feasT P tabs Lv R`, for `ηL ≤ δ/(48 R (Lv+1))`.  The level
tables have fixed constants `(a, CJ, k₀)`, and `p` is good, so the known state has radius
`⌈R⌉` (`GoodPairL.gauge_scale_le`). -/
theorem linStepT_of_specs (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hL : LinOracleSpecT linOracle) (hI : ContactIntSpecT hd tab contactInt) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {a CJ : ℝ} {k₀ : ℕ}
    (ha : 0 < a) (hCJ : 0 ≤ CJ) (htc : ∀ t, TabConst a CJ k₀ (tabs t)) {Lv : ℕ} {R ηL : ℚ}
    (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (hη : 0 < ηL)
    (hηle : (ηL : ℝ) ≤ δ / (48 * R * ((Lv : ℝ) + 1))) (p : LPair V d Lv) (hp : GoodPairL p) :
    GoodPairL (linPairT contactInt linOracle V P tabs (scalePairL R p) ηL) ∧
      LinStep P hd (P.tableFactor tab) (feasT P tabs Lv R) δ ((R : ℝ) • evalPairL P tabs p)
        ((R : ℝ) • evalPairL P tabs (linPairT contactInt linOracle V P tabs (scalePairL R p) ηL)) := by
  obtain ⟨CL, hL⟩ := hL
  obtain ⟨CI, hI⟩ := hI a CJ k₀ ha hCJ
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set b := P.tableFactor tab
  set q := scalePairL R p
  set x : LState d := (R : ℝ) • evalPairL P tabs p with hxdef
  have hq : evalPairL P tabs q = x := evalPairL_scale P tabs R p
  have hη0 : (0 : ℝ) ≤ ηL := by exact_mod_cast hη.le
  have hI1 : ∀ t : ℕ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u v M →
      |(contactInt V P tabs Lv q t ηL).1.valT t M u v -
          a5FstL hd P b x (slice t (readFn P (tabs t) u v M))| ≤ ηL ∧
      |(contactInt V P tabs Lv q t ηL).2.valT t M u v -
          a5SndL hd P b x (slice t (readFn P (tabs t) u v M))| ≤ ηL := by
    intro t E _ _ u v M hU
    have h := (hI V P tabs Lv q t ηL ⌈|R|⌉₊ hη htc (LRep.adm_scale _ hp.1.adm)
      (LRep.adm_scale _ hp.2.adm) (hp.gauge_scale_le R)).1 E u v M hU
    rw [hq] at h
    rw [a5FstL_apply, a5SndL_apply]
    exact h
  set y := linPairT contactInt linOracle V P tabs q ηL with hydef
  have hy1 : ∀ t : Fin Lv, (y.1 t).Admissible ∧ (y.1 t).gauge ≤ 1 ∧
      (contactInt V P tabs Lv q t ηL).1.optT t - ηL ≤
        (contactInt V P tabs Lv q t ηL).1.valRep t (y.1 t) := fun t => by
    obtain ⟨a, g, o, -⟩ := hL V (contactInt V P tabs Lv q t ηL).1 t ηL hη
    exact ⟨a, g, o⟩
  have hy2 : ∀ t : Fin Lv, (y.2 t).Admissible ∧ (y.2 t).gauge ≤ 1 ∧
      (contactInt V P tabs Lv q t ηL).2.optT t - ηL ≤
        (contactInt V P tabs Lv q t ηL).2.valRep t (y.2 t) := fun t => by
    obtain ⟨a, g, o, -⟩ := hL V (contactInt V P tabs Lv q t ηL).2 t ηL hη
    exact ⟨a, g, o⟩
  have hgood : GoodPairL y :=
    ⟨fun t => ⟨(hy1 t).1, (hy1 t).2.1⟩, fun t => ⟨(hy2 t).1, (hy2 t).2.1⟩⟩
  refine ⟨hgood, smul_mem_feasT hRr (hgood.mem_feasT P tabs), fun z hz => ?_⟩
  -- per-level upper bounds on the competitor
  have up1 : ∀ t : Fin Lv, a5FstL hd P b x (slice t z.1) ≤
      R * ((contactInt V P tabs Lv q t ηL).1.optT t + ηL) := by
    intro t
    obtain ⟨g, hg, hgz⟩ := hz.1 t
    rw [slice_congr (fun w => (hgz w).symm)]
    exact slice_le_of_inGaugeT _ _ _ hη0 (fun E _ _ u v M hU => (hI1 t E u v M hU).1) hg
  have up2 : ∀ t : Fin Lv, a5SndL hd P b x (slice t z.2) ≤
      R * ((contactInt V P tabs Lv q t ηL).2.optT t + ηL) := by
    intro t
    obtain ⟨g, hg, hgz⟩ := hz.2.1 t
    rw [slice_congr (fun w => (hgz w).symm)]
    exact slice_le_of_inGaugeT _ _ _ hη0 (fun E _ _ u v M hU => (hI1 t E u v M hU).2) hg
  -- per-level lower bounds on the output
  have lo1 : ∀ t : Fin Lv, (contactInt V P tabs Lv q t ηL).1.optT t - 2 * ηL ≤
      a5FstL hd P b x (slice t (y.1.eval P tabs)) := by
    intro t
    rw [LRep.slice_eval]
    have h := abs_slice_eval_sub_valRep_le (a5FstL hd P b x) _ _ hη0
      (fun E _ _ u v M hU => (hI1 t E u v M hU).1) (hy1 t).1 (𝔗 := tabs t) (P := P)
    have hg : ((y.1 t).gauge : ℝ) * ηL ≤ ηL := by
      have : ((y.1 t).gauge : ℝ) ≤ 1 := by exact_mod_cast (hy1 t).2.1
      nlinarith
    have := (abs_le.1 h).1
    linarith [(hy1 t).2.2]
  have lo2 : ∀ t : Fin Lv, (contactInt V P tabs Lv q t ηL).2.optT t - 2 * ηL ≤
      a5SndL hd P b x (slice t (y.2.eval P tabs)) := by
    intro t
    rw [LRep.slice_eval]
    have h := abs_slice_eval_sub_valRep_le (a5SndL hd P b x) _ _ hη0
      (fun E _ _ u v M hU => (hI1 t E u v M hU).2) (hy2 t).1 (𝔗 := tabs t) (P := P)
    have hg : ((y.2 t).gauge : ℝ) * ηL ≤ ηL := by
      have : ((y.2 t).gauge : ℝ) ≤ 1 := by exact_mod_cast (hy2 t).2.1
      nlinarith
    have := (abs_le.1 h).1
    linarith [(hy2 t).2.2]
  -- sum over levels
  have sz1 := map_eq_sum_slice (a5FstL hd P b x) hz.2.2.1
  have sz2 := map_eq_sum_slice (a5SndL hd P b x) hz.2.2.2
  have sy1 := map_eq_sum_slice (a5FstL hd P b x) (LRep.vanishFrom_eval P tabs y.1)
  have sy2 := map_eq_sum_slice (a5SndL hd P b x) (LRep.vanishFrom_eval P tabs y.2)
  rw [Finset.sum_range] at sz1 sz2 sy1 sy2
  have S1 : a5FstL hd P b x z.1 ≤
      R * a5FstL hd P b x (y.1.eval P tabs) + (R : ℝ) * (3 * ηL) * Lv := by
    rw [sz1, sy1, Finset.mul_sum]
    have : ∑ t : Fin Lv, a5FstL hd P b x (slice t z.1) ≤
        ∑ t : Fin Lv, ((R : ℝ) * a5FstL hd P b x (slice t (y.1.eval P tabs)) + R * (3 * ηL)) :=
      Finset.sum_le_sum fun t _ => by nlinarith [up1 t, lo1 t]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have S2 : a5SndL hd P b x z.2 ≤
      R * a5SndL hd P b x (y.2.eval P tabs) + (R : ℝ) * (3 * ηL) * Lv := by
    rw [sz2, sy2, Finset.mul_sum]
    have : ∑ t : Fin Lv, a5SndL hd P b x (slice t z.2) ≤
        ∑ t : Fin Lv, ((R : ℝ) * a5SndL hd P b x (slice t (y.2.eval P tabs)) + R * (3 * ηL)) :=
      Finset.sum_le_sum fun t _ => by nlinarith [up2 t, lo2 t]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  -- the error budget
  have hLv0 : (0 : ℝ) ≤ Lv := Nat.cast_nonneg _
  have hbud : (R : ℝ) * (3 * ηL) * Lv * 2 ≤ δ / 8 := by
    have h48 : (0 : ℝ) < 48 * R * ((Lv : ℝ) + 1) := by positivity
    have h1 : (ηL : ℝ) * (48 * R * ((Lv : ℝ) + 1)) ≤ δ := by
      rwa [le_div_iff₀ h48] at hηle
    nlinarith
  rw [two_lossInner_split, two_lossInner_split]
  simp only [evalPairL, Prod.smul_fst, Prod.smul_snd]
  rw [← a5FstL_apply, ← a5FstL_apply, ← a5SndL_apply, ← a5SndL_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  linarith

/-- **Bridge 2 (compression).**  `CompressSpecT ⇒` for every good pair `m`, the compressed pair is
good and `R • eval (compressPairT m ηC)` lies in `feasT P tabs Lv R` within live distance `ξ` of
`R • eval m`, for `ηC ≤ ξ/(2R(Lv+1))` and `|S| ≤ Lv`. -/
theorem compStepT_of_spec (hd : 2 ≤ d) {compress : CompressProcT d}
    (hC : CompressSpecT hd compress) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a)
    (hCJ : 0 ≤ CJ) (htc : ∀ t, TabConst a CJ k₀ (tabs t)) {Lv : ℕ} (hLv : P.S.card ≤ Lv)
    {R ηC : ℚ} (hR : 0 < R) {ξ : ℝ} (hξ : 0 < ξ) (hη : 0 < ηC)
    (hηle : (ηC : ℝ) ≤ ξ / (2 * R * ((Lv : ℝ) + 1))) (m : LPair V d Lv) (hm : GoodPairL m) :
    GoodPairL (compressPairT compress V P tabs m ηC) ∧
      CompStep P hd (feasT P tabs Lv R) ξ ((R : ℝ) • evalPairL P tabs m)
        ((R : ℝ) • evalPairL P tabs (compressPairT compress V P tabs m ηC)) := by
  obtain ⟨C, hC⟩ := hC a CJ k₀ ha hCJ
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hc1 := fun t : Fin Lv => hC V P (tabs t) t (m.1 t) ηC hη (htc t) (hm.1 t).1 (hm.1 t).2
  have hc2 := fun t : Fin Lv => hC V P (tabs t) t (m.2 t) ηC hη (htc t) (hm.2 t).1 (hm.2 t).2
  have hgood : GoodPairL (compressPairT compress V P tabs m ηC) :=
    ⟨fun t => ⟨(hc1 t).1, (hc1 t).2.1⟩, fun t => ⟨(hc2 t).1, (hc2 t).2.1⟩⟩
  refine ⟨hgood, smul_mem_feasT hRr (hgood.mem_feasT P tabs), ?_⟩
  rw [← smul_sub, DeletionTree.liveNormSq_smul]
  have hη0 : (0 : ℝ) ≤ ηC := by exact_mod_cast hη.le
  have hlev : ∀ t ∈ Finset.range P.S.card,
      (P.toTree hd).levelNormSq (evalPairL P tabs m - evalPairL P tabs
          (compressPairT compress V P tabs m ηC)).1 t +
        (P.toTree hd).levelNormSq (evalPairL P tabs m - evalPairL P tabs
          (compressPairT compress V P tabs m ηC)).2 t ≤ (ηC : ℝ) ^ 2 + (ηC : ℝ) ^ 2 := by
    intro t ht
    have htL : t < Lv := lt_of_lt_of_le (Finset.mem_range.1 ht) hLv
    refine add_le_add ?_ ?_
    · rw [AlgT.levelNormSq_congr (P.toTree hd) (g := (m.1 ⟨t, htL⟩).eval P (tabs t) -
          (compress V P (tabs t) t (m.1 ⟨t, htL⟩) ηC).eval P (tabs t)) fun w => by
          simp [evalPairL, LRep.eval, htL, compressPairT]]
      exact (hc1 ⟨t, htL⟩).2.2.2
    · rw [AlgT.levelNormSq_congr (P.toTree hd) (g := (m.2 ⟨t, htL⟩).eval P (tabs t) -
          (compress V P (tabs t) t (m.2 ⟨t, htL⟩) ηC).eval P (tabs t)) fun w => by
          simp [evalPairL, LRep.eval, htL, compressPairT]]
      exact (hc2 ⟨t, htL⟩).2.2.2
  have hsum : (P.toTree hd).liveNormSq (evalPairL P tabs m - evalPairL P tabs
      (compressPairT compress V P tabs m ηC)) ≤ ((Lv : ℝ) + 1) * (2 * (ηC : ℝ) ^ 2) := by
    unfold DeletionTree.liveNormSq
    refine (Finset.sum_le_sum hlev).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (P.S.card : ℝ) ≤ (Lv : ℝ) + 1 := by
      have : (P.S.card : ℝ) ≤ Lv := by exact_mod_cast hLv
      linarith
    nlinarith [sq_nonneg (ηC : ℝ)]
  have hL1 : (0 : ℝ) < (Lv : ℝ) + 1 := by positivity
  have hsq : (ηC : ℝ) ^ 2 ≤ (ξ / (2 * R * ((Lv : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ hη0 hηle 2
  have hkey : (R : ℝ) ^ 2 * (((Lv : ℝ) + 1) * (2 * (ξ / (2 * R * ((Lv : ℝ) + 1))) ^ 2)) =
      ξ ^ 2 / (2 * ((Lv : ℝ) + 1)) := by
    field_simp
  have hfin : ξ ^ 2 / (2 * ((Lv : ℝ) + 1)) ≤ ξ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ξ]
  calc (R : ℝ) ^ 2 * (P.toTree hd).liveNormSq (evalPairL P tabs m - evalPairL P tabs
        (compressPairT compress V P tabs m ηC))
      ≤ (R : ℝ) ^ 2 * (((Lv : ℝ) + 1) * (2 * (ηC : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ ≤ (R : ℝ) ^ 2 * (((Lv : ℝ) + 1) * (2 * (ξ / (2 * R * ((Lv : ℝ) + 1))) ^ 2)) := by
        gcongr
    _ = ξ ^ 2 / (2 * ((Lv : ℝ) + 1)) := hkey
    _ ≤ ξ ^ 2 := hfin

/-- **Every iterate is a good pair.** -/
theorem repIterT_good (hd : 2 ≤ d) {compress : CompressProcT d} {linOracle : LinOracleProcT d}
    {contactInt : ContactIntProcT d} (hC : CompressSpecT hd compress)
    (hL : LinOracleSpecT linOracle) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a)
    (hCJ : 0 ≤ CJ) (htc : ∀ t, TabConst a CJ k₀ (tabs t)) (Lv : ℕ) (R : ℚ) {γ ηL ηC : ℚ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hηL : 0 < ηL) (hηC : 0 < ηC) :
    ∀ j, GoodPairL (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j) := by
  obtain ⟨CC, hCs⟩ := hC a CJ k₀ ha hCJ
  obtain ⟨CL, hLs⟩ := hL
  intro j
  induction j with
  | zero => exact goodPairL_zero
  | succ j ih =>
    set p := repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j
    have hy : GoodPairL (linPairT contactInt linOracle V P tabs (scalePairL R p) ηL) := by
      refine ⟨fun t => ?_, fun t => ?_⟩
      · obtain ⟨a, g, -, -⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).1 t ηL hηL
        exact ⟨a, g⟩
      · obtain ⟨a, g, -, -⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).2 t ηL hηL
        exact ⟨a, g⟩
    have hmix := goodPairL_mix hγ0 hγ1 ih hy
    refine ⟨fun t => ?_, fun t => ?_⟩
    · obtain ⟨a, g, -, -⟩ := hCs V P (tabs t) t _ ηC hηC (htc t) (hmix.1 t).1 (hmix.1 t).2
      exact ⟨a, g⟩
    · obtain ⟨a, g, -, -⟩ := hCs V P (tabs t) t _ ηC hηC (htc t) (hmix.2 t).1 (hmix.2 t).2
      exact ⟨a, g⟩

/-- **Correctness of the per-level representation run.**  With `γ = fwGamma δ K B`, the §4.2 bounds
on `feasT P tabs Lv R`, `|S| ≤ Lv`, `ηL ≤ δ/(48R(Lv+1))` and `ηC ≤ fwXi δ K B/(2R(Lv+1))`, after
`k ≥ γ⁻¹ log(8B²/(5δ))` steps the learner state has fitting loss within `δ` of every point of
`feasT P tabs Lv R`. -/
theorem repRunT_near_minimizer (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {compress : CompressProcT d} {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hC : CompressSpecT hd compress) (hL : LinOracleSpecT linOracle)
    (hI : ContactIntSpecT hd tab contactInt) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (tabs : ℕ → PublicTable V d) {Lv : ℕ} (hLv : P.S.card ≤ Lv)
    {a CJ : ℝ} {k₀ : ℕ} (ha : 0 < a) (hCJ : 0 ≤ CJ) (htc : ∀ t, TabConst a CJ k₀ (tabs t))
    {R γ ηL ηC : ℚ} {K B δ : ℝ} (hR : 0 < R) (hK : 1 ≤ K) (hB : 1 ≤ B) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hγ : (γ : ℝ) = fwGamma δ K B)
    (hop : ∀ x : LState d, (P.toTree hd).loss (P.tableFactor tab) x.1 x.2 ≤
      K ^ 2 * (P.toTree hd).liveNormSq x)
    (hdiam : ∀ x ∈ feasT P tabs Lv R, ∀ y ∈ feasT P tabs Lv R,
      (P.toTree hd).liveNormSq (y - x) ≤ B ^ 2)
    (hbd : ∀ x ∈ feasT P tabs Lv R, (P.toTree hd).fitLoss (P.tableFactor tab) x ≤ B ^ 2)
    (hηL : 0 < ηL) (hηLle : (ηL : ℝ) ≤ δ / (48 * R * ((Lv : ℝ) + 1)))
    (hηC : 0 < ηC) (hηCle : (ηC : ℝ) ≤ fwXi δ K B / (2 * R * ((Lv : ℝ) + 1)))
    (steps : ℕ) (hk : Real.log (8 * B ^ 2 / (5 * δ)) / fwGamma δ K B ≤ steps) :
    ∀ z ∈ feasT P tabs Lv (R : ℝ),
      (P.toTree hd).fitLoss (P.tableFactor tab)
          ((R : ℝ) • evalPairL P tabs
            (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC steps)) ≤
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
  set p := repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC with hpdef
  set y : ℕ → LPair V d Lv := fun j =>
    linPairT contactInt linOracle V P tabs (scalePairL R (p j)) ηL
  have hgood := repIterT_good (contactInt := contactInt) hd hC hL V P tabs ha hCJ htc Lv R hγ0 hγ1
    hηL hηC
  have hlin : ∀ j, GoodPairL (y j) ∧ LinStep P hd (P.tableFactor tab) (feasT P tabs Lv R) δ
      ((R : ℝ) • evalPairL P tabs (p j)) ((R : ℝ) • evalPairL P tabs (y j)) := fun j =>
    linStepT_of_specs hd tab hL hI V P tabs ha hCJ htc hR hδ hηL hηLle (p j) (hgood j)
  have hmixEq : ∀ j, (1 - fwGamma δ K B) • ((R : ℝ) • evalPairL P tabs (p j)) +
      fwGamma δ K B • ((R : ℝ) • evalPairL P tabs (y j)) =
      (R : ℝ) • evalPairL P tabs (mixPairL γ (p j) (y j)) := by
    intro j
    rw [evalPairL_mix, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← hγ]
    push_cast
    congr 1 <;> congr 1 <;> ring
  have hmixGood : ∀ j, GoodPairL (mixPairL γ (p j) (y j)) := fun j =>
    goodPairL_mix hγ0 hγ1 (hgood j) (hlin j).1
  refine traj_near_minimizer hd P (P.tableFactor tab) hK hB hδ hδ1 hop (feasT P tabs Lv R) hdiam
    hbd (fun j => (R : ℝ) • evalPairL P tabs (p j)) (fun j => (R : ℝ) • evalPairL P tabs (y j))
    (smul_mem_feasT hRr ((hgood 0).mem_feasT P tabs)) (fun j => (hlin j).2) ?_ ?_ steps hk
  · intro j
    rw [hmixEq j]
    exact smul_mem_feasT hRr ((hmixGood j).mem_feasT P tabs)
  · intro j
    rw [hmixEq j]
    have hstep : p (j + 1) = compressPairT compress V P tabs (mixPairL γ (p j) (y j)) ηC := rfl
    rw [hstep]
    exact (compStepT_of_spec hd hC V P tabs ha hCJ htc hLv hR hξ hηC hηCle _ (hmixGood j)).2

/-- `b^c ≤ b'^C` for `1 ≤ b ≤ b'`, `c ≤ C` (local copy). -/
theorem pow_le_pow_of_le_le' {b b' c C : ℕ} (hb : 1 ≤ b) (hbb : b ≤ b') (hc : c ≤ C) :
    b ^ c ≤ b' ^ C :=
  (Nat.pow_le_pow_right hb hc).trans (Nat.pow_le_pow_left hbb C)

/-- **The size clauses, consumed: every representation built during the run is small.**  For fixed
table constants `(a, CJ, k₀)`, one constant `C` (before every input) such that on every problem,
every family of level tables with these constants and with bounds `(K, Ns, mm, B)` (`W = tabW`),
all rational parameters and **every step `j`**:
* the iterate has total size `≤ S = 2 Lv (n + W + Lv + ⌈1/ηC⌉ + 2)^C` (independent of `j`);
* at every level the contact objectives have total size
  `≤ O = (n + W + S (1 + sizeQ R) + ⌈|R|⌉ + 2 Lv + ⌈1/ηL⌉ + 2)^C` (`⌈|R|⌉` is the known radius);
* at every level the two oracle outputs have total size `≤ 2 (O + Lv + ⌈1/ηL⌉ + 2)^C`. -/
theorem repRunT_sizes (hd : 2 ≤ d) {rt : ℕ} (tab : LocalTable d rt)
    {compress : CompressProcT d} {linOracle : LinOracleProcT d} {contactInt : ContactIntProcT d}
    (hC : CompressSpecT hd compress) (hL : LinOracleSpecT linOracle)
    (hI : ContactIntSpecT hd tab contactInt) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (tabs : ℕ → PublicTable V d), (∀ t, TabConst a CJ k₀ (tabs t)) →
      ∀ (Lv K Ns mm B : ℕ), (∀ t, TabBound (tabs t) K Ns mm B) →
      ∀ (R γ ηL ηC : ℚ), 0 ≤ γ → γ ≤ 1 → 0 < ηL → 0 < ηC → ∀ j : ℕ,
      (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j).1.size +
          (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j).2.size ≤
        2 * Lv * (Fintype.card V + tabW d K Ns mm B + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ C ∧
      ∀ t : Fin Lv,
        (contactInt V P tabs Lv (scalePairL R
            (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j)) t ηL).1.size +
          (contactInt V P tabs Lv (scalePairL R
            (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j)) t ηL).2.size ≤
          (Fintype.card V + tabW d K Ns mm B +
            2 * Lv * (Fintype.card V + tabW d K Ns mm B + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ C * (1 + sizeQ R) +
            ⌈|R|⌉₊ + 2 * Lv + ⌈ηL⁻¹⌉₊ + 2) ^ C ∧
        ((linPairT contactInt linOracle V P tabs (scalePairL R
            (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j)) ηL).1 t).size +
          ((linPairT contactInt linOracle V P tabs (scalePairL R
            (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j)) ηL).2 t).size ≤
          2 * ((Fintype.card V + tabW d K Ns mm B +
            2 * Lv * (Fintype.card V + tabW d K Ns mm B + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ C * (1 + sizeQ R) +
            ⌈|R|⌉₊ + 2 * Lv + ⌈ηL⁻¹⌉₊ + 2) ^ C + Lv + ⌈ηL⁻¹⌉₊ + 2) ^ C := by
  have hC' := hC
  have hL' := hL
  obtain ⟨CC, hCs⟩ := hC a CJ k₀ ha hCJ
  obtain ⟨CL, hLs⟩ := hL
  obtain ⟨CI, hIs⟩ := hI a CJ k₀ ha hCJ
  refine ⟨max CC (max CI CL), ?_⟩
  intro V _ _ P tabs htc Lv K Ns mm B htab R γ ηL ηC hγ0 hγ1 hηL hηC j
  set D := max CC (max CI CL)
  have hCC : CC ≤ D := le_max_left _ _
  have hCI : CI ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : CL ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  set W := tabW d K Ns mm B
  set n := Fintype.card V
  have hgood := repIterT_good (contactInt := contactInt) hd hC' hL' V P tabs ha hCJ htc Lv R hγ0
    hγ1 hηL hηC
  -- iterates
  have hpS : ∀ j, (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j).1.size +
      (repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j).2.size ≤
      2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D := by
    intro j
    cases j with
    | zero => simp [repIterT]
    | succ j =>
      set p := repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j
      have hy : GoodPairL (linPairT contactInt linOracle V P tabs (scalePairL R p) ηL) := by
        refine ⟨fun t => ?_, fun t => ?_⟩
        · obtain ⟨a, g, -, -⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).1 t ηL hηL
          exact ⟨a, g⟩
        · obtain ⟨a, g, -, -⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).2 t ηL hηL
          exact ⟨a, g⟩
      have hmix := goodPairL_mix hγ0 hγ1 (hgood j) hy
      have lev : ∀ (m : LRep V d Lv), m.Good →
          LRep.size (fun t : Fin Lv => compress V P (tabs t) t (m t) ηC) ≤
            Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D := by
        intro m hm
        unfold LRep.size
        calc ∑ t : Fin Lv, (compress V P (tabs t) t (m t) ηC).size
            ≤ ∑ _t : Fin Lv, (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D := Finset.sum_le_sum fun t _ => by
              obtain ⟨-, -, hs, -⟩ := hCs V P (tabs t) t (m t) ηC hηC (htc t) (hm t).1 (hm t).2
              refine (hs K Ns mm B (htab t)).trans (pow_le_pow_of_le_le' (by omega) ?_ hCC)
              have := t.2
              omega
          _ = Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D := by simp
      have e1 := lev _ hmix.1
      have e2 := lev _ hmix.2
      show (compressPairT compress V P tabs _ ηC).1.size +
        (compressPairT compress V P tabs _ ηC).2.size ≤ _
      simp only [compressPairT]
      nlinarith
  have hp := hpS j
  set p := repIterT compress linOracle contactInt V P tabs Lv R γ ηL ηC j
  have hxS : (scalePairL R p).1.size + (scalePairL R p).2.size ≤
      2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D * (1 + sizeQ R) := by
    have h1 := LRep.size_scale_le R p.1
    have h2 := LRep.size_scale_le R p.2
    have h3 := Nat.mul_le_mul_right (1 + sizeQ R) hp
    simp only [scalePairL]
    nlinarith
  refine ⟨hp, fun t => ?_⟩
  obtain ⟨-, hsz⟩ := hIs V P tabs Lv (scalePairL R p) t ηL ⌈|R|⌉₊ hηL htc
    (LRep.adm_scale _ (hgood j).1.adm) (LRep.adm_scale _ (hgood j).2.adm)
    ((hgood j).gauge_scale_le R)
  have ht : (t : ℕ) < Lv := t.2
  have hO : (contactInt V P tabs Lv (scalePairL R p) t ηL).1.size +
      (contactInt V P tabs Lv (scalePairL R p) t ηL).2.size ≤
      (n + W + 2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D * (1 + sizeQ R) + ⌈|R|⌉₊ + 2 * Lv +
        ⌈ηL⁻¹⌉₊ + 2) ^ D :=
    (hsz K Ns mm B htab).trans (pow_le_pow_of_le_le' (by omega) (by omega) hCI)
  refine ⟨hO, ?_⟩
  obtain ⟨-, -, -, s1⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).1 t ηL hηL
  obtain ⟨-, -, -, s2⟩ := hLs V (contactInt V P tabs Lv (scalePairL R p) t ηL).2 t ηL hηL
  have o1 : (contactInt V P tabs Lv (scalePairL R p) t ηL).1.size ≤
      (n + W + 2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D * (1 + sizeQ R) + ⌈|R|⌉₊ + 2 * Lv +
        ⌈ηL⁻¹⌉₊ + 2) ^ D := by omega
  have o2 : (contactInt V P tabs Lv (scalePairL R p) t ηL).2.size ≤
      (n + W + 2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D * (1 + sizeQ R) + ⌈|R|⌉₊ + 2 * Lv +
        ⌈ηL⁻¹⌉₊ + 2) ^ D := by omega
  set O := (n + W + 2 * Lv * (n + W + Lv + ⌈ηC⁻¹⌉₊ + 2) ^ D * (1 + sizeQ R) + ⌈|R|⌉₊ + 2 * Lv +
        ⌈ηL⁻¹⌉₊ + 2) ^ D with hOdef
  have t1 := s1.trans (pow_le_pow_of_le_le' (by omega)
    (show (contactInt V P tabs Lv (scalePairL R p) t ηL).1.size + t + ⌈ηL⁻¹⌉₊ + 2 ≤
      O + Lv + ⌈ηL⁻¹⌉₊ + 2 by omega) hCL)
  have t2 := s2.trans (pow_le_pow_of_le_le' (by omega)
    (show (contactInt V P tabs Lv (scalePairL R p) t ηL).2.size + t + ⌈ηL⁻¹⌉₊ + 2 ≤
      O + Lv + ⌈ηL⁻¹⌉₊ + 2 by omega) hCL)
  show (linOracle V (contactInt V P tabs Lv (scalePairL R p) t ηL).1 t ηL).size +
    (linOracle V (contactInt V P tabs Lv (scalePairL R p) t ηL).2 t ηL).size ≤ _
  omega

end Run

end CritFPTAS
