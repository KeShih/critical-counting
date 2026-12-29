import CritFPTAS.CA1V2_P8_Interval
import CritFPTAS.CA1V2_P8_Weights

/-!
# CA-1 v2, P8. Row factors

Use the cube fields at unit coefficient. The remaining scalar coefficient
is constant with respect to the partial derivative. Once the finite spin
and status coordinates are fixed, only this scalar depends on the
interpolation point.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P8
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi
set_option maxHeartbeats 1200000

open D8 SC.Proj
set_option maxRecDepth 4096

section Field
variable {V : Type} [Fintype V] [DecidableEq V]

-- Primitive argument as in ConcreteCA1L_PROJ.
private theorem primitive_C2 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : ContDiff ℝ 2 (fun x => ∫ s in (0 : ℝ)..x, g s) := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g x) x :=
    fun x => (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hderiv : deriv (fun x => ∫ s in (0 : ℝ)..x, g s) = g := funext fun x => (hd x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, fun h => ?_, by rw [hderiv]; exact hg⟩
  exact absurd h (by simp)


private lemma smoothField (K : PhiConst2) (hh : ContDiff ℝ 2 K.hProm)
    (Q : Finset (V × V)) (y : V) (T : Finset V) (q : V × V) :
    ContDiff ℝ 2 (@SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) (WqT K y T) (fqT y) q) := by
  have hw (p : V × V) : ContDiff ℝ 2 (WqT K y T p) := by
    unfold WqT
    split
    · exact contDiff_const.sub hh
    · exact contDiff_const
  have hf (p : V × V) : ContDiff ℝ 2 (fqT y p) := by
    unfold fqT
    split
    · exact N2.thBump.contDiff_normed
    · exact minusBump.contDiff_normed
  have hl (p : V × V) : ContDiff ℝ 2 (SCCube.Lq (WqT K y T) (fqT y) p) :=
    contDiff_const.mul (hf p)
  have hg : ContDiff ℝ 2 (SCCube.Gq (WqT K y T) (fqT y) q) :=
    primitive_C2 (((hw q).sub (hl q)).of_le (by norm_num))
  unfold SCCube.k8Field
  split
  · refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
    exact ((contDiff_prod fun i _ => (hl i).comp (contDiff_apply ℝ (fun _ => ℝ) i)).mul
      (hg.comp (contDiff_apply ℝ (fun _ => ℝ) q))).mul
        (contDiff_prod fun i _ => (hw i).comp (contDiff_apply ℝ (fun _ => ℝ) i))
  · exact contDiff_const

private lemma field_mul (Q : Finset (V × V)) (W f : V × V → ℝ → ℝ) (c : ℂ) (q : V × V)
    (u : V × V → ℝ) :
    @SCCube.k8Field (V × V) _ ordVV Q (fun _ => c) W f q u =
      c * @SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) W f q u := by
  unfold SCCube.k8Field
  split <;> simp

private lemma mat_mul (Q : Finset (V × V)) (W f : V × V → ℝ → ℝ) (c : ℂ) (q e : V × V)
    (u : V × V → ℝ) :
    SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (V × V) _ ordVV Q (fun _ => c) W f) () q e u =
      c * (-SCCube.pderiv (@SCCube.k8Field (V × V) _ ordVV Q (fun _ => 1) W f q) e u) := by
  simp only [SCCube.Bmat, SCCube.pderiv]
  conv_lhs => enter [1,1,x]; rw [field_mul]
  rw [deriv_const_mul_field,mul_neg]

end Field

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private lemma cube_bound {F : (Dart x → ℝ) → ℂ} (hf : Continuous F) :
    BM (fun η => F (cube L p x η)) := by
  have h : Measurable (cube L p x) := by unfold cube Hid2.cube; fun_prop
  have hm (η) : cube L p x η ∈ Set.Icc 0 1 :=
    ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : Dart x → ℝ) 1) hf.continuousOn
  exact ⟨hf.measurable.comp h, max 0 M, le_max_left _ _,
    fun η => (hM _ (hm η)).trans (le_max_right _ _)⟩

private lemma phases_bound (q : Dart x) : BM (fun η => phase L p x η q) := by
  unfold phase Hid2.phases Hid2.phaseVal
  apply (BM.const _).mul
  exact ⟨by fun_prop, 1, zero_le_one, fun _ => by simp [Complex.norm_exp,Complex.mul_re]⟩

variable {u : ℂ}

private lemma output_sep (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm)
    (r : RowD) (D : SlotD x.V d) (pins : Mask d) (z : Pos (d-1)) (pm : Dart x → Bool)
    (R : ℂ → (Dart x → Bool) → ℂ) (hr : ∀ s, AnalyticAt ℂ (fun v => R v s) u) :
    Sep u (fun η v => output L p x η r D pins z pm (R v)) := by
  have hB (q e : Dart x) (Q : Finset (Dart x)) (y : x.V) (T : Finset x.V) :=
    cube_bound L p x (SCCube.continuous_pderiv (smoothField _ hh Q y T q) e).neg
  have hD (e : Dart x) :
      BM (fun η => -((deriv (D6.Grid L p x).hProm (cube L p x η e) : ℝ) : ℂ)) :=
    cube_bound L p x (F := fun u => -((deriv (D6.Grid L p x).hProm (u e) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        ((hh.continuous_deriv (by norm_num)).comp (continuous_apply e))).neg
  have hR (Q : Finset (Dart x)) (y : x.V) (T : Finset x.V) :
      BM (fun η => ((∏ i ∈ Q, SCCube.Lq (WqT (D6.Grid L p x) y T) (fqT y) i
        (cube L p x η i) : ℝ) : ℂ)) := by
    have hf (i : Dart x) : ContDiff ℝ 2 (fqT y i) := by
      unfold fqT
      split
      · exact N2.thBump.contDiff_normed
      · exact minusBump.contDiff_normed
    apply cube_bound L p x (F := fun u =>
      ((∏ i ∈ Q, SCCube.Lq (WqT (D6.Grid L p x) y T) (fqT y) i (u i) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      continuous_const.mul ((hf i).continuous.comp (continuous_apply i)))
  simp only [output]
  split
  · unfold SCCube.k8Rt
    exact (Sep.right (hr pm)).mul (Sep.left (hR _ _ _))
  · simp only [mat_mul]
    exact (Sep.left ((phases_bound L p x _).sub (BM.const _))).mul
      ((Sep.right (hr pm)).mul (Sep.left (hB _ _ _ _ _)))
  · refine (Sep.left ((phases_bound L p x _).mul (collision L p x _))).mul ?_
    split
    · simp only [mat_mul]
      exact (Sep.right (hr pm)).mul (Sep.left (hB _ _ _ _ _))
    · split
      · refine (Sep.left (hD _)).mul ?_
        conv => enter [2,η,v]; rw [field_mul]
        exact (Sep.right ((hr _).sub (hr _))).mul
          (Sep.left (cube_bound L p x (smoothField _ hh _ _ _ _).continuous))
      · exact Sep.const _
  · exact Sep.const _


/-- Regularity of a single shortened layout, before the finite terminal
and spin choices. -/
def Good (D : SlotD x.V d) (sp : Stops d) (v : ℂ) : Prop :=
  let K := D6.Grid L p x
  ∀ st σ : Stops d,
    AnalyticAt ℂ (SCShort.z4DO_f K.Lblk K.bblk (T0D D) sp st σ) v ∧
    ∀ a : Bool, (∀ g z, AnalyticAt ℂ (fun w =>
      SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 g (T0D D) D.J sp st a σ w z) v) ∧
    (∀ g, AnalyticAt ℂ (SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 g
      (T0D D) D.J sp st a σ) v)

lemma good_real (hd : 2 ≤ d) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
    (D : SlotD x.V d) (sp : Stops d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Good L p x D sp t := by
  intro st σ
  have hd' : 2 ≤ d-1+1 := by omega
  exact ⟨real_forecast hd' hL hb _ _ _ _ ht, fun a =>
    ⟨fun g z => real_heat hd' hL hb _ _ _ _ ht _ _ _ _ _ _,
      fun g => real_link hd' hL hb _ _ _ _ ht _ _ _ _ _⟩⟩

private abbrev State := Finset x.V × Finset x.V × ((D6.hidden x L p).toV2.St → Bool)
private def state (η : Ω L p x) : State L p x := (η.1.1,η.1.2.1,η.1.2.2.1)
private def fixState (s : State L p x) (η : Ω L p x) : Ω L p x :=
  ((s.1,s.2.1,s.2.2,η.1.2.2.2),η.2)

private lemma byState {F : Ω L p x → ℂ → ℂ}
    (hf : ∀ s, Sep u (fun η => F (fixState L p x s η))) : Sep u F :=
  Sep.select (s := state L p x) (by unfold state; fun_prop)
    (A := fun s η => F (fixState L p x s η)) hf

private lemma pull {F : Ω L p x → ℂ → ℂ} (s : State L p x) (hf : Sep u F) :
    Sep u (fun η => F (fixState L p x s η)) := by
  induction hf with
  | atom ha hb => exact Sep.atom (ha.comp (by unfold fixState; fun_prop)) hb
  | add _ _ ih il => exact ih.add il

private lemma endpoint_sep (r : RowD) {F : Option ℕ → Ω L p x → ℂ → ℂ}
    (hf : ∀ g, Sep u (F g)) : Sep u (fun η v => endpoint x w r fun g => F g η v) := by
  unfold endpoint
  split
  · exact hf _
  · dsimp only
    split_ifs
    · exact (hf _).sub (hf _)
    · exact ((hf _).sub (hf _)).neg
    · exact Sep.const _


variable (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm)

private lemma heat_sep (D : SlotD x.V d) (o : Option (Stops d))
    (ho : ∀ sp, o = some sp → Good L p x D sp u) (pins : Mask d) (σ : Finset x.V)
    (g : Option ℕ) (z : Pos (d-1)) (pm : Dart x → Bool) :
    AnalyticAt ℂ (fun v => heat x (D6.Grid L p x) D (o.map (·, v)) pins σ g z pm) u := by
  cases o with
  | none => simp only [Option.map_none]; exact analyticAt_const
  | some sp =>
    simp only [heat, Option.map_some]
    exact (((ho sp rfl _ _).2 _).1 _ _).mul analyticAt_const

include hh in
private lemma depth (s : State L p x) (I : IRec2 d) (r : RowD) (i : D6.Index d x.t)
    (n : ℕ) (o : Option (Stops d)) (ho : ∀ sp, o = some sp → Good L p x (slot x w i n) sp u) :
    Sep u (fun η v => atDepth L p x w (fixState L p x s η) I r i n (o.map (·,v))) := by
  let e := fixState L p x s (basePoint L p x)
  have hd (η) : D6.observed x L p (fixState L p x s η).1 = D6.observed x L p e.1 := rfl
  have hs (η) : status L p x w (fixState L p x s η) i = status L p x w e i := rfl
  have hv (η) : vacancy L p x w (fixState L p x s η) r.pos = vacancy L p x w e r.pos := rfl
  have hl (v : ℂ) : layout x (D6.Grid L p x) (slot x w i n) (o.map (·, v)) =
      layout x (D6.Grid L p x) (slot x w i n) (o.map (·, 0)) := by cases o <;> rfl
  have hp (v : ℂ) : terminals x (D6.Grid L p x) (slot x w i n) (o.map (·, v)) =
      terminals x (D6.Grid L p x) (slot x w i n) (o.map (·, 0)) := by cases o <;> rfl
  simp only [atDepth,hd,hs,hv,hl,hp]
  split
  · apply Sep.right
    cases o with
    | none => simp only [Option.map_none]; exact analyticAt_const
    | some sp =>
      simp only [Option.map_some]
      split
      · exact analyticAt_const
      · exact analyticAt_const.mul (analyticAt_const.sub (ho sp rfl _ _).1)
  · apply Sep.right
    cases o with
    | none => simp only [Option.map_none]; exact analyticAt_const
    | some sp => exact ((ho sp rfl _ _).2 _).2 _
  · refine Sep.sum _ fun z _ => ?_
    split
    · refine endpoint_sep L p x w r fun g => ?_
      exact pull L p x s (output_sep L p x hh r _ _ _ _
        (fun v => heat x _ _ (o.map (·, v)) _ _ _ _) (heat_sep L p x _ o ho _ _ _ _))
    · exact Sep.const _


section Split
variable {α : Type} [MeasurableSpace α]
private lemma chooseConst (c : Prop) [Decidable c] {F G : α → ℂ → ℂ}
    (hf : Sep u F) (hg : Sep u G) :
    Sep u (fun η v => if c then F η v else G η v) := by
  split <;> assumption

private lemma u2 {A : ℕ → α → ℂ → ℂ} (hA : ∀ i, Sep u (A i))
    (ρ S ℓ N R : ℕ) (t : CTerm) :
    Sep u (fun η v =>
      (SC.KID.RowSplitKind.u2 (fun i => A i η v) ρ S ℓ N R).termVal 0 t) := by
  cases t <;> simp only [SC.KID.RowSplitKind.termVal]
  all_goals repeat' first | exact Sep.const _ | exact hA _ | apply Sep.sub | apply chooseConst

private lemma u4 {A : ℕ → α → ℂ → ℂ} (hA : ∀ i, Sep u (A i))
    (ρ ℓ R : ℕ) (t : CTerm) :
    Sep u (fun η v =>
      (SC.KID.RowSplitKind.u4 (fun i => A i η v) ρ ℓ R).termVal 0 t) := by
  cases t with
  | u4E g j =>
    cases g <;> simp only [SC.KID.RowSplitKind.termVal]
    all_goals repeat' first | exact Sep.const _ | exact hA _ | apply Sep.sub | apply chooseConst
  | _ => first | exact Sep.const _ | exact hA _
end Split

include hh in
private lemma before_sep (I : IRec2 d) (r : RowD) (i : D6.Index d x.t) :
    Sep u (fun η _ => before L p x w η I r i) := by
  refine byState L p x fun s => ?_
  let e := fixState L p x s (basePoint L p x)
  have hd (η) : D6.observed x L p (fixState L p x s η).1 = D6.observed x L p e.1 := rfl
  have hv (η) : vacancy L p x w (fixState L p x s η) r.pos = vacancy L p x w e r.pos := rfl
  have hf (η) : first L p x w (fixState L p x s η) = first L p x w e := rfl
  have hA (n : ℕ) := depth L p x w (u := u) hh s I r i n none (by simp)
  simp only [before,hd,hv,hf]
  split
  · exact Sep.const _
  · split
    · exact chooseConst _ (u4 hA _ _ _ _) (Sep.const _)
    · exact u4 hA _ _ _ _
    · exact Sep.const _
  · split
    · exact chooseConst _ (hA _) (Sep.const _)
    · split
      · exact chooseConst _ (u2 hA _ _ _ _ _ _) (Sep.const _)
      · exact u2 hA _ _ _ _ _ _

include hh in
lemma change_sep (a : Request x) (B : Mask d)
    (hg : Good L p x (tree x a) (stopped L x a B) u) :
    Sep u (fun η => D8.change L p x η a B) := by
  refine byState L p x fun s => ?_
  exact (depth L p x a.path hh s a.recd a.inc.1 a.idx a.inc.1.rho
    (some (stopped L x a B)) (by rintro _ h; cases h; exact hg)).sub
    (depth L p x a.path hh s a.recd a.inc.1 a.idx a.inc.1.rho none (by simp))

/-- Only the masks used with nonzero probability in a Walsh response
require regularity at the evaluation point. Taylor coefficients for the
low orders always use the separate real-point argument at zero. -/
def EffectiveAt (v : ℂ) : Prop :=
  ∀ a : Request x, possible L x a → ∀ D : Labels x, ∀ B ∈ (roots L x a).powerset,
    stoppedProb L x a D B ≠ 0 → Good L p x (tree x a) (stopped L x a B) v

variable (hd : 2 ≤ d) (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk)
  (hr : SCShort.ThDensOK L.block.thDens) (he : EffectiveAt L p x u)

include hd hL hb in
lemma effective_real {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    EffectiveAt L p x t :=
  fun _ _ _ _ _ _ => good_real L p x hd hL hb _ _ ht

include hh hd hL hb in
private lemma coeff (a : Request x) (B : Mask d) (b : ℕ) :
    BM (fun η => taylorCoef b (D8.change L p x η a B)) := by
  have hg := good_real L p x hd hL hb (tree x a) (stopped L x a B)
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  rw [Complex.ofReal_zero] at hg
  exact (change_sep L p x hh a B hg).taylor b

include hh hd hL hb hr in
private lemma low_sep (a : Request x) : Sep u (fun η => low L p x η a) := by
  unfold low
  refine Sep.sum _ fun b _ => (Sep.right (analyticAt_id.pow b)).mul (Sep.left ?_)
  refine BM.sum _ fun A _ => BM.mul ?_ (tests L p x hr a A b)
  unfold difference
  exact BM.sum _ fun B _ => (BM.const _).mul (coeff L p x hh hd hL hb a B b)

include hh hd hL hb he in
private lemma high_sep (a : Request x) (ha : possible L x a) :
    Sep u (fun η => high L p x η a) := by
  have hresp (D : Labels x) : Sep u (fun η => response L p x η a D) := by
    unfold response
    refine Sep.sum _ fun B hB => ?_
    by_cases hz : stoppedProb L x a D B = 0
    · simp only [hz, Complex.ofReal_zero,zero_mul]
      exact Sep.const _
    · unfold remainder
      refine (Sep.const _).mul ((change_sep L p x hh a B (he a ha D B hB hz)).sub ?_)
      exact Sep.sum _ fun b _ => Sep.atom (coeff L p x hh hd hL hb a B b) (analyticAt_id.pow b)
  unfold high
  simp only [div_eq_mul_inv]
  refine Sep.sum _ fun A _ => (Sep.left (bounded_read L p x _)).mul (Sep.mul ?_ (Sep.const _))
  exact Sep.sum _ fun D _ => (Sep.const _).mul (hresp D)

include hh hd hL hb hr he in
lemma deformation_sep (a : Request x) : Sep u (fun η => deformation L p x η a) := by
  refine byState L p x fun s => ?_
  classical
  let draw := D6.observed x L p (fixState L p x s (basePoint L p x)).1
  let rp := D6.actual x a.path L draw.status
  change Sep u (fun η v =>
    if a.inc.1.rho = D6.cap x a.path L rp a.idx ∧ possible L x a then
      low L p x (fixState L p x s η) a v + high L p x (fixState L p x s η) a v else 0)
  split
  · next ha =>
    exact pull L p x s ((low_sep L p x hh hd hL hb hr a).add
      (high_sep L p x hh hd hL hb he a ha.2))
  · exact Sep.const _

include hh hd hL hb hr he in
lemma scalar_sep (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (I : Part d x.t) :
    Sep u (fun η => localVal Q L p x w ρ η I) := by
  unfold localVal scalar
  refine (Sep.left (((replay L p x w Q ρ I).mul (cover L p x w I)).mul
    (bounded_emit L p x w I))).mul (Sep.listProd _ fun q => ?_)
  unfold row
  split
  · exact Sep.const _
  · refine (Sep.const _).mul ?_
    split
    · exact deformation_sep L p x hh hd hL hb hr he _
    · exact before_sep L p x w hh _ _ _

end CritFPTAS.CA1V2J.P8
end
