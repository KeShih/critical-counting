import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P13

/-!
# CA-1 v2, P15. Integrated forecast estimates

CA1V2JSelected.lean:166–167 and readout.md:45–50,72. The comparison is
read on the redraw and status table. The physical forecasts also use the
original spins. Independent extra tables do not change the redraw law.

The RD13 reduction is `read`. The N17 inputs are isolated by
`moments_of_row_conditions`. The promotion proof is in CA1V2_P15_Cuts.
The static-price cases `moments_of_length`, `moments_of_degree`, and
`moments_of_paid` do not require the cut and label hypotheses.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P15
open AH ReadoutAsm CA2 SC.Phi MeasureTheory Finset ConcreteD
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Measure

variable (L : Plan d) (p : Par) (x : Instc d)

/-- Projection of the redraw disintegration through the D7 product. -/
theorem redraw (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) :
    RD13L.RedrawDisint (μ L p x) (Hid2.spinLaw x.P)
      (fun η => η.1.2.1) (fun η => D6.environment x L p η.1) := by
  intro g B hB hg hm hs
  have hp := D7.sample_preserving L p x hd hK
  let a : D7.Extra L p x :=
    (fun _ => (0,0), fun _ _ => 0, fun _ => 0,
     fun _ => ⟨0,Nat.succ_pos _⟩, fun _ => ⟨0,Nat.succ_pos _⟩)
  have hf : Measurable (fun η : D6.Sample L p x => g η.2.1 (D6.environment x L p η)) :=
    hm.comp (measurable_prodMk_right (y := a))
  obtain ⟨hi, hb⟩ := (RD13L.N.disint_d6 d (SCB26.N.muPhi2_disint hd)
    x.V _ hK (D7.PS x) (D6.hidden x L p).toV2 (fun _ => le_max_left 1 _)).1 g B hB hg hf
    (by rw [D7.spinLaw_PS]; exact hs)
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map hp.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := (μ L p x).map Prod.fst))
  rw [hp.map_eq] at he
  exact he.ge.trans hb

/-- Both draws and the shared promotion table are finite coordinates. -/
private theorem observed_meas {β : Type} [MeasurableSpace β] (f : D6.Draw x → β) :
    Measurable (fun η : Ω L p x => f (D6.observed x L p η.1)) := by
  let X := D6.hidden x L p
  let read (q : Finset x.V × Finset x.V × (X.toV2.St → Bool)) :=
    f ⟨q.1,q.2.1,D6.statusOf x X q.2.2⟩
  have ht : Measurable (fun η : D6.Sample L p x => (η.1,η.2.1,η.2.2.1)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  exact (measurable_of_finite read).comp (ht.comp measurable_fst)

theorem env_meas (w : Word d x.t) (j k : ℕ) :
    Measurable (fun η => env L p x w η j k) :=
  observed_meas L p x (fun z => D6.Wenv x w L z j k)

theorem bs_meas (w : Word d x.t) (j : ℕ) (k : Fin d) :
    Measurable (fun η => bs L p x w η j k) :=
  observed_meas L p x (fun z => D6.Bsl x w L z j k)

/-- Supply the type parameters of the B comparison theorems. Only the
status indices and grid are read from this argument (B:742–758). -/
private def rowInstance (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) :
    InstA 0 (D6.Grid L p x) x.P x.t where
  Hc := (D6.Grid L p x).Hc
  Tag := Unit
  X := D6.hidden x L p
  Gn := ⟨∅,fun _ => ∅⟩
  Vl := valsOne 0 x.t _ Unit x.V
  Ci := ⟨fun _ _ _ _ => 0, fun _ _ _ => 0⟩
  certEv := fun _ _ _ _ => False
  prob := phiHidM2_isProb _ hK x.P hd (D6.hidden x L p).toV2 (fun _ => le_max_left 1 _)
    ⟨∅,fun _ => ∅⟩ ((valsOne (d := d) 0 x.t _ Unit x.V).toVals2 x.P.G)
    (fun q => obsOf (D6.Grid L p x).g (SCB25.permBare x.P q.1))
  degU := 0
  degZ := 0

/-- Preserve the exact cover prices used in D0.read13. -/
private theorem covers (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (z : Word d x.t → ℝ) :
    (D6.comparison L p x).WCover x.P (Adv.wcover_rows_proof (d := d)).choose ∧
    (D6.comparison L p x).BCover x.P (Adv.bcover_rows_proof (d := d)).choose
      (Adv.bcover_rows_proof (d := d)).choose_spec.choose z := by
  let A := rowInstance L p x hd hK
  let a : AtomA A := fun _ => (0,0)
  constructor
  · intro w hw σ τ j hj k hk
    exact Adv.wcover_rows_proof.choose_spec.2 A L.Cm L.Cp 1 (D0.roles d)
      (D6.rep x L A) w hw σ (τ,a) j hj k hk
  · intro w hw σ τ
    exact Adv.bcover_rows_proof.choose_spec.choose_spec.2.2 A L.Cm L.Cp 1 (D0.roles d)
      (D6.rep x L A) z w hw σ (τ,a)

/-- RD13 reads the measure and the two forecasts of the template. -/
private def forecastKit (Q : Quadrature d m) :
    Engine x.P Q x.t (H p x) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B where
  Ω := Ω L p x
  μ := μ L p x
  Name := Name L p x
  iv := iv L p x
  kind := kind L p x
  shape := shape L p x
  coef := coef Q L p x
  fore := fore L p x
  env := env L p x
  bs := bs L p x
  phi := phi Q L p x
  du := du L p x
  dz := dz L p x
  dom := dom L
  succ := fun _ _ _ _ _ _ => False
  delta := fun _ _ _ _ => 0
  sd := fun _ _ _ _ _ => 0
  E := ℂ
  u := 0
  v := 0
  op := fun _ _ _ _ => 0
  mark := fun _ _ _ _ _ _ _ _ _ => false
  scale := 1

end Measure

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "R₀" => (D0.rows hd ε)
local notation "S₀" => (D0.static17 hd ε)

/-- The tuned comparison uses the actual D5 maximum and the D0 tag loss. -/
theorem grid_ok : (D6.Grid L₀ p x).Ok := by
  have hy := D0.small_pos hd h
  have ha : 0 < (L₀).block.ε0 := div_pos hy (mul_pos (by norm_num) (D0.tagPrice_pos hd _))
  obtain ⟨_,_,_,he,_,hg,hh,hi,hj,hk,hl,hm,hn,_,_⟩ :=
    ConcreteCA1.L.K2TrueAt_ok hd (D0.early_pos hd h)
  exact ⟨⟨le_max_left _ _, Nat.lt_of_succ_le (le_max_right _ _), Nat.succ_pos _, le_rfl, ha⟩,
    (show 1 ≤ 8 by decide).trans (le_max_left _ _), le_rfl, he, hy, hg, hh, hi, hj, hk, hl, hm, hn,
    ConcreteCA1.L.M20At_spec ha _ (le_max_right _ _), le_rfl⟩

/-- The precise score inequality at the comparison in D6. -/
def Moment : Prop :=
  Probe2A5.N17R3 x.P x.t (fun _ => Hid2.spinLaw x.P) (Probe2A5.zWord x.P (D0.path hd ε))
    ((D6.comparison L₀ p x).score (S₀).choose_spec.choose)
    (S₀).choose_spec.choose_spec.choose (S₀).choose_spec.choose_spec.choose_spec.choose

/-- Lift RD13 through the status projection, including measurability of
both physical forecasts on the full product space. -/
theorem read (hok : OK (L₀).K ε p x) (hm : Moment hd Q ε h p x) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  have hK := grid_ok hd Q ε h p x
  obtain ⟨hs,hs'⟩ := RD13L.N.spinLaw_sub hd x.V x.P
  obtain ⟨hc,hc'⟩ := covers L₀ p x hd hK (Probe2A5.zWord x.P (D0.path hd ε))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hn,_⟩ := hok
  have h13 := (D0.read13 hd ε).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
  exact h13 x.V m x.P Q x.n x.T x.t hn _ _ _ _ _ _ (forecastKit L₀ p x Q).tpl
    (Finset x.V) (D6.Env L₀ p x) (D6.Index d x.t) (Hid2.spinLaw x.P)
    (fun η => η.1.2.1) (fun η => D6.environment x L₀ p η.1) (D6.comparison L₀ p x)
    hs hs' (redraw L₀ p x hd hK)
    (fun w hw η => D6.wdom x L₀ p hd w hw η.1)
    (fun w hw η => D6.bdom x L₀ p hd w hw η.1)
    (D6.n16 x L₀ p) hc hc' hm
    (fun w j k => ((D6.comparison_measurable x w L₀ p).1 j k).comp measurable_fst)
    (fun w j k => ((D6.comparison_measurable x w L₀ p).2 j k).comp measurable_fst)
    (env_meas L₀ p x) (bs_meas L₀ p x)

/-- N17 also suffices for any set of comparison rows increasing the
absolute baselines, for example when a static unit price is available. -/
theorem moment_of_rows (rp : Word d x.t → D6.Status x → D6.Rep x)
    (hok : ∀ w, (x.P.bareRun w).isSome → ∀ s, RepOK (P := x.P) R₀ w (rp w s))
    (h15 : ∀ w, (x.P.bareRun w).isSome → ∀ s,
      PerLevelN15 (P := x.P) (R₀).C15 (R₀).κ w (rp w s) (R₀).Cm (R₀).Cp)
    (hell : ∀ w, (x.P.bareRun w).isSome → ∀ s, ConcreteD4.EllOnS4 x.P (rp w s))
    (hle : ∀ w, (x.P.bareRun w).isSome → ∀ s σ i, i ∈ rowsV d x.t 1 (D0.roles d) →
      |bvR x.P (L₀).Cm (L₀).Cp w (D6.auxiliary x w L₀ s) σ i| ≤
        |bvR x.P (L₀).Cm (L₀).Cp w (rp w s) σ i|) :
    Moment hd Q ε h p x := by
  let A := rowInstance L₀ p x hd (grid_ok hd Q ε h p x)
  let r := fun w (z : StopsDat A.K A.X.toV2) (_ : AtomA A) => rp w (D6.statusOf x A.X z.1)
  obtain ⟨_,_,_,hc,hC,ht⟩ := (S₀).choose_spec.choose_spec.choose_spec.choose_spec
  have ht' := ht A r (fun w hw z _ => hok w hw (D6.statusOf x A.X z.1))
    (fun w hw z _ => h15 w hw (D6.statusOf x A.X z.1))
    (fun w hw z _ => hell w hw (D6.statusOf x A.X z.1))
  intro b hb w hw τ
  let a : AtomA A := fun _ => (0,0)
  refine le_trans ?_ ((ht' b hb w hw (τ,a)).trans ?_)
  · apply sum_le_sum
    intro σ _
    apply mul_le_mul_of_nonneg_left _ ((RD13L.N.spinLaw_sub hd x.V x.P).1 σ)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (hc b hb).le
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    simp only [RD13L.rowBr,D6.comparison,D6.staticWith,Adv.ofStatic,range_zero,sum_empty,add_zero]
    exact sq_le_sq.mpr (hle w hw (D6.readStatus x L₀ p τ) σ i hi)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left ((D0.path_bounds hd ε).1 x.V x.P.GS x.P.GS_degree_le
        (SCGreen.barePath x.P w).reverse) _) (hC b hb))

open SCLevelsN1518

/-- The first level estimate is proved at the original cap. Only the
upper truncation error changes in the passage to the tuned cap. -/
theorem level_bounds (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (rp : D6.Rep x)
    (hok : RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w rp)
    (hr : RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rp) :
    PerLevelN15 (P := x.P) (R₀).C15 (R₀).κ w rp (R₀).Cm (R₀).Cp ∧
      ConcreteD4.PerLevelN18 x.P (D0.perLevel hd) w rp := by
  obtain ⟨h15,h18⟩ := (D0.joint hd).choose_spec.choose_spec.2.2 x.P w hw rp hok hr
  refine ⟨?_,h18⟩
  intro ν hν hν1 hac n o r
  apply le_trans _ (h15 ν hν hν1 hac n o r)
  refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (hν σ)
  exact SCLevels.lv_mono d x.V x.P.GS (bbOf x.P w) x.t (R₀).Cm D0.initialCap
    (D0.cap hd ε) (Nat.le_add_right _ _) rp.F r (ellC rp) i σ

/-- Integrability on the product needs no row-count hypothesis.
The same finite projection works for arbitrary rates in both moments. -/
private theorem observed_integrable (L : Plan d) (f : D6.Draw x → ℝ) :
    Integrable (fun η : Ω L p x => f (D6.observed x L p η.1)) (μ L p x) := by
  let X := D6.hidden x L p
  let read (q : Finset x.V × Finset x.V × (X.toV2.St → Bool)) :=
    ‖f ⟨q.1,q.2.1,D6.statusOf x X q.2.2⟩‖
  exact Integrable.of_bound (observed_meas L p x f).aestronglyMeasurable
    (univ.sup' univ_nonempty read) (ae_of_all _ fun η =>
      le_sup' read (mem_univ (η.1.1,η.1.2.1,η.1.2.2.1)))

theorem r19_integrable (L : Plan d) (b c : ℝ) :
    Integrable (fun η => bareE x.P Q x.n x.T x.t
      (fun w _ => Real.exp (c * winSumW x.t b (env L p x w η)))) (μ L p x) :=
  observed_integrable p x L (fun z => bareE x.P Q x.n x.T x.t
      (fun w _ => Real.exp (c * winSumW x.t b (D6.Wenv x w L z))))

theorem b26_integrable (L : Plan d) (c : ℝ) :
    Integrable (fun η => bareE x.P Q x.n x.T x.t
      (fun w _ => Real.exp (c * bslSumW x.t (bs L p x w η)))) (μ L p x) :=
  observed_integrable p x L (fun z => bareE x.P Q x.n x.T x.t
      (fun w _ => Real.exp (c * bslSumW x.t (D6.Bsl x w L z))))

/-! ## Row counts at fixed length and offset -/

def role {t : ℕ} : D6.Index d t → Fin (D0.roles d) ⊕ Fin d
  | .inl a => .inl a.2.2.2
  | .inr a => .inr a.2

theorem role_inj {t : ℕ} (i j : D6.Index d t) (hs : i.st = j.st)
    (hn : i.len = j.len) (ho : i.off = j.off) (hr : role i = role j) : i = j := by
  cases i <;> cases j <;> simp only [role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hr
  · exact congrArg Sum.inl (Prod.ext (Fin.ext hs)
      (Prod.ext (Fin.ext hn) (Prod.ext (Fin.ext ho) hr)))
  · exact congrArg Sum.inr (Prod.ext (Fin.ext hs) hr)

/-- The paid layers use one row per start and per role or direction. -/
theorem count_layer {t n o : ℕ} (s : Finset (D6.Index d t))
    (hs : ∀ i ∈ s, i.len = n ∧ i.off = o) :
    s.card ≤ (t+1) * (D0.roles d + d) := by
  let f : D6.Index d t → Fin (t+1) × (Fin (D0.roles d) ⊕ Fin d)
    | .inl a => (a.1,.inl a.2.2.2)
    | .inr a => (a.1,.inr a.2)
  have h (i : D6.Index d t) : (f i).1.val = i.st ∧ (f i).2 = role i := by
    cases i <;> exact ⟨rfl,rfl⟩
  have hi : Set.InjOn f (s : Set (D6.Index d t)) := by
    intro i hi j hj he
    apply role_inj i j _ ((hs i hi).1.trans (hs j hj).1.symm)
      ((hs i hi).2.trans (hs j hj).2.symm)
    · rw [← (h i).2,← (h j).2,he]
    · rw [← (h i).1,← (h j).1,he]
  simpa using (card_le_card_of_injOn f (fun _ _ => mem_univ _) hi)

/-- The fill rule places the slot at the requested pivot. -/
theorem fill_pos (w : Word d x.t) (a : D6.Window d x.t) (b : D6.Label d)
    (he : D6.fill x w a = some b) : b.1 = a.1.val + a.2.2.1.val := by
  let j := a.1.val + a.2.2.1.val
  cases hr : D6.request x w a with
  | some c =>
    have hcb : c = b := Option.some.inj (by simpa [D6.fill, hr] using he)
    subst c
    unfold D6.request at hr
    dsimp only at hr
    split at hr
    · cases hk : D6.atFin d (a.2.2.2.val % (d+2)) with
      | none => simp [hk] at hr
      | some k =>
        simp only [hk,Option.bind_some] at hr
        split at hr
        · exact (congrArg Prod.fst (Option.some.inj hr)).symm
        · contradiction
    · contradiction
  | none =>
    let a' := (List.finRange d).find? fun k => decide (k ∈ D6.sides x w j)
    have h' : a'.map (j, ·) = some b := by simpa only [D6.fill,hr,Option.orElse] using he
    obtain ⟨k,_,hk⟩ := Option.map_eq_some_iff.mp h'
    exact (congrArg Prod.fst hk).symm

theorem book_pos (w : Word d x.t) (s : D6.Status x) (L : Plan d)
    (i : D6.Index d x.t) (hi : i ∈ rowsL (D6.auxiliary x w L s)) :
    (D6.auxiliary x w L s).F.pos i = i.st + i.off := by
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 :=
    of_decide_eq_false (mem_filter.mp hi).2
  change ((D6.book x w i).map Prod.fst).getD i.st = _
  rw [D6.book_weight] at hn
  rw [D6.book_active x w i hn]
  cases i with
  | inr a => rfl
  | inl a =>
    simp only [D6.placed] at hn ⊢
    cases he : D6.fill x w a with
    | none => rw [he] at hn; exact (hn rfl).elim
    | some b => exact fill_pos x w a b he

/-- Pivot multiplicity in RepOK. This includes filled vacancies, as well
as the directional slots. -/
theorem multiplicity (w : Word d x.t) (s : D6.Status x) (L : Plan d)
    (n o j : ℕ) :
    let rp := D6.auxiliary x w L s
    ∑ i ∈ (rowsL rp).filter (fun i => i.len = n ∧ i.off = o),
      Probe3LEVELS.ind (rp.F.pos i = j) ≤ (D0.copies d : ℝ) := by
  classical
  intro rp
  let J := (rowsL rp).filter (fun i => i.len = n ∧ i.off = o)
  let S := J.filter (fun i => rp.F.pos i = j)
  have he (i : D6.Index d x.t) (hi : i ∈ S) :
      i.len = n ∧ i.off = o ∧ i.st + i.off = j := by
    obtain ⟨hi', hpos⟩ := mem_filter.mp hi
    obtain ⟨hi'', hl, ho⟩ := mem_filter.mp hi'
    exact ⟨hl,ho,(book_pos x w s L i hi'').symm.trans hpos⟩
  have hinj : Set.InjOn role (S : Set (D6.Index d x.t)) := by
    intro i hi i' hi' hrole
    obtain ⟨hl,ho,hj⟩ := he i hi
    obtain ⟨hl',ho',hj'⟩ := he i' hi'
    exact role_inj i i' (by omega) (hl.trans hl'.symm) (ho.trans ho'.symm) hrole
  have hcard : S.card ≤ D0.roles d + d := by
    simpa using (card_le_card_of_injOn role (fun _ _ => mem_univ _) hinj)
  have hc : D0.roles d + d ≤ D0.copies d := by
    unfold D0.copies
    rw [Nat.add_mul,Nat.mul_add]
    omega
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := by
      conv_rhs => rw [show S = J.filter (fun i => rp.F.pos i = j) from rfl, sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hj : rp.F.pos i = j <;> simp [Probe3LEVELS.ind, hj]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard.trans hc

/-! ## Static unit comparison for a layer covered by the path price -/

/-- Use every slot as a unit comparison, keeping the same row type.
This comparison is used only under a sufficient bound on the count. -/
private def units (w : Word d x.t) (s : D6.Status x) : D6.Rep x where
  F := D6.frame x w (D6.book x w) s
  ell _ _ := 0
  short _ := false
  stat _ := true

private theorem no_levels (w : Word d x.t) (s : D6.Status x) :
    rowsL (units x w s) = ∅ := by
  classical
  simp [rowsL, units]

/-- Sufficient budget for the direct comparison, including the slots of
length zero. The factor in front of the path cost is part of D0.coeff3. -/
def Paid (w : Word d x.t) : Prop :=
  (((x.t+1) * (D0.roles d + d) : ℕ) : ℝ) ≤
    ((D0.copies d : ℝ) * (2 * (((d : ℝ) + 2) * (4 * d)))) *
      D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t)

/-- The path price is at least one by the N5 summand. -/
theorem row_path_one (l : List x.V) : 1 ≤ D0.rowPath hd x.V x.P.GS l :=
  le_add_of_le_of_nonneg (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le l)
    (zero_le_one.trans (((D0.uniform_n1 hd).choose_spec.choose_spec.1.choose_spec.choose_spec.2
      x.V x.P.GS x.P.GS_degree_le).1 l))

/-- At small horizons the budget suffices on every path. -/
theorem paid_of_length (ht : x.t+1 ≤ D0.copies d) (w : Word d x.t) : Paid hd x w := by
  have hR : D0.roles d + d ≤ 2 * ((d + 2) * (4 * d)) := by
    unfold D0.roles
    nlinarith
  have hprice : (x.t+1) * (D0.roles d + d) ≤ D0.copies d * (2 * ((d + 2) * (4 * d))) :=
    Nat.mul_le_mul ht hR
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (row_path_one hd x _))
  exact_mod_cast hprice

private theorem units_ok (w : Word d x.t) (s : D6.Status x) (hw : Paid hd x w) :
    RepOK (P := x.P) R₀ w (units x w s) := by
  classical
  dsimp only [RepOK, D0.rows, D0.rawRows]
  have hz := (zero_le_one.trans (row_path_one hd x (SCLevels.bbList (bbOf x.P w) x.t)))
  have h₀ (η : ℝ) (n : ℕ) := mul_nonneg
    (mul_nonneg (D0.coeff3_nonneg hd η) (Real.exp_pos (η * n)).le) hz
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [no_levels]
  · simp [no_levels]
  · intro n o j
    rw [no_levels, filter_empty, sum_empty]
    exact Nat.cast_nonneg _
  · intro η _ n o
    rw [no_levels, filter_empty, sum_empty]
    exact h₀ η n
  · intro η hη n o
    apply le_trans (Nat.cast_le.mpr (count_layer (n := n) (o := o) _
      (fun _ hi => (mem_filter.mp hi).2.2)))
    apply hw.trans
    apply mul_le_mul_of_nonneg_right _ hz
    apply le_trans _ (le_mul_of_one_le_right (D0.coeff3_nonneg hd η)
      (Real.one_le_exp (by positivity)))
    unfold D0.coeff3
    dsimp only
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
      ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  · simp [no_levels]

private theorem units_n15 (w : Word d x.t) (s : D6.Status x) :
    PerLevelN15 (P := x.P) (R₀).C15 (R₀).κ w (units x w s) (R₀).Cm (R₀).Cp := by
  intro ν hν hν1 hac n o r
  simp only [no_levels, filter_empty, sum_empty, mul_zero, sum_const_zero]
  have hkl := SCProb.kl_nonneg_of_le ν _ hν (SCLevels.muC_nonneg x.P.GS hd) hac
    (by rw [SCLevels.muC_sum x.P.GS hd,hν1])
  exact mul_nonneg (mul_nonneg (D0.perLevel_pos hd).le (Real.exp_pos _).le)
    (add_nonneg (zero_le_one.trans (SCLevels.zN5_ge_one x.P.GS hd x.P.GS_degree_le _)) hkl)

include hd in
private theorem units_dom (L : Plan d) (w : Word d x.t) (s : D6.Status x)
    (σ : Finset x.V) (i : D6.Index d x.t) :
    |bvR x.P L.Cm L.Cp w (D6.auxiliary x w L s) σ i| ≤
      |bvR x.P L.Cm L.Cp w (units x w s) σ i| := by
  have hp : SCStops.pD d ≤ 1 := by
    unfold SCStops.pD
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
  have h0 : 0 ≤ SCStops.pD d := by unfold SCStops.pD; positivity
  have hrow (r : ℕ) :
      |SCStops.pD d - SCLevels.rowT x.P.GS (bbOf x.P w)
        (D6.auxiliary x w L s).F i r (bv σ)| ≤ 1 := by
    have hy : 0 ≤ SCLevels.rowT x.P.GS (bbOf x.P w) (D6.auxiliary x w L s).F i r (bv σ) ∧
        SCLevels.rowT x.P.GS (bbOf x.P w) (D6.auxiliary x w L s).F i r (bv σ) ≤ 1 :=
      SCLevels.fcCut_mem x.P.GS hd _ _ _
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hy.1).trans hp, (sub_le_self _ h0).trans hy.2⟩
  have h1 : bvR x.P L.Cm L.Cp w (units x w s) σ i = 1 := by
    simp [bvR, fvR, RowRep.flat, units]
  rw [h1,abs_one]
  unfold bvR fvR
  split_ifs
  · exact abs_one.le
  · exact hrow _
  · exact hrow _

/-- Separate the geometric hypotheses from the estimate on the spin law.
The cap-independent fields of RepOK are common to both uses. -/
def Geometry (w : Word d x.t) (rp : D6.Rep x) : Prop :=
  RepOK (P := x.P) R₀ w rp ∧
  RepOK (P := x.P) (D0.rawRows hd D0.initialCap) w rp ∧
  RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
    (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd) rp

/-- Use the unit comparison when paid and the full retained-level
comparison elsewhere. -/
theorem moments_of_geometry (hok : OK (L₀).K ε p x)
    (hg : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → ∀ s,
      Geometry hd ε x w (D6.auxiliary x w L₀ s)) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  classical
  let rp := fun w s => if Paid hd x w then units x w s else D6.auxiliary x w L₀ s
  apply read hd Q ε h p x hok
  apply moment_of_rows hd Q ε h p x rp
  · intro w hw s
    unfold rp
    split
    · exact units_ok hd ε x w s ‹_›
    · exact (hg w hw ‹_› s).1
  · intro w hw s
    unfold rp
    split
    · exact units_n15 hd ε x w s
    · obtain ⟨_,hr,hl⟩ := hg w hw ‹_› s
      exact (level_bounds hd ε x w hw _ hr hl).1
  · intro w hw s
    unfold rp
    split
    · intro i hi
      rw [no_levels] at hi
      contradiction
    · exact D6.ell_on_S x w L₀ _ s
  · intro w hw s σ i _
    unfold rp
    split
    · exact units_dom hd x L₀ w s σ i
    · exact le_rfl

/-- Both integral bounds with the field constants on short horizons,
and more generally whenever the N3 price covers all unit comparisons. -/
theorem moments_of_paid (hok : OK (L₀).K ε p x)
    (hp : ∀ w, (x.P.bareRun w).isSome → Paid hd x w) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 :=
  moments_of_geometry hd Q ε h p x hok fun w hw hn => (hn (hp w hw)).elim

theorem moments_of_length (ht : x.t+1 ≤ D0.copies d) (hok : OK (L₀).K ε p x) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 :=
  moments_of_paid hd Q ε h p x hok fun w _ => paid_of_length hd x ht w

/-! ## Admissibility of the booked cuts

Adapt the forward restriction and shortening arguments from
ConcreteCA1S2RowsN_forward, ConcreteCA1S2RowsStopping and
ConcreteCA1S2RowsN_mark to D6's chosen encodings and marks.
-/

section Cuts
open SCCutsPre SCCutsPivot.N.cut_piv_aux SCLevels SCTransport
open SCCutsPre.N.cut_ext_aux SCCutsPre.N.cut_bal_aux

theorem forward (a u : x.V) (hau : x.P.GS.Adj a u) :
    IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u (some a)
      (D6.originalDepth x u) (D6.originalWeight x u) (D6.forward x a u) := by
  let T := D6.original x u
  let F := D6.forward x a u
  have ho := (D6.original_spec x hd u).1
  have hs : F.S ⊆ T.S := filter_subset _ _
  have hp : F.P ⊆ T.P := filter_subset _ _
  have hmiss : ∀ γ ∈ F.S, missing d (some a) F γ ≤ missing d none T γ :=
    fun _ h => missing_fwdPart_le ho.cut h
  have hrel (γ : List (Fin (d + 1))) : relDepths d (some a) F γ ⊆ relDepths d none T γ := by
    apply union_subset_union <;> apply image_mono <;> intro w hw
    · obtain ⟨hw, he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hp hw, he⟩
    · obtain ⟨hw, he, hm⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hs hw, he, hm.trans_le (hmiss w hw)⟩
  refine ⟨isCut_fwdPart hau ho.cut, fun γ hγ => ho.geod γ (union_subset_union hs hp hγ),
    fun γ hγ r hr s hs' => ho.bal γ (hs hγ) r (hrel γ hr) s (hrel γ hs'),
    depthLe_fwdPart ho.cut ho.depth, le_trans ?_ ho.mass⟩
  unfold leafMass
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
    exact sum_le_sum fun γ hγ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmiss γ hγ)) (by positivity)

section Truncation
variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {pre : Option V} {T : Cut V d}

theorem stop_mass (hT : IsCut G d u pre T) {A : Finset (Wd d)} (ha : A ⊆ T.S) :
    leafMass d pre (stopAt T (A.image T.lab)) ≤
    leafMass d pre T + ∑ γ ∈ A, ((d : ℝ)⁻¹) ^ (2 * γ.length) := by
  let U := A.image T.lab
  have hsub : (stopAt T U).P ⊆ T.P ∪ A := by
    intro γ hγ
    obtain ⟨h,_,_,hh⟩ := mem_stopAt_P.mp hγ
    rcases mem_union.mp h with h|h
    · rcases hh with hh|hh
      · exact mem_union_left _ hh
      · obtain ⟨δ,hδ,he⟩ := mem_image.mp hh
        exact mem_union_right _ (hT.inj (ha hδ) h he ▸ hδ)
    · exact mem_union_left _ h
  have hp := sum_le_sum_of_subset_of_nonneg (f := fun γ => ((d : ℝ)⁻¹) ^ (2 * γ.length))
    hsub (fun _ _ _ => by positivity)
  rw [sum_union (Disjoint.mono (by exact Finset.Subset.refl _) ha hT.disj.symm)] at hp
  unfold leafMass
  rw [add_right_comm (∑ γ ∈ T.P, _)]
  refine add_le_add hp ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (stopAt_S_sub (T0 := T) (U := U)) (fun _ _ _ => by positivity))
  exact le_of_eq (sum_congr rfl fun γ hγ => by rw [stopAt_missing hT hγ])

theorem trunc_stop (hT : IsCut G d u pre T) {r : ℕ} (hr : 0 < r) :
    truncCut T r = stopAt T ((T.S.filter (fun γ => γ.length = r)).image T.lab) := by
  let U := (T.S.filter (fun γ => γ.length = r)).image T.lab
  have hu (γ : Wd d) (hγ : γ ∈ T.S) : T.lab γ ∈ U ↔ γ.length = r := by
    constructor
    · intro h
      obtain ⟨δ,hδ,he⟩ := mem_image.mp h
      rw [← hT.inj (mem_filter.mp hδ).1 hγ he]
      exact (mem_filter.mp hδ).2
    · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨hγ,h⟩)
  have hs (γ : Wd d) : γ ∈ (stopAt T U).S ↔ γ ∈ T.S ∧ γ.length < r := by
    rw [mem_stopAt_S]
    constructor
    · rintro ⟨hγ,h⟩
      refine ⟨hγ,lt_of_not_ge fun he => ?_⟩
      have hl := List.length_take_of_le (l := γ) he
      have ht : γ.take r <+: γ := List.take_prefix r γ
      exact h _ ht (List.ne_nil_of_length_pos (hl.symm ▸ hr))
        ((hu _ (SCCutsPre.prefix_mem_S hT _ hγ _ ht)).mpr hl)
    · rintro ⟨hγ,h⟩
      exact ⟨hγ,fun δ hδ _ he => (ne_of_lt (hδ.length_le.trans_lt h))
        ((hu δ (SCCutsPre.prefix_mem_S hT _ hγ _ hδ)).mp he)⟩
  have eS : (truncCut T r).S = (stopAt T U).S := by
    ext γ
    exact mem_filter.trans (hs γ).symm
  have eP : (truncCut T r).P = (stopAt T U).P := by
    ext γ
    change γ ∈ (T.P.filter (fun q => q.length ≤ r)) ∪ T.S.filter (fun q => q.length = r) ↔ _
    rw [mem_union, mem_filter, mem_filter]
    have hc := stopAt_isCut (U := U) hT
    constructor
    · intro h
      have hm : γ ∈ T.S ∪ T.P := h.elim (fun g => mem_union_right _ g.1)
        (fun g => mem_union_left _ g.1)
      have hn : γ ≠ [] := by
        rintro rfl
        exact h.elim (fun g => disjoint_left.mp hT.disj hT.root_mem g.1)
          (fun g => hr.ne g.2)
      have hg := (mem_stopAt_SP_iff_of_ne_nil (U := U) hT hn).mpr
        ⟨hm,(hs _).mpr ⟨hT.par_mem γ hm hn,by rw [List.length_dropLast]; omega⟩⟩
      rcases mem_union.mp hg with hg|hg
      · obtain ⟨hg,hl⟩ := (hs _).mp hg
        exact (h.elim (fun g => disjoint_left.mp hT.disj hg g.1) (fun g => hl.ne g.2)).elim
      · exact hg
    · intro h
      obtain ⟨hm,hn,_,hp⟩ := mem_stopAt_P.mp h
      have hl := ((hs _).mp (hc.par_mem γ (mem_union_right _ h) hn)).2
      rw [List.length_dropLast] at hl
      rcases mem_union.mp hm with hm|hm
      · exact Or.inr ⟨hm, (hu γ hm).mp (hp.resolve_left (disjoint_left.mp hT.disj hm))⟩
      · exact Or.inl ⟨hm,by omega⟩
  exact congrArg₂ (fun s p => Cut.mk (d := d) s p T.lab) eS eP

theorem trunc_mass (hd : 2 ≤ d) (hg : ∀ z, G.degree z ≤ d+1) (hT : IsCut G d u pre T)
    {r : ℕ} (hr : 0 < r) :
    leafMass d pre (truncCut T r) ≤ leafMass d pre T + 2 * ((d : ℝ)⁻¹) ^ r := by
  let A := T.S.filter (fun γ => γ.length = r)
  have hcard : A.card ≤ 2 * d ^ r := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    apply le_trans _ ((card_desc_le (by omega) hg hT [] m).trans (by rw [hm]))
    apply card_le_card
    intro γ hγ
    obtain ⟨hγ,hl⟩ := mem_filter.mp hγ
    exact mem_filter.mpr ⟨mem_union_left _ hγ,List.nil_prefix,by simpa using hl.trans hm⟩
  rw [trunc_stop hT hr]
  apply (stop_mass hT (show A ⊆ T.S from filter_subset _ _)).trans
  apply add_le_add le_rfl
  calc
    _ = (A.card : ℝ) * ((d : ℝ)⁻¹) ^ (2*r) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2]
    _ ≤ (2 * (d : ℝ) ^ r) * ((d : ℝ)⁻¹) ^ (2*r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by
      have hne : (d : ℝ) ^ r ≠ 0 := by positivity
      rw [two_mul r,pow_add,inv_pow,← mul_assoc,mul_assoc (2 : ℝ),mul_inv_cancel₀ hne,mul_one]

end Truncation

theorem shorter {V : Type} {T R Q : Cut V d}
    (h : IsShortening d T R) (g : IsShortening d R Q) : IsShortening d T Q := by
  have hh : T.S ∪ T.P ⊆ R.S ∪ R.P := union_subset (h.1.trans subset_union_left) h.2.1
  have hg : R.S ∪ R.P ⊆ Q.S ∪ Q.P := union_subset (g.1.trans subset_union_left) g.2.1
  exact ⟨h.1.trans g.1,h.2.1.trans hg,fun γ hγ => (h.2.2 γ hγ).trans (g.2.2 γ (hh hγ))⟩

/-- The initial cut already has D0's admissibility constant. The new
mass estimate after stopping and rebalancing tracks the extra factors. -/
theorem marked_cut (w : Word d x.t) (p : D6.Window d x.t) (a : D6.Label d) (u : x.V)
    (hu : D4.slotRoot x w a.1 a.2 = some u)
    (ha : x.P.GS.Adj (D6.vertex x w a.1) u)
    (hw : D6.weight x w (.inl p) (some a) < 1) :
    let v := D6.vertex x w a.1
    let W := D6.weight x w (.inl p) (some a)
    let R := D6.cut x w (.inl p) (some a)
    IsAdmCut x.P.GS d x.P.GS 4 (2 * ((SCCutsPre.p1 hd).choose + 3)) u
      (some v) (rIdx d W) W R ∧ IsShortening d R (D6.tree x w a) := by
  classical
  intro v W R
  let T := D6.tree x w a
  let C := 2 * ((SCCutsPre.p1 hd).choose + 3)
  have hd1 : 1 ≤ d := by omega
  have ht : IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u (some v)
      (D6.originalDepth x u) (D6.originalWeight x u) T := by
    simp only [T,D6.tree,hu]
    exact forward hd x v u ha
  let U := D6.marked x w (.inl p) a
  let Y := stopAt T U
  let r := rIdx d W
  let Z := truncCut Y r
  have heq : R = balCut d (some v) Z := by
    simp only [R,D6.cut, if_neg hw.ne]
    rfl
  rw [heq]
  have hm := D6.markSum_nonneg x w (.inl p) a
  have hv := SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u
  have he : W = V0c x.P.GS d u + D6.markSum x w (.inl p) a := by
    have ht' : W = min 1 (V0c x.P.GS d u + D6.markSum x w (.inl p) a) := by
      simp [W,D6.weight,hu,D6.originalWeight]
    exact ht'.trans (min_eq_right (le_of_not_gt fun h => hw.ne (ht'.trans (min_eq_left h.le))))
  have hW : 0 < W := by rw [he]; positivity
  have hcap : ((d : ℝ)⁻¹) ^ r ≤ W := SCCutsPre.N.cut_ext_aux.inv_pow_rIdx_le hd hW
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hcap
    exact hw.not_ge hcap
  have hy : IsCut x.P.GS d u (some v) Y := stopAt_isCut ht.cut
  have hz : IsCut x.P.GS d u (some v) Z := by
    unfold Z
    rw [trunc_stop hy hr]
    exact stopAt_isCut hy
  have hs : IsShortening d (balCut d (some v) Z) T := by
    refine shorter balCut_shortening (shorter ?_ (show IsShortening d Y T from
      ⟨stopAt_S_sub,stopAt_P_sub,fun _ _ => rfl⟩))
    unfold Z
    rw [trunc_stop hy hr]
    exact ⟨stopAt_S_sub,stopAt_P_sub,fun _ _ => rfl⟩
  refine ⟨⟨balCut_isCut hd1 hz,SCCutsPre.N.cut_ext_aux.isGeod_of_shortening hs ht.geod,balCut_isBal hd1 hz,
    balCut_depthLe hd1 (T := Z) ?_,?_⟩,hs⟩
  · constructor
    · intro γ hγ
      rcases mem_union.mp hγ with h|h
      · exact (mem_filter.mp h).2.trans (Nat.le_add_right _ _)
      · exact (mem_filter.mp h).2.le.trans (Nat.le_add_right _ _)
    · intro γ hγ _
      exact Nat.le_trans (mem_filter.mp hγ).2 (Nat.le_add_right _ _)
  · let A := T.S.filter (fun γ => 0 < D6.comparisons x w (.inl p) a γ)
    have hA : ∑ γ ∈ A, ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ D6.markSum x w (.inl p) a := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show A ⊆ T.S from filter_subset _ _)
        (fun _ _ _ => by positivity))
      exact sum_le_sum fun γ hγ => le_mul_of_one_le_left (by positivity)
        (Nat.one_le_cast.mpr (mem_filter.mp hγ).2)
    have hY : leafMass d (some v) Y ≤
        ((SCCutsPre.p1 hd).choose : ℝ) * V0c x.P.GS d u + D6.markSum x w (.inl p) a :=
      (stop_mass ht.cut (show A ⊆ T.S from filter_subset _ _)).trans (add_le_add ht.mass hA)
    have hZ := (trunc_mass hd x.P.GS_degree_le hy hr).trans
      (add_le_add hY (mul_le_mul_of_nonneg_left hcap (by norm_num)))
    apply (balCut_leafMass_le hd x.P.GS_degree_le hz).trans
    apply (mul_le_mul_of_nonneg_left hZ (by norm_num : (0:ℝ) ≤ 2)).trans
    change _ ≤ (C : ℝ) * W
    unfold C
    push_cast
    rw [he]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) ((SCCutsPre.p1 hd).choose)) hm]

theorem chosen_slot (w : Word d x.t) (i : D6.Index d x.t)
    (hn : D6.weight x w i (D6.book x w i) ≠ 1) :
    ∃ (a : D6.Label d) (u : x.V), D6.book x w i = some a ∧
      D4.slotRoot x w a.1 a.2 = some u ∧ a.1 ≤ x.t := by
  cases ha : D6.book x w i with
  | none => rw [ha] at hn; exact (hn rfl).elim
  | some a =>
    rw [ha] at hn
    cases hu : D4.slotRoot x w a.1 a.2 with
    | none => simp [D6.weight,hu] at hn
    | some u =>
      refine ⟨a,u,rfl,hu,?_⟩
      cases i with
      | inr q =>
        cases (show (q.1.val,q.2) = a from Option.some.inj ha)
        exact Nat.le_of_lt_succ q.1.isLt
      | inl q =>
        have hh : D6.fill x w q = some a := by
          simp only [D6.book] at ha
          split at ha
          · contradiction
          · exact ha
        rw [fill_pos x w q a hh]
        by_contra h
        have hempty : D6.sides x w (q.1.val + q.2.2.1.val) = ∅ := by
          ext k
          simp [D6.sides,D6.realSide,trace,h]
        rw [D6.fill_empty x w q hempty] at hh
        contradiction

theorem chosen_adj (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (a : D6.Label d) (u : x.V) (hu : D4.slotRoot x w a.1 a.2 = some u) (hj : a.1 ≤ x.t) :
    x.P.GS.Adj (D6.vertex x w a.1) u ∧ (1 ≤ a.1 → u ≠ D6.vertex x w (a.1-1)) := by
  have hv : D6.vertex x w a.1 ∈ x.P.S := by
    rw [D6.vertex_eq x w hw]
    have hb := (bbOf_isBackbone x.P w hw).1
    rcases Nat.eq_zero_or_pos a.1 with hz | hp
    · rw [hz]
      exact (hb 0 ht).2.1
    · have hm := (hb (a.1 - 1) (by omega)).2.2
      rwa [Nat.sub_add_cancel hp] at hm
  cases hs : x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2 with
  | none =>
    change (x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2).bind
      (fun z => if z ∈ x.P.S then some z else none) = _ at hu
    rw [hs] at hu
    contradiction
  | some y =>
    have he : (if y ∈ x.P.S then some y else none) = some u := by
      change (x.P.slots (D6.vertex x w a.1) (D6.previous x w a.1) a.2).bind
        (fun z => if z ∈ x.P.S then some z else none) = _ at hu
      rw [hs] at hu
      exact hu
    split at he
    · rename_i hm
      cases he
      obtain ⟨ha,hp⟩ := x.P.slot_adj _ _ _ _ hs
      refine ⟨⟨ha,hv,hm⟩,?_⟩
      intro hj' he
      exact hp (by rw [D6.previous, if_neg (by omega),he])
    · contradiction

/-- The mass estimate needed to use the original Cadm also after marking.
The depth estimate at that constant follows from truncation alone. -/
def MarkedMass (w : Word d x.t) : Prop :=
  ∀ p : D6.Window d x.t, Idx13.valid (.inl p : D6.Index d x.t) →
    let i : D6.Index d x.t := .inl p
    let W := D6.weight x w i (D6.book x w i)
    W ≠ 1 →
    leafMass d (some (D6.vertex x w (i.st + i.off))) (D6.cut x w i (D6.book x w i)) ≤
      ((SCCutsPre.p1 hd).choose : ℝ) * W

private theorem window_depth (w : Word d x.t) (p : D6.Window d x.t) (a : D6.Label d)
    (hn : D6.weight x w (.inl p) (some a) ≠ 1) :
    DepthLe d (some (D6.vertex x w a.1)) (D6.cut x w (.inl p) (some a))
      (rIdx d (D6.weight x w (.inl p) (some a)) + (SCCutsPre.p1 hd).choose) := by
  simp only [D6.cut, if_neg hn]
  apply balCut_depthLe (by omega : 1 ≤ d)
  constructor
  · intro γ hγ
    rcases mem_union.mp hγ with h|h
    · exact (mem_filter.mp h).2.trans (Nat.le_add_right _ _)
    · exact (mem_filter.mp h).2.le.trans (Nat.le_add_right _ _)
  · intro γ hγ _
    exact Nat.le_trans (mem_filter.mp hγ).2 (Nat.le_add_right _ _)

/-- All active rows have the prescription and forward slot required in
N17. Only the mass field for marked windows uses the additional estimate. -/
theorem row_of_mass (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L s))
    (hm : 0 < i.len →
      leafMass d (some (D6.vertex x w (i.st + i.off))) (D6.cut x w i (D6.book x w i)) ≤
        ((SCCutsPre.p1 hd).choose : ℝ) * D6.weight x w i (D6.book x w i)) :
    RowOK x.P.GS d (bbOf x.P w) x.t 4 (SCCutsPre.p1 hd).choose 3 1
      (D6.auxiliary x w L s).F i ∧
    (let F := (D6.auxiliary x w L s).F
     IsShortening d (F.T i) (D6.forward x (bbOf x.P w (F.pos i)) (F.x i))) := by
  classical
  let rp := D6.auxiliary x w L s
  have hn : D6.weight x w i (D6.book x w i) ≠ 1 := of_decide_eq_false (mem_filter.mp hi).2
  obtain ⟨a,u,ha,hu,hj⟩ := chosen_slot x w i hn
  obtain ⟨hadj,hfw⟩ := chosen_adj x ht w hw a u hu hj
  have hpos : rp.F.pos i = a.1 := by
    change ((D6.book x w i).map Prod.fst).getD i.st = _
    rw [ha]
    rfl
  have hwu : V0c x.P.GS d u ≤ rp.F.W i ∧ rp.F.W i ≤ 1 := by
    have h1 : V0c x.P.GS d u ≤ 1 := min_le_left _ _
    change V0c x.P.GS d u ≤ D6.weight x w i (D6.book x w i) ∧
      D6.weight x w i (D6.book x w i) ≤ 1
    rw [ha]
    cases i with
    | inr q =>
      simp only [D6.weight,hu]
      exact ⟨le_rfl,h1⟩
    | inl p =>
      simp only [D6.weight,hu]
      exact ⟨le_min h1 (le_add_of_nonneg_right (D6.markSum_nonneg ..)),min_le_left _ _⟩
  have hadm : IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u
      (some (D6.vertex x w a.1)) (rp.F.R i) (rp.F.W i) (rp.F.T i) ∧
      IsShortening d (rp.F.T i) (D6.forward x (D6.vertex x w a.1) u) := by
    change IsAdmCut _ _ _ _ _ _ _ (rIdx d (D6.weight x w i (D6.book x w i)))
      (D6.weight x w i (D6.book x w i)) (D6.cut x w i (D6.book x w i)) ∧
      IsShortening d (D6.cut x w i (D6.book x w i)) (D6.forward x (D6.vertex x w a.1) u)
    have he := hpos.symm.trans (book_pos x w s L i hi)
    rw [ha] at hn ⊢
    cases i with
    | inr q =>
      simp only [D6.cut,if_neg hn]
      simp only [D6.weight,hu,D6.tree]
      exact ⟨forward hd x _ u hadj,Subset.rfl,subset_union_right,fun _ _ => rfl⟩
    | inl p =>
      have hw' : D6.weight x w (.inl p) (some a) < 1 := by
        apply lt_of_le_of_ne _ hn
        simp only [D6.weight,hu]
        exact min_le_left _ _
      obtain ⟨hc,hs⟩ := marked_cut hd x w p a u hu hadj hw'
      simp only [D6.tree,hu] at hs
      refine ⟨⟨hc.cut,hc.geod,hc.bal,window_depth hd x w p a hn,?_⟩,hs⟩
      have hmass := hm (mem_filter.mp (mem_filter.mp hi).1).2.1
      rw [ha] at hmass
      rw [he]
      exact hmass
  obtain ⟨hadm,hshort⟩ := hadm
  have hx : rp.F.x i = u := hadm.cut.root_lab
  constructor
  swap
  · change IsShortening d (rp.F.T i) (D6.forward x (bbOf x.P w (rp.F.pos i)) (rp.F.x i))
    rw [← D6.vertex_eq x w hw,hpos,hx]
    exact hshort
  change RowOK _ _ _ _ _ _ _ _ rp.F i
  rw [← D6.vertex_eq x w hw]
  refine ⟨hpos.le.trans hj, ?_, ?_, ?_, hwu.2, ?_, hadm.cut.root_mem, Nat.zero_le _⟩
  · rw [hx,hpos]; exact hadj
  · rw [hx,hpos]; exact hfw
  · rw [hx]; exact hwu.1
  · rw [hx,hpos]; exact hadm

theorem row_and_shortening (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (hm : MarkedMass hd x w) (L : Plan d) (s : D6.Status x) (i : D6.Index d x.t)
    (hi : i ∈ rowsL (D6.auxiliary x w L s)) :
    RowOK x.P.GS d (bbOf x.P w) x.t 4 (SCCutsPre.p1 hd).choose 3 1
      (D6.auxiliary x w L s).F i ∧
    (let F := (D6.auxiliary x w L s).F
     IsShortening d (F.T i) (D6.forward x (bbOf x.P w (F.pos i)) (F.x i))) := by
  classical
  apply row_of_mass hd x ht w hw L s i hi
  cases i with
  | inl a =>
    exact fun _ => hm a (mem_filter.mp (mem_filter.mp hi).1).2 (of_decide_eq_false (mem_filter.mp hi).2)
  | inr a => exact fun h => (Nat.lt_irrefl _ h).elim
end Cuts

/-! ## The common N3 price -/

def layer (d t n o : ℕ) :=
  (rowsV d t 1 (D0.roles d)).filter fun i => i.len = n ∧ i.off = o

/-- A single charge before booking. Both directional and ordinary rows
use this estimate, even if their original trees are empty. -/
def LayerPrice (w : Word d x.t) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n o : ℕ,
    ∑ i ∈ layer d x.t n o, D6.weight x w i (D6.placed x w i) ≤
      D0.coeff3 hd η * Real.exp (η * n) * D0.rowPath hd x.V x.P.GS
        (SCLevels.bbList (bbOf x.P w) x.t)

include hd in
theorem weight_nn (w : Word d x.t) (i : D6.Index d x.t) (l : Option (D6.Label d)) :
    0 ≤ D6.weight x w i l := by
  cases l with
  | none => exact zero_le_one
  | some a =>
    cases hs : D4.slotRoot x w a.1 a.2 with
    | none => simp [D6.weight,hs]
    | some u =>
      have hu := SCLevels.V0c_nonneg x.P.GS hd x.P.GS_degree_le u
      cases i with
      | inr q =>
        simp only [D6.weight,hs]
        exact hu
      | inl q =>
        simp only [D6.weight,hs]
        exact le_min zero_le_one (add_nonneg hu (D6.markSum_nonneg ..))

/-- Completion of a promoted cut at one of the two upper caps. -/
def Completed (cp : ℕ) (w : Word d x.t) (rp : D6.Rep x) : Prop :=
  let rc := D0.rawRows hd cp
  ∀ i ∈ rowsL rp, ([] : SCLevels.Wd d) ∈ (SCLevels.treeP (rp.F.T i) (rp.F.y i) (rp.F.pm i)
      (Geo3.rhoN4 x.P.GS (bbOf x.P w) (rp.F.R i) rc.Cm cp x.t (rp.F.pos i))).S →
    ∃ Tc : SCCutsPre.Cut x.V d,
      SCCutsPre.IsAdmCut x.P.GS d x.P.GS rc.K₂ rc.C₂ (rp.F.x i) none
        (SCTransport.rIdx d (SCLevels.vAct x.P.GS (bbOf x.P w) x.t rc.Cm cp rp.F i))
        (SCLevels.vAct x.P.GS (bbOf x.P w) x.t rc.Cm cp rp.F i) Tc ∧
      SCCutsPre.CutEq d (SCCutsPre.fwdPart d Tc (bbOf x.P w (rp.F.pos i)))
        (SCLevels.treeP (rp.F.T i) (rp.F.y i) (rp.F.pm i)
          (Geo3.rhoN4 x.P.GS (bbOf x.P w) (rp.F.R i) rc.Cm cp x.t (rp.F.pos i)))

/-- The static rows are a sub-sum of the same nonnegative weights,
since the booking rule assigns exactly weight one to each of them. -/
theorem rep_ok (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x) (cp : ℕ)
    (hm : MarkedMass hd x w) (hp : LayerPrice hd x w)
    (hc : Completed hd x cp w (D6.auxiliary x w L s)) :
    RepOK (P := x.P) (D0.rawRows hd cp) w (D6.auxiliary x w L s) := by
  classical
  let rp := D6.auxiliary x w L s
  have hprice (η : ℝ) (hη : 0 < η) (n o : ℕ) (S : Finset (D6.Index d x.t))
      (hS : S ⊆ layer d x.t n o) :
      ∑ i ∈ S, rp.F.W i ≤ D0.coeff3 hd η * Real.exp (η * n) *
        D0.rowPath hd x.V x.P.GS (SCLevels.bbList (bbOf x.P w) x.t) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS
      (fun i _ _ => weight_nn hd x w i (D6.book x w i))) ?_
    exact le_trans (le_of_eq (sum_congr rfl fun i _ => D6.book_weight x w i)) (hp η hη n o)
  dsimp only [RepOK,D0.rawRows]
  refine ⟨?_,fun _ _ => rfl, multiplicity x w s L, ?_, ?_, hc⟩
  · intro i hi
    have hr := (row_and_shortening hd x ht w hw hm L s i hi).1
    have hC : (SCCutsPre.p1 hd).choose ≤ (D0.rawRows hd cp).Cadm := by
      dsimp only [D0.rawRows]
      omega
    refine ⟨hr.pos_le,hr.adj,hr.fwd,hr.wlo,hr.whi,?_,hr.ymem,hr.ylen⟩
    exact ⟨hr.adm.cut,hr.adm.geod,hr.adm.bal,
      SCCutsPre.N.cut_ext_aux.depthLe_mono hr.adm.depth (Nat.add_le_add_left hC _),
      hr.adm.mass.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC)
        (weight_nn hd x w i (D6.book x w i)))⟩
  · intro η hη n o
    apply hprice η hη n o
    intro i hi
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hh⟩
  · intro η hη n o
    let S := (rowsV d x.t 1 (D0.roles d)).filter (fun i =>
      rp.stat i = true ∧ i.len = n ∧ i.off = o)
    have hS : S ⊆ layer d x.t n o := by
      intro i hi
      obtain ⟨hi,_,hh⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,hh⟩
    apply le_trans _ (hprice η hη n o S hS)
    change (S.card : ℝ) ≤ _
    rw [← mul_one (S.card : ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => le_of_eq
      (of_decide_eq_true (show decide (D6.weight x w i (D6.book x w i) = 1) = true from
        (mem_filter.mp hi).2.1)).symm

/-- Collect the cut and recording requirements in the order they enter
D0.joint and D0.static17. No change of cap is needed for the N3 price. -/
theorem geometry_of_cuts (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (s : D6.Status x)
    (hm : MarkedMass hd x w) (hp : LayerPrice hd x w)
    (hc : Completed hd x D0.initialCap w (D6.auxiliary x w L s))
    (hc' : Completed hd x (D0.cap hd ε) w (D6.auxiliary x w L s))
    (hr : RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd)
      (D6.auxiliary x w L s)) :
    Geometry hd ε x w (D6.auxiliary x w L s) :=
  ⟨rep_ok hd x ht w hw L s _ hm hp hc', rep_ok hd x ht w hw L s _ hm hp hc,hr⟩

/-! ## First retained levels -/

open SCLevels

/-- At each level it suffices to match the three signed differences
and the disjunction of their retention events. The first-time clauses
of the record interface are consequences of D6.gate_iff. -/
def LabelsAt (w : Word d x.t) (L : Plan d) (s : D6.Status x) : Prop :=
  let rp := D6.auxiliary x w L s
  let P := D0.geometry hd
  ∀ n o : ℕ,
    let J := winLongRows rp n o
    ∃ (Λ : ℕ → Type) (_ : ∀ l, Fintype (Λ l)) (_ : ∀ l, DecidableEq (Λ l))
      (Ls : ∀ l, LabLevel x.V d (Λ l))
      (lab : ∀ l, {y : {i // i ∈ J} × Fin 3 // l < rp.F.R y.1.1} → Λ l),
      (∀ l, D0.firstTest hd ≤ l → LabLevelOK x.P.GS d P (D0.walkLen hd) l
        (zN5 x.P.GS d (bbList (bbOf x.P w) x.t)) (Ls l)) ∧
      (∀ l, D0.firstTest hd ≤ l → ∀ y : {i // i ∈ J} × Fin 3, ∀ (hR : l < rp.F.R y.1.1), ∀ σ,
        rowS x.P.GS (bbOf x.P w) rp.F l (y.1.1, y.2) σ = (Ls l).S x.P.GS (lab l ⟨y, hR⟩) σ) ∧
      (∀ l, D0.firstTest hd ≤ l → ∀ (i : {i // i ∈ J}) (hR : l < rp.F.R i.1) σ,
        D6.testAt x w hd (D6.book x w) s i.1 σ l ↔
        ∃ k : Fin 3, isRetained ((Ls l).prox x.P.GS P.K0 l) ((Ls l).mR P.c0 l)
          (Real.exp (-D0.markLoss hd * l)) ((Ls l).S x.P.GS) (lab l ⟨(i,k),hR⟩) σ) ∧
      (∀ l, D0.firstTest hd ≤ l → ∀ α : Λ l,
        ((univ : Finset {y : {i // i ∈ J} × Fin 3 // l < rp.F.R y.1.1}).filter
          (fun y => lab l y = α)).card ≤ D0.labMult d)

theorem record_of_labels (w : Word d x.t) (L : Plan d) (s : D6.Status x)
    (hl : LabelsAt hd x w L s) :
    RowRecAt x.P.GS d x.t (bbOf x.P w) (D0.rawRows hd D0.initialCap)
      (D0.geometry hd) (D0.walkLen hd) (D0.labMult d) (D0.firstTest hd) (D0.markLoss hd)
      (D6.auxiliary x w L s) := by
  intro n o J
  obtain ⟨Λ,ft,de,Ls,lab,hok,hS,ht,hm⟩ := hl n o
  refine ⟨Λ,ft,de,Ls,lab,hok,?_,hS,?_,?_,hm⟩
  · intro i _ σ r hr hR
    apply lt_of_not_ge
    intro he
    obtain ⟨j,hj,hjr,_⟩ := (D6.gate_iff x w hd L (D6.book x w) s i σ hR).mp he
    exact hr.not_ge (hj.trans hjr)
  · intro r _ σ i hR he
    obtain ⟨l,hN,hlr,hl⟩ := (D6.gate_iff x w hd L (D6.book x w) s i.1 σ hR).mp he
    exact ⟨l,hN,hlr,(ht l hN i (hlr.trans_lt hR) σ).mp hl⟩
  · intro r hN σ y hR he hy
    have hg := (ht r hN y.1 hR σ).mpr ⟨y.2,hy⟩
    exact he.not_ge ((D6.gate_iff x w hd L (D6.book x w) s y.1.1 σ hR).mpr
      ⟨r,hN,le_rfl,hg⟩)

/-! ## Charging unit rows to missing slots -/

include hd in
theorem charge_deficient (v : x.V) (hv : x.P.GS.degree v ≤ d) :
    1 ≤ ((d : ℝ)+1) * SCCutsPre.V0c x.P.GS d v := by
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hdef : 1 ≤ ((d : ℝ)+1) * SCGen.degDefect x.P.GS d v := by
    unfold SCGen.degDefect
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hd1.ne']
    linarith [show (x.P.GS.degree v : ℝ) ≤ d by exact_mod_cast hv]
  apply hdef.trans
  apply mul_le_mul_of_nonneg_left _ hd1.le
  refine le_min ?_ ?_
  · unfold SCGen.degDefect
    exact sub_le_self _ (by positivity)
  have hg (u : x.V) : 0 ≤ SCPos0.posE x.P.GS d u + (Fintype.card x.V : ℝ)⁻¹ :=
    add_nonneg (SCPos0.posE_nonneg _ _ _) (by positivity)
  exact le_trans (SCCutsPre.N.cut_raw_aux.degDefect_le_cutCharge x.P.GS hd x.P.GS_degree_le v)
    (le_trans (le_add_of_nonneg_left (hg v))
      (SCTransport.v0b_le_Sop x.P.GS d _ (fun u =>
        add_nonneg (hg u) (SCLevels.cutCharge_nonneg x.P.GS hd x.P.GS_degree_le u)) v))

/-- Count deficient pivots in the successful path, including both ends. -/
def deficient (w : Word d x.t) : Finset ℕ :=
  (range (x.t+1)).filter fun j => x.P.GS.degree (bbOf x.P w j) ≤ d

theorem deficient_price (w : Word d x.t) (hw : (x.P.bareRun w).isSome) :
    ((deficient x w).card : ℝ) ≤ ((d : ℝ)+1) *
      D0.rowPath hd x.V x.P.GS (bbList (bbOf x.P w) x.t) := by
  let bb := bbOf x.P w
  let l := bbList bb x.t
  have he : l.toFinset = (range (x.t+1)).image bb := by ext u; simp [l, bbList]
  have hinj : Set.InjOn bb ↑(range (x.t+1)) := fun i hi j hj =>
    (bbOf_isBackbone x.P w hw).2 i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  have hsum : ∑ j ∈ range (x.t+1), SCCutsPre.V0c x.P.GS d (bb j) ≤
      D0.rowPath hd x.V x.P.GS l := by
    have hZ := ((D0.uniform_n1 hd).choose_spec.choose_spec.1.choose_spec.choose_spec.2
      x.V x.P.GS x.P.GS_degree_le).1 l
    apply le_add_of_le_of_nonneg _ (zero_le_one.trans hZ)
    apply le_add_of_nonneg_of_le
      (zero_le_one.trans (pcN1a_ge_one x.P.GS hd x.P.GS_degree_le l))
    rw [he,sum_image hinj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [mul_sum, ← mul_one ((deficient x w).card : ℝ), ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show deficient x w ⊆ range (x.t+1) from filter_subset _ _) (fun j _ _ =>
      mul_nonneg (by positivity) (V0c_nonneg x.P.GS hd x.P.GS_degree_le (bb j))))
  exact sum_le_sum fun j hj => charge_deficient hd x _ (mem_filter.mp hj).2

/-- Even on long paths, a positive fraction of deficient vertices can
cover all slot charges. -/
theorem paid_of_deficient (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (hf : (x.t+1) * (D0.roles d + d) ≤ (D0.roles d + 1) *
      (2 * ((d + 2) * (4 * d))) * (deficient x w).card) :
    Paid hd x w := by
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hf)
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (deficient_price hd x w hw) (Nat.cast_nonneg _))
  unfold D0.copies
  push_cast
  exact le_of_eq (by ring)

theorem moments_of_degree (hg : ∀ u, x.P.GS.degree u ≤ d) (hok : OK (L₀).K ε p x) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  apply moments_of_paid hd Q ε h p x hok
  intro w hw
  apply paid_of_deficient hd x w hw
  have he : deficient x w = range (x.t+1) := filter_true_of_mem fun _ _ => hg _
  rw [he,card_range,mul_comm (x.t+1)]
  apply Nat.mul_le_mul_right
  have hr : D0.roles d + d ≤ 2 * ((d + 2) * (4 * d)) := by
    unfold D0.roles
    nlinarith
  exact hr.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- Remaining geometric input for a path not covered by the static price.
The two completion assertions refer to the same rows with different caps. -/
structure RowConditions (L : Plan d) (w : Word d x.t) : Prop where
  mass : MarkedMass hd x w
  price : LayerPrice hd x w
  initial : ∀ s, Completed hd x D0.initialCap w (D6.auxiliary x w L s)
  tuned : ∀ s, Completed hd x (D0.cap hd ε) w (D6.auxiliary x w L s)
  labels : ∀ s, LabelsAt hd x w L s

theorem moments_of_row_conditions (hok : OK (L₀).K ε p x)
    (hr : ∀ w, (x.P.bareRun w).isSome → ¬ Paid hd x w → RowConditions hd ε x L₀ w) :
    R19Int x.P Q x.n x.T x.t (μ L₀ p x) (env L₀ p x) (L₀).K.c19 (L₀).K.C19 ∧
    B26Int x.P Q x.n x.T x.t (μ L₀ p x) (bs L₀ p x) (L₀).K.c26 (L₀).K.C26 := by
  apply moments_of_geometry hd Q ε h p x hok
  intro w hw hbudget s
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hok
  have r := hr w hw hbudget
  exact geometry_of_cuts hd ε x ht w hw L₀ s r.mass r.price (r.initial s) (r.tuned s)
    (record_of_labels hd x w L₀ s (r.labels s))

section Directional
open SCCutsPre

/-- The directional part of the N3 estimate does not require any contact
bounds. Adapt the missing-slot argument of ConcreteCA1S2RowsN_basic. -/
theorem no_slot (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j : ℕ) (hj : j ≤ x.t) (k : Fin d) (hn : D4.slotRoot x w j k = none) :
    x.P.GS.degree (bbOf x.P w j) ≤ d := by
  let bb := bbOf x.P w
  let S := (univ : Finset (Fin d)).erase k
  let prev := if j = 0 then none else some (bb (j-1))
  let f (i : Fin d) := (x.P.slots (bb j) prev i).toFinset
  have h : x.P.GS.neighborFinset (bb j) ⊆ insert (bb (j-1)) (S.biUnion f) := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    by_cases he : u = bb (j-1)
    · exact mem_insert.mpr (.inl he)
    have ha : prev ≠ some u := by
      unfold prev
      split
      · simp
      · exact fun e => he (Option.some.inj e).symm
    obtain ⟨i,hi⟩ := x.P.slot_cover (bb j) prev u hu.2.2 hu.1 ha (by
      intro e
      unfold prev at e
      split at e
      · rename_i ez
        rw [ez]
        obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp hw
        have hr : (SCGreen.barePath x.P w).reverse.head? = some x.P.root := by
          rw [List.head?_reverse]
          exact (SCGreen.bare_path_mass_spec x.P w bs hb).1.1
        unfold bb bbOf
        cases he' : (SCGreen.barePath x.P w).reverse with
        | nil => rfl
        | cons y l =>
          rw [he'] at hr
          exact Option.some.inj hr
      · contradiction) (by
      intro y hy
      unfold prev at hy
      split at hy
      · contradiction
      · cases hy
        have h := (bbOf_isBackbone x.P w hw).1 (j-1) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
        exact h.symm.1)
    have hik : i ≠ k := by
      intro e
      subst k
      change ((x.P.slots (D6.vertex x w j) (D6.previous x w j) i).bind
        (fun v => if v ∈ x.P.S then some v else none)) = none at hn
      unfold D6.previous at hn
      rw [D6.vertex_eq x w hw] at hn
      change ((x.P.slots (bb j) prev i).bind
        (fun v => if v ∈ x.P.S then some v else none)) = none at hn
      simp [hi,hu.2.2] at hn
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hik,mem_univ _⟩,by simp [f,hi]⟩))
  have hb : (S.biUnion f).card ≤ d-1 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => by
        unfold f
        cases x.P.slots (bb j) prev i <;> simp
      _ = d-1 := by simp [S]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (card_le_card h).trans ((card_insert_le _ _).trans (by have := k.isLt; omega))

private theorem dir_price (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (j : Fin (x.t+1)) (k : Fin d) :
    D6.weight x w (.inr (j,k)) (D6.placed x w (.inr (j,k))) ≤
      (((d : ℝ)+1) * (D0.comparison hd).choose) * V0c x.P.GS d (bbOf x.P w j) := by
  have h₀ := (D0.comparison hd).choose_spec.1
  have h₁ : 0 ≤ (D0.comparison hd).choose := zero_le_one.trans h₀
  have hv := SCLevels.V0c_nonneg x.P.GS hd x.P.GS_degree_le (bbOf x.P w j)
  have hj := Nat.le_of_lt_succ j.isLt
  cases he : D4.slotRoot x w j k with
  | none =>
    have hdeg := no_slot x w hw j hj k he
    simp only [D6.placed,D6.weight,he]
    exact (charge_deficient hd x _ hdeg).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₀) hv)
  | some u =>
    obtain ⟨ha,_⟩ := chosen_adj x ht w hw (j.val,k) u he hj
    rw [D6.vertex_eq x w hw] at ha
    obtain ⟨hh,hg,_⟩ := (SCCutsPre.p4_charge hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le
    have hneigh := ((D0.comparison hd).choose_spec.2 x.V x.P.GS x.P.GS_degree_le
      _ hh hg).2.2.2.2
    simp only [D6.placed,D6.weight,he]
    exact (hneigh u _ ha.symm).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₁ (by simp)) hv)

/-- Directional rows use only d copies per pivot. Reserve the remaining
factor for replacing rows of weight at least 1/(d+1) by units. -/
theorem scaled_directional_price (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : ℝ) (o : ℕ) :
    ((d : ℝ) + 1) * ∑ i ∈ layer d x.t 0 o, D6.weight x w i (D6.placed x w i) ≤
      D0.coeff3 hd η * D0.rowPath hd x.V x.P.GS (bbList (bbOf x.P w) x.t) := by
  classical
  let bb := bbOf x.P w
  let l := bbList bb x.t
  let A := ((d : ℝ)+1) * (D0.comparison hd).choose
  have ha : 0 ≤ A := mul_nonneg (by positivity) (zero_le_one.trans (D0.comparison hd).choose_spec.1)
  have he : l.toFinset = (range (x.t+1)).image bb := by ext u; simp [l,bbList]
  have hinj : Set.InjOn bb ↑(range (x.t+1)) := fun i hi j hj =>
    (bbOf_isBackbone x.P w hw).2 i j (Nat.le_of_lt_succ (mem_range.mp hi))
      (Nat.le_of_lt_succ (mem_range.mp hj))
  have hsum : ∑ j ∈ range (x.t+1), V0c x.P.GS d (bb j) ≤ D0.rowPath hd x.V x.P.GS l := by
    have hZ := ((D0.uniform_n1 hd).choose_spec.choose_spec.1.choose_spec.choose_spec.2
      x.V x.P.GS x.P.GS_degree_le).1 l
    apply le_add_of_le_of_nonneg _ (zero_le_one.trans hZ)
    apply le_add_of_nonneg_of_le
      (zero_le_one.trans (pcN1a_ge_one x.P.GS hd x.P.GS_degree_le l))
    rw [he,sum_image hinj]
  have hcoeff : ((d : ℝ) + 1) * (d * A) ≤ D0.coeff3 hd η := by
    have hc : ((d : ℝ) + 1) * d ≤ D0.copies d := by
      exact_mod_cast Nat.mul_le_mul_left (d + 1)
        (show d ≤ D0.roles d + 1 by unfold D0.roles; omega)
    unfold D0.coeff3
    dsimp only
    rw [← mul_assoc]
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    apply le_trans _ ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
    exact mul_le_mul hc (le_max_left _ _) ha (Nat.cast_nonneg _)
  have ht' (i : D6.Index d x.t) (hi : i ∈ layer d x.t 0 o) :
      ∃ j k, i = .inr (j,k) := by
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hi
    have hv := (mem_filter.mp hi).2
    cases i with
    | inl p => simp only [Idx13.len,Idx13.valid] at hl hv; omega
    | inr q => exact ⟨q.1,q.2,rfl⟩
  have hm (i : D6.Index d x.t) (hi : i ∈ layer d x.t 0 o) : i.st ∈ range (x.t+1) := by
    obtain ⟨j,k,rfl⟩ := ht' i hi
    exact mem_range.mpr j.isLt
  apply le_trans _ (mul_le_mul hcoeff hsum
    (sum_nonneg fun _ _ => SCLevels.V0c_nonneg x.P.GS hd x.P.GS_degree_le _)
    (D0.coeff3_nonneg hd η))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  apply sum_le_sum
  intro j _
  let S := (layer d x.t 0 o).filter (fun i => i.st = j)
  let g : D6.Index d x.t → Fin d
    | .inl _ => ⟨0,by omega⟩
    | .inr q => q.2
  have hin : Set.InjOn g (S : Set (D6.Index d x.t)) := by
    intro i hi k hk heq
    obtain ⟨i₁,i₂,rfl⟩ := ht' i (mem_filter.mp hi).1
    obtain ⟨k₁,k₂,rfl⟩ := ht' k (mem_filter.mp hk).1
    exact congrArg Sum.inr (Prod.ext (Fin.ext ((mem_filter.mp hi).2.trans
      (mem_filter.mp hk).2.symm)) heq)
  have hcard : S.card ≤ d := by
    simpa using (card_le_card_of_injOn g (fun _ _ => mem_univ _) hin)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (mul_nonneg ha (V0c_nonneg x.P.GS hd x.P.GS_degree_le (bb j))))
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨a,b,rfl⟩ := ht' i (mem_filter.mp hi).1
  rw [← (mem_filter.mp hi).2]
  exact dir_price hd x ht w hw a b

theorem directional_price (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (η : ℝ) (o : ℕ) :
    ∑ i ∈ layer d x.t 0 o, D6.weight x w i (D6.placed x w i) ≤
      D0.coeff3 hd η * D0.rowPath hd x.V x.P.GS (bbList (bbOf x.P w) x.t) :=
  (le_mul_of_one_le_left (sum_nonneg fun i _ => weight_nn hd x w i (D6.placed x w i))
    (by simp)).trans (scaled_directional_price hd x ht w hw η o)

end Directional

/-- Only positive spans need the contact charge. -/
def WindowPrice (w : Word d x.t) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n o : ℕ, 0 < n →
    ∑ i ∈ layer d x.t n o, D6.weight x w i (D6.placed x w i) ≤
      D0.coeff3 hd η * Real.exp (η * n) * D0.rowPath hd x.V x.P.GS
        (bbList (bbOf x.P w) x.t)

theorem price_of_windows (ht : 1 ≤ x.t) (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    (hp : WindowPrice hd x w) : LayerPrice hd x w := by
  intro η hη n o
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] using
      directional_price hd x ht w hw η o
  · exact hp η hη n o hn

end CritFPTAS.CA1V2J.P15
end
