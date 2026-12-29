import CritFPTAS.CA1V2_P7K_S6_b_Val

/-!
# CA-1 v2, P7K, Step 6, piece 6b (sums). Products of menu sums and the conditional expectation

* `prod_sum_dep`, `prod_sum_nondep`: a product of list sums is the sum over `D4.product` of the
  products (exact, with multiplicity); `product_nodup`: `D4.product` of duplicate-free lists is
  duplicate-free.
* `condE_list_sum`: the conditional expectation `condE` (CA1V2_P7K_I.lean) is additive over a
  finite list of bounded measurable integrands. The component laws `N2.nuD` are finite
  measures for every problem (`nuD_finite`: the density `statusLaw · redrawK` is at most one), so
  the proof does not depend on which problem is passed to `N2.nuD`.
* `menuVal_eq`: the window indicator of `menuVal` as a filter.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open P7.Regularity

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

namespace MP

/-! ## Products of sums -/

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem prod_sum_dep {α β : Type} (xs : List α) (V : α → List β) (g : α → β → ℂ) :
    (xs.map fun a => ((V a).map (g a)).sum).prod =
      ((D4.product (xs.map V)).map fun t => (List.zipWith g xs t).prod).sum := by
  induction xs with
  | nil => simp [D4.product]
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, D4.product, sum_map_flatMap,
      ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, List.zipWith_cons_cons, List.prod_cons]

theorem prod_sum_nondep {β : Type} (ls : List (List β)) (g : β → ℂ) :
    (ls.map fun l => (l.map g).sum).prod = ((D4.product ls).map fun t => (t.map g).prod).sum := by
  induction ls with
  | nil => simp [D4.product]
  | cons l ls ih =>
    rw [List.map_cons, List.prod_cons, ih, D4.product, sum_map_flatMap,
      ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons]

theorem product_nodup {α : Type} {ls : List (List α)} (h : ∀ l ∈ ls, l.Nodup) :
    (D4.product ls).Nodup := by
  induction ls with
  | nil => simp [D4.product]
  | cons l ls ih =>
    rw [D4.product]
    have hl := h l List.mem_cons_self
    have hr := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => hr.map fun a b hab => List.cons_injective hab, ?_⟩
    refine hl.pairwise_of_forall_ne fun u _ v _ huv => ?_
    intro t htu htv
    obtain ⟨t1, -, rfl⟩ := List.mem_map.mp htu
    obtain ⟨t2, -, he⟩ := List.mem_map.mp htv
    exact huv (List.cons.inj he).1.symm

/-! ## Indexed products over the occurrences -/

theorem prod_occ {x : Instc d} (e : List (Part d x.t)) (f : P7.Entry d → ℂ) :
    ∏ j : P7.Occ x e, f ((P7.ordered x e).get j) =
      (e.map fun P => ((D4.rows P.recd).map fun q => f (P.recd, q)).prod).prod := by
  have key : ∀ {α : Type} (l : List α) (g : α → ℂ),
      ∏ j : Fin l.length, g (l.get j) = (l.map g).prod :=
    fun l g => by rw [← List.prod_ofFn, List.ofFn_comp', List.ofFn_get]
  refine (key (P7.ordered x e) f).trans ?_
  unfold P7.ordered
  rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun P _ => ?_)
  simp only [Function.comp_apply, List.map_map]
  rfl

/-! ## The window indicator of a menu value -/

theorem sum_ite_filter {β : Type} (l : List β) (P : β → Prop) [DecidablePred P] (f : β → ℂ) :
    (l.map fun v => if P v then f v else 0).sum = ((l.filter fun v => decide (P v)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem menuVal_eq (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (η : Ω L p x)
    (e : List (Part d x.t)) (a : P7.Entry d) :
    menuVal L p x w η e a =
      (((variants L x w a.1 a.2).filter fun v =>
          decide (Disjoint (P7.Stretch.allMarks (permanents x.P w) e) v.1.forbWin)).map
        fun v => P7.averagedRow L p x w η (a.1, v) (P7.deliveries x w e)).sum := by
  unfold menuVal
  exact sum_ite_filter _ _ _

/-! ## Finite component laws and additivity of `condE` -/

section Cond
variable {V : Type} [Fintype V] [DecidableEq V]

theorem redrawK_le_one (P : DirectedProblem V d) (hd : 2 ≤ d) (A σ σ' : Finset V) :
    Hid2.redrawK P A σ σ' ≤ 1 := by
  classical
  unfold Hid2.redrawK
  split_ifs with hc
  · refine div_le_one_of_le₀ ?_ (Finset.sum_nonneg fun τ _ => (N2.gibbsW_pos P hd τ).le)
    exact Finset.single_le_sum (f := fun τ => AH.gibbsW P τ)
      (fun τ _ => (N2.gibbsW_pos P hd τ).le) (Finset.mem_filter.mpr ⟨hc.1, hc.2⟩)
  · exact zero_le_one

omit [Fintype V] [DecidableEq V] in
theorem statusLaw_le_one {St : Type} [Fintype St] {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (stDart : St → V × V) (u : V × V → ℝ) (s : St → Bool) : Hid2.statusLaw h stDart u s ≤ 1 := by
  unfold Hid2.statusLaw
  refine Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)
  · split_ifs
    · exact (hh _).1
    · linarith [(hh (u (stDart i))).2]
  · split_ifs
    · exact (hh _).2
    · linarith [(hh (u (stDart i))).1]

/-- **The component laws are finite**, for every problem. -/
theorem nuD_finite (K : PhiConst2) (hK : K.Ok) (P : DirectedProblem V d) (hd : 2 ≤ d)
    (X : Hid2.HidIdx V d) (σ σ' : Finset V) (s : X.St → Bool) :
    IsFiniteMeasure (N2.nuD K P X σ σ' s) := by
  have hh01 : ∀ x, 0 ≤ K.hProm x ∧ K.hProm x ≤ 1 := hK.2.2.2.2.2.2.2.1
  have := N2.unitLaw_prob
  have := N2.phaseLaw1_prob
  have := N2.thLaw1_prob K hK
  have hν : IsProbabilityMeasure (Hid2.contLaw (V := V) K X.St) := by
    unfold Hid2.contLaw Hid2.cubeLaw Hid2.phaseLaw Hid2.thLaw
    infer_instance
  have hle : ∫⁻ c, N2.dens K P X σ σ' s c ∂(Hid2.contLaw (V := V) K X.St) ≤
      ∫⁻ _c, (1 : ENNReal) ∂(Hid2.contLaw (V := V) K X.St) := lintegral_mono fun c => by
    unfold N2.dens
    exact ENNReal.ofReal_le_one.mpr (mul_le_one₀ (statusLaw_le_one hh01 _ _ _)
      (N2.redrawK_nonneg P hd _ _ _) (redrawK_le_one P hd _ _ _))
  rw [lintegral_one, measure_univ] at hle
  exact isFiniteMeasure_withDensity (ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top))

end Cond

theorem finset_sum_list {κ ι : Type} (s : Finset κ) (T : List ι) (f : ι → κ → ℂ) :
    ∑ k ∈ s, (T.map fun i => f i k).sum = (T.map fun i => ∑ k ∈ s, f i k).sum := by
  induction T with
  | nil => simp
  | cons i T ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- **`condE` is additive over a list of bounded measurable integrands.** -/
theorem condE_list_sum {L : Plan d} {p : Par} {x : Instc d} (hd : 2 ≤ d) (hk : (D6.Grid L p x).Ok)
    (σ : Finset x.V) {ι : Type} (T : List ι) (F : ι → D6.Sample L p x → ℂ)
    (hF : ∀ i ∈ T, BM (F i)) :
    condE σ (fun z => (T.map fun i => F i z).sum) = (T.map fun i => condE σ (F i)).sum := by
  have hint : ∀ (P : DirectedProblem x.V d) (σ' : Finset x.V) (s : (D6.hidden x L p).toV2.St → Bool)
      (ω : Hid2.Z12Om (D6.Grid L p x) (D6.hidden x L p).toV2),
      ∫ c, (T.map fun i => F i (N2.mkH (D6.Grid L p x) (D6.hidden x L p).toV2 σ σ' s ω c)).sum
        ∂N2.nuD (D6.Grid L p x) P (D6.hidden x L p).toV2 σ σ' s =
      (T.map fun i => ∫ c, F i (N2.mkH (D6.Grid L p x) (D6.hidden x L p).toV2 σ σ' s ω c)
        ∂N2.nuD (D6.Grid L p x) P (D6.hidden x L p).toV2 σ σ' s).sum := by
    intro P σ' s ω
    have := nuD_finite (D6.Grid L p x) hk P hd (D6.hidden x L p).toV2 σ σ' s
    exact (P7K.S1.integral_list_sum T _ fun i hi =>
      ((hF i hi).comp (N2.mkH_emb _ _ σ σ' s ω).measurable).integrable).2
  unfold condE
  simp only [hint, ← List.sum_map_mul_left, finset_sum_list]

/-! ## Bounded measurable products of averaged rows -/

section BMRows
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem embed0_measurable : Measurable (embed0 L p x) :=
  (P7K.embed_measurable L p x).comp (measurable_id.prodMk measurable_const)

theorem zipProd_bm (hh : ContDiff ℝ 2 (D6.Grid L p x).hProm) (hd : 2 ≤ d)
    (hL : 1 ≤ L.block.Lblk) (hb : 2 ≤ L.block.bblk) (D : D8.Labels x)
    (eL : List (Part d x.t)) (tt : List (List (D4.Inc d))) :
    BM (fun z : D6.Sample L p x => (List.zipWith (fun P ys => (ys.map fun v =>
      P7.averagedRow L p x w (embed0 L p x z) (P.recd, v) D).prod) eL tt).prod) := by
  induction eL generalizing tt with
  | nil => simpa using BM.const (α := D6.Sample L p x) (1 : ℂ)
  | cons P eL ih =>
    cases tt with
    | nil => simpa using BM.const (α := D6.Sample L p x) (1 : ℂ)
    | cons ys tt =>
      simp only [List.zipWith_cons_cons, List.prod_cons]
      refine BM.mul ?_ (ih tt)
      exact BM.listProd ys fun v =>
        (P7K.averagedRow_bm L p x w hh hd hL hb (P.recd, v) D).comp (embed0_measurable L p x)

end BMRows

end MP

end CritFPTAS.CA1V2J.P7K.S6
end
