import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P3
import CritFPTAS.IntegT14Nodes
import CritFPTAS.KIDN_b22_alt_expand
import CritFPTAS.CA1V2_P6
import CritFPTAS.SCB26Final
import CritFPTAS.d6phi4Defs

/-!
# CA-1 v2, P7. The unmasked average

CA1V2JSelected.lean:188, CA1V2JA.lean:572. The Gibbs coordinate below
is the original draw. The extra grid has one coordinate per physical
or phase tag. Count occurrences in lists before using its moments.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
namespace P7
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open SCAn.A20

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "K₀" => D6.Grid L p x

section Gibbs

/-- First marginal from SCB26Defs.lean:322, testing both sides of an event. -/
private theorem spin_singleton (hd : 2 ≤ d) (hk : (K₀).Ok) (s : Finset x.V) :
    ((D7.sampleLaw L p x).map Prod.fst).real {s} = Hid2.spinLaw x.P s := by
  classical
  have := D7.sampleLaw_prob L p x hd hk
  let ν := D7.sampleLaw L p x
  let f : Finset x.V → ℝ := fun σ => if σ = s then 1 else 0
  have pos (σ : Finset x.V) : 0 ≤ Hid2.spinLaw x.P σ := by
    unfold Hid2.spinLaw
    split
    · exact (N2.gibbsW_pos _ hd _).le
    · exact le_rfl
  have bound (g : Finset x.V → ℝ) (hg : ∀ σ, 0 ≤ g σ) :
      Integrable (fun η => g η.1) ν ∧
      (∫ η, g η.1 ∂ν) ≤ ∑ σ, Hid2.spinLaw x.P σ * g σ :=
    (SCB26.N.muPhi2_disint hd).2.1 x.V K₀ hk (D7.PS x) (D6.hidden x L p).toV2
      (fun _ => le_max_left 1 _) (fun σ _ => g σ) _
      (sum_nonneg fun σ _ => mul_nonneg (pos σ) (hg σ)) (fun σ _ => hg σ)
      ((measurable_of_finite g).comp measurable_fst) (fun _ => le_of_eq (by rw [D7.spinLaw_PS]))
  have hs : ∑ σ, Hid2.spinLaw x.P σ = 1 := by
    unfold Hid2.spinLaw
    rw [sum_ite_mem, univ_inter, sum_gibbsW _ hd]
  obtain ⟨hi,hu⟩ := bound f (by intro σ; by_cases h : σ = s <;> simp [f,h])
  have hl := (bound (fun σ => 1 - f σ) (by intro σ; by_cases h : σ = s <;> simp [f,h])).2
  have he : ∑ σ, Hid2.spinLaw x.P σ * f σ = Hid2.spinLaw x.P s := by simp [f]
  rw [he] at hu
  simp only [mul_sub, mul_one, sum_sub_distrib, hs, he] at hl
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at hl
  have he' : (∫ η, f η.1 ∂ν) = Hid2.spinLaw x.P s := le_antisymm hu (by linarith)
  rw [← he', ← integral_indicator_one (measurableSet_singleton s),
      integral_map_of_stronglyMeasurable measurable_fst
        (measurable_of_finite _).stronglyMeasurable]
  simp [Set.indicator, f, ν]

/-- Complex expectation of an arbitrary function of the original spins. -/
theorem spin_integral (hd : 2 ≤ d) (hk : (K₀).Ok) (f : Finset x.V → ℂ) :
    (∫ η, f η.1 ∂D7.sampleLaw L p x) =
      ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) * f σ := by
  classical
  have := D7.sampleLaw_prob L p x hd hk
  have h := integral_map_of_stronglyMeasurable (μ := D7.sampleLaw L p x)
    measurable_fst (measurable_of_finite f).stronglyMeasurable
  rw [← h, integral_fintype Integrable.of_finite]
  simp only [spin_singleton L p x hd hk, Complex.real_smul, Hid2.spinLaw, apply_ite
    Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_mem, univ_inter]

end Gibbs


section Cover

abbrev Pair (x : Instc d) := Finset (Key x.V) × Finset (Key x.V)
abbrev Cover (L : Plan d) (p : Par) (x : Instc d) := D7.Cover L p x

def declared (es : List (Pair x)) : Prop :=
  ∀ e ∈ es, e.1 ⊆ D7.tagKeys x ∧ e.2 ⊆ D7.tagKeys x

def expAt (a : Key x.V) (f : Pair x → Finset (Key x.V)) (es : List (Pair x)) : ℕ :=
  es.countP fun e => decide (a ∈ f e)

def gridVal (b : Bool) (q : D7.GridPoint K₀) : ℂ :=
  if b then a20X (a20C (K₀).ε0) (K₀).M20 q else a20Y (K₀).ε0 (K₀).M20 q

def gridProd (es : List (Pair x)) (γ : Cover L p x) : ℂ :=
  ∏ a : D7.Tag x, gridVal L p x true (γ a) ^ expAt x a.val Prod.fst es *
    gridVal L p x false (γ a) ^ expAt x a.val Prod.snd es

private theorem tag_set (η : Ω L p x) (b : Bool) (S : Finset (Key x.V))
    (h : S ⊆ D7.tagKeys x) :
    (∏ a ∈ S, D8.tagValue L p x η b a) =
      ∏ a : D7.Tag x, if a.val ∈ S then gridVal L p x b (η.2.1 a) else 1 := by
  let f := D8.tagValue L p x η b
  calc
    _ = ∏ a ∈ D7.tagKeys x, if a ∈ S then f a else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr h]
    _ = _ := by
      rw [prod_subtype (D7.tagKeys x) (p := fun a => a ∈ D7.tagKeys x) (fun _ => Iff.rfl)]
      refine prod_congr rfl fun a _ => ?_
      simp only [f, D8.tagValue, dif_pos a.property, gridVal, D7.cover]

def tagProd (η : Ω L p x) (es : List (Pair x)) : ℂ :=
  (es.map fun e => (∏ a ∈ e.1, D8.tagValue L p x η true a) *
    ∏ a ∈ e.2, D8.tagValue L p x η false a).prod

theorem tagProd_eq (η : Ω L p x) (es : List (Pair x)) (he : declared x es) :
    tagProd L p x η es = gridProd L p x es η.2.1 := by
  induction es with
  | nil => simp [gridProd,tagProd,expAt]
  | cons e es ih =>
    obtain ⟨h₁,h₂⟩ := he e (by simp)
    rw [show tagProd L p x η (e :: es) =
      ((∏ a ∈ e.1, D8.tagValue L p x η true a) *
       ∏ a ∈ e.2, D8.tagValue L p x η false a) * tagProd L p x η es from rfl,
      tag_set L p x η _ _ h₁, tag_set L p x η _ _ h₂,
      ih (fun a ha => he a (List.mem_cons_of_mem _ ha))]
    unfold gridProd
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    by_cases h : a.val ∈ e.1 <;> by_cases k : a.val ∈ e.2 <;>
      simp [expAt, h, k, pow_succ] <;> ring

theorem cover_eq (η : Ω L p x) (w : Word d x.t) (c : List (Part d x.t))
    (he : declared x (c.flatMap (tags L x w))) :
    (c.map (D8.coverFactor L p x w η)).prod =
      gridProd L p x (c.flatMap (tags L x w)) η.2.1 := by
  rw [← tagProd_eq L p x η _ he]
  clear he
  induction c with
  | nil => rfl
  | cons I c ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp [tagProd, D8.coverFactor, List.flatMap_cons]

def moments (es : List (Pair x)) : ℂ :=
  ∏ a : D7.Tag x, (a20Mom (expAt x a.val Prod.fst es) (expAt x a.val Prod.snd es) : ℂ)

/-- Integrate every coordinate with its own two occurrence counts (cover.md:32–45). -/
theorem cover_integral (hk : (K₀).Ok) (es : List (Pair x))
    (hM : es.length ≤ (K₀).M20) :
    (∫ γ, gridProd L p x es γ ∂D7.coverLaw L p x) = moments x es := by
  have := D7.coverPoint_prob K₀ hk
  let term := fun (a : D7.Tag x) (q : D7.GridPoint K₀) =>
    gridVal L p x true q ^ expAt x a.val Prod.fst es *
    gridVal L p x false q ^ expAt x a.val Prod.snd es
  rw [D7.coverLaw, show gridProd L p x es = fun γ => ∏ a, term a (γ a) from rfl,
      integral_fintype_prod_eq_prod (E := fun _ => D7.GridPoint K₀) term]
  exact prod_congr rfl fun a _ => D7.cover_moment K₀ hk
    (m := expAt x a.val Prod.fst es) (n := expAt x a.val Prod.snd es)
    (le_trans List.countP_le_length hM) (le_trans List.countP_le_length hM)

end Cover


section Alphabet
open D4

private theorem phys_mem (z : x.V) : physical z ∈ D7.tagKeys x :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ _))

private theorem phase_mem (q : x.V × x.V) : phase q ∈ D7.tagKeys x :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

private theorem phys_subset (S : Finset x.V) : physicalSet S ⊆ D7.tagKeys x := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := mem_image.mp ha
  exact phys_mem _ _

private theorem tagOf_mem (r : RowD) {a : Key x.V} (ha : tagOf x r = some a) :
    a ∈ D7.tagKeys x := by
  cases h : r.ch <;> simp [tagOf, h] at ha
  all_goals
    obtain ⟨y,_,rfl⟩ := ha
    first | exact phys_mem _ _ | exact phase_mem _ _

private def safe (fs : List (Face x.V)) : Prop :=
  ∀ f ∈ fs, f.tags ⊆ D7.tagKeys x

variable (w : Word d x.t)

private theorem stars_safe (r z) : safe x (stars x w r z) := by
  intro f hf
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
  exact phys_subset x _

private theorem stretch_safe (r i j) : safe x (stretchFaces L x w r i j) := by
  intro f hf
  rcases List.mem_append.mp hf with h | h <;>
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h <;> exact phys_subset x _

private theorem row_safe (q : Inc d) : safe x (rowFaces L x w q) := by
  intro f hf
  unfold rowFaces at hf
  dsimp only at hf
  split at hf
  · rw [List.mem_singleton] at hf
    subst f
    exact phys_subset x _
  · contradiction
  · rcases List.mem_append.mp hf with h|h
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
      exact phys_subset x _
    · simp only [Option.mem_toList, Option.map_eq_some_iff] at h
      obtain ⟨b,hb,rfl⟩ := h
      apply singleton_subset_iff.mpr
      split at hb
      · obtain ⟨y,_,rfl⟩ := Option.map_eq_some_iff.mp hb
        exact phase_mem x _
      · exact tagOf_mem x _ hb

private theorem terminal_safe (I : IRec2 d) : safe x (terminalFaces L x w I) := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨q,_,h⟩ := List.mem_flatMap.mp h
    exact row_safe L x w q f h
  · split at h
    · exact stars_safe x w _ _ f h
    · exact stars_safe x w _ _ f h
    · contradiction

private theorem declaration_safe (a : Declaration x.V) (hd : a.demands ⊆ D7.tagKeys x)
    (hf : safe x a.faces) :
    a.tags.1 ⊆ D7.tagKeys x ∧ a.tags.2 ⊆ D7.tagKeys x := by
  refine ⟨hd,fun k h => ?_⟩
  obtain ⟨S,hS,hk⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
  exact hf f hm hk

/-- The fallback for an address outside the grid is unreachable (D4:444–548). -/
theorem all_declared (c : List (Part d x.t)) : declared x (c.flatMap (tags L x w)) := by
  intro e he
  obtain ⟨I,_,he⟩ := List.mem_flatMap.mp he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  rcases List.mem_append.mp ha with h|h
  · split at h
    · contradiction
    · rw [List.mem_singleton] at h
      subst a
      exact declaration_safe x _ (empty_subset _) (stretch_safe L x w _ _ _)
  · split at h
    · obtain ⟨⟨⟨k,z⟩,n⟩,_,rfl⟩ := List.mem_map.mp h
      exact declaration_safe x _ (empty_subset _) (stars_safe x w _ _)
    · rw [List.mem_singleton] at h
      subst a
      apply declaration_safe x _ _ (terminal_safe L x w _)
      intro b hb
      obtain ⟨r,_,hr⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hb)
      exact tagOf_mem x r hr

end Alphabet


section Product

private theorem extra_integral (hk : (K₀).Ok) (es : List (Pair x))
    (hM : es.length ≤ (K₀).M20) :
    (∫ ξ, gridProd L p x es ξ.1 ∂D7.extraLaw L p x) = moments x es := by
  have := D7.coverPoint_prob K₀ hk
  have := N2.unitLaw_prob
  have := D7.uniform_prob (by decide : 0 < 2)
  have := D7.uniform_prob (show 0 < D7.order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (D7.occurrences L p x)
  have := D7.discrete_prob _ hw.1 hw.2.1
  unfold D7.extraLaw D7.fourierLaw D7.signLaw D7.phaseLaw D7.collisionLaw
  have : IsProbabilityMeasure (D7.coverLaw L p x) := by unfold D7.coverLaw; infer_instance
  rw [integral_fun_fst, probReal_univ, one_smul, cover_integral L p x hk es hM]

private theorem fin_comp {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Finite β] [MeasurableSingletonClass β] {ν : Measure α} [IsFiniteMeasure ν]
    (f : β → ℂ) {g : α → β} (hg : Measurable g) :
    Integrable (fun a => f (g a)) ν :=
  (show Integrable f (ν.map g) from Integrable.of_finite).comp_measurable hg

/-- Shared original spin and cover coordinates, including coincident tags. -/
theorem spin_cover (hd : 2 ≤ d) (hk : (K₀).Ok) (w : Word d x.t)
    (c : List (Part d x.t)) (hM : (c.flatMap (tags L x w)).length ≤ (K₀).M20)
    (f : Finset x.V → ℂ) :
    let F := fun η : Ω L p x => f η.1.1 * (c.map (D8.coverFactor L p x w η)).prod
    Integrable F (μ L p x) ∧
    (∫ η, F η ∂μ L p x) =
      (∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) * f σ) *
        moments x (c.flatMap (tags L x w)) := by
  have := D7.sampleLaw_prob L p x hd hk
  have := D7.extraLaw_prob L p x hk
  let es := c.flatMap (tags L x w)
  dsimp only
  simp_rw [D7.μ_eq L p x hd hk, fun η => cover_eq L p x η w c (all_declared L x w c)]
  constructor
  · have hf := fin_comp (ν := D7.sampleLaw L p x) (g := Prod.fst) f measurable_fst
    have hg := fin_comp (ν := D7.extraLaw L p x) (g := Prod.fst)
      (gridProd L p x es) measurable_fst
    have hprod := hf.mul_prod hg
    exact hprod
  · rw [integral_prod_mul (fun a : D6.Sample L p x => f a.1)
          (fun b : D7.Extra L p x => gridProd L p x es b.1),
        extra_integral L p x hk es hM, spin_integral L p x hd hk f]

theorem moments_no_demands (es : List (Pair x)) (h : ∀ e ∈ es, e.1 = ∅) :
    moments x es = 1 := by
  apply prod_eq_one
  intro a _
  have : expAt x a.val Prod.fst es = 0 := by
    simp [expAt, List.countP_eq_zero]
    intro u v he
    have hu : u = ∅ := h (u,v) he
    simp [hu]
  simp [this,a20Mom]

end Product

section Source
open D2

private theorem parsed {s : Source d t} (hs : s ∈ sources d t) :
    ∃ pin f e v C, s = source pin f e v C ∧ C ⊆ priorityTimes v := by
  obtain ⟨pin,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨f,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hs
  refine ⟨pin,f,e,v,C,rfl,?_⟩
  simpa only [centers, ordered, mem_sort, mem_powerset] using hC

theorem restrict_total {s : Source d t} (hs : s ∈ sources d t) :
    D4.restrictSource s (0,t) = s := by
  obtain ⟨pin,f,e,v,C,rfl,_⟩ := parsed hs
  have he (k : Fin t) : k.val ≤ t := k.isLt.le
  unfold D4.restrictSource
  simp only [D4.inside, zero_le, he, and_self, decide_true, Bool.and_true, if_true,
    row_source, filter_true]
  simp [source,branch]
  rfl

end Source


section Neutral
open D2

def oneSource (d t : ℕ) := source (d := d) (t := t) false (fun _ => none)
  (fun _ => (false,false)) (fun _ _ => (false,none)) ∅

theorem neutral {s : Source d t} (hs : s ∈ sources d t) (h : s.occurrence = [0]) :
    s = oneSource d t := by
  obtain ⟨pin,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨f,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e,he,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨v,_,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hs
  have hc : C ⊆ priorityTimes v := by
    simpa only [centers, ordered, mem_sort, mem_powerset] using hC
  have hend : ∀ k, e k ∈ endOpts (f k) := by
    simpa only [endTables, tables, ordered, mem_sort, Fintype.mem_piFinset] using he
  simp only [source, List.cons.injEq] at h
  have hp : pin = false := by
    have := h.1
    cases pin <;> simp_all only [Bool.toNat_false, Bool.toNat_true, Nat.one_ne_zero]
  have ht (k : Fin t) : f k = none ∧ ¬ (D2.labels (v k)).Nonempty := by
    by_contra hb
    have h₀ : (f k).isSome || decide (D2.labels (v k)).Nonempty := by
      cases h' : f k <;> simp [h'] at hb ⊢
      exact hb
    have hm : k.val ∈ (List.finRange t).flatMap (fun j =>
        entry j (f j) (e j) (v j) (decide (j ∈ C))) :=
      List.mem_flatMap.mpr ⟨k,by simp,by simp [entry,h₀]⟩
    rw [h.2] at hm
    contradiction
  have hf : f = fun _ => none := funext fun k => (ht k).1
  have he' : e = fun _ => (false,false) := by
    funext k
    simpa [hf,endOpts] using hend k
  have hv : v = fun _ _ => (false,none) := by
    funext k j
    have hn : selected (v k j) ≠ true := fun h' =>
      (ht k).2 ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
    rcases h' : v k j with ⟨b,_|y⟩ <;> cases b <;> simp [selected,h'] at hn ⊢
  have hc' : C = ∅ := by simpa [hv,priorityTimes] using hc
  rw [hp,hf,he',hv,hc']
  rfl

theorem active {s : Source d t} (hs : s ∈ sources d t) (h : s.occurrence ≠ [0])
    (R : ℕ) : ¬ Disjoint (support R s) (Icc 0 t) := by
  intro he
  have hu (k : Fin t) : ¬ P3.Used s k := fun hk =>
    disjoint_left.mp he (P3.used_mem hs k hk) (mem_Icc.mpr ⟨Nat.zero_le _, k.isLt.le⟩)
  have hp : s.initial = false := by
    by_contra! hp
    refine disjoint_left.mp he (show 0 ∈ support R s from ?_) (by simp)
    simp [support,D2.optional,hp]
  apply h
  obtain ⟨pin,f,e,v,C,rfl,_⟩ := parsed hs
  change pin = false at hp
  have hid (k : Fin t) : f k = none ∧ ¬ (D2.labels (v k)).Nonempty := by
    simpa [P3.Used,not_or,show (source pin f e v C).transition k = f k from rfl] using hu k
  simp [source,hp,entry,fun k => (hid k).1,fun k => (hid k).2]

theorem neutral_weight (Q : Quadrature d m) (hg : 1 ≤ L.block.g)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)
    {s : Source d x.t} (hs : s ∈ original x) (h : s.occurrence = [0]) (σ : Finset x.V) :
    mon (s.degree p.R) u * value Q L p x w ρ (start L p x (permanents x.P w) s) σ = 1 := by
  rw [P3.start_eq Q L p x hg w ρ s hs σ, neutral hs h]
  unfold oneSource
  simp only [bracket, scalar, row_source]
  simp [initialVal, transitionVal, rowVal,
    Source.degree, mon, source, requested, D2.optional, armNeed, sideNeed, negCount, sideNeg,
    axisLabels, D2.labels, selected]
  have H : (univ : Finset (Fin x.t)).biUnion (fun _ => (∅ : Finset ℕ)) = ∅ := by ext; simp
  simp [H]

end Neutral



section Constant
open D2

theorem zero_occurrence {s : Source d t} {R : ℕ} (hr : 1 ≤ R) (hs : s ∈ sources d t)
    (hz : s.degree R = 0) : s.occurrence = [0] := by
  obtain ⟨pin,f,e,v,C,rfl,_,_⟩ := P3.source_mem hs
  have hh : (raw R (source pin f e v C)).card = 0 := congrArg Prod.fst hz
  have he : requested pin f e v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hu : i ∈ raw R (source pin f e v C) :=
      mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    rw [card_eq_zero.mp hh] at hu
    contradiction
  simp only [requested,union_eq_empty] at he
  have hp : pin = false := by
    by_contra! hn
    simpa [D2.optional,hn] using he.1.1
  have hf (k : Fin t) : f k = none := by
    have hem : armNeed k.val (e k) (f k) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hu : i ∈ univ.biUnion (fun l => armNeed l.val (e l) (f l)) :=
        mem_biUnion.mpr ⟨k,mem_univ _,hi⟩
      rw [he.1.2] at hu
      contradiction
    cases z : f k with
    | none => rfl
    | some n =>
      rw [z] at hem
      match n with
      | 0 | 1 => simp [armNeed] at hem
      | r + 2 =>
        have hl := P3.long_valid hs k (r := r) z
        have hu : k.val ∈ armNeed k.val (e k) (some (r+2)) :=
          mem_union_left _ (mem_union_left _ (mem_Ioc.mpr ⟨hl,le_rfl⟩))
        rw [hem] at hu
        contradiction
  have hx : (∑ k, (axisLabels (v k) false).card) = 0 :=
    congrArg (fun a : A3 => a.2.1) hz
  have hw : (∑ k, (axisLabels (v k) true).card) = 0 :=
    congrArg (fun a : A3 => a.2.2) hz
  have hv (k : Fin t) : D2.labels (v k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have ht : (v k j).1 ≠ true := by
      intro hn
      have ht : k.val ∈ sideNeed k.val (v k) := by simp [sideNeed,show ∃ i, (v k i).1 = true from ⟨j,hn⟩]
      have hu : k.val ∈ univ.biUnion (fun l => sideNeed l.val (v l)) :=
        mem_biUnion.mpr ⟨k,mem_univ _,ht⟩
      rw [he.2] at hu
      contradiction
    have ha (b : Bool) : (v k j).2 ≠ some b := by
      intro hn
      have he : (∑ k, (axisLabels (v k) b).card) = 0 := by cases b; exact hx; exact hw
      have he' := card_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Nat.zero_le _)).mp he k (mem_univ _))
      have hm : j ∈ axisLabels (v k) b := mem_filter.mpr ⟨mem_univ _,hn⟩
      rw [he'] at hm
      contradiction
    have hno : (v k j).2 = none := Option.eq_none_iff_forall_not_mem.mpr ha
    simp [D2.labels,selected,ht,hno] at hj
  simp [source,hp,hf,entry,hv]

/-- P4's neutral start argument, now for any zero-degree source at any time. -/
theorem neutral_work (w : Word d x.t) {s : Source d x.t} (hs : s ∈ original x)
    (hn : s.occurrence = [0]) :
    unfinishedAny (start L p x (permanents x.P w) s).work = false := by
  let P := insert 0 (insert x.t (permanents x.P w))
  have hp : ∀ i ∈ P, i ≤ x.t := by
    simp only [P,mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w i hi
  have hu : support p.R s = ∅ := by
    rw [neutral hs hn]
    simp only [oneSource,support,row_source]
    simp [source,D2.optional,raw,requested,armNeed,sideNeed,armSites,D2.labels,selected]
    ext
    simp
  apply List.any_eq_false.mpr
  intro y hy
  change y ∈ (spans L.block.g x.t (support p.R s ∪ P)).map (item p.R s P) at hy
  rw [hu,empty_union] at hy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have he := P3.mem_spans.mp hz
  have hn : ¬ Disjoint P (Icc z.1 z.2) := fun h =>
    disjoint_left.mp h (he.ends hp).1 (mem_Icc.mpr ⟨le_rfl,he.ord⟩)
  rw [item,if_neg hn]
  exact Bool.false_ne_true

theorem start_only (w : Word d x.t) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ P3.layer L p x w n)
    (hu : unfinishedAny (start L p x (permanents x.P w) a.src).work = false) :
    a = start L p x (permanents x.P w) a.src := by
  induction n generalizing a with
  | zero =>
    unfold P3.layer at ha
    rw [Function.iterate_zero_apply] at ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    rfl
  | succ n ih =>
    rw [P3.layer_succ] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    have hsrc : a.src = b.src := by
      unfold reduce at hba
      split at hba
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hba
        rfl
      · rw [List.mem_singleton.mp hba]
    rw [hsrc] at hu ⊢
    have he := ih hb hu
    rw [he] at hba
    simpa [reduce,hu] using hba

end Constant

section Short
open D2
variable {g R : ℕ}

/-- When both sentinels share a closed component, no other component remains. -/
theorem full_span {U : Finset ℕ} (hf : Icc 0 t ⊆ closeSet g t U) :
    spans g t U = [(0,t)] := by
  have ha : P3.Interval g t U (0,t) :=
    ⟨Nat.zero_le _, hf, Or.inl rfl, fun h => (Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp h).1))⟩
  have hm := P3.mem_spans.mpr ha
  have he (z) (hz : z ∈ spans g t U) : z = (0,t) :=
    (P3.mem_spans.mp hz).unique ha (mem_Icc.mpr ⟨le_rfl,(P3.mem_spans.mp hz).ord⟩)
      (mem_Icc.mpr ⟨Nat.zero_le _, (P3.mem_spans.mp hz).ord.trans (P3.mem_spans.mp hz).le⟩)
  have hn := P3.nodup_spans g t U
  generalize spans g t U = l at *
  match l with
  | [] => contradiction
  | z :: l =>
    rw [he z (by simp)]
    have hl : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      have := he z (by simp)
      have := (he y (by simp [hy])).trans this.symm
      exact (List.nodup_cons.mp hn).1 (this ▸ hy)
    rw [hl]

theorem short_spans (ht : t ≤ g) (U : Finset ℕ) (h0 : 0 ∈ U) (ht' : t ∈ U) :
    spans g t U = [(0,t)] := by
  apply full_span
  intro i hi
  rw [mem_Icc] at hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),0,h0,t,ht',hi.1,hi.2,by omega⟩

theorem first_wit (P : Finset ℕ) : witOf g (insert 0 P) (0,t) = some 0 := by
  have hz : 0 ∈ (insert 0 P).filter (InEnl g (0,t)) := by simp [InEnl]
  unfold witOf
  rw [dif_pos ⟨0,hz⟩, Nat.eq_zero_of_le_zero (min'_le _ _ hz)]

theorem short_work (ht : t ≤ g) (R : ℕ) (P : Finset ℕ) (s : Source d t) :
    (beginReplay g R P s).work = [.ob 0 t []] := by
  have h0 : ¬Disjoint (insert 0 (insert t P)) (Icc 0 t) :=
    fun h => disjoint_left.mp h (mem_insert_self _ _) (by simp)
  simp only [beginReplay, short_spans ht (support R s ∪ insert 0 (insert t P))
    (by simp) (by simp), List.map_cons, List.map_nil, item, if_neg h0]

theorem short_fixed (ht : t ≤ g) (R : ℕ) (P : Finset ℕ) (s : Source d t) :
    (beginReplay g R P s).fixed = [(0,t)] := by
  simp [beginReplay, fixedSpans,
    short_spans ht (insert 0 (insert t (support R s))) (by simp) (by simp), first_wit]

theorem short_walls (ht : t ≤ g) (R : ℕ) (P : Finset ℕ) {s : Source d t}
    (hs : s ∈ sources d t) (ha : s.occurrence ≠ [0]) :
    (beginReplay g R P s).walls = [(0,t)] := by
  change paidWalls g t (insert 0 (insert t P)) (support R s) (beginReplay g R P s).fixed = _
  rw [short_fixed ht]
  simp [paidWalls,active hs ha R, first_wit]
  exact short_spans ht _ (by simp) (by simp)

theorem short_finals (ht : x.t ≤ L.block.g) (P : Finset ℕ) :
    finals L p x P = (original x).map (start L p x P) := by
  unfold finals
  refine Function.iterate_fixed ?_ _
  suffices ∀ l : List (Source d x.t), (l.map (start L p x P)).flatMap (reduce L x P) =
      l.map (start L p x P) from this _
  intro l
  induction l with
  | nil => rfl
  | cons s l ih =>
    have he : reduce L x P (start L p x P s) = [start L p x P s] := by
      unfold reduce start
      rw [short_work ht]
      rfl
    simp only [List.map_cons,List.flatMap_cons,he,ih,List.singleton_append]

end Short


section Wall
open D2 D4

def wall (s : Source d t) (b : Tape) : Replay d t :=
  ⟨s,[.ob 0 t []],[],[(0,t)],[(0,t)],b⟩

def wallFrame (R : ℕ) (s : Source d t) (b : Tape) (j : Fin d) : Frame d t :=
  ⟨wall s b, project (skeleton R (wall s b) j) []⟩

def wallPart (w : Word d x.t) (s : Source d x.t) (b : Tape) (j : Fin d) : Part d x.t :=
  D4.emit L x w [] (wallFrame p.R s b j)

def slot0 (hd : 2 ≤ d) : Fin d := ⟨0,by omega⟩

private theorem first_slot (hd : 2 ≤ d) :
    (List.finRange d).take 1 = [slot0 hd] := by
  cases d with
  | zero => omega
  | succ d => rw [List.finRange_succ]; rfl

theorem wall_frames (hd : 2 ≤ d) (w : Word d x.t) (s : Source d x.t) (b : Tape) :
    frames L p x w (wall s b) = [wallFrame p.R s b (slot0 hd)] := by
  have he : slots (wall s b) = [slot0 hd] := first_slot hd
  unfold frames
  rw [he]
  rfl

theorem wall_decorate (hd : 2 ≤ d) (w w' : Word d x.t) (s : Source d x.t) (b : Tape) :
    decorate L p x w' [wall s b] = [[wallPart L p x w s b (slot0 hd)]] := by
  classical
  let F := wallFrame p.R s b (slot0 hd)
  have hw (ds) (rs) : wire x w' ds rs F = [F] := rfl
  have hp {α : Type} (y : α) : D4.product [[y]] = [[y]] := rfl
  have hm : matrix [F] = [] := rfl
  have hc : cyclesOK ([] : List (Inc d)) := by simp [cyclesOK]
  unfold decorate
  rw [List.map_singleton, wall_frames L p x hd]
  change (D4.product [[F]]).flatMap _ = _
  simp only [hp,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_singleton,hw,
    List.filterMap_cons,hm,if_pos hc]
  rfl

theorem wall_menus (hd : 2 ≤ d) (w : Word d x.t) (s : Source d x.t) (b : Tape) :
    menus L p x [wall s b] = { [wallPart L p x w s b (slot0 hd)] } := by
  classical
  ext c
  simp only [menus,mem_biUnion,mem_univ,true_and, List.mem_toFinset,
    fun w' => wall_decorate L p x hd w w' s b,List.mem_singleton,mem_singleton]
  exact ⟨fun ⟨_,he⟩ => he, fun he => ⟨w,he⟩⟩

theorem wall_split (hd : 2 ≤ d) (w : Word d x.t) (a : Replay d x.t)
    (hs : a.src ∈ sources d x.t) (ha : a.src.occurrence ≠ [0])
    (hw : a.work = [.ob 0 x.t []]) (hz : a.steps = [])
    (hp : a.walls = [(0,x.t)]) (hf : a.fixed = [(0,x.t)]) :
    ∃ b, split L p x a = [[wallPart L p x w a.src b (slot0 hd)]] := by
  let B : Block d := ⟨[], .ob 0 x.t []⟩
  have hb : wallSpans L.block.g a 0 x.t false = [(0,x.t)] := by
    simp [wallSpans,hp,enclosed]
    apply full_span
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), i,hi,i,hi,
      le_rfl,le_rfl,Nat.le_add_right _ _⟩
  have hgroup : group L.block.g a a.work [] = [[B]] := by
    simp only [hw,group,wallBlocks,List.isEmpty_nil,Bool.not_true,hb]
    rfl
  let b := boundary L.block.g (blockers a) (0,x.t) [(0,x.t)] x.t
  have hr : restrictTo L.block.g p.R a B = wall a.src b := by
    have hspan : B.span = (0,x.t) := rfl
    simp only [restrictTo,hspan,restrict_total hs,hf,hz]
    simp [enclosed, active hs ha p.R]
    rfl
  refine ⟨b,?_⟩
  have hu : unfinishedAny a.work = false := by rw [hw]; rfl
  simp [split,hu,ha,hgroup,hr,wall_menus L p x hd w]


/-- The single wall has no incidence, no arrow target, and no outgoing matrix row.
The padding at the end of the path is governed by SuppOK4. -/
theorem valid_single (hg : 1 ≤ L.block.g) (w : Word d x.t) (I : Part d x.t)
    (hk : I.recd.base.tkind = .wall) (hr : I.recd.base.rows = [])
    (hx : I.recd.rx = []) (hs : I.recd.base.str = [])
    (ha : I.recd.base.aux = 0) (hl : I.recd.base.term.s = 0)
    (he : I.recd.base.term.e = x.t) : valid L x w [I] := by
  have h0 : 0 ∈ permanents x.P w := (SCB25.mem_permBare_ends x.P w).1
  have hf : I.recd.base.first = 0 := by simp [IRec.first,hs,hl]
  have ht : I.recd.base.last = x.t := he
  have hw : WF4 L.block x.t I.recd := by
    refine ⟨by simp [hx,hr], Or.inr hk, by simp [hf], by simp [hr], by simp [ha],
      by simp [hr], ?_, ?_, by simp [hr], by simp [hx]⟩
    · simp [IRec.implicitShape,hk]
    · unfold SuppOK4
      rw [if_pos hk]
      refine ⟨fun i hi => ?_, by simp [IRec.wins,IRec.tgts,hr]⟩
      rw [IRec.pad,padIv,hf,ht] at hi
      have hi' : i ≤ x.t + L.block.g - 1 := (mem_Icc.mp hi).2
      exact mem_range.mpr (by omega)
  have ho : obstacles L.block (permanents x.P w) I.recd := by
    refine ⟨by simp [IRec.forb,hr],?_⟩
    rw [if_pos hk]
    exact ⟨by simp [hl], ⟨0,h0, by simp [hl], Nat.zero_le _⟩, by simp [hs], by simp [hl]⟩
  have hp (i : Fin [I].length) : placed [I] i = I.recd := by
    have : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst i
    rfl
  have hi (i j : Fin [I].length) : i = j := Subsingleton.elim (α := Fin 1) i j
  refine ⟨by simpa using And.intro hw ho, by simp [SelfNarrow,hp,hr], ?_⟩
  refine ⟨fun i _ j _ h => False.elim (h (hi i j)), by simp [hp,IRec.forb,hr],
    by simp [hp,hr], by simp [hp,IRec.tgts,hr], by simp [hp,filterPair,D4.rows,hr],
    by simp [hp,IRec2.rids,hx], fun i _ j _ h => False.elim (h (hi i j)),
    fun i _ j _ h => False.elim (h (hi i j)), fun i _ j _ _ => hi i j,
    by simp [hp,hr], by simp [hp,hr], ?_⟩
  apply convRows_of_noOut
  intro q hq
  obtain ⟨i,_,hq⟩ := mem_rowsOf.mp hq
  simp [hp,hx] at hq

theorem wall_compatible (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (w : Word d x.t)
    (s : Source d x.t) (b : Tape) : compatible L p x w [wallPart L p x w s b (slot0 hd)] := by
  refine Or.inr ⟨?_,valid_single L x hg w _ rfl rfl rfl rfl rfl rfl rfl⟩
  change _ ∈ decorate L p x w [wall s b]
  rw [wall_decorate L p x hd w]
  exact List.mem_singleton_self _

theorem wall_tags (w : Word d x.t) (s : Source d x.t) (b : Tape) (j : Fin d) :
    ∀ e ∈ tags L x w (wallPart L p x w s b j), e.1 = ∅ := by
  intro e he
  have hh : tags L x w (wallPart L p x w s b j) =
      [(tags L x w (wallPart L p x w s b j))[0]?.getD (∅,∅)] := rfl
  rw [hh,List.mem_singleton] at he
  subst e
  rfl

end Wall


section Factor
open D2
variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (s : Source d x.t) (b : Tape) (j : Fin d)

theorem wall_factor (hw : (start L p x (permanents x.P w) s).work = [.ob 0 x.t []])
    (hf : (start L p x (permanents x.P w) s).fixed = [(0,x.t)]) (η : Ω L p x) :
    D8.replayFactor L p x w η Q ρ (wallPart L p x w s b j) =
      value Q L p x w ρ (start L p x (permanents x.P w) s) η.1.1 := by
  let a := start L p x (permanents x.P w) s
  let e := D3.draw w ρ
  let f (β : D3.Beta d x.t) :=
    D3.initialTable Q s e (0,x.t) [] [] (D3.physical x w s β η.1.1)
  let v := (∑ β, (1 * (f β * 1) : ℝ)) / Fintype.card (D3.Beta d x.t)
  have he : D3.average x w s (D3.initial Q e a) η.1.1 = v := by
    change a.work = _ at hw
    change a.fixed = _ at hf
    simp only [D3.average,D3.Layer.eval,D3.initial,hw,hf]
    rfl
  change PhiIn.sgnC s.sign * (v : ℂ) =
    ((if s.sign then -D3.average x w s (D3.initial Q e a) η.1.1
      else D3.average x w s (D3.initial Q e a) η.1.1 : ℝ) : ℂ)
  rw [he]
  cases s.sign <;> simp [PhiIn.sgnC]

theorem wall_full (hw : (start L p x (permanents x.P w) s).work = [.ob 0 x.t []])
    (hf : (start L p x (permanents x.P w) s).fixed = [(0,x.t)]) (u : U3) (η : Ω L p x) :
    full Q L p x w ρ η (wallPart L p x w s b j) u 1 1 =
      (mon (s.degree p.R) u * value Q L p x w ρ (start L p x (permanents x.P w) s) η.1.1) *
      D8.coverFactor L p x w η (wallPart L p x w s b j) := by
  have hr : D4.rows (wallPart L p x w s b j).recd = [] := rfl
  have hi : (wallPart L p x w s b j).intrinsic = s.degree p.R := rfl
  have hem : D8.emit L p x w η (wallPart L p x w s b j) = 1 := by
    simp [D8.emit,emissions,hr,SC.Z12.emitProd]
  simp [full,D8.scalar,hi,wall_factor L p x Q w ρ s b j hw hf,hem,hr,mul_assoc]

end Factor


section Packets
variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)

open Classical in
def packet (a : Replay d x.t) (η : Ω L p x) : ℂ :=
  (((split L p x a).filter (fun c => decide (compatible L p x w c))).map fun c =>
    (c.map fun I => full Q L p x w ρ η I u 1 1).prod).sum

def total (l : List (Replay d x.t)) (η : Ω L p x) : ℂ :=
  (l.map fun a => packet L p x Q w ρ u a η).sum

theorem shadow_packets :
    (fun η => shadow Q L p x w ρ η u 1 1) =
      total L p x Q w ρ u (finals L p x (permanents x.P w)) := by
  classical
  funext η
  unfold shadow D8.placements total
  induction finals L p x (permanents x.P w) with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.filter_append,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]
    rfl

def Balanced (l : List (Replay d x.t)) : Prop :=
  Integrable (total L p x Q w ρ u l) (μ L p x) ∧
  (∫ η, total L p x Q w ρ u l η ∂μ L p x) = (l.map (P3.weight Q L p x w ρ u)).sum

theorem balanced_nil : Balanced L p x Q w ρ u [] := by
  unfold Balanced total
  simp

theorem balanced_cons {a : Replay d x.t} {l : List (Replay d x.t)}
    (ha : Balanced L p x Q w ρ u [a]) :
    Balanced L p x Q w ρ u (a :: l) ↔ Balanced L p x Q w ρ u l := by
  have e : total L p x Q w ρ u (a :: l) =
      total L p x Q w ρ u [a] + total L p x Q w ρ u l := by
    funext η
    simp [total]
  rw [Balanced, e]
  constructor
  · rintro ⟨h,he⟩
    have hi := h.sub ha.1
    rw [add_sub_cancel_left] at hi
    rw [integral_add' ha.1 hi, ha.2] at he
    exact ⟨hi, by simpa using he⟩
  · rintro ⟨hi,he⟩
    refine ⟨ha.1.add hi,?_⟩
    rw [integral_add' ha.1 hi, ha.2, he]
    simp


theorem balanced_perm {l r : List (Replay d x.t)} (h : l.Perm r) :
    Balanced L p x Q w ρ u l ↔ Balanced L p x Q w ρ u r := by
  have he : total L p x Q w ρ u l = total L p x Q w ρ u r :=
    funext fun _ => (h.map _).sum_eq
  unfold Balanced
  rw [he,(h.map _).sum_eq]

/-- Terms already evaluated may be removed without any termwise
assumption on the remaining signed histories. -/
theorem balanced_filter (l : List (Replay d x.t)) (f : Replay d x.t → Bool)
    (hf : ∀ a ∈ l, f a = false → Balanced L p x Q w ρ u [a]) :
    Balanced L p x Q w ρ u l ↔ Balanced L p x Q w ρ u (l.filter f) := by
  suffices ∀ l r : List (Replay d x.t),
      (∀ a ∈ l, f a = false → Balanced L p x Q w ρ u [a]) →
      (Balanced L p x Q w ρ u (l ++ r) ↔ Balanced L p x Q w ρ u (l.filter f ++ r)) by
    simpa using this l [] hf
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro r ha
    have hb := fun b h => ha b (List.mem_cons_of_mem a h)
    cases e : f a with
    | false =>
      simp only [List.cons_append,List.filter_cons,e,Bool.false_eq_true,if_false]
      exact (balanced_cons L p x Q w ρ u (ha _ (by simp) e)).trans (ih r hb)
    | true =>
      simp only [List.cons_append,List.filter_cons,e,if_true]
      have hp (l : List (Replay d x.t)) : (a :: (l ++ r)).Perm (l ++ a :: r) :=
        List.perm_middle.symm
      exact (balanced_perm L p x Q w ρ u (hp l)).trans
        ((ih (a :: r) hb).trans (balanced_perm L p x Q w ρ u (hp _).symm))


theorem neutral_balanced (hd : 2 ≤ d) (hg : 1 ≤ L.block.g)
    (s : Source d x.t) (hs : s ∈ original x) (hn : s.occurrence = [0])
    (hu : unfinishedAny (start L p x (permanents x.P w) s).work = false) :
    Balanced L p x Q w ρ u [start L p x (permanents x.P w) s] := by
  classical
  have := prob L p x
  let a := start L p x (permanents x.P w) s
  have hsrc : a.src = s := rfl
  have hspl : split L p x a = [[]] := by
    change unfinishedAny a.work = false at hu
    simp [split,hu,hsrc,hn]
  have hp : total L p x Q w ρ u [a] = fun _ => 1 := by
    have hc : compatible L p x w [] := Or.inl rfl
    funext η
    simp [total,packet,hspl,hc]
  have hm : P3.weight Q L p x w ρ u a = 1 := by
    unfold P3.weight
    rw [hsrc, mul_sum]
    calc
      _ = ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) := by
        apply sum_congr rfl
        intro σ _
        unfold a
        rw [mul_left_comm, neutral_weight L p x Q hg w ρ u hs hn, mul_one]
      _ = 1 := by rw [← Complex.ofReal_sum,sum_gibbsW _ hd,Complex.ofReal_one]
  change Balanced L p x Q w ρ u [a]
  simp [Balanced,hp,hm]

theorem wall_balanced (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hk : (K₀).Ok)
    (hM : 1 ≤ (K₀).M20) (s : Source d x.t) (hs : s ∈ original x)
    (hw : (start L p x (permanents x.P w) s).work = [.ob 0 x.t []])
    (hf : (start L p x (permanents x.P w) s).fixed = [(0,x.t)])
    (hp : (start L p x (permanents x.P w) s).walls = [(0,x.t)]) :
    Balanced L p x Q w ρ u [start L p x (permanents x.P w) s] := by
  classical
  by_cases hn : s.occurrence = [0]
  · exact neutral_balanced L p x Q w ρ u hd hg s hs hn (by rw [hw]; rfl)
  let a := start L p x (permanents x.P w) s
  obtain ⟨b,hb⟩ := wall_split L p x hd w a hs hn hw rfl hp hf
  let I := wallPart L p x w s b (slot0 hd)
  change split L p x a = [[I]] at hb
  have hc : compatible L p x w [I] := wall_compatible L p x hd hg w s b
  let f := fun σ => mon (s.degree p.R) u * value Q L p x w ρ a σ
  have ht : total L p x Q w ρ u [a] =
      fun η => f η.1.1 * ([I].map (D8.coverFactor L p x w η)).prod := by
    funext η
    simp only [total,List.map_singleton,List.sum_singleton,packet,hb,List.filter_cons,hc,
      decide_true,if_true,List.filter_nil,List.prod_singleton]
    exact wall_full L p x Q w ρ s b (slot0 hd) hw hf u η
  have hm : moments x ([I].flatMap (tags L x w)) = 1 := by
    apply moments_no_demands
    rw [List.flatMap_singleton]
    exact wall_tags L p x w s b _
  have hlen : ([I].flatMap (tags L x w)).length ≤ (K₀).M20 := by
    change 1 ≤ (K₀).M20
    exact hM
  obtain ⟨hi,he⟩ := spin_cover L p x hd hk w [I] hlen f
  change Balanced L p x Q w ρ u [a]
  rw [Balanced,ht]
  refine ⟨hi,?_⟩
  rw [he,hm,mul_one,List.map_singleton,List.sum_singleton,P3.weight,mul_sum]
  exact sum_congr rfl fun σ _ => mul_left_comm _ _ _

end Packets


section Reduction
open D2

/-- A source is covered when all sites from the initial to the terminal
sentinel are filled by its own gap closure. This test ignores the other
permanent vertices. -/
def Covered (s : Source d x.t) : Prop :=
  Icc 0 x.t ⊆ closeSet L.block.g x.t (insert 0 (insert x.t (support p.R s)))

theorem covered_short (ht : x.t ≤ L.block.g) (s : Source d x.t) : Covered L p x s := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),0,by simp,x.t,by simp,hl,hu,by omega⟩


theorem start_covered (w : Word d x.t) {s : Source d x.t} (hc : Covered L p x s) :
    (start L p x (permanents x.P w) s).work = [.ob 0 x.t []] := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let U := support p.R s
  have hc' : Icc 0 x.t ⊆ closeSet L.block.g x.t (U ∪ P) := by
    have hsub : insert 0 (insert x.t U) ⊆ U ∪ P := by
      rw [insert_subset_iff,insert_subset_iff]
      exact ⟨by simp [P],by simp [P],subset_union_left⟩
    intro i hi
    obtain ⟨h,a,ha,b,hb,hc⟩ := mem_filter.mp (hc hi)
    exact mem_filter.mpr ⟨h,a,hsub ha,b,hsub hb,hc⟩
  change (spans L.block.g x.t (U ∪ P)).map (item p.R s P) = _
  have hn : ¬Disjoint P (Icc 0 x.t) :=
    fun h => disjoint_left.mp h (mem_insert_self _ _) (by simp)
  simp [full_span hc',item,hn]

theorem covered_balanced (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hk : (K₀).Ok)
    (hM : 1 ≤ (K₀).M20) (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : U3) (s : Source d x.t) (hs : s ∈ original x) (hc : Covered L p x s) :
    Balanced L p x Q w ρ u [start L p x (permanents x.P w) s] := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let U := support p.R s
  let a := start L p x (permanents x.P w) s
  have hw : a.work = [.ob 0 x.t []] := start_covered L p x w hc
  by_cases hn : s.occurrence = [0]
  · exact neutral_balanced L p x Q w ρ u hd hg s hs hn (by change unfinishedAny a.work = _; rw [hw]; rfl)
  have hf : a.fixed = [(0,x.t)] := by
    change fixedSpans L.block.g x.t P U = _
    simp [fixedSpans, P, U, full_span hc, first_wit]
  apply wall_balanced L p x Q w ρ u hd hg hk hM s hs hw hf
  change paidWalls L.block.g x.t P U a.fixed = _
  rw [hf]
  simp [paidWalls,P,U,active hs hn p.R,first_wit]
  apply full_span
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2), i,hi,i,hi,
    le_rfl,le_rfl,Nat.le_add_right _ _⟩


open Classical in
def residual (w : Word d x.t) :=
  (finals L p x (permanents x.P w)).filter fun a =>
    !decide (Covered L p x a.src ∨ a.src.occurrence = [0])

theorem residual_short (ht : x.t ≤ L.block.g) (w : Word d x.t) :
    residual L p x w = [] := by
  classical
  unfold residual
  rw [short_finals L p x ht]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a h
  obtain ⟨ha, hb⟩ := List.mem_filter.mp h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
  have he : (start L p x (permanents x.P w) s).src = s := rfl
  simp [he,covered_short L p x ht] at hb

theorem balanced_iff_residual (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hk : (K₀).Ok)
    (hM : 1 ≤ (K₀).M20) (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : U3) :
    Balanced L p x Q w ρ u (finals L p x (permanents x.P w)) ↔
    Balanced L p x Q w ρ u (residual L p x w) := by
  classical
  apply balanced_filter
  intro a hf ha
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hs := (P3.layer_reach p x L w hf).1
  simp only [Bool.not_eq_false',decide_eq_true_eq] at ha
  rcases ha with hc|hn
  · have he := covered_balanced L p x hd hg hk hM Q w ρ u a.src hs hc
    have hw := start_covered L p x w hc
    have ha := start_only L p x w hf (by rw [hw]; rfl)
    rwa [← ha] at he
  · have hw := neutral_work L p x w hs hn
    have he := neutral_balanced L p x Q w ρ u hd hg a.src hs hn hw
    rwa [← start_only L p x w hf hw] at he

theorem residual_positive (w : Word d x.t) {a : Replay d x.t} (hr : 1 ≤ p.R)
    (ha : a ∈ residual L p x w) : a.src.degree p.R ≠ 0 := by
  intro hz
  obtain ⟨hf,h⟩ := List.mem_filter.mp ha
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have he := zero_occurrence hr (P3.layer_reach p x L w hf).1 hz
  simp [he] at h

end Reduction

section Assembly
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- The residual condition concerns only the sum of histories outside the single
fixed component. Integrability is also obtained at the unmasked point. -/
theorem agreement_of_residual
    (hr : ∀ w : Word d x.t, x.P.live w → ∀ ρ u,
      Balanced L₀ p x Q w ρ u (residual L₀ p x w)) :
    Agreement (make hd Q ε h p x) := by
  intro w hw ρ u
  have hgrid := P6.grid hd Q ε h p x
  have hb := (balanced_iff_residual L₀ p x hd (P3.gap_pos hd Q ε h)
    hgrid.2.1 hgrid.2.2.1 Q w ρ u).mpr (hr w hw ρ u)
  change (∫ η, shadow Q L₀ p x w ρ η u 1 1 ∂μ L₀ p x) =
    ((finals L₀ p x (permanents x.P w)).map (P3.weight Q L₀ p x w ρ u)).sum
  have he := congrArg (fun f => ∫ η, f η ∂μ L₀ p x) (shadow_packets L₀ p x Q w ρ u)
  exact he.trans hb.2

/-- Agreement at all horizons up to the gap parameter, including the
single-step mask-one probe. No liveness or degree budget is needed
for the equality of the integrated sums on these paths. -/
theorem agreement_short (ht : x.t ≤ (L₀).block.g) :
    Agreement (make hd Q ε h p x) := by
  apply agreement_of_residual
  intro w _ ρ u
  rw [residual_short L₀ p x ht]
  exact balanced_nil L₀ p x Q w ρ u

end Assembly

section Disintegrate

/-! ## A20 for arbitrary placements, including active rows

Use a permutation of the probability coordinates, so no absolute
integrability premise on the other kernels enters a single product.
This does not interchange a possibly nonintegrable sum and an integral.
-/

private theorem isolate_middle {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] (f : A × C → ℂ) (g : B → ℂ) :
    (∫ z, f (z.1,z.2.2) * g z.2.1 ∂α.prod (β.prod γ)) =
      (∫ y, f y ∂α.prod γ) * ∫ b, g b ∂β := by
  let e : A × C × B ≃ᵐ A × B × C :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  have hs : MeasurePreserving e (α.prod (γ.prod β)) (α.prod (β.prod γ)) := by
    refine ⟨e.measurable,?_⟩
    change Measure.map (Prod.map id Prod.swap) (α.prod (γ.prod β)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  rw [← hs.integral_comp', ← (measurePreserving_prodAssoc α γ β).integral_comp']
  exact integral_prod_mul f g

abbrev Other := D7.Fourier L p x × D7.Signs L p x × D7.Phases L p x × D7.Collisions L p x

def otherLaw : Measure (Other L p x) :=
  (D7.fourierLaw L p x).prod ((D7.signLaw L p x).prod ((D7.phaseLaw L p x).prod
    (D7.collisionLaw L p x)))

theorem other_prob : IsProbabilityMeasure (otherLaw L p x) := by
  have := N2.unitLaw_prob
  have := D7.uniform_prob (by decide : 0 < 2)
  have := D7.uniform_prob (show 0 < D7.order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (D7.occurrences L p x)
  have := D7.discrete_prob _ hw.1 hw.2.1
  unfold otherLaw D7.fourierLaw D7.signLaw D7.phaseLaw D7.collisionLaw
  infer_instance

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3)
    (z v : ℂ)

def withoutCover (η : Ω L p x) (I : Part d x.t) : ℂ :=
  mon I.intrinsic u * z^I.cost *
    (D8.replayFactor L p x w η Q ρ I * D8.emit L p x w η I *
      ((D4.rows I.recd).map fun q => D8.row L p x w η I.recd q v).prod)

def remainderProduct (c : List (Part d x.t)) (y : D6.Sample L p x × Other L p x) : ℂ :=
  (c.map (withoutCover L p x Q w ρ u z v (y.1,(fun _ => (0,0)),y.2))).prod

theorem placement_product (c : List (Part d x.t)) (η : Ω L p x) :
    (c.map fun I => full Q L p x w ρ η I u z v).prod =
      remainderProduct L p x Q w ρ u z v c (η.1,η.2.2) *
        gridProd L p x (c.flatMap (tags L x w)) η.2.1 := by
  rw [← cover_eq L p x η w c (all_declared L x w c)]
  unfold remainderProduct
  rw [← List.prod_map_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro I _
  have h : withoutCover L p x Q w ρ u z v (η.1,(fun _ => (0,0)),η.2.2) I =
      withoutCover L p x Q w ρ u z v η I := rfl
  rw [h]
  unfold full D8.scalar withoutCover
  ac_rfl

theorem placement_integral (hd : 2 ≤ d) (hk : (K₀).Ok) (c : List (Part d x.t))
    (hM : (c.flatMap (tags L x w)).length ≤ (K₀).M20) :
    (∫ η, (c.map fun I => full Q L p x w ρ η I u z v).prod ∂μ L p x) =
      (∫ y, remainderProduct L p x Q w ρ u z v c y
          ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) * moments x (c.flatMap (tags L x w)) := by
  have := D7.sampleLaw_prob L p x hd hk
  have := D7.coverPoint_prob K₀ hk
  have := other_prob L p x
  have : IsProbabilityMeasure (D7.coverLaw L p x) := by unfold D7.coverLaw; infer_instance
  simp_rw [D7.μ_eq L p x hd hk,placement_product L p x Q w ρ u z v c]
  rw [← cover_integral L p x hk _ hM]
  exact isolate_middle (D7.sampleLaw L p x) (D7.coverLaw L p x) (otherLaw L p x)
    (remainderProduct L p x Q w ρ u z v c) (gridProd L p x _)

/-- The multiplicity before imposing the contact filter. As in
SCCoverN_a20_cancel_prod.lean:12–34 the excluded tag is a demand
with no second declaration. -/
def choices (es : List (Pair x)) : ℕ :=
  ∏ a : D7.Tag x, (expAt x a.val Prod.fst es + expAt x a.val Prod.snd es - 1) ^
    expAt x a.val Prod.fst es

def supplied (es : List (Pair x)) : Prop :=
  ∀ a : D7.Tag x, ¬ (expAt x a.val Prod.fst es = 1 ∧ expAt x a.val Prod.snd es = 0)

theorem lone_zero {es : List (Pair x)} (hn : ¬ supplied x es) : moments x es = 0 := by
  unfold supplied at hn
  obtain ⟨a,h⟩ := not_forall.mp hn
  obtain ⟨ha,hb⟩ := not_not.mp h
  exact prod_eq_zero (mem_univ a) (by simp [ha,hb,a20Mom])

theorem choices_moments (es : List (Pair x)) (hs : supplied x es) :
    (choices x es : ℂ) * moments x es = 1 := by
  unfold choices moments
  rw [Nat.cast_prod, ← prod_mul_distrib]
  refine prod_eq_one fun a _ => ?_
  let r := expAt x a.val Prod.fst es
  let k := expAt x a.val Prod.snd es
  have h : ¬ (r = 1 ∧ k = 0) := hs a
  change (((r + k - 1) ^ r : ℕ) : ℂ) * (a20Mom r k : ℂ) = 1
  by_cases hr : r = 0
  · simp [hr,a20Mom]
  have hne : ((r + k - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [a20Mom,if_neg hr,if_neg h,Nat.cast_pow,Complex.ofReal_pow,Complex.ofReal_inv,
    Complex.ofReal_natCast,← mul_pow,mul_inv_cancel₀ hne,one_pow]

/-- Cancellation with the full count. No equality between this count
and the size after filtering is assumed. -/
theorem placement_cancel (hd : 2 ≤ d) (hk : (K₀).Ok) (c : List (Part d x.t))
    (hM : (c.flatMap (tags L x w)).length ≤ (K₀).M20) :
    let es := c.flatMap (tags L x w)
    ((choices x es : ℂ) * ∫ η, (c.map fun I => full Q L p x w ρ η I u z v).prod ∂μ L p x) =
      (by classical exact if supplied x es then
        ∫ y, remainderProduct L p x Q w ρ u z v c y ∂(D7.sampleLaw L p x).prod (otherLaw L p x)
        else 0) := by
  classical
  dsimp only
  rw [placement_integral L p x Q w ρ u z v hd hk c hM,mul_left_comm]
  split
  · next hs => rw [choices_moments x _ hs,mul_one]
  · next hs => rw [lone_zero x hs,mul_zero,mul_zero]

end Disintegrate

section Walsh
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The subset characters used by the high-order read. -/
def chi (A D : Finset α) := (-1 : ℂ) ^ (A ∩ D).card

omit [Fintype α] in
private theorem chi_eq (A D : Finset α) :
    chi A D = ∏ i ∈ A, (if i ∈ D then (-1 : ℂ) else 1) := by
  rw [← prod_filter, filter_mem_eq_inter, prod_const]
  rfl

private theorem orthogonal (D E : Finset α) :
    (∑ A ∈ (univ : Finset α).powerset, chi A D * chi A E) =
      if E = D then (2 : ℂ) ^ Fintype.card α else 0 := by
  let f := fun i => (if i ∈ D then (-1 : ℂ) else 1) * (if i ∈ E then (-1 : ℂ) else 1)
  have hc (A : Finset α) : chi A D * chi A E = ∏ i ∈ A, f i := by
    rw [chi_eq,chi_eq,← prod_mul_distrib]
  simp_rw [hc]
  rw [← prod_one_add]
  by_cases h : E = D
  · rw [if_pos h]
    have hh (i : α) : 1 + f i = 2 := by
      by_cases hi : i ∈ D <;> norm_num [f,h,hi]
    simp [hh]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, ¬ (i ∈ E ↔ i ∈ D) := not_forall.mp fun hh => h (Finset.ext hh)
    apply prod_eq_zero (mem_univ i)
    by_cases he : i ∈ E <;> by_cases hd : i ∈ D <;> simp [f,he,hd] at hi ⊢

theorem walsh_sum (F : Finset α → ℂ) (D : Finset α) :
    (∑ A ∈ (univ : Finset α).powerset, chi A D *
      ((∑ E ∈ (univ : Finset α).powerset, chi A E * F E) / (2 : ℂ) ^ Fintype.card α)) = F D := by
  simp only [← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal]
  simp [ite_mul]

/-- Substituting the exact characters for the Z12 reads in the
remainder recovers the stopped response (CA1V2_D8.lean:583–589). -/
theorem high_response (η : Ω L p x) (a : D8.Request x) (D : D8.Labels x) (v : ℂ) :
    (∑ A ∈ (univ : D8.Labels x).powerset, (-1 : ℂ) ^ (A ∩ D).card *
      ((∑ E ∈ (univ : D8.Labels x).powerset, (-1 : ℂ) ^ (A ∩ E).card *
        D8.response L p x η a E v) / (2 : ℂ) ^ (univ : D8.Labels x).card)) =
      D8.response L p x η a D v :=
  walsh_sum (fun E => D8.response L p x η a E v) D

end Walsh


section Differences
variable {α : Type} [DecidableEq α]

private def atom (q : α → ℂ) (U B : Finset α) : ℂ :=
  ∏ i ∈ U, if i ∈ B then q i else 1 - q i

private theorem atom_moment (q : α → ℂ) (U A : Finset α) (ha : A ⊆ U) :
    (∑ B ∈ U.powerset, if A ⊆ B then atom q U B else 0) = ∏ i ∈ A, q i := by
  let g := fun i => if i ∈ A then 0 else 1 - q i
  have hg (i : α) : q i + g i = if i ∈ A then q i else 1 := by
    by_cases h : i ∈ A <;> simp [g,h]
  calc
    _ = ∑ B ∈ U.powerset, (∏ i ∈ B, q i) * (∏ i ∈ U \ B, g i) := by
      refine sum_congr rfl fun B hb => ?_
      have hu := mem_powerset.mp hb
      by_cases h : A ⊆ B
      · rw [if_pos h,atom,← prod_sdiff hu,mul_comm]
        congr 1
        · exact prod_congr rfl fun i hi => if_pos hi
        · refine prod_congr rfl fun i hi => ?_
          have hn := (mem_sdiff.mp hi).2
          simp [g,hn,mt (@h i) hn]
      · obtain ⟨i,hi,hb⟩ := not_subset.mp h
        rw [if_neg h,prod_eq_zero (mem_sdiff.mpr ⟨ha hi,hb⟩) (show g i = 0 by simp [g,hi]),
          mul_zero]
    _ = ∏ i ∈ U, (q i + g i) := (prod_add q g U).symm
    _ = _ := by simp_rw [hg]; rw [prod_ite_mem,inter_eq_right.mpr ha]

private theorem mix (q : α → ℂ) (U : Finset α) (g : Finset α → ℂ) :
    (∑ A ∈ U.powerset, I14.mobius g A * ∏ i ∈ A, q i) =
      ∑ B ∈ U.powerset, atom q U B * g B := by
  calc
    _ = ∑ A ∈ U.powerset, ∑ B ∈ U.powerset,
        if A ⊆ B then atom q U B * I14.mobius g A else 0 := by
      refine sum_congr rfl fun A ha => ?_
      rw [← atom_moment q U A (mem_powerset.mp ha), mul_comm, sum_mul]
      simp only [ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun B hb => ?_
      have h : U.powerset.filter (· ⊆ B) = B.powerset := by
        ext A
        simp only [mem_filter,mem_powerset]
        exact ⟨And.right,fun hk => ⟨hk.trans (mem_powerset.mp hb),hk⟩⟩
      rw [← sum_filter,h,← mul_sum,I14.sum_mobius]

open D8
variable (η : Ω L p x) (a : D8.Request x) (D : D8.Labels x)

def stopMean (i : SC.Proj.Pos (d-1)) : ℂ :=
  SCShort.thCDF L.block.thDens (∑ j ∈ D, massAt L x a i j)

theorem stop_complements (A : Mask d) :
    (∑ T ∈ A.powerset, (-1 : ℂ)^T.card *
        ∏ i ∈ T, (SCShort.thTail L.block.thDens (∑ j ∈ D, massAt L x a i j) : ℂ)) =
      ∏ i ∈ A, stopMean L x a D i := by
  let f := fun i => (SCShort.thTail L.block.thDens (∑ j ∈ D, massAt L x a i j) : ℂ)
  have hh (i) : stopMean L x a D i = 1 + -f i := by
    simp [stopMean,f,SCShort.thTail]
  simp_rw [hh,prod_one_add,prod_neg]
  rfl

theorem low_response (b : ℕ) :
    (∑ A ∈ (roots L x a).powerset,
      difference L p x η a A b * ∏ i ∈ A, stopMean L x a D i) =
    ∑ B ∈ (roots L x a).powerset,
      (stoppedProb L x a D B : ℂ) * taylorCoef b (D8.change L p x η a B) := by
  let g := fun B => taylorCoef b (D8.change L p x η a B)
  have hd (A : Mask d) : difference L p x η a A b = I14.mobius g A := by
    refine sum_congr rfl fun B hb => ?_
    rw [card_sdiff_of_subset (mem_powerset.mp hb),Complex.real_smul]
    simp [g]
  simp_rw [hd]
  rw [mix]
  refine sum_congr rfl fun B _ => congrArg (· * g B) ?_
  unfold stoppedProb atom
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ B <;> simp [h,stopMean,SCShort.thTail]

theorem stopped_reconstruction (v : ℂ) :
    (∑ b ∈ range (H p x + 1), v^b *
      ∑ A ∈ (roots L x a).powerset,
        difference L p x η a A b * ∏ i ∈ A, stopMean L x a D i) +
      D8.response L p x η a D v =
    ∑ B ∈ (roots L x a).powerset,
      (stoppedProb L x a D B : ℂ) * D8.change L p x η a B v := by
  simp_rw [low_response L p x η a D]
  simp only [mul_sum]
  rw [sum_comm,D8.response,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp only [D8.remainder,mul_sub,mul_sum]
  let g := D8.change L p x η a B
  let m : ℂ := stoppedProb L x a D B
  have he : (∑ b ∈ range (H p x + 1), v ^ b * (m * taylorCoef b g)) =
      ∑ b ∈ range (H p x + 1), m * (taylorCoef b g * v ^ b) :=
    sum_congr rfl fun _ _ => by ring
  rw [he]
  simp only [m,g]
  ring

end Differences

section Z12

/-- Keep the two spin coordinates, statuses, continuous draws and all
auxiliary coordinates fixed while integrating the Z12 trials. -/
def withTrials (η : Ω L p x) (ω : Hid2.Z12Om K₀ ((D6.hidden x L p).toV2)) : Ω L p x :=
  ((η.1.1,η.1.2.1,η.1.2.2.1,ω,η.1.2.2.2.2),η.2)

def emitsAt (w : Word d x.t) (I : Part d x.t) :=
  ((emissions x I).map (D5.emEnc x w)).toFinset

theorem read_family (η : Ω L p x) (ω : Hid2.Z12Om K₀ ((D6.hidden x L p).toV2)) (rd : Finset (D7.ReadAddr L p x)) :
    (∏ a ∈ rd, D8.read L p x (withTrials L p x η ω) a.val) =
    SC.Z12.readProd (K₀).BZ12 (Hid2.JA ((D6.hidden x L p).toV2)) (Hid2.ℓA ((D6.hidden x L p).toV2)) rd ω := by
  unfold SC.Z12.readProd
  apply prod_congr rfl
  intro a _
  simp only [D8.read,dif_pos a.property,SC.Z12.readProd,prod_singleton]
  rfl

/-- Apply Z12 simultaneously, before exposing any of the trials.
Reads are indexed by their physical addresses. -/
theorem z12_joint (hk : (K₀).Ok) (w : Word d x.t) (η : Ω L p x)
    {ι : Type} [DecidableEq ι] (R : Finset ι) (I : ι → Part d x.t)
    (rd : ι → Finset (D7.ReadAddr L p x))
    (hr : (R : Set ι).PairwiseDisjoint rd)
    (he : (R : Set ι).PairwiseDisjoint (fun i => emitsAt x w (I i))) :
    (∑ ω, (Hid2.z12Law K₀ ((D6.hidden x L p).toV2) ω : ℂ) * ∏ i ∈ R,
      D8.emit L p x w (withTrials L p x η ω) (I i) *
      ∏ b ∈ rd i, D8.read L p x (withTrials L p x η ω) b.val) =
      ∏ a ∈ R.biUnion rd, ∏ j ∈ (R.biUnion fun i => emitsAt x w (I i)) ∩ Hid2.JA ((D6.hidden x L p).toV2) a,
        D8.phaseAt L p x η a j := by
  let u := fun (n : ℕ) =>
    (((D8.dictionary L p x η).find? fun e => e.1 == n).map Prod.snd).getD (fun _ => 1)
  let raw := fun i => (rd i).image Subtype.val
  let em := fun i => emitsAt x w (I i)
  have hraw : (fun i => Vals2.readsA ((D6.hidden x L p).toV2) (raw i)) = rd := by
    funext i
    ext a
    simp only [Vals2.readsA,raw,mem_filter,mem_univ,true_and,mem_image]
    exact ⟨fun ⟨b,hb,h⟩ => (Subtype.ext h : b = a) ▸ hb,fun ha => ⟨a,ha,rfl⟩⟩
  have hlen : ∀ a, 1 ≤ Hid2.ℓA ((D6.hidden x L p).toV2) a := fun _ => le_max_left 1 _
  have h := z12_factor_mean K₀ hk ((D6.hidden x L p).toV2) hlen u raw em R (by rw [hraw]; exact hr) he
  rw [hraw] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun ω _ => congrArg (_ * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  have hrd : Vals2.readsA ((D6.hidden x L p).toV2) (raw i) = rd i := congrFun hraw i
  rw [read_family,Vals2.z12Fac,SC.Z12.phaseProd,hrd]
  rfl

end Z12

section Endpoints
open SC.KID

/-- B22 on exactly the two signed alternatives inserted by D4, with
the current marks including those coming from idle permanent sites. -/
theorem endpoints (w : Word d x.t) (r : RowD) (hr : r.alt = none)
    (hs : D4.short r = true) (M : Finset ℕ) (K : Option ℕ → ℂ) :
    ((D4.alternatives x.t true r).map fun q =>
      if Disjoint M q.forbWin then D8.endpoint x w q K else 0).sum =
      if D8.successor x w r then
        kAtFirstMark r.pos (x.t-r.pos) M (fun h => K (some h)) (K none)
      else K none := by
  simp only [D4.alternatives,hs,Bool.and_true,if_true,List.map_cons,List.sum_cons,
    SCGen.sum_map_flatMap]
  rw [← List.sum_toFinset _ List.nodup_range', List.toFinset_range'_1_1]
  have h₀ : r.forbWin = ∅ := by simp [RowD.forbWin,hr]
  have h₁ : D8.endpoint x w r K = K none := by simp [D8.endpoint,hr]
  rw [h₀,if_pos (disjoint_empty_right _),h₁]
  cases h : D8.successor x w r with
  | false =>
    unfold D8.successor at h
    simp [D8.endpoint,D8.successor,h]
  | true =>
    rw [if_pos rfl,b22_alt_expand_proof]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold D8.successor at h
    simp only [List.map_nil,List.sum_nil,add_zero,
      D8.endpoint,D8.successor,h,if_true,RowD.forbWin,forbWinAlt]
    by_cases hp : Disjoint M (Icc (r.pos + 1) (r.pos + i - 1)) <;>
      by_cases hn : Disjoint M (Icc (r.pos + 1) (r.pos + i)) <;> simp [hp,hn]

end Endpoints

end P7
end CritFPTAS.CA1V2J
