import CritFPTAS.CA1V2I
import CritFPTAS.SCShortN_s4_fourier_tail
import CritFPTAS.SCShortN_z7_second
import CritFPTAS.SCProjN_k1_mean_zero
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P3
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.CA1V2_P7_Integral
import CritFPTAS.CA1V2_P7_Slots
import CritFPTAS.CA1V2_P7_Regularity

/-!
# CA-1 v2, P7. Regrouping the unmasked average

Use the exact degree of a split and integrate the A20 coordinates
before combining signed terms. All lists retain their multiplicities.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
namespace P7
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m t : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "K₀" => D6.Grid L p x

section Grade

open Classical in
def accepted (w : Word d x.t) (a : Replay d x.t) :=
  (split L p x a).filter fun c => decide (compatible L p x w c)

private theorem mon_add (b c : A3) (u : U3) :
    mon (b+c) u = mon b u * mon c u := by
  simp only [mon,Prod.fst_add,Prod.snd_add,pow_add]
  ring

private theorem product_monomial (Q : Quadrature d m) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : U3) (η : Ω L p x) (c : List (Part d x.t)) :
    (c.map fun I => full Q L p x w ρ η I u 1 1).prod =
      mon (c.map Part.intrinsic).sum u * (c.map fun I => full Q L p x w ρ η I 1 1 1).prod := by
  induction c with
  | nil => simp [mon]
  | cons I c ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,mon_add,ih]
    have h : mon I.intrinsic 1 = 1 := by simp [mon]
    simp only [full,h,one_mul]
    ac_rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem placement_grade (ho : OK (L₀).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) {a : Replay d x.t} (ha : a ∈ finals L₀ p x (permanents x.P w))
    {c : List (Part d x.t)} (hc : c ∈ accepted L₀ p x w a) :
    (c.map Part.intrinsic).sum = a.src.degree p.R ∧
    (c.flatMap (tags L₀ x w)).length ≤ (D6.Grid L₀ p x).M20 := by
  classical
  obtain ⟨hs,he⟩ := List.mem_filter.mp hc
  have hm := missing_proof hd Q ε h p x ho
  have hwalls := walls_proof hd Q ε h p x ho
  have hor := origin_proof hd Q ε h p x ho
  have hg := graded_proof hd Q ε h p x ho hm hor hwalls
  have hpaid := paid_proof hd Q ε h p x ho hm hor hwalls
  have hgr := grid_proof hd Q ε h p x ho hpaid hg
  have hbare : (x.P.bareRun w).isSome := by
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hw
    obtain ⟨s,hs,_⟩ := x.P.live_bare w v hv
    exact Option.isSome_iff_exists.mpr ⟨s,hs⟩
  have hl : c ∈ lists (make hd Q ε h p x) w :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,ha,hs⟩,he⟩
  refine ⟨?_,(hgr.2.2.2 w a ha c hs).1⟩
  have hu := (hor w hw a ha c hs (of_decide_eq_true he)).1
  refine Eq.trans (congrArg List.sum ?_) hu
  apply List.map_congr_left
  exact fun I hi => (hg I ((hm w hbare).2 c hl I hi)).2.2.1

theorem integrated_placement (ho : OK (L₀).K ε p x) (w : Word d x.t)
    (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3)
    {a : Replay d x.t} (ha : a ∈ finals L₀ p x (permanents x.P w))
    {c : List (Part d x.t)} (hc : c ∈ accepted L₀ p x w a) :
    (∫ η, (c.map fun I => full Q L₀ p x w ρ η I u 1 1).prod ∂μ L₀ p x) =
      mon (a.src.degree p.R) u *
        ((∫ y, remainderProduct L₀ p x Q w ρ 1 1 1 c y
          ∂(D7.sampleLaw L₀ p x).prod (otherLaw L₀ p x)) * moments x (c.flatMap (tags L₀ x w))) := by
  obtain ⟨hg,hm⟩ := placement_grade p x hd Q ε h ho w hw ha hc
  have hk := (P6.grid hd Q ε h p x).2.1
  have hu (η : Ω L₀ p x) := product_monomial L₀ p x Q w ρ u η c
  simp_rw [hu,hg]
  rw [integral_const_mul,placement_integral L₀ p x Q w ρ 1 1 1 hd hk c hm]

theorem unmasked_short (ho : OK (L₀).K ε p x) (ht : x.t ≤ (L₀).block.g)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3) :
    shadowAvg (make hd Q ε h p x) w ρ u 1 1 =
      evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Q p.R x.t w ρ) :=
  (agreement_short p x hd Q ε h ht w hw ρ u).trans
    (grouped_proof hd Q ε h p x ho w hw ρ u).symm

end Grade

section Coefficients

/-- Keep list multiplicities when integrating an expansion. -/
private theorem list_integral {α β : Type} [MeasurableSpace β] {ν : Measure β}
    (l : List α) (f : α → β → ℂ) (g : α → ℂ)
    (hf : ∀ a ∈ l, Integrable (f a) ν ∧ (∫ y, f a y ∂ν) = g a) :
    Integrable (fun y => (l.map fun a => f a y).sum) ν ∧
    (∫ y, (l.map fun a => f a y).sum ∂ν) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hi,he⟩ := hf a (List.mem_cons_self ..)
    obtain ⟨hi',he'⟩ := ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,List.sum_cons]
    exact ⟨hi.add hi', by rw [integral_add hi hi',he,he']⟩

variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)

def contribution (c : List (Part d x.t)) : ℂ :=
  (∫ y, remainderProduct L p x Q w ρ 1 1 1 c y
    ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) * moments x (c.flatMap (tags L x w))

def correction (a : Replay d x.t) : ℂ :=
  ((accepted L p x w a).map (contribution L p x Q w ρ)).sum -
    ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) * value Q L p x w ρ a I

private theorem sum_cancel {α : Type} (l : List α) (f : α → A3) (g : α → ℂ)
    (hg : ∀ δ, ((l.filter fun a => decide (f a = δ)).map g).sum = 0) (u : U3) :
    (l.map fun a => mon (f a) u * g a).sum = 0 := by
  let U := (l.map f).toFinset
  have hh (r : List α) (hr : ∀ b ∈ r, f b ∈ U) :
      (r.map fun a => mon (f a) u * g a).sum =
      ∑ δ ∈ U, mon δ u * ((r.filter fun a => decide (f a = δ)).map g).sum := by
    induction r with
    | nil => simp
    | cons a r ih =>
      have ha := hr a (List.mem_cons_self ..)
      have hf (δ : A3) : ((List.filter (fun b => decide (f b = δ)) (a :: r)).map g).sum =
          (if f a = δ then g a else 0) +
          ((List.filter (fun b => decide (f b = δ)) r).map g).sum := by
        by_cases h : f a = δ <;> simp [h]
      simp_rw [hf, mul_add]
      rw [sum_add_distrib, List.map_cons, List.sum_cons,
        ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))]
      simp [mul_ite, ha]
  rw [hh l (fun b hb => List.mem_toFinset.mpr (List.mem_map_of_mem hb))]
  simp [hg]

variable (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

/-- Suffices to recover the signed coefficient at each intrinsic degree.
In particular no assertion about the number of receivers at each nonzero
hidden prevalue is used. -/
theorem agreement_of_coefficients (ho : OK (L₀).K ε p x)
    (hi : ∀ w : Word d x.t, x.P.live w → ∀ ρ, ∀ a ∈ residual L₀ p x w,
      ∀ c ∈ accepted L₀ p x w a,
        Integrable (fun η => (c.map fun I => full Q L₀ p x w ρ η I 1 1 1).prod) (μ L₀ p x))
    (hc : ∀ w : Word d x.t, x.P.live w → ∀ ρ δ,
      (((residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)).map
        (correction L₀ p x Q w ρ)).sum = 0) :
    Agreement (make hd Q ε h p x) := by
  apply agreement_of_residual
  intro w hw ρ u
  let l := residual L₀ p x w
  let v := P3.weight Q L₀ p x w ρ u
  let E (a : Replay d x.t) := mon (a.src.degree p.R) u * correction L₀ p x Q w ρ a
  have he : (l.map E).sum = 0 :=
    sum_cancel l (fun a => a.src.degree p.R) _ (hc w hw ρ) u
  have hb (a : Replay d x.t) (ha : a ∈ l) :
      Integrable (packet L₀ p x Q w ρ u a) (μ L₀ p x) ∧
      (∫ η, packet L₀ p x Q w ρ u a η ∂μ L₀ p x) = E a + v a := by
    have hf := (List.mem_filter.mp ha).1
    let f (c : List (Part d x.t)) (η : Ω L₀ p x) :=
      (c.map fun I => full Q L₀ p x w ρ η I u 1 1).prod
    let g (c : List (Part d x.t)) := mon (a.src.degree p.R) u * contribution L₀ p x Q w ρ c
    have hp (c) (hm : c ∈ accepted L₀ p x w a) :
        Integrable (f c) (μ L₀ p x) ∧ (∫ η, f c η ∂μ L₀ p x) = g c := by
      refine ⟨?_,integrated_placement p x hd Q ε h ho w hw ρ u hf hm⟩
      unfold f
      simp_rw [product_monomial L₀ p x Q w ρ u]
      exact (hi w hw ρ a ha c hm).const_mul _
    obtain ⟨h1,h2⟩ := list_integral _ _ _ hp
    refine ⟨h1,h2.trans ?_⟩
    dsimp only [g,E,v,P3.weight,correction]
    rw [List.sum_map_mul_left, mul_sub, sub_add_cancel]
  obtain ⟨hi',he'⟩ := list_integral l _ _ hb
  refine ⟨hi',he'.trans ?_⟩
  rw [List.sum_map_add,he,zero_add]

end Coefficients


section Vanishing

private theorem mon_zero (δ : A3) (hd : δ ≠ 0) : mon δ 0 = 0 := by
  by_cases h₁ : δ.1 = 0
  · by_cases h₂ : δ.2.1 = 0
    · have h₃ : δ.2.2 ≠ 0 := fun e => hd (Prod.ext h₁ (Prod.ext h₂ e))
      simp [mon,zero_pow h₃]
    simp [mon,zero_pow h₂]
  simp [mon,zero_pow h₁]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem unmasked_of_vanishing (ho : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) (u : U3)
    (hz : ∀ a ∈ residual L₀ p x w, mon (a.src.degree p.R) u = 0) :
    shadowAvg (make hd Q ε h p x) w ρ u 1 1 =
      ((finals L₀ p x (permanents x.P w)).map (P3.weight Q L₀ p x w ρ u)).sum := by
  let l := residual L₀ p x w
  have he (a : Replay d x.t) (ha : a ∈ l) (η : Ω L₀ p x) :
      packet L₀ p x Q w ρ u a η = 0 := by
    let f (c : List (Part d x.t)) := (c.map fun I => full Q L₀ p x w ρ η I u 1 1).prod
    have hc (c : List (Part d x.t)) (hm : c ∈ accepted L₀ p x w a) : f c = 0 := by
      have hg := (placement_grade p x hd Q ε h ho w hw (List.mem_filter.mp ha).1 hm).1
      unfold f
      rw [product_monomial,hg,hz a ha,zero_mul]
    change ((accepted L₀ p x w a).map f).sum = 0
    rw [List.map_congr_left hc]
    simp
  have ht : total L₀ p x Q w ρ u l = fun _ => 0 := by
    funext η
    unfold total
    rw [List.map_congr_left (fun a ha => he a ha η)]
    simp
  have hf (a) (ha : a ∈ l) : P3.weight Q L₀ p x w ρ u a = 0 := by
    rw [P3.weight,hz a ha,zero_mul]
  have hb : Balanced L₀ p x Q w ρ u l := by
    rw [Balanced,ht,List.map_congr_left hf]
    simp
  have hk := P6.grid hd Q ε h p x
  have ha := (balanced_iff_residual L₀ p x hd (P3.gap_pos hd Q ε h)
    hk.2.1 hk.2.2.1 Q w ρ u).mpr hb
  have hs := congrArg (fun f => ∫ η, f η ∂μ L₀ p x) (shadow_packets L₀ p x Q w ρ u)
  exact hs.trans ha.2

/-- Constant coefficient of the unmasked average at arbitrary horizon,
including all signed row histories. -/
theorem agreement_zero (ho : OK (L₀).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m) :
    shadowAvg (make hd Q ε h p x) w ρ 0 1 1 =
      (((make hd Q ε h p x).finals (permanents x.P w)).map
        (finalValue (make hd Q ε h p x) w ρ 0)).sum :=
  unmasked_of_vanishing p x hd Q ε h ho w hw ρ 0
    (fun _ ha => mon_zero _ (residual_positive L₀ p x w ho.1 ha))

end Vanishing


section Incidences
variable (Q : Quadrature d m) (w : Word d x.t) (ρ : Fin x.t → Fin m)

def cycleSign (I : Part d x.t) := PhiIn.sgnC (I.hist.src.sign ^^ I.recd.base.sgn)

def rowProduct (η : Ω L p x) (I : Part d x.t) :=
  D8.emit L p x w η I *
    ((D4.rows I.recd).map fun q => D8.row L p x w η I.recd q 1).prod

def slotProduct (σ : Finset x.V) (I : Part d x.t) :=
  jointWeight L p x w σ Q ρ I.hist ((D8.resolved I).map some)

def reduced (c : List (Part d x.t)) (y : D6.Sample L p x × Other L p x) :=
  let η : Ω L p x := (y.1,(fun _ => (0,0)),y.2)
  (c.map (slotProduct L p x Q w ρ y.1.1)).prod *
    (c.map (rowProduct L p x w η)).prod

theorem scalar_split {a : Replay d x.t} {c : List (Part d x.t)} (hc : c ∈ split L p x a)
    (y : D6.Sample L p x × Other L p x) :
    remainderProduct L p x Q w ρ 1 1 1 c y =
      (c.map (cycleSign x)).prod * reduced L p x Q w ρ c y := by
  obtain ⟨rs,_,he⟩ := split_data L p x hc
  unfold remainderProduct reduced
  simp only [← List.prod_map_mul]
  apply congrArg List.prod
  refine List.map_congr_left fun I hi => ?_
  obtain ⟨hk,_⟩ := he I hi
  have h (η : Ω L p x) : D8.replayFactor L p x w η Q ρ I =
      cycleSign x I * slotProduct L p x Q w ρ η.1.1 I := by
    unfold slotProduct cycleSign D8.replayFactor jointWeight atSlots joint
    rw [hk]
    have e : PhiIn.sgnC I.recd.base.sgn =
        PhiIn.sgnC (I.hist.src.sign ^^ I.recd.base.sgn) * PhiIn.sgnC I.hist.src.sign := by
      cases I.hist.src.sign <;> cases I.recd.base.sgn <;> simp [PhiIn.sgnC]
    rw [e]
    cases D4.localLayer Q L.block.g p.R (D3.draw w ρ) I.hist with
    | none => rw [mul_zero]
    | some => exact mul_assoc _ _ _
  simp only [withoutCover,rowProduct,h,mon,Pi.one_apply,one_pow,one_mul,mul_assoc]

/-- D4's matrix convention can be checked on the emitted part. -/
theorem cycleSign_split {a : Replay d x.t} {c : List (Part d x.t)} (hc : c ∈ split L p x a) :
    ∃ rs : List (D4.Inc d), D4.cyclesOK rs ∧
      (c.map (cycleSign x)).prod = (c.map fun I => PhiIn.sgnC (determinant rs I)).prod := by
  obtain ⟨rs,hcy,he⟩ := split_data L p x hc
  refine ⟨rs,hcy,congrArg List.prod (List.map_congr_left fun I hi => ?_)⟩
  simp [cycleSign,(he I hi).2]

/-- The full coefficient of one accepted placement has no remaining grid
variables. All occurrences are present even in a repeated projected fibre. -/
theorem contribution_split {a : Replay d x.t} {c : List (Part d x.t)}
    (hc : c ∈ split L p x a) :
    contribution L p x Q w ρ c =
      (c.map (cycleSign x)).prod *
      (∫ y, reduced L p x Q w ρ c y ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) *
      moments x (c.flatMap (tags L x w)) := by
  unfold contribution
  simp_rw [scalar_split L p x Q w ρ hc,integral_const_mul]

def spinTarget (a : Replay d x.t) : ℂ :=
  ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
    ∑ js ∈ images x w a.src (words a.work),
      jointWeight L p x w σ Q ρ a js * slotTest x w a.src σ (words a.work) js

def splitTarget (c : List (Part d x.t)) : ℂ :=
  (c.map (cycleSign x)).prod *
    (∫ y, reduced L p x Q w ρ c y ∂(D7.sampleLaw L p x).prod (otherLaw L p x)) *
    moments x (c.flatMap (tags L x w))

theorem correction_slots (hd : 2 ≤ d) {a : Replay d x.t} (ha : a ∈ residual L p x w) :
    correction L p x Q w ρ a =
      ((accepted L p x w a).map (splitTarget L p x Q w ρ)).sum -
      spinTarget L p x Q w ρ a := by
  unfold correction spinTarget
  apply congrArg₂ (· - ·)
  · exact congrArg List.sum (List.map_congr_left fun _ hc =>
      contribution_split L p x Q w ρ (List.mem_filter.mp hc).1)
  refine sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  exact value_slots L p x w σ Q ρ hd (List.mem_filter.mp ha).1

end Incidences

section Assembly

private theorem with_cover {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {α : Measure A} {β : Measure B} {γ : Measure C}
    [SFinite α] [SFinite β] [SFinite γ] {f : A × C → ℂ} {g : B → ℂ}
    (hf : Integrable f (α.prod γ)) (hg : Integrable g β) :
    Integrable (fun z => f (z.1,z.2.2) * g z.2.1) (α.prod (β.prod γ)) := by
  let e : A × C × B ≃ᵐ A × B × C :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) MeasurableEquiv.prodComm
  have hs : MeasurePreserving e (α.prod (γ.prod β)) (α.prod (β.prod γ)) := by
    refine ⟨e.measurable,?_⟩
    change Measure.map (Prod.map id Prod.swap) (α.prod (γ.prod β)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_swap, Measure.map_id, Measure.prod_swap]
  apply (hs.integrable_comp_emb e.measurableEmbedding).mp
  apply ((measurePreserving_prodAssoc α γ β).integrable_comp_emb
    MeasurableEquiv.prodAssoc.measurableEmbedding).mp
  exact hf.mul_prod hg

theorem integrable_placement (hd : 2 ≤ d) (hk : (K₀).Ok) (Q : Quadrature d m)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) {a : Replay d x.t} {c : List (Part d x.t)}
    (hc : c ∈ split L p x a)
    (hi : Integrable (reduced L p x Q w ρ c) ((D7.sampleLaw L p x).prod (otherLaw L p x))) :
    Integrable (fun η => (c.map fun I => full Q L p x w ρ η I 1 1 1).prod) (μ L p x) := by
  have := D7.sampleLaw_prob L p x hd hk
  have := D7.coverPoint_prob K₀ hk
  have := other_prob L p x
  have : IsProbabilityMeasure (D7.coverLaw L p x) := by unfold D7.coverLaw; infer_instance
  have hg : Integrable (gridProd L p x (c.flatMap (tags L x w))) (D7.coverLaw L p x) :=
    Integrable.of_finite
  simp_rw [D7.μ_eq L p x hd hk,placement_product,scalar_split L p x Q w ρ hc]
  exact with_cover (hi.const_mul _) hg

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

open Regularity in
theorem reduced_bm (w : Word d x.t) (ρ : Fin x.t → Fin m) (c : List (Part d x.t)) :
    BM (reduced L₀ p x Q w ρ c) := by
  let put (y : D6.Sample L₀ p x × Other L₀ p x) : Ω L₀ p x :=
    (y.1, (fun _ => (0,0)), y.2)
  have hp : Measurable put := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hb (I : Part d x.t) : BM (fun η => rowProduct L₀ p x w η I) :=
    (bounded_emit L₀ p x w I).mul
      (BM.listProd _ fun q => row_bound p x w hd Q ε h I.recd q 1)
  have hv (I : Part d x.t) :
      BM (fun y : D6.Sample L₀ p x × Other L₀ p x => slotProduct L₀ p x Q w ρ y.1.1 I) :=
    BM.of_fintype (fun σ => slotProduct L₀ p x Q w ρ σ I) measurable_fst.fst
  exact ((BM.listProd c hv).mul ((BM.listProd c hb).comp hp))

theorem reduced_integrable (w : Word d x.t) (ρ : Fin x.t → Fin m) (c : List (Part d x.t)) :
    Integrable (reduced L₀ p x Q w ρ c)
      ((D7.sampleLaw L₀ p x).prod (otherLaw L₀ p x)) := by
  have := D7.sampleLaw_prob L₀ p x hd (P6.grid hd Q ε h p x).2.1
  have := other_prob L₀ p x
  exact (reduced_bm p x hd Q ε h w ρ c).integrable

/-- Only the active, positive-degree terms remain. The right side uses the
unsplit conditional tables on the complete slot tuple. The left side uses
the restricted tables, cycle signs and the row/emission integrals. -/
theorem agreement_of_slots (ho : OK (L₀).K ε p x)
    (he : ∀ w : Word d x.t, x.P.live w → ∀ ρ (δ : A3), δ ≠ 0 →
      let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
      ((l.flatMap (accepted L₀ p x w)).map (splitTarget L₀ p x Q w ρ)).sum =
      (l.map (spinTarget L₀ p x Q w ρ)).sum) :
    Agreement (make hd Q ε h p x) := by
  apply agreement_of_coefficients p x Q hd ε h ho
  · intro w hw ρ a ha c hc
    exact integrable_placement L₀ p x hd (P6.grid hd Q ε h p x).2.1 Q w ρ
      (List.mem_filter.mp hc).1 (reduced_integrable p x hd Q ε h w ρ c)
  intro w hw ρ δ
  let l := (residual L₀ p x w).filter fun a => decide (a.src.degree p.R = δ)
  by_cases hz : δ = 0
  · have hl : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨ha,hδ⟩ := List.mem_filter.mp ha
      exact residual_positive L₀ p x w ho.1 ha ((of_decide_eq_true hδ).trans hz)
    change (l.map _).sum = _
    rw [hl]; rfl
  have hs := he w hw ρ δ hz
  dsimp only at hs
  rw [SCGen.sum_map_flatMap] at hs
  have hc (a) (ha : a ∈ l) := correction_slots L₀ p x Q w ρ hd (List.mem_filter.mp ha).1
  change (l.map _).sum = _
  have hsub (f g : Replay d x.t → ℂ) (r : List (Replay d x.t)) :
      (r.map fun a => f a - g a).sum = (r.map f).sum - (r.map g).sum := by
    induction r with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      ring
  rw [List.map_congr_left hc,hsub,sub_eq_zero]
  exact hs

end Assembly


section Fourier
open SCShort D8
open scoped ContDiff
open private thTail_contDiff thTail_eq_zero_of_one_le from CritFPTAS.SCShortN_s4_fourier_tail

def drawFreq (t : ℝ) := Real.tan (Real.pi * (t - 1/2))

private theorem change_freq (g : ℝ → ℂ) (hg : Integrable g) :
    let f := fun t => ((Real.pi * (1 + drawFreq t ^ 2) : ℝ) : ℂ) * g (drawFreq t)
    Integrable f Hid2.unitLaw ∧ (∫ t, f t ∂Hid2.unitLaw) = ∫ ξ, g ξ := by
  let θ := fun t : ℝ => Real.pi * (t - 1/2)
  let J := fun t : ℝ => Real.pi * (1 + drawFreq t ^ 2)
  have hm : Set.MapsTo θ (Set.Ioo 0 1) (Set.Ioo (-(Real.pi/2)) (Real.pi/2)) := by
    rintro t ⟨ht,hu⟩
    change -(Real.pi/2) < Real.pi * (t - 1/2) ∧ Real.pi * (t - 1/2) < Real.pi/2
    constructor <;> nlinarith [Real.pi_pos]
  have hj (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : HasDerivWithinAt drawFreq (J t) (Set.Ioo 0 1) t := by
    have hθ : HasDerivAt θ Real.pi t := by
      simpa [θ] using ((hasDerivAt_id' t).sub_const (1/2 : ℝ)).const_mul Real.pi
    have h := (Real.hasDerivAt_tan_of_mem_Ioo (hm ht)).comp t hθ
    rw [one_div,← Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo (hm ht)).ne',
      inv_inv,mul_comm] at h
    exact h.hasDerivWithinAt
  have h_inj : Set.InjOn drawFreq (Set.Ioo 0 1) := by
    intro t ht u hu he
    have h := Real.injOn_tan (hm ht) (hm hu) he
    dsimp only [θ] at h
    have h' := mul_left_cancel₀ Real.pi_pos.ne' h
    linarith
  have h_im : drawFreq '' Set.Ioo 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ξ
    obtain ⟨z,⟨hz,hu⟩,rfl⟩ := Real.surjOn_tan (Set.mem_univ ξ)
    refine ⟨z/Real.pi+1/2,⟨?_,?_⟩,?_⟩
    · rw [← neg_lt_iff_pos_add,lt_div_iff₀ Real.pi_pos]; linarith
    · rw [← lt_sub_iff_add_lt,div_lt_iff₀ Real.pi_pos]; linarith
    · simp only [drawFreq,add_sub_cancel_right]
      congr 1
      field_simp
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hj h_inj g
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hj h_inj g
  have hjp (t) : |J t| = J t := abs_of_nonneg (by unfold J; positivity)
  simp only [h_im,integrableOn_univ,hjp,Complex.real_smul,Measure.restrict_univ] at hi he
  dsimp only
  rw [Hid2.unitLaw,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ⟨hi.mp hg,he.symm⟩

def tailIntegrand (m t : ℝ) : ℂ :=
  density L (drawFreq t) * Complex.exp (2 * Real.pi * Complex.I * drawFreq t * m)

/-- Use the particular smooth extension in D8, then pass from Lebesgue
measure to the actual unit draw. The endpoints carry zero mass. -/
theorem tail_integral (hρ : ThDensOK L.block.thDens) (m : ℝ) (hm : 0 ≤ m) :
    Integrable (tailIntegrand L m) Hid2.unitLaw ∧
    (∫ t, tailIntegrand L m t ∂Hid2.unitLaw) = thTail L.block.thDens m := by
  let χ := fun x : ℝ => Real.smoothTransition (x+1)
  let r := fun x : ℝ => χ x * thTail L.block.thDens x
  let f := fun x : ℝ => (r x : ℂ)
  have hf : ContDiff ℝ ∞ f := by
    have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp (hχ.mul (thTail_contDiff hρ))
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro t ht
    constructor
    · by_contra! hu
      exact ht (by simp [f,r,χ,Real.smoothTransition.zero_of_nonpos (show t+1 ≤ 0 by linarith)])
    · by_contra! hu
      exact ht (by simp [f,r,thTail_eq_zero_of_one_le hρ hu.le])
  let F := FourierTransform.fourier (hc.toSchwartzMap hf)
  have hF : (F : ℝ → ℂ) = FourierTransform.fourier f := SchwartzMap.fourier_coe _
  let e := fun ξ : ℝ => Complex.exp (2 * Real.pi * Complex.I * ξ * m)
  have he (ξ : ℝ) : ‖e ξ‖ = 1 := by
    have h : (2 * Real.pi * Complex.I * ξ * m) = ((2 * Real.pi * ξ * m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [e,h,Complex.norm_exp_ofReal_mul_I]
  have hi : Integrable (fun ξ => F ξ * e ξ) := by
    have hcont : Continuous e := by unfold e; fun_prop
    refine F.integrable.norm.mono' (F.continuous.mul hcont).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ξ => by simp [he]
  have hfi : Integrable (FourierTransform.fourier f) volume := by rw [← hF]; exact F.integrable
  have hv := (hc.toSchwartzMap hf).continuous.fourierInv_fourier_eq
    (hc.toSchwartzMap hf).integrable hfi
  have hh := congrFun hv m
  change FourierTransformInv.fourierInv (FourierTransform.fourier f) m = f m at hh
  have hm' : f m = thTail L.block.thDens m := by
    simp [f,r,χ,Real.smoothTransition.one_of_one_le (show 1 ≤ m+1 by linarith)]
  rw [← hF,Real.fourierInv_eq',hm'] at hh
  have hs := change_freq _ hi
  have ha : tailIntegrand L m = fun t =>
      ((Real.pi * (1 + drawFreq t ^ 2) : ℝ) : ℂ) * (F (drawFreq t) * e (drawFreq t)) := by
    rw [hF]
    funext t
    exact mul_assoc _ _ _
  rw [ha]
  refine ⟨hs.1,hs.2.trans (Eq.trans ?_ hh)⟩
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hin : inner ℝ ξ m = m * ξ := by simp
  simp only [smul_eq_mul,hin,e]
  rw [mul_comm]
  congr 2
  push_cast
  ring

end Fourier

section MaskMoments
open SCShort D8

theorem mass_nonneg (a : D8.Request x) (i : SC.Proj.Pos (d-1)) (k : Label x) :
    0 ≤ massAt L x a i k := by
  unfold massAt
  split
  · exact le_rfl
  unfold z1W
  refine mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_)
  split <;> positivity

def maskTerm (a : D8.Request x) (D : Labels x) (T : Mask d) (v : T → ℝ) :=
  ∏ i : T, tailIntegrand L (∑ j ∈ D, massAt L x a i j) (v i)

theorem mask_integral (hρ : ThDensOK L.block.thDens) (a : D8.Request x) (D : Labels x)
    (T : Mask d) :
    Integrable (maskTerm L x a D T) (Measure.pi fun _ => Hid2.unitLaw) ∧
    (∫ v, maskTerm L x a D T v ∂Measure.pi fun _ => Hid2.unitLaw) =
      ∏ i ∈ T, (thTail L.block.thDens (∑ j ∈ D, massAt L x a i j) : ℂ) := by
  have := N2.unitLaw_prob
  let F (i : T) := tailIntegrand L (∑ j ∈ D, massAt L x a i j)
  have hm (i : T) := tail_integral L hρ (∑ j ∈ D, massAt L x a i j)
    (sum_nonneg fun j _ => mass_nonneg L x a i j)
  refine ⟨Integrable.fintype_prod (f := F) (fun i => (hm i).1),?_⟩
  unfold maskTerm
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) F]
  calc
    _ = ∏ i : T, (thTail L.block.thDens (∑ j ∈ D, massAt L x a i j) : ℂ) :=
      prod_congr rfl fun i _ => (hm i).2
    _ = _ := Finset.prod_attach T (fun i => (thTail L.block.thDens (∑ j ∈ D, massAt L x a i j) : ℂ))

theorem integrated_stop (hρ : ThDensOK L.block.thDens) (a : D8.Request x)
    (D : Labels x) (A : Mask d) :
    (∑ T ∈ A.powerset, (-1 : ℂ)^T.card *
      ∫ v, maskTerm L x a D T v ∂Measure.pi fun _ => Hid2.unitLaw) =
    ∏ i ∈ A, stopMean L x a D i := by
  rw [← stop_complements]
  exact sum_congr rfl fun T _ => congrArg (_ * ·) (mask_integral L x hρ a D T).2

end MaskMoments

section Draws
open SCShort D8

private theorem iid_subsample {ι κ : Type} [Fintype ι] [Fintype κ]
    (f : ι → κ) (hf : Function.Injective f) :
    MeasurePreserving (fun r : κ → ℝ => r ∘ f) (Measure.pi fun _ => Hid2.unitLaw)
      (Measure.pi fun _ : ι => Hid2.unitLaw) := by
  classical
  have := N2.unitLaw_prob
  let e := Equiv.ofInjective f hf
  have hr := measurePreserving_piEquivPiSubtypeProd (fun _ : κ => Hid2.unitLaw)
    (fun i => i ∈ Set.range f)
  let : Fintype (Set.range f) := Subtype.fintype (fun i => i ∈ Set.range f)
  have hs := measurePreserving_piCongrLeft (fun _ : ι => Hid2.unitLaw) e.symm
  convert hs.comp (measurePreserving_fst.comp hr) using 1
  funext r i
  simp only [Function.comp_apply,MeasurableEquiv.coe_piCongrLeft]
  simp [Equiv.piCongrLeft_apply,e]

def testIndex (T : Mask d) (ht : T.card ≤ horizon L p x) (i : T) :
    Fin (horizon L p x + 1) :=
  ⟨T.toList.idxOf i.val + 1, by
    have h := List.idxOf_lt_length_of_mem (T.mem_toList.mpr i.property)
    rw [Finset.length_toList] at h
    omega⟩

theorem testIndex_injective (T : Mask d) (ht : T.card ≤ horizon L p x) :
    Function.Injective (testIndex L p x T ht) := by
  intro i j h
  exact Subtype.ext ((List.idxOf_inj (T.mem_toList.mpr i.property)).mp
    (Nat.add_right_cancel (congrArg Fin.val h)))

variable (η : Ω L p x)

def withDraw (r : D7.Fourier L p x) : Ω L p x := (η.1,η.2.1,r,η.2.2.2)

theorem test_law (n : D7.ReadAddr L p x) (T : Mask d) (ht : T.card ≤ horizon L p x) :
    MeasurePreserving (fun r : D7.Fourier L p x => r n ∘ testIndex L p x T ht)
      (D7.fourierLaw L p x) (Measure.pi fun _ => Hid2.unitLaw) := by
  have := N2.unitLaw_prob
  exact (iid_subsample _ (testIndex_injective L p x T ht)).comp
    (measurePreserving_eval (fun _ : D7.ReadAddr L p x =>
      Measure.pi fun _ : Fin (horizon L p x + 1) => Hid2.unitLaw) n)

def testTerm (a : Request x) (n : ℕ) (T : Mask d) (J : Finset ℕ) : ℂ :=
  (∏ i ∈ T, density L (frequency L p x η n T i)) *
  ∏ j ∈ J, lowPhase L p x η a n T j

theorem testTerm_eq (a : Request x) (n : D7.ReadAddr L p x) (T : Mask d)
    (ht : T.card ≤ horizon L p x) (J : Finset ℕ)
    (hj : Set.InjOn (decodeLabel x) ↑J) (r : D7.Fourier L p x) :
    testTerm L p x (withDraw L p x η r) a n T J =
      maskTerm L x a (J.image (decodeLabel x)) T (r n ∘ testIndex L p x T ht) := by
  let η' := withDraw L p x η r
  have he (i : T) :
      frequency L p x η' n T i = drawFreq ((r n ∘ testIndex L p x T ht) i) := by
    rw [frequency,dif_pos n.prop]
    dsimp only
    have hb : T.toList.idxOf i.val + 1 < horizon L p x + 1 := (testIndex L p x T ht i).isLt
    rw [dif_pos hb]
    rfl
  unfold testTerm lowPhase
  rw [prod_comm (s := J),← prod_mul_distrib,← prod_attach T]
  refine prod_congr rfl fun i _ => ?_
  rw [he,← Complex.exp_sum]
  unfold tailIntegrand
  rw [sum_image hj,Complex.ofReal_sum,mul_sum]

theorem test_integral (hρ : ThDensOK L.block.thDens) (a : Request x)
    (n : D7.ReadAddr L p x) (T : Mask d) (ht : T.card ≤ horizon L p x)
    (J : Finset ℕ) (hj : Set.InjOn (decodeLabel x) ↑J) :
    let f := fun r => testTerm L p x (withDraw L p x η r) a n T J
    Integrable f (D7.fourierLaw L p x) ∧ (∫ r, f r ∂D7.fourierLaw L p x) =
      ∏ i ∈ T, (thTail L.block.thDens (∑ j ∈ J.image (decodeLabel x), massAt L x a i j) : ℂ) := by
  have hm := test_law L p x n T ht
  obtain ⟨hi,he⟩ := mask_integral L x hρ a (J.image (decodeLabel x)) T
  dsimp only
  simp_rw [testTerm_eq L p x η a n T ht J hj]
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  rw [← he,← hm.map_eq,integral_map hm.measurable.aemeasurable]
  rw [hm.map_eq]
  exact hi.aestronglyMeasurable

end Draws

section Menu
open SCShort D8 SC.Proj Probe2Layout.PTree
open private regRootsT0_sub from CritFPTAS.SCShortN_z7_second
open private SC.Proj.N.mem_blockPos from CritFPTAS.SCProjN_k1_mean_zero

private theorem depth_tree {V : Type} {n : ℕ} (T : SCCutsPre.Cut V (n+1)) (k : ℕ)
    (γ : List (Fin (n+1+1))) : (CompT11.treeOf T k γ).mx ≤ k := by
  induction k generalizing γ with
  | zero => simp [CompT11.treeOf]
  | succ k ih =>
    rw [CompT11.treeOf]
    split
    · rw [mx_node,add_comm]
      refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) _
      split
      · exact ih _
      · exact Nat.zero_le _
    · exact Nat.zero_le _

private theorem cut_cast {V : Type} {e : ℕ} (h : d = e) (T : SCCutsPre.Cut V d) :
    (cast (congrArg (SCCutsPre.Cut V) h) T).S.sup List.length = T.S.sup List.length := by
  subst e
  rfl

theorem roots_in_menu (a : Request x) (hl : 1 ≤ L.block.Lblk) :
    roots L x a ⊆ blockPos (d-1) (1+a.inc.1.rho) := by
  intro v hv
  obtain ⟨s,hs,_⟩ := regRootsT0_sub hl hv
  have hv' := length_add_mx_sub_le _ hs
  apply (SC.Proj.N.mem_blockPos _ _).2
  refine le_trans (Nat.le_add_right _ _) (le_trans hv' ?_)
  unfold T0D CompT11.layT
  refine le_trans (depth_tree _ _ _) ?_
  rw [add_comm 1]
  apply Nat.add_le_add_right
  dsimp only [tree,slot,cutC]
  split
  · rename_i h
    rw [cut_cast h]
    exact Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2.le
  · simp

/-- A read occurring at this row is included before applying the filter
for compatibility or any of the numerical tests. -/
def Issued (a : Request x) : Prop :=
  ∃ c ∈ placements L p x a.path, ∃ I ∈ c, I.recd = a.recd ∧
    a.inc ∈ D4.rows a.recd ∧ a.inc.1.term = .z4

private theorem sublength {α β : Type} {s : List α} {a : α} {f : α → List β} (ha : a ∈ s) :
    (f a).length ≤ (s.flatMap f).length := by
  obtain ⟨r,t,rfl⟩ := List.append_of_mem ha
  simp only [List.flatMap_append,List.flatMap_cons,List.length_append]
  omega

theorem row_horizon {a : Request x} (ha : Issued L p x a) :
    let vals := D5.menu L p x a.recd a.inc
    vals.length ≤ horizon L p x ∧ ∀ b ∈ vals, b.2.length ≤ horizon L p x := by
  obtain ⟨c,hc,I,hi,he,hq,_⟩ := ha
  obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp (List.mem_filter.mp hc).1
  let l := c.flatMap (reads L p x) ++ c.flatMap (emissions x)
  have hh : D5.needed l ≤ horizon L p x :=
    le_trans (D5.le_preGridMax L p x (fun _ c =>
      D5.needed (c.flatMap (reads L p x) ++ c.flatMap (emissions x))) a.path hb hs)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have heq : D5.menu L p x a.recd a.inc = D5.menu L p x I.recd a.inc := by rw [he]
  rw [← he] at hq
  dsimp only
  rw [heq]
  constructor
  · refine le_trans (sublength (f := D5.menu L p x I.recd) hq)
      (le_trans (sublength (f := reads L p x) hi) ?_)
    exact le_trans (by simp [l] : (c.flatMap (reads L p x)).length ≤ l.length)
      (le_trans (le_max_left _ _) hh)
  · intro t ht
    have hm : t ∈ l := List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨I,hi,List.mem_flatMap.mpr ⟨a.inc,hq,ht⟩⟩)
    exact le_trans (le_max_right (t.1+1) _)
      (le_trans (Finset.le_sup (f := fun b => max (b.1+1) b.2.length) (List.mem_toFinset.mpr hm))
        (le_trans (le_max_right _ _) hh))

theorem address_mem {a : Request x} (ha : Issued L p x a) (b : D5.Bits)
    (hb : b ∈ D5.branches p x a.inc.1) (hn : 1 ≤ b.length) :
    D8.address L x a b ∈ (D6.hidden x L p).toV2.Ard := by
  let raw := D5.window L x a.path a.recd.base a.inc.1
  let z := D5.address x a.recd a.inc raw b
  have hz : z ∈ D5.menu L p x a.recd a.inc := by
    obtain ⟨_,_,_,_,_,_,hq⟩ := ha
    rw [D5.menu,if_pos hq]
    refine List.mem_flatMap.mpr ⟨raw,Finset.mem_toList.mpr
      (Finset.mem_image.mpr ⟨a.path,mem_univ _,rfl⟩),List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  have hbase : 1 < ConcreteCA1.L.codeAT d := by
    unfold ConcreteCA1.L.codeAT
    exact one_lt_pow₀ (by omega) (by decide)
  have hg : 1 ≤ z.2.length := by
    simp only [z,D5.address,List.length_map,List.length_append]
    omega
  have hd : ∀ i ∈ z.2, i < ConcreteCA1.L.codeAT d := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hi
    cases t <;> simp <;> omega
  change D5.rdEnc x a.path z ∈ D6.addresses x (horizon L p x)
  refine mem_biUnion.mpr ⟨SCB25.bareVtx x.P a.path z.1,mem_univ _,mem_biUnion.mpr
    ⟨z.2.length,mem_Icc.mpr ⟨hg,(row_horizon L p x ha).2 z hz⟩,mem_image.mpr
      ⟨_,mem_range.mpr (Nat.ofDigits_lt_base_pow_length hbase hd),rfl⟩⟩⟩

private theorem menu_length {a : Request x} (ha : Issued L p x a) :
    (D5.branches p x a.inc.1).length ≤ horizon L p x := by
  refine le_trans ?_ (row_horizon L p x ha).1
  obtain ⟨_,_,_,_,_,_,hq⟩ := ha
  rw [D5.menu,if_pos hq]
  let raw := D5.window L x a.path a.recd.base a.inc.1
  have hr : raw ∈ ((univ : Finset (Word d x.t)).image fun w =>
      D5.window L x w a.recd.base a.inc.1).toList :=
    Finset.mem_toList.mpr (mem_image.mpr ⟨a.path,mem_univ _,rfl⟩)
  simpa only [List.length_map] using sublength
    (f := fun t => (D5.branches p x a.inc.1).map (D5.address x a.recd a.inc t)) hr

theorem roots_bound {a : Request x} (ha : Issued L p x a) (hl : 1 ≤ L.block.Lblk) :
    (roots L x a).card ≤ horizon L p x := by
  let U := blockPos (d-1) (1+a.inc.1.rho)
  let tests := D5.prescriptions (d-1) (1+a.inc.1.rho)
  have hu : U.powerset.toList.length ≤ tests.length := by
    have hh := sublength (f := fun pass : Mask d =>
      (U \ pass).powerset.toList.flatMap fun stop =>
        stop.powerset.toList.map fun neg => D5.trie pass stop neg (1+a.inc.1.rho+1) [])
      (show (∅ : Mask d) ∈ U.powerset.toList by simp)
    rw [sdiff_empty] at hh
    refine le_trans ?_ hh
    generalize U.powerset.toList = l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append,List.length_map,
        Finset.length_toList,card_powerset]
      have hp : 0 < 2^t.card := by positivity
      omega
  rw [Finset.length_toList,card_powerset] at hu
  refine le_trans (Finset.card_le_card (roots_in_menu L x a hl))
    (le_trans Nat.lt_two_pow_self.le (le_trans hu (le_trans ?_ (menu_length L p x ha))))
  have hb := sublength (f := fun k => tests.map fun σ => false :: (D5.tally k ++ σ))
    (show 0 ∈ List.range (H p x + 1) by simp)
  rw [List.length_map] at hb
  rw [D5.branches]
  rw [List.length_append]
  exact le_trans hb (Nat.le_add_right _ _)

theorem low_mem {a : Request x} (ha : Issued L p x a) (hl : 1 ≤ L.block.Lblk)
    {b : ℕ} (hb : b ∈ range (H p x + 1))
    {A T : Mask d} (hA : A ∈ (roots L x a).powerset) (ht : T ∈ A.powerset) :
    address L x a (lowBits x a b A T) ∈ (D6.hidden x L p).toV2.Ard := by
  apply address_mem L p x ha _ _ (by simp [lowBits])
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr
    (mem_range.mp hb),List.mem_map.mpr ⟨_,?_,rfl⟩⟩)
  refine List.mem_flatMap.mpr ⟨∅,Finset.mem_toList.mpr (by simp),
    List.mem_flatMap.mpr ⟨A,Finset.mem_toList.mpr ?_,List.mem_map.mpr
      ⟨T,Finset.mem_toList.mpr ht,rfl⟩⟩⟩
  rw [sdiff_empty]
  exact mem_powerset.mpr (Subset.trans (mem_powerset.mp hA) (roots_in_menu L x a hl))

theorem high_mem {a : Request x} (ha : Issued L p x a) (A : Labels x) :
    address L x a (D5.walsh x A) ∈ (D6.hidden x L p).toV2.Ard := by
  apply address_mem L p x ha _ _ (by simp [D5.walsh])
  exact List.mem_append_right _ (List.mem_map.mpr ⟨A,Finset.mem_toList.mpr (by simp),rfl⟩)

end Menu


section SingleRow
open SCShort D8

def labelCode (j : Label x) := Nat.pair (ConcreteC.vEnc j.1) j.2.val

theorem label_correct (j : Label x) : decodeLabel x (labelCode x j) = j := by
  simp [decodeLabel,labelCode,ConcreteC.vDec_vEnc,Nat.mod_eq_of_lt j.2.isLt]

theorem emit_code (w : Word d x.t) (I : Part d x.t) (j : ℕ) (hj : j ∈ emitsAt x w I) :
    labelCode x (decodeLabel x j) = j := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
  obtain ⟨q,_,hb⟩ := List.mem_filterMap.mp hb
  unfold D5.emission at hb
  obtain ⟨n,_,rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [D5.emEnc,List.head?_cons,Option.getD_some]
  split <;> simp [decodeLabel,labelCode,ConcreteC.vDec_vEnc]

theorem emit_injective (w : Word d x.t) (c : List (Part d x.t)) (J : Finset ℕ)
    (hs : J ⊆ (c.flatMap (fun I => (emissions x I).map (D5.emEnc x w))).toFinset) :
    Set.InjOn (decodeLabel x) ↑J := by
  refine Set.LeftInvOn.injOn (f₁' := labelCode x) ?_
  intro j hj
  obtain ⟨I,_,hi⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp (hs hj))
  exact emit_code x w I j (List.mem_toFinset.mpr hi)

variable (η : Ω L p x) (a : Request x) (J : Finset ℕ)

def walshValue (v : ℂ) : ℂ :=
  ∑ A ∈ (univ : Labels x).powerset, (∏ j ∈ J, highPhase x A j) *
    ((∑ D ∈ (univ : Labels x).powerset, (-1 : ℂ) ^ (A ∩ D).card *
      D8.response L p x η a D v) / (2 : ℂ) ^ (univ : Labels x).card)

theorem walsh_eq (hj : Set.InjOn (decodeLabel x) ↑J) (v : ℂ) :
    walshValue L p x η a J v = D8.response L p x η a (J.image (decodeLabel x)) v := by
  have he (A : Labels x) : (∏ j ∈ J, highPhase x A j) =
      (-1 : ℂ) ^ (A ∩ J.image (decodeLabel x)).card := by
    let f (i : Label x) := if i ∈ A then (-1 : ℂ) else 1
    change (∏ j ∈ J, f (decodeLabel x j)) = _
    rw [← prod_image hj]
    unfold f
    rw [prod_ite_mem _ A (fun _ => (-1 : ℂ)),inter_comm,prod_const]
  unfold walshValue
  simp_rw [he]
  exact high_response L p x η a _ v

def observedTest (A : Mask d) (b : ℕ) (r : D7.Fourier L p x) : ℂ :=
  ∑ T ∈ A.powerset, (-1 : ℂ)^T.card * testTerm L p x (withDraw L p x η r)
    a (address L x a (lowBits x a b A T)) T J

theorem observedTest_mean (hρ : ThDensOK L.block.thDens) (hl : 1 ≤ L.block.Lblk)
    (ha : Issued L p x a) (hj : Set.InjOn (decodeLabel x) ↑J)
    {b : ℕ} (hb : b ∈ range (H p x+1)) {A : Mask d} (hA : A ∈ (roots L x a).powerset) :
    Integrable (observedTest L p x η a J A b) (D7.fourierLaw L p x) ∧
    (∫ r, observedTest L p x η a J A b r ∂D7.fourierLaw L p x) =
      ∏ i ∈ A, stopMean L x a (J.image (decodeLabel x)) i := by
  let f (T : Mask d) (r : D7.Fourier L p x) :=
    testTerm L p x (withDraw L p x η r) a (address L x a (lowBits x a b A T)) T J
  have h (T : Mask d) (ht : T ∈ A.powerset) :=
    test_integral L p x η hρ a ⟨_,low_mem L p x ha hl hb hA ht⟩ T
      (le_trans (card_le_card (Subset.trans (mem_powerset.mp ht) (mem_powerset.mp hA)))
        (roots_bound L p x ha hl)) J hj
  have hi (T : Mask d) (ht : T ∈ A.powerset) :
      Integrable (fun r => (-1 : ℂ)^T.card * f T r) (D7.fourierLaw L p x) :=
    (h T ht).1.const_mul _
  unfold observedTest
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,← stop_complements]
  refine sum_congr rfl fun T ht => ?_
  rw [integral_const_mul]
  exact congrArg (_ * ·) (h T ht).2

/-- The value of one reader after substituting the character products
from its low and high entries for the Z12 reads. -/
def observedChange (v : ℂ) (r : D7.Fourier L p x) : ℂ :=
  (∑ b ∈ range (H p x+1), v^b *
    ∑ A ∈ (roots L x a).powerset,
      difference L p x η a A b * observedTest L p x η a J A b r) +
    walshValue L p x η a J v

theorem observedChange_mean (hρ : ThDensOK L.block.thDens) (hl : 1 ≤ L.block.Lblk)
    (ha : Issued L p x a) (hj : Set.InjOn (decodeLabel x) ↑J) (v : ℂ) :
    Integrable (observedChange L p x η a J v) (D7.fourierLaw L p x) ∧
    (∫ r, observedChange L p x η a J v r ∂D7.fourierLaw L p x) =
      ∑ B ∈ (roots L x a).powerset,
        (stoppedProb L x a (J.image (decodeLabel x)) B : ℂ) * D8.change L p x η a B v := by
  have := N2.unitLaw_prob
  have : IsProbabilityMeasure (D7.fourierLaw L p x) := by unfold D7.fourierLaw; infer_instance
  have hi (b) (hb : b ∈ range (H p x+1)) (A) (hA : A ∈ (roots L x a).powerset) :
      Integrable (fun r => difference L p x η a A b * observedTest L p x η a J A b r)
        (D7.fourierLaw L p x) :=
    (observedTest_mean L p x η a J hρ hl ha hj hb hA).1.const_mul _
  have hk (b) (hb : b ∈ range (H p x+1)) :
      Integrable (fun r => v^b * ∑ A ∈ (roots L x a).powerset,
        difference L p x η a A b * observedTest L p x η a J A b r)
        (D7.fourierLaw L p x) :=
    (integrable_finsetSum _ (hi b hb)).const_mul _
  have hs := integrable_finsetSum _ hk
  unfold observedChange
  refine ⟨hs.add (integrable_const _),?_⟩
  rw [integral_add hs (integrable_const _),integral_const,probReal_univ,one_smul,
    walsh_eq L p x η a J hj,integral_finsetSum _ hk,← stopped_reconstruction]
  refine congrArg (· + _) (sum_congr rfl fun b hb => ?_)
  rw [integral_const_mul,integral_finsetSum _ (hi b hb)]
  refine congrArg (_ * ·) (sum_congr rfl fun A hA => ?_)
  rw [integral_const_mul,(observedTest_mean L p x η a J hρ hl ha hj hb hA).2]

end SingleRow

section JointResponse
open D8 SCShort

private theorem disjoint_blocks {κ A : Type} [Fintype κ] [MeasurableSpace A] [Zero A]
    (ν : Measure A) [IsProbabilityMeasure ν] (s : Set κ) (f g : (κ → A) → ℂ)
    (hf : ∀ y z, Set.EqOn y z s → f y = f z)
    (hg : ∀ y z, Set.EqOn y z sᶜ → g y = g z) :
    (∫ y, f y * g y ∂Measure.pi fun _ => ν) =
      (∫ y, f y ∂Measure.pi fun _ => ν) * ∫ y, g y ∂Measure.pi fun _ => ν := by
  classical
  let P := fun i => i ∈ s
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ => A) P
  have he := (measurePreserving_piEquivPiSubtypeProd (fun _ : κ => ν) P).symm e
  let F := fun y => f (e.symm (y,0))
  let G := fun z => g (e.symm (0,z))
  have hF (z) : f (e.symm z) = F z.1 := by
    refine hf _ _ fun i hi => ?_
    change (Equiv.piEquivPiSubtypeProd P (fun _ => A)).symm z i =
      (Equiv.piEquivPiSubtypeProd P (fun _ => A)).symm (z.1,0) i
    simp [Equiv.piEquivPiSubtypeProd_symm_apply,P,hi]
  have hG (z) : g (e.symm z) = G z.2 := by
    refine hg _ _ fun i hi => ?_
    change (Equiv.piEquivPiSubtypeProd P (fun _ => A)).symm z i =
      (Equiv.piEquivPiSubtypeProd P (fun _ => A)).symm (0,z.2) i
    have hn : ¬ i ∈ s := hi
    simp [Equiv.piEquivPiSubtypeProd_symm_apply,P,hn]
  rw [← he.integral_comp',← he.integral_comp' f,← he.integral_comp' g]
  simp_rw [hF,hG]
  rw [integral_prod_mul,integral_fun_fst,integral_fun_snd,probReal_univ,probReal_univ,
    one_smul,one_smul]

private theorem joint_blocks {κ A ι : Type} [Fintype κ] [MeasurableSpace A] [Zero A]
    (ν : Measure A) [IsProbabilityMeasure ν] (s : ι → Set κ) (f : ι → (κ → A) → ℂ)
    (R : Finset ι) (hd : (R : Set ι).PairwiseDisjoint s)
    (hf : ∀ i ∈ R, ∀ y z, Set.EqOn y z (s i) → f i y = f i z) :
    (∫ y, ∏ i ∈ R, f i y ∂Measure.pi fun _ => ν) =
      ∏ i ∈ R, ∫ y, f i y ∂Measure.pi fun _ => ν := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    simp only [prod_insert hi]
    rw [disjoint_blocks ν (s i) (f i) (fun y => ∏ j ∈ R, f j y) (hf i (mem_insert_self ..))]
    · rw [ih (Set.Pairwise.mono (show (R : Set ι) ⊆ ↑(insert i R) by simp) hd) (fun j hj => hf j (mem_insert_of_mem hj))]
    · intro y z hy
      refine prod_congr rfl fun j hj => hf j (mem_insert_of_mem hj) y z ?_
      intro a ha
      exact hy (fun hb => Set.disjoint_left.mp
        (hd (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)) hb ha)

def lowAddresses (a : Request x) : Set (D7.ReadAddr L p x) :=
  {n | ∃ b ∈ range (H p x + 1), ∃ A ∈ (roots L x a).powerset, ∃ T ∈ A.powerset,
     n.val = address L x a (lowBits x a b A T)}

theorem observedChange_congr (η : Ω L p x) (a : Request x) (J : Finset ℕ) (v : ℂ)
    (y z : D7.Fourier L p x) (he : Set.EqOn y z (lowAddresses L p x a)) :
    observedChange L p x η a J v y = observedChange L p x η a J v z := by
  unfold observedChange
  refine congrArg (· + _) (sum_congr rfl fun b hb => congrArg (_ * ·)
    (sum_congr rfl fun A hA => congrArg (_ * ·) ?_))
  unfold observedTest
  refine sum_congr rfl fun T ht => congrArg (_ * ·) ?_
  let n := address L x a (lowBits x a b A T)
  have hh : frequency L p x (withDraw L p x η y) n T =
      frequency L p x (withDraw L p x η z) n T := by
    ext i
    unfold frequency
    split
    · rename_i hn
      have hx := he (show (⟨n,hn⟩ : D7.ReadAddr L p x) ∈ lowAddresses L p x a from
        ⟨b,hb,A,hA,T,ht,rfl⟩)
      dsimp only [D7.fourier,withDraw]
      rw [hx]
    · rfl
  simp only [testTerm,lowPhase,← show n = address L x a (lowBits x a b A T) from rfl,hh]

/-- Integrate a family of separate readers in the original Fourier law.
Masks within a reader need no independence assumption. -/
theorem joint_change_mean (hρ : ThDensOK L.block.thDens) (hl : 1 ≤ L.block.Lblk)
    (η : Ω L p x) {ι : Type} (R : Finset ι) (a : ι → Request x) (J : ι → Finset ℕ)
    (ha : ∀ i ∈ R, Issued L p x (a i))
    (hj : ∀ i ∈ R, Set.InjOn (decodeLabel x) ↑(J i))
    (hd : (R : Set ι).PairwiseDisjoint (fun i => lowAddresses L p x (a i))) (v : ℂ) :
    (∫ r, ∏ i ∈ R, observedChange L p x η (a i) (J i) v r ∂D7.fourierLaw L p x) =
      ∏ i ∈ R, ∑ B ∈ (roots L x (a i)).powerset,
        (stoppedProb L x (a i) ((J i).image (decodeLabel x)) B : ℂ) *
          D8.change L p x η (a i) B v := by
  have := N2.unitLaw_prob
  refine (joint_blocks (Measure.pi fun _ : Fin (horizon L p x + 1) => Hid2.unitLaw) _
    (fun i => observedChange L p x η (a i) (J i) v) R hd
    (fun i _ => observedChange_congr L p x η (a i) (J i) v)).trans ?_
  exact prod_congr rfl fun i hi =>
    (observedChange_mean L p x η (a i) (J i) hρ hl (ha i hi) (hj i hi) v).2

end JointResponse


section TrialExpansion
open D8
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₁" => (D6.Grid L p x)
local notation "Ω₁" => (Hid2.Z12Om K₁ X₀)
local notation "Addr" => (D7.ReadAddr L p x)

/-- Linear substitution for one factor in a product of reads. The weight
g can contain all unexpanded factors and all the emissions. -/
def ReadLinear (η : Ω L p x) (S : Set Addr) (χ : Addr → ℂ)
    (F : Ω₁ → ℂ) (u : ℂ) : Prop :=
  ∀ (g : Ω₁ → ℂ) (c : ℂ), (∀ n ∈ S,
    (∑ ω, g ω * D8.read L p x (withTrials L p x η ω) n.val) = c * χ n) →
    (∑ ω, g ω * F ω) = c * u

variable {L p x}
variable {η : Ω L p x} {S : Set (D7.ReadAddr L p x)} {χ : D7.ReadAddr L p x → ℂ}

theorem ReadLinear.add {F G : Ω₁ → ℂ} {u v : ℂ}
    (hf : ReadLinear L p x η S χ F u) (hg : ReadLinear L p x η S χ G v) :
    ReadLinear L p x η S χ (fun ω => F ω + G ω) (u + v) := by
  unfold ReadLinear at *
  intro g c h
  simp only [mul_add,sum_add_distrib,hf g c h,hg g c h]

theorem ReadLinear.scale {F : Ω₁ → ℂ} {u : ℂ}
    (hf : ReadLinear L p x η S χ F u) (q : ℂ) :
    ReadLinear L p x η S χ (fun ω => q * F ω) (q * u) := by
  unfold ReadLinear at *
  intro g c h
  simp_rw [mul_left_comm (g _) q,← mul_sum,hf g c h,mul_left_comm q c]

theorem ReadLinear.sum {ι : Type} (R : Finset ι) (F : ι → Ω₁ → ℂ) (u : ι → ℂ)
    (hf : ∀ i ∈ R, ReadLinear L p x η S χ (F i) (u i)) :
    ReadLinear L p x η S χ (fun ω => ∑ i ∈ R, F i ω) (∑ i ∈ R, u i) := by
  unfold ReadLinear
  intro g c h
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => hf i hi g c h

theorem read_linear_joint {ι : Type} (R : Finset ι) (s : ι → Set Addr)
    (hs : (R : Set ι).PairwiseDisjoint s) (F : ι → Ω₁ → ℂ) (u : ι → ℂ)
    (hf : ∀ i ∈ R, ReadLinear L p x η (s i) χ (F i) (u i))
    (w : Ω₁ → ℂ) (hw : ∀ T : Finset Addr,
      (∑ ω, w ω * ∏ n ∈ T, D8.read L p x (withTrials L p x η ω) n.val) = ∏ n ∈ T, χ n) :
    (∑ ω, w ω * ∏ i ∈ R, F i ω) = ∏ i ∈ R, u i := by
  classical
  let g := fun (T : Finset Addr) ω => ∏ n ∈ T, D8.read L p x (withTrials L p x η ω) n.val
  suffices h : ∀ T : Finset Addr, (∀ i ∈ R, Disjoint (↑T : Set Addr) (s i)) →
      (∑ ω, w ω * g T ω * ∏ i ∈ R, F i ω) = (∏ n ∈ T, χ n) * ∏ i ∈ R, u i by
    simpa [g] using h ∅ (by simp)
  induction R using Finset.induction_on with
  | empty =>
    intro T _
    simpa [g] using hw T
  | @insert i R hi ih =>
    intro T ht
    simp only [prod_insert hi]
    have hd := ht i (mem_insert_self ..)
    have h := hf i (mem_insert_self ..)
    unfold ReadLinear at h
    simp_rw [mul_comm (F i _) (∏ j ∈ R, F j _),mul_comm (u i) (∏ j ∈ R, u j),← mul_assoc]
    apply h (fun ω => w ω * g T ω * ∏ j ∈ R, F j ω) ((∏ n ∈ T, χ n) * ∏ j ∈ R, u j)
    intro n hn
    have hn' : n ∉ T := fun hT => Set.disjoint_left.mp hd hT hn
    have hrec := ih (Set.Pairwise.mono (show (R : Set ι) ⊆ ↑(insert i R) by simp) hs)
      (fun j hj => hf j (mem_insert_of_mem hj)) (insert n T) (by
        intro j hj
        refine Set.disjoint_left.mpr fun b hb hb' => ?_
        rcases Finset.mem_insert.mp hb with rfl|ht'
        · exact Set.disjoint_left.mp
            (hs (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)) hn hb'
        · exact Set.disjoint_left.mp (ht j (mem_insert_of_mem hj)) ht' hb')
    simp only [g,prod_insert hn'] at hrec
    refine Eq.trans (sum_congr rfl fun ω _ => ?_) (hrec.trans ?_)
    · unfold g; ring
    · ring

end TrialExpansion

section ReadResponse
open SCShort D8
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "K₁" => (D6.Grid L p x)
local notation "Ω₁" => (Hid2.Z12Om K₁ X₀)
local notation "Addr" => (D7.ReadAddr L p x)

def allAddresses (a : Request x) : Set Addr :=
  lowAddresses L p x a ∪ {n | ∃ A : Labels x, n.val = address L x a (D5.walsh x A)}

def character (η : Ω L p x) (E : Finset ℕ) (n : Addr) :=
  ∏ j ∈ E ∩ Hid2.JA X₀ n, phaseAt L p x η n j

/-- The precise agreement of the local entry and the global dictionary
needed at an issuer, after the emission neighbourhood is imposed. -/
def Matches (η : Ω L p x) (E : Finset ℕ) (a : Request x) (J : Finset ℕ) : Prop :=
  ∀ (n : Addr) (φ : ℕ → ℂ), (n.val,φ) ∈ entries L p x η a →
    character L p x η E n = ∏ j ∈ J, φ j

def trialWeight (w : Word d x.t) (η : Ω L p x) {ι : Type} (R : Finset ι)
    (I : ι → Part d x.t) (ω : Ω₁) :=
  (Hid2.z12Law K₁ X₀ ω : ℂ) * ∏ i ∈ R, D8.emit L p x w (withTrials L p x η ω) (I i)

theorem trial_weight (hk : (K₁).Ok) (w : Word d x.t) (η : Ω L p x)
    {ι : Type} (R : Finset ι) (I : ι → Part d x.t)
    (he : (R : Set ι).PairwiseDisjoint (fun i => emitsAt x w (I i))) (T : Finset Addr) :
    (∑ ω, trialWeight L p x w η R I ω *
      ∏ n ∈ T, D8.read L p x (withTrials L p x η ω) n.val) =
      ∏ n ∈ T, character L p x η (R.biUnion fun i => emitsAt x w (I i)) n := by
  classical
  let E := R.biUnion fun i => emitsAt x w (I i)
  have hh := SC.Z12.z12_mean hk.2.2.2.2.1 hk.2.2.2.2.2.1 (Hid2.JA X₀) (Hid2.ℓA X₀)
    (fun _ => le_max_left 1 _) (phaseAt L p x η) E T
  unfold SC.Z12.expect SC.Z12.phaseProd at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun ω _ => ?_
  rw [trialWeight,mul_assoc,read_family]
  have hem : (∏ i ∈ R, D8.emit L p x w (withTrials L p x η ω) (I i)) =
      SC.Z12.emitProd (K₁).BZ12 (Hid2.JA X₀) (Hid2.ℓA X₀) (phaseAt L p x η) E ω := by
    unfold D8.emit SC.Z12.emitProd
    dsimp only
    rw [prod_comm]
    refine prod_congr rfl fun n _ => ?_
    unfold E
    rw [biUnion_inter,prod_biUnion]
    · rfl
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_left inter_subset_left (he hi hj hij)
  rw [hem]
  rfl

variable (η : Ω L p x) (r : D7.Fourier L p x) (E : Finset ℕ) (a : Request x) (J : Finset ℕ)

def rawChange (v : ℂ) (ω : Ω₁) :=
  let ξ := withTrials L p x (withDraw L p x η r) ω
  low L p x ξ a v + high L p x ξ a v

theorem raw_linear (hl : 1 ≤ L.block.Lblk) (ha : Issued L p x a)
    (hm : Matches L p x (withDraw L p x η r) E a J) (v : ℂ) :
    ReadLinear L p x (withDraw L p x η r) (allAddresses L p x a)
      (character L p x (withDraw L p x η r) E)
      (rawChange L p x η r a v) (observedChange L p x η a J v r) := by
  let ξ := withDraw L p x η r
  let ξ' := fun ω => withTrials L p x ξ ω
  have h₀ (n : Addr) (φ : ℕ → ℂ) (hn : n ∈ allAddresses L p x a)
      (he : (n.val,φ) ∈ entries L p x ξ a) :
      ReadLinear L p x ξ (allAddresses L p x a) (character L p x ξ E)
        (fun ω => D8.read L p x (ξ' ω) n.val) (∏ j ∈ J, φ j) := by
    rw [← hm n φ he]
    exact fun g c h => h n hn
  unfold rawChange observedChange
  apply ReadLinear.add
  · unfold low
    apply ReadLinear.sum
    intro b hb
    apply ReadLinear.scale
    apply ReadLinear.sum
    intro A hA
    refine ReadLinear.scale (F := fun ω => testProduct L p x (ξ' ω) a A b)
      ?_ (difference L p x η a A b)
    unfold testProduct observedTest
    apply ReadLinear.sum
    intro T ht
    let n : Addr := ⟨_,low_mem L p x ha hl hb hA ht⟩
    have hx := h₀ n (lowPhase L p x ξ a n T) (Or.inl ⟨b,hb,A,hA,T,ht,rfl⟩)
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (mem_range.mp hb),
        List.mem_flatMap.mpr ⟨A,Finset.mem_toList.mpr hA,List.mem_map.mpr
          ⟨T,Finset.mem_toList.mpr ht,rfl⟩⟩⟩))
    let q := ∏ i ∈ T, density L (frequency L p x ξ n T i)
    have he (ω) : (-1 : ℂ)^T.card * D8.read L p x (ξ' ω) n.val * q =
        (-1 : ℂ)^T.card * (q * D8.read L p x (ξ' ω) n.val) := by ring
    change ReadLinear L p x ξ _ _ (fun ω => (-1 : ℂ)^T.card * D8.read L p x (ξ' ω) n.val * q) _
    simp_rw [he]
    exact (hx.scale q).scale _
  · unfold high walshValue
    apply ReadLinear.sum
    intro A hA
    let n : Addr := ⟨_,high_mem L p x ha A⟩
    have hx := h₀ n (highPhase x A) (Or.inr ⟨A,rfl⟩)
      (List.mem_append_right _ (List.mem_map.mpr ⟨A,Finset.mem_toList.mpr hA,rfl⟩))
    let q := (∑ D ∈ (univ : Labels x).powerset, (-1 : ℂ) ^ (A ∩ D).card *
      D8.response L p x η a D v) / (2 : ℂ) ^ (univ : Labels x).card
    change ReadLinear L p x ξ _ _ (fun ω => D8.read L p x (ξ' ω) n.val * q)
      ((∏ j ∈ J, highPhase x A j) * q)
    simp_rw [mul_comm _ q]
    exact hx.scale q


/-- One joint expectation with the actual Z12 trials inside the private
Fourier integral. The two families index parts and active readers
separately, so parts with no reader still supply their emissions. -/
theorem integrated_changes (hk : (K₁).Ok) (hρ : ThDensOK L.block.thDens)
    (hl : 1 ≤ L.block.Lblk) (w : Word d x.t) {ι κ : Type}
    (R : Finset ι) (I : ι → Part d x.t)
    (he : (R : Set ι).PairwiseDisjoint (fun i => emitsAt x w (I i)))
    (B : Finset κ) (b : κ → Request x) (D : κ → Finset ℕ)
    (ha : ∀ i ∈ B, Issued L p x (b i))
    (hj : ∀ i ∈ B, Set.InjOn (decodeLabel x) ↑(D i))
    (hd : (B : Set κ).PairwiseDisjoint (fun i => allAddresses L p x (b i)))
    (hm : ∀ r, ∀ i ∈ B, Matches L p x (withDraw L p x η r)
      (R.biUnion fun j => emitsAt x w (I j)) (b i) (D i)) (v : ℂ) :
    (∫ r, ∑ ω, trialWeight L p x w (withDraw L p x η r) R I ω *
      ∏ i ∈ B, rawChange L p x η r (b i) v ω ∂D7.fourierLaw L p x) =
      ∏ i ∈ B, ∑ A ∈ (roots L x (b i)).powerset,
        (stoppedProb L x (b i) ((D i).image (decodeLabel x)) A : ℂ) *
        D8.change L p x η (b i) A v := by
  have ht : (B : Set κ).PairwiseDisjoint (fun i => lowAddresses L p x (b i)) := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono Set.subset_union_left Set.subset_union_left
  refine Eq.trans ?_ (joint_change_mean L p x hρ hl η B b D ha hj ht v)
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  exact read_linear_joint B _ hd (fun i => rawChange L p x η r (b i) v)
    (fun i => observedChange L p x η (b i) (D i) v r)
    (fun i hi => raw_linear L p x η r _ (b i) (D i) hl (ha i hi) (hm r i hi) v)
    _ (trial_weight L p x hk w (withDraw L p x η r) R I he)


theorem dictionary_mem (η : Ω L p x) (a : Request x) (ha : Issued L p x a)
    (hb : (x.P.bareRun a.path).isSome) (hi : D6.index x a.recd a.inc = some a.idx)
    {e : ℕ × (ℕ → ℂ)} (he : e ∈ entries L p x η a) :
    e ∈ dictionary L p x η := by
  classical
  obtain ⟨c,hc,I,hI,hr,hq,hz⟩ := ha
  unfold dictionary
  refine List.mem_flatMap.mpr ⟨a.path,Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hb⟩),
    List.mem_flatMap.mpr ⟨I,List.mem_flatten.mpr ⟨c,hc,hI⟩,?_⟩⟩
  rw [hr]
  refine List.mem_flatMap.mpr ⟨a.inc,hq,?_⟩
  rw [if_pos hz,hi]
  exact List.mem_flatMap.mpr ⟨a.idx,by simp,he⟩

theorem matches_of_entries (η : Ω L p x) (a : Request x) (ha : Issued L p x a)
    (hb : (x.P.bareRun a.path).isSome) (hi : D6.index x a.recd a.inc = some a.idx)
    (E J : Finset ℕ)
    (hc : ∀ (n : Addr) (φ ψ : ℕ → ℂ), (n.val,φ) ∈ entries L p x η a →
      (n.val,ψ) ∈ dictionary L p x η →
      (∏ j ∈ E ∩ Hid2.JA X₀ n, ψ j) = ∏ j ∈ J, φ j) :
    Matches L p x η E a J := by
  intro n φ he
  unfold character phaseAt
  cases h : (dictionary L p x η).find? (fun e => e.1 == n.val) with
  | none =>
    exact False.elim (List.find?_eq_none.mp h _ (dictionary_mem L p x η a ha hb hi he) (by simp))
  | some e =>
    obtain ⟨k,ψ⟩ := e
    have hk : k = n.val := by simpa using List.find?_some h
    subst k
    exact hc n φ ψ he (List.mem_of_find?_eq_some h)

end ReadResponse

end P7
end CritFPTAS.CA1V2J
