import CritFPTAS.CA1V2_P7_alt_opus

/-!
# CA-1 v2, P7K. Interface for the history identity (`Histories`)

`Histories` (CA1V2_P7_alt_opus.lean) is the first line of (B25) (combination.md:12,19)
on the concrete D4/D6/D8 objects. This module splits it into six named steps, each an
exact statement on those objects, and proves `histories_of_steps` and
`agreement_of_steps` (sorry-free). Plan: reports/P7K-plan.md.

Chain, for a residual final `r` on a live path, groupings `bs` of `r`:

* `Step1` (cover.md:52–62): the geometric filter `D4.filterPair` removes a zero total.
* `Step2` (cover.md:41): without that filter every scalar-arrow class has `choices` members.
* `Step3` (cover.md:30–32): classes of the unfiltered wirings are the covered pre-placements.
* `Step4` (projection.md:177, cover.md:32): uncovered pre-placements sum to zero.
* `Step5` (words.md:61,134): Gibbs disintegration and the block factorisation of the tables.
* `Step6` (projection.md:153–169, shortening.md:43, placement.md:55): (K10) at fixed spins.

A *pre-placement* (`decoratePre`) is a placement before the scalar arrows: frames from
`D4.frames`, matrix inputs matched by `D4.matchInput`, cycles tested by `D4.cyclesOK`,
signs by `D4.emit`, every demand row left unwired. Its validity `validPre` keeps the two
(B22) window tests of `D4.valid`. Every step is a `Prop`; no step is assumed anywhere.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Defs
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- `D4.valid` with the geometric filter `D4.filterPair` replaced by `True` (CA1V2_D4.lean:727). -/
def validNF (c : List (Part d x.t)) : Prop :=
  (∀ P ∈ c, WF4 L.block x.t P.recd ∧ D4.obstacles L.block (permanents x.P w) P.recd) ∧
    SelfNarrow (D4.placed c) univ ∧
    SC.KID.ValidR2NoL3 L.block (D4.placed c) (fun _ _ => True) univ

open Classical in
/-- `Stretch.placedMenu` with `validNF` in place of `D4.valid` (CA1V2_P7_Stretches.lean:328). -/
def placedNF (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  ((D4.menus L p x hs).toList.filter fun c => !c.isEmpty).filter fun c =>
    decide (c ∈ D4.decorate L p x w (c.map Part.hist) ∧ validNF L x w c)

open Classical in
/-- The scalar-arrow classes of the unfiltered placements, each once. -/
def classesNF (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  ((placedNF L p x w hs).map (P7.stripped L x)).dedup

/-- Arrows of a row before scalar wiring: only matrix inputs are matched. -/
def arrowsPre (rs : List (D4.Inc d)) (q : D4.Inc d) : List (D4.Inc d) :=
  if q.1.ch = .mat then rs.filterMap (D4.matchInput q) else [q]

/-- `D4.wire` with `arrowsPre` in place of `D4.arrows` (CA1V2_D4.lean:584). -/
def wirePre (rs : List (D4.Inc d)) (F : D4.Frame d x.t) : List (D4.Frame d x.t) :=
  (D4.product ((D4.rows F.recd).map (arrowsPre rs))).map fun qs =>
    { F with recd := D4.project F.recd.base qs }

open Classical in
/-- `D4.decorate` with `wirePre` in place of `D4.wire` (CA1V2_D4.lean:691). -/
def decoratePre (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  (D4.product (hs.map (D4.frames L p x w))).flatMap fun fs =>
    let rs := fs.flatMap fun F => D4.rows F.recd
    (D4.product (fs.map (wirePre x rs))).filterMap fun wired =>
      let ms := D4.matrix wired
      if D4.cyclesOK ms then some (wired.map (D4.emit L x w ms)) else none

/-- The (B22) window clauses of `D4.valid`: no forbidden window meets a permanent site
or a mark of any record (placement.md:59; KIDDefs.lean:121). -/
def validPre (e : List (Part d x.t)) : Prop :=
  (∀ P ∈ e, D4.obstacles L.block (permanents x.P w) P.recd) ∧
    ∀ i j : Fin e.length, Disjoint (D4.placed e j).base.marks (D4.placed e i).base.forb

/-- Every demand row has an admissible landing in another declared set (cover.md:32). -/
def covered (e : List (Part d x.t)) : Prop :=
  ∀ I ∈ e, ∀ q ∈ D4.rows I.recd, D4.demand q.1 = true →
    ∃ a, D4.tagOf x q.1 = some a ∧
      ∃ D ∈ e.flatMap (fun J => D4.declarations L x w J.hist J.recd),
        (D4.land x w q a D).isSome

open Classical in
/-- All valid pre-placements of one grouping, each once. -/
def pre (hs : List (Replay d x.t)) : List (List (Part d x.t)) :=
  (((decoratePre L p x w hs).filter fun e => !e.isEmpty).filter fun e =>
    decide (validPre L x w e)).dedup

variable {L p x} in
/-- Conditional expectation given the original spin set `σ` under `Hid2.muPhi2`
(SCPhi2Hid.lean:189), in the decomposition of d6phi2N_phi2_z12_integrated.lean:93. -/
def condE (σ : Finset x.V) (φ : D6.Sample L p x → ℂ) : ℂ :=
  ∑ σ' : Finset x.V, ∑ s : (D6.hidden x L p).toV2.St → Bool,
    ∑ ω : Hid2.Z12Om (D6.Grid L p x) (D6.hidden x L p).toV2,
      (Hid2.z12Law (D6.Grid L p x) (D6.hidden x L p).toV2 ω : ℂ) *
        ∫ c, φ (N2.mkH (D6.Grid L p x) (D6.hidden x L p).toV2 σ σ' s ω c)
          ∂N2.nuD (D6.Grid L p x) (D7.PS x) (D6.hidden x L p).toV2 σ σ' s

/-- The averaged rows and determinant signs of a pre-placement at fixed spins. -/
def condValue (σ : Finset x.V) (e : List (Part d x.t)) : ℂ :=
  (e.map (P7.cycleSign x)).prod *
    condE σ (fun z => ∫ t, P7.meanProduct L p x w e (P7.embed L p x z t) ∂P7.tailLaw L p x)

/-- The resolved terminal slots of a pre-placement, in block order. -/
def slotsOf (e : List (Part d x.t)) : List (Option ℕ) :=
  e.flatMap fun I => (D8.resolved I).map some

/-- The expanded side of (K10) at fixed spins and fixed terminal slots: all groupings
and all valid pre-placements, uncovered ones included. -/
def Kexp (σ : Finset x.V) (r : Replay d x.t) (js : List (Option ℕ)) : ℂ :=
  ((D4.group L.block.g r r.work []).map fun bs =>
    ((pre L p x w (bs.map (D4.restrictTo L.block.g p.R r))).map fun e =>
      if slotsOf x e = js then condValue L p x w σ e else 0).sum).sum

end Defs

section Steps
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **Step 1 (filters, cover.md:52–62).** Removing `D4.filterPair` from the menus of a
residual history adds only placements whose total is zero. -/
def Step1 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ ρ : Fin x.t → Fin m,
    ∀ r ∈ P7.residual L₀ p x w,
      ((P7.accepted L₀ p x w r).map (P7.averagedTarget L₀ p x Q w ρ)).sum =
      ((D4.group (L₀).block.g r r.work []).map fun bs =>
        ((placedNF L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map
          (P7.averagedTarget L₀ p x Q w ρ)).sum).sum

open Classical in
/-- **Step 2 (fibre count, cover.md:41).** On the unfiltered list, each scalar-arrow class
occurs exactly `choices` times. -/
def Step2 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ r ∈ P7.residual L₀ p x w, ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
      let cs := (placedNF L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map
        (P7.stripped L₀ x)
      ∀ e ∈ cs, cs.count e = P7.choices x (e.flatMap (tags L₀ x w))

open Classical in
/-- **Step 3 (cover partition, cover.md:30–32).** The classes of the unfiltered wirings
are the covered valid pre-placements. -/
def Step3 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ ρ : Fin x.t → Fin m,
    ∀ r ∈ P7.residual L₀ p x w, ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      let hs := bs.map (D4.restrictTo (L₀).block.g p.R r)
      ((classesNF L₀ p x w hs).map (P7.rawAverage L₀ p x Q w ρ)).sum =
      (((pre L₀ p x w hs).filter fun e => decide (covered L₀ x w e)).map
        (P7.rawAverage L₀ p x Q w ρ)).sum

open Classical in
/-- **Step 4 (vanishing, projection.md:177).** The uncovered valid pre-placements of a
residual history have total zero. -/
def Step4 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ ρ : Fin x.t → Fin m,
    ∀ r ∈ P7.residual L₀ p x w,
      ((D4.group (L₀).block.g r r.work []).map fun bs =>
        (((pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).filter
          fun e => !decide (covered L₀ x w e)).map (P7.rawAverage L₀ p x Q w ρ)).sum).sum = 0

/-- **Step 5 (tables, words.md:61,134).** Disintegrate the Gibbs coordinate and factor
the replay tables of the blocks into the joint table of the history. -/
def Step5 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ ρ : Fin x.t → Fin m,
    ∀ r ∈ P7.residual L₀ p x w,
      ((D4.group (L₀).block.g r r.work []).map fun bs =>
        ((pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))).map
          (P7.rawAverage L₀ p x Q w ρ)).sum).sum =
      ∑ σ ∈ indepSets x.P.G x.P.S, (gibbsW x.P σ : ℂ) *
        ∑ js ∈ P7.images x w r.src (words r.work),
          P7.jointWeight L₀ p x w σ Q ρ r js * Kexp L₀ p x w σ r js

/-- **Step 6 ((K10) at fixed spins, projection.md:153–169).** At every independent spin
set and every joint slot image, the expanded side equals the unsplit slot test. -/
def Step6 : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ r ∈ P7.residual L₀ p x w, ∀ σ ∈ indepSets x.P.G x.P.S,
      ∀ js ∈ P7.images x w r.src (words r.work),
        Kexp L₀ p x w σ r js = (P7.slotTest x w r.src σ (words r.work) js : ℂ)

end Steps

section Glue

private theorem count_pos {α : Type} [DecidableEq α] {l : List α} {a : α} (ha : a ∈ l) :
    letI : BEq α := instBEqOfDecidableEq
    0 < l.count a := by
  let _ : BEq α := instBEqOfDecidableEq
  exact List.count_pos_iff.mpr ha

open Classical in
/-- Full fibres give weight one: with `count = choices` the A20 regrouping is exact. -/
theorem sum_of_count (L : Plan d) (p : Par) (x : Instc d) (Q : Quadrature d m)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) (cs : List (List (Part d x.t)))
    (hc : letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
      ∀ e ∈ cs.map (P7.stripped L x),
        (cs.map (P7.stripped L x)).count e = P7.choices x (e.flatMap (tags L x w))) :
    (cs.map (P7.averagedTarget L p x Q w ρ)).sum =
      (((cs.map (P7.stripped L x)).dedup).map (P7.rawAverage L p x Q w ρ)).sum := by
  letI : BEq (List (Part d x.t)) := instBEqOfDecidableEq
  rw [P7.group_scalar]
  unfold P7.fibreSum
  set ds := cs.map (P7.stripped L x)
  have hw : ∀ e ∈ ds.toFinset,
      P7.fibreWeight L x w e (ds.count e) * P7.rawAverage L p x Q w ρ e =
        P7.rawAverage L p x Q w ρ e := by
    intro e he
    have hm := List.mem_toFinset.mp he
    have hk := hc e hm
    have hpos : 0 < ds.count e := count_pos hm
    have hne : (P7.choices x (e.flatMap (tags L x w)) : ℂ) ≠ 0 := by
      rw [← hk]; exact_mod_cast hpos.ne'
    rw [P7.fibreWeight, hk, div_self hne, one_mul]
  rw [Finset.sum_congr rfl hw, Finset.sum_eq_multiset_sum, List.toFinset_val,
    Multiset.map_coe, Multiset.sum_coe]

private theorem sum_filter_split {α : Type} (l : List α) (P : α → Bool) (f : α → ℂ) :
    ((l.filter P).map f).sum = (l.map f).sum - ((l.filter fun a => !P a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : P a <;> simp [hp, ih] <;> ring

private theorem sum_sub_lists {α : Type} (l : List α) (f g : α → ℂ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

open Classical in
/-- **The six steps give the per-history identity.** -/
theorem perHistory_of_steps (hx : OK (L₀).K ε p x)
    (h1 : Step1 hd Q ε h p x) (h2 : Step2 hd Q ε h p x) (h3 : Step3 hd Q ε h p x)
    (h4 : Step4 hd Q ε h p x) (h5 : Step5 hd Q ε h p x) (h6 : Step6 hd Q ε h p x) :
    P7.altOpus.PerHistory L₀ p x Q := by
  intro w hw ρ r hr
  rw [h1 hx w hw ρ r hr]
  let R := fun bs : List (D4.Block d) => bs.map (D4.restrictTo (L₀).block.g p.R r)
  let f := P7.rawAverage L₀ p x Q w ρ
  have e23 : ∀ bs ∈ D4.group (L₀).block.g r r.work [],
      ((placedNF L₀ p x w (R bs)).map (P7.averagedTarget L₀ p x Q w ρ)).sum =
        ((pre L₀ p x w (R bs)).map f).sum -
          (((pre L₀ p x w (R bs)).filter fun e => !decide (covered L₀ x w e)).map f).sum := by
    intro bs hbs
    rw [sum_of_count L₀ p x Q w ρ _ (h2 hx w hw r hr bs hbs)]
    change ((classesNF L₀ p x w (R bs)).map f).sum = _
    rw [h3 hx w hw ρ r hr bs hbs]
    exact sum_filter_split _ _ _
  rw [List.map_congr_left e23, sum_sub_lists, h4 hx w hw ρ r hr, sub_zero,
    h5 hx w hw ρ r hr, P7.spinTarget]
  refine Finset.sum_congr rfl fun σ hσ => congrArg _ (Finset.sum_congr rfl fun js hjs => ?_)
  rw [h6 hx w hw r hr σ hσ js hjs]

/-- **`histories_of_steps`.** The six steps give `Histories` at the selected plan. -/
theorem histories_of_steps (hx : OK (L₀).K ε p x)
    (h1 : Step1 hd Q ε h p x) (h2 : Step2 hd Q ε h p x) (h3 : Step3 hd Q ε h p x)
    (h4 : Step4 hd Q ε h p x) (h5 : Step5 hd Q ε h p x) (h6 : Step6 hd Q ε h p x) :
    P7.altOpus.Histories L₀ p x Q :=
  P7.altOpus.histories_of_perHistory L₀ p x Q
    (perHistory_of_steps hd Q ε h p x hx h1 h2 h3 h4 h5 h6)

/-- The `Each.agreement` field at `make` from the six steps (CA1V2JSelected.lean:188). -/
theorem agreement_of_steps (hx : OK (L₀).K ε p x)
    (h1 : Step1 hd Q ε h p x) (h2 : Step2 hd Q ε h p x) (h3 : Step3 hd Q ε h p x)
    (h4 : Step4 hd Q ε h p x) (h5 : Step5 hd Q ε h p x) (h6 : Step6 hd Q ε h p x) :
    Agreement (make hd Q ε h p x) :=
  P7.altOpus.agreement_of_histories hd Q ε h p x hx
    (histories_of_steps hd Q ε h p x hx h1 h2 h3 h4 h5 h6)

end Glue

end CritFPTAS.CA1V2J.P7K
end
