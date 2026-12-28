import CritFPTAS.CA1V2_P7K_I
import CritFPTAS.CA1V2_P7K_S4_M
import CritFPTAS.SCCoverN_proj_vanish

/-!
# CA-1 v2, P7K, Step 4. Sub-interface: uncovered pre-placements vanish

`Step4` (CA1V2_P7K_I.lean) says that the uncovered valid pre-placements of a residual history
have total zero. Here every uncovered pre-placement is shown to have `rawAverage = 0`
(projection.md:171–177: "If such an input is unique and no other factor has it among its
declared arguments, the entire expectation vanishes"), from five named statements on the
concrete rows (plan reports/P7K-S4-plan.md):

* `DemandTagged` (4a, shape): every demand row of a pre-placement has a tag.
* `UncoveredPhysSupport` (4a): an uncovered physical demand at `y` has value zero unless `y`
  is in the active set `Hid2.act` of the cube (projection.md:130).
* `LocalityTables` (4b): for a live uncovered physical demand at `y`, the block tables
  (`slotProduct`) do not read `σ_y` (cover.md:30–32, words.md:23).
* `LocalityRows` (4c): every other row of the placement does not read `σ_y` (physical case) or
  the phase `φ_q` (auxiliary case); the demand occurs once in the row list (projection.md:176).
* `HeatBathCentering` (4d): the demand row itself is centred: at a fixed redraw, status table and
  cube with `y` active, the two Gibbs-weighted values at `σ` and `σ ∪ {y}` cancel; an auxiliary
  demand is `(ρ_q − 1)` times a factor not reading `φ_q` (projection.md:175–176).

`step4_of_pieces` (proved here) assembles them with the measure lemma `phys_pair_zero`
(CA1V2_P7K_S4_M.lean) and the root lemma `SC.KID.unmatched_aux_integral_zero`
(KIDN_unmatched_vanish.lean:324). Every piece is a `Prop`; none is assumed anywhere.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Defs
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The declared sets offered to the scalar arrows of `e` (the scope of `covered`). -/
def decls (e : List (Part d x.t)) : List (D4.Declaration x.V) :=
  e.flatMap fun J => D4.declarations L x w J.hist J.recd

/-- **An uncovered demand** of `e`: a demand row with tag `a` and no admissible landing in
any declared set of `e` (`covered`, CA1V2_P7K_I.lean). -/
def Uncov (e : List (Part d x.t)) (I : Part d x.t) (q : D4.Inc d) (a : Key x.V) : Prop :=
  I ∈ e ∧ q ∈ D4.rows I.recd ∧ D4.demand q.1 = true ∧ D4.tagOf x q.1 = some a ∧
    ∀ D ∈ decls L x w e, D4.land x w q a D = none

/-- One factor of `P7.meanProduct` (CA1V2_P7.lean:163). -/
def rowValue (e : List (Part d x.t)) (a : P7.Entry d) (η : Ω L p x) : ℂ :=
  P7.averagedRow L p x w η a (P7.deliveries x w e)

/-- The integrand of `P7.rawAverage` on the sample space (CA1V2_P7.lean:524). -/
def integrand (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (e : List (Part d x.t))
    (z : D6.Sample L p x) : ℂ :=
  (e.map (P7.slotProduct L p x Q w ρ z.1)).prod *
    ∫ t, P7.meanProduct L p x w e (P7.embed L p x z t) ∂P7.tailLaw L p x

/-- The sample with the original spin set replaced (`SC.KID.withSpin`, KIDDefs.lean:340). -/
def flipTo (σ : Finset x.V) (η : Ω L p x) : Ω L p x := ((σ, η.1.2), η.2)

/-- The sample with one phase angle replaced (`SC.KID.withPhase`, KIDDefs.lean:345). -/
def phaseTo (q : D8.Dart x) (a : ℝ) (η : Ω L p x) : Ω L p x :=
  (SC.KID.withPhase (X := D6.hidden x L p) η.1 q a, η.2)

/-- **The pairing context** at a hidden sample: `y` absent from the original independent spin
set, positive status weight, `y` active for the cube, positive redraw weight (the support of
`Hid2.muPhi2`, SCPhi2Hid.lean:189, at which the pairing `σ ↔ σ ∪ {y}` is made). -/
def PairCtx (y : x.V) (z : D6.Sample L p x) : Prop :=
  y ∉ z.1 ∧ z.1 ∈ indepSets x.P.G x.P.S ∧
    Hid2.statusLaw (D6.Grid L p x).hProm (D6.hidden x L p).toV2.stDart
      (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 z)
      (Hid2.status (D6.Grid L p x) (D6.hidden x L p).toV2 z) ≠ 0 ∧
    y ∈ Hid2.act (D7.PS x) (D6.Grid L p x).hProm (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 z) ∧
    Hid2.redrawK (D7.PS x)
      (Hid2.act (D7.PS x) (D6.Grid L p x).hProm (Hid2.cube (D6.Grid L p x) (D6.hidden x L p).toV2 z))
      z.1 z.2.1 ≠ 0

end Defs

section Pieces
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- `e` is a valid pre-placement of a grouping of a residual final on the path `w`. -/
def PreOf (w : Word d x.t) (e : List (Part d x.t)) : Prop :=
  ∃ r ∈ P7.residual L₀ p x w, ∃ bs ∈ D4.group (L₀).block.g r r.work [],
    e ∈ pre L₀ p x w (bs.map (D4.restrictTo (L₀).block.g p.R r))

/-- **4a (shape).** Demand rows of pre-placements carry their tag (D4.outputs sets `site`
on a physical row and `phase` on an auxiliary row; CA1V2_D4.lean:283). -/
def DemandTagged : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ e, PreOf hd Q ε h p x w e →
    ∀ I ∈ e, ∀ q ∈ D4.rows I.recd, D4.demand q.1 = true → (D4.tagOf x q.1).isSome

/-- **4a (`uncovered_phys_support`).** An uncovered physical demand at `y` has value zero
off the active set of the cube (projection.md:130: "The physical output `R̃_z` is supported
on `z ∈ 𝒜`"). -/
def UncoveredPhysSupport : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ e, PreOf hd Q ε h p x w e →
    ∀ I q y, Uncov L₀ x w e I q (D4.physical y) → ∀ η : Ω L₀ p x,
      y ∉ Hid2.act (D7.PS x) (D6.Grid L₀ p x).hProm
          (Hid2.cube (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1) →
        rowValue L₀ p x w e (I.recd, q) η = 0

/-- **4b (`locality_tables`).** For a live uncovered physical demand at `y`, the block tables
of the pre-placement do not read `σ_y` (cover.md:30–32; words.md:23: D words carry no spin
multiplier; the own multiplier omits the protected interior, projection.md:176). -/
def LocalityTables : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ ρ : Fin x.t → Fin m,
    ∀ e, PreOf hd Q ε h p x w e →
      ∀ I q y, Uncov L₀ x w e I q (D4.physical y) →
        (∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0) →
        ∀ σ : Finset x.V, y ∉ σ → σ ∈ indepSets x.P.G x.P.S →
          insert y σ ∈ indepSets x.P.G x.P.S →
            (e.map (P7.slotProduct L₀ p x Q w ρ σ)).prod =
              (e.map (P7.slotProduct L₀ p x Q w ρ (insert y σ))).prod

/-- **4c (`locality_rows`).** The uncovered demand occurs once in the row list, and every
other row does not read `σ_y` in the pairing context (physical case), or the phase `φ_q`
(auxiliary case) (projection.md:176: "For this test include all other physical and auxiliary
inputs, … the displayed physical arguments of the scalar rows, and the arguments and phases of
the matched rows"). -/
def LocalityRows : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ e, PreOf hd Q ε h p x w e →
    (∀ I q y, Uncov L₀ x w e I q (D4.physical y) →
      (∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0) →
      ∃ j₀ : P7.Occ x e, (P7.ordered x e).get j₀ = (I.recd, q) ∧
        ∀ j, j ≠ j₀ → ∀ η : Ω L₀ p x, PairCtx L₀ p x y η.1 →
          insert y η.1.1 ∈ indepSets x.P.G x.P.S →
            rowValue L₀ p x w e ((P7.ordered x e).get j) (flipTo L₀ p x (insert y η.1.1) η) =
              rowValue L₀ p x w e ((P7.ordered x e).get j) η) ∧
    (∀ I q qd, Uncov L₀ x w e I q (D4.phase qd) →
      ∃ j₀ : P7.Occ x e, (P7.ordered x e).get j₀ = (I.recd, q) ∧
        ∀ j, j ≠ j₀ → ∀ (η : Ω L₀ p x) (a : ℝ),
          rowValue L₀ p x w e ((P7.ordered x e).get j) (phaseTo L₀ p x qd a η) =
            rowValue L₀ p x w e ((P7.ordered x e).get j) η)

/-- **4d (`heat_bath_centering`).** The uncovered demand row is centred in its own input
(projection.md:175–176: "each physical output has a centered input `D_z` with coefficient
omitting its spin. Each auxiliary output has a centered input `ρ_q − 1` with coefficient
omitting the phase"). -/
def HeatBathCentering : Prop :=
  OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w → ∀ e, PreOf hd Q ε h p x w e →
    (∀ I q y, Uncov L₀ x w e I q (D4.physical y) → ∀ η : Ω L₀ p x, PairCtx L₀ p x y η.1 →
      (Hid2.spinLaw x.P η.1.1 : ℂ) * rowValue L₀ p x w e (I.recd, q) η +
        (Hid2.spinLaw x.P (insert y η.1.1) : ℂ) *
          rowValue L₀ p x w e (I.recd, q) (flipTo L₀ p x (insert y η.1.1) η) = 0) ∧
    (∀ I q qd, Uncov L₀ x w e I q (D4.phase qd) → ∀ (η : Ω L₀ p x) (a : ℝ),
      (Hid2.phases (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1 qd - 1) *
          rowValue L₀ p x w e (I.recd, q) (phaseTo L₀ p x qd a η) =
        (Hid2.phaseVal a - 1) * rowValue L₀ p x w e (I.recd, q) η)

end Pieces

section Assembly

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem meanProduct_rows (e : List (Part d x.t)) (η : Ω L p x) :
    P7.meanProduct L p x w e η = ∏ j : P7.Occ x e, rowValue L p x w e ((P7.ordered x e).get j) η :=
  rfl

theorem meanProduct_split (e : List (Part d x.t)) (j₀ : P7.Occ x e) (η : Ω L p x) :
    P7.meanProduct L p x w e η =
      rowValue L p x w e ((P7.ordered x e).get j₀) η *
        ∏ j ∈ univ.erase j₀, rowValue L p x w e ((P7.ordered x e).get j) η := by
  rw [meanProduct_rows]
  exact (Finset.mul_prod_erase univ
    (fun j => rowValue L p x w e ((P7.ordered x e).get j) η) (mem_univ j₀)).symm

theorem exists_occ {e : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} (hI : I ∈ e)
    (hq : q ∈ D4.rows I.recd) : ∃ j₀ : P7.Occ x e, (P7.ordered x e).get j₀ = (I.recd, q) := by
  have hm : (I.recd, q) ∈ P7.ordered x e :=
    List.mem_flatMap.mpr ⟨I, hI, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
  exact ⟨j, hj⟩

/-- A row equal to zero kills the row product. -/
theorem meanProduct_zero {e : List (Part d x.t)} (j₀ : P7.Occ x e) {η : Ω L p x}
    (h0 : rowValue L p x w e ((P7.ordered x e).get j₀) η = 0) :
    P7.meanProduct L p x w e η = 0 := by
  rw [meanProduct_split L p x w e j₀, h0, zero_mul]

theorem rawAverage_integrand (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (e : List (Part d x.t)) :
    P7.rawAverage L p x Q w ρ e =
      (e.map (P7.cycleSign x)).prod * ∫ z, integrand L p x w Q ρ e z ∂D7.sampleLaw L p x :=
  rfl

theorem indep_of_subset {σ τ : Finset x.V} (hτ : τ ∈ indepSets x.P.G x.P.S) (h : σ ⊆ τ) :
    σ ∈ indepSets x.P.G x.P.S := by
  unfold indepSets at hτ ⊢
  rw [mem_filter, mem_powerset] at hτ ⊢
  exact ⟨h.trans hτ.1, fun a ha b hb => hτ.2 a (h ha) b (h hb)⟩

theorem spinLaw_zero {σ : Finset x.V} (h : σ ∉ indepSets x.P.G x.P.S) :
    Hid2.spinLaw x.P σ = 0 := by
  unfold Hid2.spinLaw
  rw [if_neg h]

/-- The phase factor never vanishes: `|ρ| = 2`. -/
theorem phaseVal_norm (a : ℝ) : ‖Hid2.phaseVal a‖ = 2 := by
  unfold Hid2.phaseVal
  rw [norm_mul, Complex.norm_ofNat, mul_comm Complex.I (a : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem phaseVal_sub_ne (a : ℝ) : Hid2.phaseVal a - 1 ≠ 0 := by
  intro h0
  have h1 : Hid2.phaseVal a = 1 := sub_eq_zero.mp h0
  have h2 := phaseVal_norm a
  rw [h1, norm_one] at h2
  norm_num at h2

theorem phaseVal_sub_inv_le (a : ℝ) : ‖(Hid2.phaseVal a - 1)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  have h1 : 1 ≤ ‖Hid2.phaseVal a - 1‖ := by
    have h2 := norm_sub_norm_le (Hid2.phaseVal a) 1
    rw [phaseVal_norm, norm_one] at h2
    linarith
  exact inv_le_one_of_one_le₀ h1

end Assembly

section Main
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- An uncovered pre-placement has an uncovered physical or auxiliary demand. -/
theorem exists_uncov (h0 : DemandTagged hd Q ε h p x) (hx : OK (L₀).K ε p x)
    {w : Word d x.t} (hw : x.P.live w) {e : List (Part d x.t)} (he : PreOf hd Q ε h p x w e)
    (hnc : ¬ covered L₀ x w e) :
    ∃ I q, (∃ y, Uncov L₀ x w e I q (D4.physical y)) ∨
      (∃ qd : D8.Dart x, Uncov L₀ x w e I q (D4.phase qd)) := by
  classical
  unfold covered at hnc
  push Not at hnc
  obtain ⟨I, hI, q, hq, hdem, hno⟩ := hnc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h0 hx w hw e he I hI q hq hdem)
  have hland : ∀ D ∈ decls L₀ x w e, D4.land x w q a D = none := by
    intro D hD
    by_contra hne
    exact hno a ha D hD (Option.isSome_iff_ne_none.mpr hne)
  have hU : Uncov L₀ x w e I q a := ⟨hI, hq, hdem, ha, hland⟩
  refine ⟨I, q, ?_⟩
  unfold D4.tagOf at ha
  split at ha
  · obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Or.inl ⟨_, hU⟩
  · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Or.inr ⟨_, hU⟩
  · exact absurd ha (by simp)

/-- **The physical case.** -/
theorem integral_phys (hx : OK (L₀).K ε p x)
    (ha : UncoveredPhysSupport hd Q ε h p x) (hb : LocalityTables hd Q ε h p x)
    (hc : LocalityRows hd Q ε h p x) (hcent : HeatBathCentering hd Q ε h p x)
    {w : Word d x.t} (hw : x.P.live w) (ρ : Fin x.t → Fin m) {e : List (Part d x.t)}
    (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d} {y : x.V}
    (hU : Uncov L₀ x w e I q (D4.physical y)) :
    ∫ z, integrand L₀ p x w Q ρ e z ∂D7.sampleLaw L₀ p x = 0 := by
  classical
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  obtain ⟨j₁, hj₁⟩ := exists_occ x hU.1 hU.2.1
  -- the integrand vanishes when the demand row vanishes identically
  have hdead : (∀ η, rowValue L₀ p x w e (I.recd, q) η = 0) →
      ∀ z, integrand L₀ p x w Q ρ e z = 0 := by
    intro h0 z
    unfold integrand
    have : ∀ t, P7.meanProduct L₀ p x w e (P7.embed L₀ p x z t) = 0 := fun t =>
      meanProduct_zero L₀ p x w j₁ (by rw [hj₁]; exact h0 _)
    simp only [this, integral_zero, mul_zero]
  change ∫ z, integrand L₀ p x w Q ρ e z
    ∂(Hid2.muPhi2 (D6.Grid L₀ p x) (D7.PS x) (D6.hidden x L₀ p).toV2) = 0
  refine phys_pair_zero hd (D6.Grid L₀ p x) hK (D7.PS x) (D6.hidden x L₀ p).toV2
    (fun _ => le_max_left 1 _) y _ ?_ ?_
  · -- support: off the active set the demand row vanishes
    intro σ σ' s ω c _ hyA
    unfold integrand
    have : ∀ t, P7.meanProduct L₀ p x w e
        (P7.embed L₀ p x (σ, σ', s, ω, c) t) = 0 := fun t =>
      meanProduct_zero L₀ p x w j₁ (by rw [hj₁]; exact ha hx w hw e he I q y hU _ hyA)
    simp only [this, integral_zero, mul_zero]
  · -- pairing
    intro σ σ' s ω c hyσ hst hyA hrd
    rw [D7.spinLaw_PS]
    by_cases hσ : σ ∈ indepSets x.P.G x.P.S
    swap
    · have hσ1 : insert y σ ∉ indepSets x.P.G x.P.S := fun h1 =>
        hσ (indep_of_subset x h1 (Finset.subset_insert y σ))
      rw [spinLaw_zero x hσ, spinLaw_zero x hσ1]
      simp
    by_cases hlive : ∃ η, rowValue L₀ p x w e (I.recd, q) η ≠ 0
    swap
    · push Not at hlive
      rw [hdead hlive, hdead hlive]
      ring
    have hctx : ∀ t : P7.Tail L₀ p x,
        PairCtx L₀ p x y (P7.embed L₀ p x (σ, σ', s, ω, c) t).1 :=
      fun _ => ⟨hyσ, hσ, hst, hyA, hrd⟩
    have hcen := fun t => (hcent hx w hw e he).1 I q y hU
      (P7.embed L₀ p x (σ, σ', s, ω, c) t) (hctx t)
    obtain ⟨j₀, hj₀, hinv⟩ := (hc hx w hw e he).1 I q y hU hlive
    -- the embedded flipped sample
    have hflip : ∀ t : P7.Tail L₀ p x,
        flipTo L₀ p x (insert y σ) (P7.embed L₀ p x (σ, σ', s, ω, c) t) =
          P7.embed L₀ p x (insert y σ, σ', s, ω, c) t := fun _ => rfl
    set z0 : D6.Sample L₀ p x := (σ, σ', s, ω, c)
    set z1 : D6.Sample L₀ p x := (insert y σ, σ', s, ω, c)
    let R0 := fun z t => rowValue L₀ p x w e (I.recd, q) (P7.embed L₀ p x z t)
    let Rest := fun z t => ∏ j ∈ univ.erase j₀,
      rowValue L₀ p x w e ((P7.ordered x e).get j) (P7.embed L₀ p x z t)
    have hmp : ∀ z t, P7.meanProduct L₀ p x w e (P7.embed L₀ p x z t) = R0 z t * Rest z t := by
      intro z t
      rw [meanProduct_split L₀ p x w e j₀, hj₀]
    by_cases hσ1 : insert y σ ∈ indepSets x.P.G x.P.S
    · have hS := hb hx w hw ρ e he I q y hU hlive σ hyσ hσ hσ1
      have hRest : ∀ t, Rest z1 t = Rest z0 t := by
        intro t
        refine Finset.prod_congr rfl fun j hj => ?_
        exact hinv j (Finset.ne_of_mem_erase hj) (P7.embed L₀ p x z0 t) (hctx t) hσ1
      have key : ∀ t, (Hid2.spinLaw x.P (insert y σ) : ℂ) * (R0 z1 t * Rest z1 t) =
          -((Hid2.spinLaw x.P σ : ℂ) * (R0 z0 t * Rest z0 t)) := by
        intro t
        have h4 : (Hid2.spinLaw x.P σ : ℂ) * R0 z0 t +
            (Hid2.spinLaw x.P (insert y σ) : ℂ) * R0 z1 t = 0 := hcen t
        rw [hRest t]
        linear_combination (Rest z0 t) * h4
      unfold integrand
      simp_rw [hmp]
      change (Hid2.spinLaw x.P σ : ℂ) * ((e.map (P7.slotProduct L₀ p x Q w ρ σ)).prod *
          ∫ t, R0 z0 t * Rest z0 t ∂P7.tailLaw L₀ p x) +
        (Hid2.spinLaw x.P (insert y σ) : ℂ) *
          ((e.map (P7.slotProduct L₀ p x Q w ρ (insert y σ))).prod *
            ∫ t, R0 z1 t * Rest z1 t ∂P7.tailLaw L₀ p x) = 0
      rw [← hS, mul_left_comm, ← integral_const_mul, mul_left_comm (Hid2.spinLaw x.P (insert y σ) : ℂ),
        ← integral_const_mul (Hid2.spinLaw x.P (insert y σ) : ℂ)]
      simp_rw [key]
      rw [integral_neg]
      ring
    · rw [spinLaw_zero x hσ1, Complex.ofReal_zero, zero_mul, add_zero]
      have hz : ∀ t, (Hid2.spinLaw x.P σ : ℂ) * (R0 z0 t * Rest z0 t) = 0 := by
        intro t
        have h4 : (Hid2.spinLaw x.P σ : ℂ) * R0 z0 t +
            (Hid2.spinLaw x.P (insert y σ) : ℂ) * R0 z1 t = 0 := hcen t
        rw [spinLaw_zero x hσ1, Complex.ofReal_zero, zero_mul, add_zero] at h4
        rw [← mul_assoc, h4, zero_mul]
      unfold integrand
      simp_rw [hmp]
      change (Hid2.spinLaw x.P σ : ℂ) * ((e.map (P7.slotProduct L₀ p x Q w ρ σ)).prod *
          ∫ t, R0 z0 t * Rest z0 t ∂P7.tailLaw L₀ p x) = 0
      rw [mul_left_comm, ← integral_const_mul]
      simp_rw [hz]
      rw [integral_zero, mul_zero]

/-- **The auxiliary case.** -/
theorem integral_aux (hx : OK (L₀).K ε p x)
    (hc : LocalityRows hd Q ε h p x) (hcent : HeatBathCentering hd Q ε h p x)
    {w : Word d x.t} (hw : x.P.live w) (ρ : Fin x.t → Fin m) {e : List (Part d x.t)}
    (he : PreOf hd Q ε h p x w e) {I : Part d x.t} {q : D4.Inc d} {qd : D8.Dart x}
    (hU : Uncov L₀ x w e I q (D4.phase qd)) :
    ∫ z, integrand L₀ p x w Q ρ e z ∂D7.sampleLaw L₀ p x = 0 := by
  classical
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  let K := D6.Grid L₀ p x
  let X := D6.hidden x L₀ p
  let Φ := integrand L₀ p x w Q ρ e
  let ph : D6.Sample L₀ p x → ℂ := fun z => Hid2.phases K X.toV2 z qd - 1
  have hph : ∀ z, ph z ≠ 0 := fun z => phaseVal_sub_ne _
  obtain ⟨j₀, hj₀, hinv⟩ := (hc hx w hw e he).2 I q qd hU
  have hown := (hcent hx w hw e he).2 I q qd hU
  -- the phase identity for the integrand
  have hphase : ∀ (z : D6.Sample L₀ p x) (a : ℝ),
      ph z * Φ (SC.KID.withPhase (X := X) z qd a) = (Hid2.phaseVal a - 1) * Φ z := by
    intro z a
    have hmp : ∀ t, ph z * P7.meanProduct L₀ p x w e
        (P7.embed L₀ p x (SC.KID.withPhase (X := X) z qd a) t) =
        (Hid2.phaseVal a - 1) * P7.meanProduct L₀ p x w e (P7.embed L₀ p x z t) := by
      intro t
      rw [meanProduct_split L₀ p x w e j₀, meanProduct_split L₀ p x w e j₀, hj₀]
      have hE : P7.embed L₀ p x (SC.KID.withPhase (X := X) z qd a) t =
          phaseTo L₀ p x qd a (P7.embed L₀ p x z t) := rfl
      have hR : ∏ j ∈ univ.erase j₀, rowValue L₀ p x w e ((P7.ordered x e).get j)
            (P7.embed L₀ p x (SC.KID.withPhase (X := X) z qd a) t) =
          ∏ j ∈ univ.erase j₀, rowValue L₀ p x w e ((P7.ordered x e).get j)
            (P7.embed L₀ p x z t) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [hE]
        exact hinv j (Finset.ne_of_mem_erase hj) _ a
      rw [hR, hE]
      have h1 := hown (P7.embed L₀ p x z t) a
      change ph z * _ = _ at h1
      linear_combination (∏ j ∈ univ.erase j₀, rowValue L₀ p x w e ((P7.ordered x e).get j)
            (P7.embed L₀ p x z t)) * h1
    change ph z * ((e.map (P7.slotProduct L₀ p x Q w ρ z.1)).prod *
        ∫ t, P7.meanProduct L₀ p x w e
          (P7.embed L₀ p x (SC.KID.withPhase (X := X) z qd a) t) ∂P7.tailLaw L₀ p x) =
      (Hid2.phaseVal a - 1) * ((e.map (P7.slotProduct L₀ p x Q w ρ z.1)).prod *
        ∫ t, P7.meanProduct L₀ p x w e (P7.embed L₀ p x z t) ∂P7.tailLaw L₀ p x)
    rw [mul_left_comm, ← integral_const_mul, mul_left_comm (Hid2.phaseVal a - 1),
      ← integral_const_mul (Hid2.phaseVal a - 1)]
    simp_rw [hmp]
  by_cases hInt : Integrable Φ (D7.sampleLaw L₀ p x)
  swap
  · exact integral_undef hInt
  let C : D6.Sample L₀ p x → ℂ := fun z => (ph z)⁻¹ * Φ z
  have hCm : AEStronglyMeasurable (fun z => (ph z)⁻¹) (D7.sampleLaw L₀ p x) := by
    apply Measurable.aestronglyMeasurable
    have : Measurable fun z : D6.Sample L₀ p x => Hid2.phases K X.toV2 z qd := by
      unfold Hid2.phases Hid2.phaseVal
      fun_prop
    exact (this.sub measurable_const).inv
  have hCint : Integrable C (X.muPhi3 K (D7.PS x)) :=
    hInt.bdd_mul hCm (Filter.Eventually.of_forall fun z => phaseVal_sub_inv_le _)
  have hCt : ∀ (z : D6.Sample L₀ p x) (a : ℝ), C (SC.KID.withPhase (X := X) z qd a) = C z := by
    intro z a
    have hpa : ph (SC.KID.withPhase (X := X) z qd a) = Hid2.phaseVal a - 1 := by
      simp only [ph, Hid2.phases, SC.KID.withPhase, Function.update_self]
    simp only [C]
    rw [hpa]
    have h1 := hphase z a
    field_simp [hph z, phaseVal_sub_ne a]
    linear_combination h1
  have hzero := SC.KID.unmatched_aux_integral_zero SC.Cover.N.proj_vanish_proof K hK (D7.PS x) X qd C
    hCint hCt
  have heq : ∀ z, (Hid2.phases K X.toV2 z qd - 1) * C z = Φ z := by
    intro z
    simp only [C]
    rw [← mul_assoc, mul_inv_cancel₀ (hph z), one_mul]
  simp only [heq] at hzero
  exact hzero

/-- **Step 4 from its pieces.** Each uncovered valid pre-placement has `rawAverage = 0`. -/
theorem uncovered_zero (h0 : DemandTagged hd Q ε h p x) (ha : UncoveredPhysSupport hd Q ε h p x)
    (hb : LocalityTables hd Q ε h p x) (hc : LocalityRows hd Q ε h p x)
    (hcent : HeatBathCentering hd Q ε h p x) (hx : OK (L₀).K ε p x)
    {w : Word d x.t} (hw : x.P.live w) (ρ : Fin x.t → Fin m) {e : List (Part d x.t)}
    (he : PreOf hd Q ε h p x w e) (hnc : ¬ covered L₀ x w e) :
    P7.rawAverage L₀ p x Q w ρ e = 0 := by
  rw [rawAverage_integrand]
  obtain ⟨I, q, hy | hq⟩ := exists_uncov hd Q ε h p x h0 hx hw he hnc
  · obtain ⟨y, hU⟩ := hy
    rw [integral_phys hd Q ε h p x hx ha hb hc hcent hw ρ he hU, mul_zero]
  · obtain ⟨qd, hU⟩ := hq
    rw [integral_aux hd Q ε h p x hx hc hcent hw ρ he hU, mul_zero]

open Classical in
/-- **`step4_of_pieces`.** -/
theorem step4_of_pieces (h0 : DemandTagged hd Q ε h p x) (ha : UncoveredPhysSupport hd Q ε h p x)
    (hb : LocalityTables hd Q ε h p x) (hc : LocalityRows hd Q ε h p x)
    (hcent : HeatBathCentering hd Q ε h p x) : Step4 hd Q ε h p x := by
  intro hx w hw ρ r hr
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hv
  apply List.sum_eq_zero
  intro u hu
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hep, hcov⟩ := List.mem_filter.mp he
  have hnc : ¬ covered L₀ x w e := by simpa using hcov
  exact uncovered_zero hd Q ε h p x h0 ha hb hc hcent hx hw ρ ⟨r, hr, bs, hbs, hep⟩ hnc

end Main

end CritFPTAS.CA1V2J.P7K.S4
end
