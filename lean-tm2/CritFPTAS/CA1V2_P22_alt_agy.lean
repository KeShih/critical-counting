import CritFPTAS.CA1V2_P22
import CritFPTAS.CA1V2_P22_alt_kimi_Transport

/-!
# CA-1 v2, P22 (`altAgy`). `registers` reduction and row-cap transport analysis

Target field: `Each.registers` at the closed `ca1` (`CA1V2JSelected.lean:104–116, 200`,
Revision 1 applied).

This companion module (namespace `CritFPTAS.CA1V2J.P22.altAgy`) provides:
1. The exact `registers_goal` interface and clean reductions to `P22.Replay`,
   `P22.comparison`, and the split family obligations `P22.sweepComparison ∧ P22.placementComparison`,
   plus the unconditional `z`-degree-0 closure `registers_grade_zero`.
2. Complete sorry-free cap-transport theorems built on `P22.Dictionary.row_cap` covering EVERY
   branch of `D8.before` / `D8.deformation` where `CA1V2_D11.reach` suffices:
   * `.shortJ` rows (exact `D6.cap` equality whenever `R ≤ D6.shortScale L * (1 + span)`),
   * `.z4` rows (exact `D6.cap = r.rho` equivalence),
   * `.n16A j`, `.n16E j`, `.u2hi j`, `.u4E g j` rows (exact `D6.cap ≤ j` and `capHi ≤ j`
     equivalences),
   * `.u2lo`, `.u2hi`, and non-short `.static` rows (exact `D6.cap < N`, `S < N`, `N ≤ D6.cap`,
     `D6.cap ≤ k`, exact value transport for `D6.cap` and `S = (min R capHi).toNat`, and full
     `RowSplitKind.termVal` transport across `.u2`, `.u4`, and `.n16`),
   * `.static` short rows **conditional on `rhoN4 ≤ D11.reach L I.recd q.1`**.

## Verified Revision 1 Design Blockers for `registers`

Full closure of `registers_goal` at the Revision 1 definitions of `ca1` is blocked by three
design defects documented in `reports/CA1V2-design.md` and formally analyzed in scratch
(`scratch/ca1v2-P22agy2/CritFPTAS/`):

* **Bug β (`CA1V2_D11.reach`, `CA1V2_D11.lean:119–126`)**: `reach` includes
  `D6.shortScale L * (1 + span)` only on `| .shortJ =>`, omitting it for short `.phys/.aux/.mat`
  `.static` rows (`rp.short i = true`, `r.term = .static`), where `D8.before` (`CA1V2_D8.lean:370–371`)
  evaluates `A ρ` at `ρ = D6.cap`. Verified refutation: `ReachBug.short_static_cap_not_transported`
  and `ReachBug.exists_OK_short_static_cap_not_transported` (explicit `CA2.OK`-admissible `d = 2`
  instance with `L.Cm * (H + 3) ≤ D6.shortScale L * (1 + (H + 2)) ≤ H p x`, identical
  `D11.capClaims` and `D11.absent = true` through `reach`, yet `rhoN4(wordA) < rhoN4(wordB)` inside
  the short-window range). Exact Revision 2 fix: add
  `let sh := if D4.short r && r.term = .static then D6.shortScale L * (1 + span) else 0`
  (verified sufficient by `ReachBug.reachFixed_covers_short_static`).
* **Bug α (`CA1V2_D10.tickets`, `CA1V2_D10.lean:281`)**: `D8.before` for `.stop / .u4E g j` and
  `.phys/.aux/.mat / .u2hi j` uses `ℓ = D8.first`, which tests `D8.retained` across ALL shifted
  descendants `y ∈ D8.descendants x (F.T i) reach` (`y.length ≤ g` or `g + Dc`). `D10.tickets`
  emits statistical tickets only via `D10.rowTickets` → `D6.testAt`, which fixes `y = []`.
  Verified analysis in `ShiftedTicketBug.lean`: `payable_ticket_must_be_unshifted_row`,
  `no_tests_when_unshifted_quiet`, and `selected_empty_when_unshifted_quiet` (on any acyclic graph
  avoiding endpoints/missing/short slots, every payable ticket must witness unshifted `D6.testAt`;
  when unshifted tests are quiet, `D10.tests = ∅`, `D10.attempt = none`, `D11.success = false`,
  `D11.hit = false`, `D11.selected = []`, `P22.Trace.select = []`, and
  `P22.Dictionary.selectedReports = []`), `u4_case_a_at_min_gap` and `u4E_before_min_gap` (at
  minimum stretch gap `g = L.block.g + 1`, `k4case2 = .a` makes the `u4E` difference
  `draw.redraw`-independent), and `shifted_chg3_nonzero_while_unshifted_zero` +
  `exists_OK_acyclic_G5` (explicit 5-vertex degree-3 tree cut embedded in a `CA2.OK`-admissible
  acyclic `Instc 2` separating shifted vs unshifted `chg3`). Exact Revision 2 fix: add
  shifted-descendant row tickets to `D10.tickets` / `D10.pool` / `D10.stat`.
* **Bug γ (`CA1V2_D0.contour` / `CA1V2_D11.depth`, `CA1V2_D0.lean:745–755`, `CA1V2_D6.lean:334`)**:
  `D6.shortScale L` contains `8 * D0.neighbourGap hd`, where `neighbourGap` depends on
  `(SCTransport.v0_bundle ...).choose`, which is absent from `D0.margin` / `D0.contour`, blocking
  bounding `.shortJ` (and fixed short-static) contour lengths by `depth = L.charge * H p x`.
  Verified in `ContourGapBug.lean`: `shortJ_recordCode_length_lb` proves
  `D6.shortScale L * (1 + span) + 2 ≤ s.length` and `8 * D0.neighbourGap hd * (1 + span) < s.length`
  for every coded `.shortJ` record with a nonempty remote cap claim, `shortJ_dropped_if_depth_insufficient`
  shows `D11.shift` drops it (`none`) whenever `D0.contour hd ε * H p x` falls short, and
  `shortScale_le_contourFixed` verifies that adding `neighbourGap hd` to `D0.margin hd ε` makes
  `contourFixed` dominate `D6.shortScale`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.altAgy

open Finset MeasureTheory AH AH.N ReadoutAsm CA2 SC.Phi D11 P22

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-! ## 1. Exact `Each.registers` target and reductions -/

/-- Exact statement of the `registers` field of `Each` after unfolding `ca1`. -/
def registers_goal : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d), OK ((ca1 hd Q).g.plan ε h).K ε p x →
    Exchange ((ca1 hd Q).g.make ε h p x)
      (middle ((ca1 hd Q).g.make ε h p x) ((ca1 hd Q).aux ε h p x))
      (readSum ((ca1 hd Q).g.make ε h p x))

/-- Reduction of `registers_goal` to the per-trace `P22.comparison` obligation. -/
theorem registers_of_comparison
    (hc : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      ∀ w : Word d x.t, x.P.live w → ∀ ρ, P22.comparison Q (plan hd Q ε h) p x w ρ) :
    registers_goal := by
  intro d m hd Q ε h p x hx
  exact P22.exchange_of_comparison hd Q ε h p x hx (hc hd Q ε h p x hx)

/-- Reduction of `registers_goal` to the split sweep and placement family obligations. -/
theorem registers_of_families
    (hf : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
      ∀ w : Word d x.t, x.P.live w → ∀ ρ (u : Trace.Base (plan hd Q ε h) p x)
        (T : D11.Signs (plan hd Q ε h) p x),
        T ⊆ chosen (plan hd Q ε h) p x w univ →
        D11.signCost (plan hd Q ε h) p x T ≤ H p x →
        (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
          (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
        P22.sweepComparison Q (plan hd Q ε h) p x w ρ u T ∧
        P22.placementComparison Q (plan hd Q ε h) p x w ρ u T) :
    registers_goal := by
  intro d m hd Q ε h p x hx
  exact P22.exchange_of_families hd Q ε h p x hx (hf hd Q ε h p x hx)

/-- Unconditional `z`-degree-0 closure of `Each.registers` at `ca1`. -/
theorem registers_grade_zero {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x)
    (w : Word d x.t) (hw : x.P.live w) (ρ : Fin x.t → Fin m)
    (a : A3) (b : ℕ) (hk : keep (H p x) a 0 b) :
    Integrable (fun η => coefRet a 0 b (middle (make hd Q ε h p x) (aux hd Q ε h p x) w ρ η))
      (make hd Q ε h p x).kit.μ ∧
    Integrable (fun η => coefRet a 0 b (readSum (make hd Q ε h p x) w ρ η))
      (make hd Q ε h p x).kit.μ ∧
    (∫ η, coefRet a 0 b (middle (make hd Q ε h p x) (aux hd Q ε h p x) w ρ η)
        ∂(make hd Q ε h p x).kit.μ) =
      ∫ η, coefRet a 0 b (readSum (make hd Q ε h p x) w ρ η)
        ∂(make hd Q ε h p x).kit.μ :=
  P22.registers_grade_zero hd Q ε h p x hx w hw ρ a b hk

/-! ## 2. Exact row-cap transport across matching words on all valid branches of `D11.reach` -/

section CapTransport

private lemma nat_eq_of_le_iff {a b H : ℕ} (h : ∀ n ≤ H, (a ≤ n ↔ b ≤ n)) (ha : a ≤ H) :
    a = b := by
  have hba : b ≤ a := (h a ha).mp le_rfl
  have hab : a ≤ b := (h b (hba.trans ha)).mpr le_rfl
  exact le_antisymm hab hba

private lemma nat_lt_iff_of_le_iff {a b H : ℕ} (h : ∀ n ≤ H, (a ≤ n ↔ b ≤ n)) :
    a < H ↔ b < H := by
  cases H with
  | zero => simp
  | succ k =>
    simpa only [Nat.lt_succ_iff] using h k (Nat.le_succ k)

private lemma min_toNat_le_iff (R n : ℕ) (c : ℕ∞) :
    (min (R : ℕ∞) c).toNat ≤ n ↔ R ≤ n ∨ c ≤ (n : ℕ∞) := by
  have hne : min (R : ℕ∞) c ≠ ⊤ := ne_of_lt ((min_le_left _ _).trans_lt (by simp))
  have hcoe : ((min (R : ℕ∞) c).toNat : ℕ∞) = min (R : ℕ∞) c := ENat.natCast_toNat hne
  constructor
  · intro h
    have h1 : min (R : ℕ∞) c ≤ (n : ℕ∞) := by
      rw [← hcoe]
      exact_mod_cast h
    rcases min_le_iff.mp h1 with hR | hc
    · exact Or.inl (by exact_mod_cast hR)
    · exact Or.inr hc
  · rintro (hR | hc)
    · have h1 : min (R : ℕ∞) c ≤ (n : ℕ∞) := (min_le_left _ _).trans (by exact_mod_cast hR)
      rw [← hcoe] at h1
      exact_mod_cast h1
    · have h1 : min (R : ℕ∞) c ≤ (n : ℕ∞) := (min_le_right _ _).trans hc
      rw [← hcoe] at h1
      exact_mod_cast h1

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w v : Word d x.t)

/-- Transport of the capped `S = (min R capHi).toNat` threshold at every `n ≤ D11.reach`. -/
theorem row_S_le_iff (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (R n : ℕ) (hn : n ≤ D11.reach L I.recd q.1) :
    (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat ≤ n ↔
    (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j)).toNat ≤ n := by
  rw [min_toNat_le_iff, min_toNat_le_iff]
  exact or_congr Iff.rfl
    (Dictionary.row_cap L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n hn).1

/-- Whenever `Geo3.rhoN4` on `v` is within `D11.reach L I.recd q.1`, it coincides with `Geo3.rhoN4`
on the matching actual word `w`. -/
theorem row_cap_eq_of_le_reach (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (R : ℕ)
    (hbound : Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos ≤
      D11.reach L I.recd q.1) :
    Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos =
    Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j :=
  nat_eq_of_le_iff
    (fun n hn => (Dictionary.row_cap L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n hn).2)
    hbound

/-- Whenever `S = (min R capHi).toNat` on `v` is within `D11.reach L I.recd q.1`, it coincides
with `S` on the matching actual word `w`. -/
theorem row_S_eq_of_le_reach (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (R : ℕ)
    (hbound : (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat ≤
      D11.reach L I.recd q.1) :
    (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat =
    (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j)).toNat :=
  nat_eq_of_le_iff
    (fun n hn => row_S_le_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n hn)
    hbound

/-- Exact `D6.cap` (`Geo3.rhoN4`) transport for `.shortJ` rows (where `D11.reach` includes
`D6.shortScale L * (1 + span)`). -/
theorem cap_eq_shortJ (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (hterm : q.1.term = .shortJ) (R : ℕ)
    (hR : R ≤ D6.shortScale L * (1 + I.recd.base.term.span)) :
    Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos =
    Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j := by
  apply row_cap_eq_of_le_reach L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R
  have hle_R : Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos ≤ R :=
    Probe3LEVELS.rhoCap_le _ _ _
  have hreach : D6.shortScale L * (1 + I.recd.base.term.span) ≤ D11.reach L I.recd q.1 := by
    unfold D11.reach
    simp only [hterm]
    exact le_max_left _ _
  exact (hle_R.trans hR).trans hreach

/-- Exact `D6.cap = q.1.rho` transport for `.z4` rows (since `D11.reach` exceeds `q.1.rho`). -/
theorem cap_eq_z4_iff (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (hterm : q.1.term = .z4) (R : ℕ) :
    Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos = q.1.rho ↔
    Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j = q.1.rho := by
  have hreach : q.1.rho ≤ D11.reach L I.recd q.1 := by
    unfold D11.reach
    simp only [hterm]
    exact le_trans (by omega) (le_max_left _ _)
  have hle := fun n hn =>
    (Dictionary.row_cap L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n hn).2
  constructor
  · intro heq
    rw [← heq]
    exact (nat_eq_of_le_iff hle (heq.le.trans hreach)).symm
  · intro heq
    rw [← heq]
    exact (nat_eq_of_le_iff (fun n hn => (hle n hn).symm) (heq.le.trans hreach)).symm

/-- Exact `ρ ≤ k` and `S ≤ k` transport for all step-indexed correction rows
(`.n16A k`, `.n16E k`, `.u2hi k`, `.u4E g k`), where `D11.reach ≥ k + 1`. -/
theorem cap_step_iff (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (R k : ℕ)
    (hterm : q.1.term = .n16A k ∨ q.1.term = .n16E k ∨ q.1.term = .u2hi k ∨
      ∃ g, q.1.term = .u4E g k) :
    (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos ≤ (k : ℕ∞) ↔
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j ≤ (k : ℕ∞)) ∧
    (Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos ≤ k ↔
      Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j ≤ k) := by
  have hk_le : k ≤ D11.reach L I.recd q.1 := by
    unfold D11.reach
    rcases hterm with h1 | h1 | h1 | ⟨g, h1⟩ <;>
      simp only [h1, D4.testAt, Option.map_some, Option.getD_some] <;>
      exact le_trans (Nat.le_succ k) (le_max_left _ _)
  exact Dictionary.row_cap L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R k hk_le

/-- Complete `.u2lo` cap and `S = (min R capHi).toNat` transport on every non-short-window
`.phys/.aux/.mat` row (`D4.short q.1 = true`):
both activation guards (`ρ < N` and `S < N`) agree across `v` and `w`, and whenever either
guard holds the corresponding depth (`ρ` or `S`) coincides exactly on `v` and `w`. -/
theorem u2lo_cap_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (hshort : D4.short q.1 = true) (R : ℕ) :
    let N := D4.lowRange L q.1
    let ρv := Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos
    let ρw := Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j
    let Sv := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat
    let Sw := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j)).toNat
    (ρv < N ↔ ρw < N) ∧
    (Sv < N ↔ Sw < N) ∧
    (ρv < N → ρv = ρw) ∧
    (Sv < N → Sv = Sw) := by
  intro N ρv ρw Sv Sw
  have hN : N ≤ D11.reach L I.recd q.1 := by
    unfold D11.reach
    simp only [hshort, ↓reduceIte]
    exact le_max_of_le_right (le_max_left _ _)
  have hρ_le : ∀ n ≤ N, (ρv ≤ n ↔ ρw ≤ n) := fun n hn =>
    (Dictionary.row_cap L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n (hn.trans hN)).2
  have hS_le : ∀ n ≤ N, (Sv ≤ n ↔ Sw ≤ n) := fun n hn =>
    row_S_le_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R n (hn.trans hN)
  exact ⟨nat_lt_iff_of_le_iff hρ_le, nat_lt_iff_of_le_iff hS_le,
    fun hlt => nat_eq_of_le_iff hρ_le hlt.le,
    fun hlt => nat_eq_of_le_iff hS_le hlt.le⟩

/-- Complete `.u2hi k` cap transport on every `.phys/.aux/.mat` row (`D4.short q.1 = true`,
`q.1.term = .u2hi k`): both `N ≤ ρ` and `ρ ≤ k` coincide across `v` and `w`. -/
theorem u2hi_cap_transport (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (hshort : D4.short q.1 = true) (R k : ℕ) (hterm : q.1.term = .u2hi k) :
    let N := D4.lowRange L q.1
    let ρv := Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos
    let ρw := Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j
    (N ≤ ρv ↔ N ≤ ρw) ∧ (ρv ≤ k ↔ ρw ≤ k) := by
  intro N ρv ρw
  have hlo := (u2lo_cap_transport L p x w v hr hg hw hv r hrc h hc I hi q hq hj he hshort R).1
  have hstep := (cap_step_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R k
    (Or.inr (Or.inr (Or.inl hterm)))).2
  exact ⟨by rw [← not_lt, ← not_lt]; exact not_congr hlo, hstep⟩

/-- Complete `RowSplitKind.u2` term-value transport across `v` and `w` for EVERY `CTerm` on a
non-short-window `.phys/.aux/.mat` row (`D4.short q.1 = true`), given common local `A`, `ℓ`, `R`.
Together with `cap_eq_shortJ`, `u4_termVal_eq`, and `n16_termVal_eq`, this isolates Bug β
(`rp.short i = true ∧ r.term = .static`) as the exact and sole cap-transport gap in `D11.reach`. -/
theorem u2_termVal_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (hshort : D4.short q.1 = true) (A : ℕ → ℂ) (ℓ R : ℕ) :
    let N := D4.lowRange L q.1
    let ρv := Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos
    let ρw := Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j
    let Sv := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat
    let Sw := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j)).toNat
    (SC.KID.RowSplitKind.u2 A ρv Sv ℓ N R).termVal 0 q.1.term =
    (SC.KID.RowSplitKind.u2 A ρw Sw ℓ N R).termVal 0 q.1.term := by
  intro N ρv ρw Sv Sw
  obtain ⟨hρlt, hSlt, hρeq, hSeq⟩ :=
    u2lo_cap_transport L p x w v hr hg hw hv r hrc h hc I hi q hq hj he hshort R
  change ρv < N ↔ ρw < N at hρlt
  change Sv < N ↔ Sw < N at hSlt
  change ρv < N → ρv = ρw at hρeq
  change Sv < N → Sv = Sw at hSeq
  have hS_branch : (if Sv < N then A Sv else A ℓ) = (if Sw < N then A Sw else A ℓ) := by
    by_cases hS : Sv < N
    · rw [if_pos hS, if_pos (hSlt.mp hS), hSeq hS]
    · rw [if_neg hS, if_neg (mt hSlt.mpr hS)]
  cases hterm : q.1.term with
  | static =>
    simpa [SC.KID.RowSplitKind.termVal] using hS_branch
  | u2lo =>
    simp only [SC.KID.RowSplitKind.termVal]
    by_cases hρ : ρv < N
    · rw [if_pos hρ, if_pos (hρlt.mp hρ), hρeq hρ, hS_branch]
    · rw [if_neg hρ, if_neg (mt hρlt.mpr hρ)]
  | u2hi k =>
    obtain ⟨hNle, hkle⟩ :=
      u2hi_cap_transport L p x w v hr hg hw hv r hrc h hc I hi q hq hj he hshort R k hterm
    change N ≤ ρv ↔ N ≤ ρw at hNle
    change ρv ≤ k ↔ ρw ≤ k at hkle
    simp only [SC.KID.RowSplitKind.termVal, hNle, hkle]
  | z4 | shortJ | n16A _ | n16E _ | u4E _ _ =>
    simp [SC.KID.RowSplitKind.termVal]

/-- Complete `RowSplitKind.u4` term-value transport across `v` and `w` for `.static` and `.u4E g k`
rows, given common local `U`, `ℓ`, `R`. -/
theorem u4_termVal_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (U : ℕ → ℂ) (ℓ R : ℕ) :
    let ρv := Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos
    let ρw := Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j
    (match q.1.term with
      | .u4E _ k => (SC.KID.RowSplitKind.u4 U ρv ℓ R).termVal 0 (.u4E 0 k)
      | .static => (SC.KID.RowSplitKind.u4 U ρv ℓ R).termVal 0 .static
      | _ => 0) =
    (match q.1.term with
      | .u4E _ k => (SC.KID.RowSplitKind.u4 U ρw ℓ R).termVal 0 (.u4E 0 k)
      | .static => (SC.KID.RowSplitKind.u4 U ρw ℓ R).termVal 0 .static
      | _ => 0) := by
  intro ρv ρw
  cases hterm : q.1.term with
  | static => simp [SC.KID.RowSplitKind.termVal]
  | u4E g k =>
    have hkle : ρv ≤ k ↔ ρw ≤ k := (cap_step_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he
      R k (Or.inr (Or.inr (Or.inr ⟨g, hterm⟩)))).2
    simp only [SC.KID.RowSplitKind.termVal, hkle]
  | z4 | shortJ | n16A _ | n16E _ | u2lo | u2hi _ => rfl

/-- Complete `RowSplitKind.n16` term-value transport across `v` and `w` for EVERY `CTerm` on a
`.fore` row (`.static`, `.n16A k`, `.n16E k`, and all others), given common local `t`, `p₀`, `ℓ`, `R`. -/
theorem n16_termVal_eq (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) (hv : x.P.live v) (r : Record L p x)
    (hrc : r ∈ records L p x v)
    (h : Dictionary.Agrees x w v (D11.required L p x v r.parts r.neg))
    (hc : Dictionary.verdict L p x w v r ≠ 0)
    (I : Part d x.t) (hi : I ∈ r.parts) (q : D4.Inc d) (hq : q ∈ D4.rows I.recd)
    {j : ℕ} (hj : j ≤ x.t) (he : D6.vertex x v q.1.pos = D6.vertex x w j)
    (t : ℕ → ℂ) (p₀ : ℂ) (ℓ R : ℕ) :
    let ρv := Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t q.1.pos
    let ρw := Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t j
    let Sv := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x v) L.Cm q.1.pos)).toNat
    let Sw := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm j)).toNat
    (SC.KID.RowSplitKind.n16 t p₀ ℓ R Sv ρv).termVal 0 q.1.term =
    (SC.KID.RowSplitKind.n16 t p₀ ℓ R Sw ρw).termVal 0 q.1.term := by
  intro ρv ρw Sv Sw
  cases hterm : q.1.term with
  | static => simp [SC.KID.RowSplitKind.termVal]
  | n16A k =>
    have hk_le : k ≤ D11.reach L I.recd q.1 := by
      unfold D11.reach
      simp only [hterm, D4.testAt, Option.map_some, Option.getD_some]
      exact le_trans (Nat.le_succ k) (le_max_left _ _)
    have hS : Sv ≤ k ↔ Sw ≤ k := row_S_le_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R k hk_le
    simp only [SC.KID.RowSplitKind.termVal, hS]
  | n16E k =>
    have hk_le : k ≤ D11.reach L I.recd q.1 := by
      unfold D11.reach
      simp only [hterm, D4.testAt, Option.map_some, Option.getD_some]
      exact le_trans (Nat.le_succ k) (le_max_left _ _)
    have hS : Sv ≤ k ↔ Sw ≤ k := row_S_le_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R k hk_le
    have hF : ρv ≤ k ↔ ρw ≤ k := (cap_step_iff L p x w v hr hg hw hv r hrc h hc I hi q hq hj he R k
      (Or.inr (Or.inl hterm))).2
    have hlt : k < Sv ↔ k < Sw := by rw [← not_le, ← not_le]; exact not_congr hS
    simp only [SC.KID.RowSplitKind.termVal, hF, hlt]
  | z4 | shortJ | u2lo | u2hi _ | u4E _ _ =>
    simp [SC.KID.RowSplitKind.termVal]

end CapTransport

end CritFPTAS.CA1V2J.P22.altAgy
end
