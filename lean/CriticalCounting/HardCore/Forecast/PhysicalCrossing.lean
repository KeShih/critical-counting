import CriticalCounting.HardCore.Geometry.WindowScale
import CriticalCounting.HardCore.Geometry.CaptureSchedule
import CriticalCounting.HardCore.Geometry.CrossingMass
import CriticalCounting.HardCore.Forecast.SlotPath

/-!
# D.2: a common partition with physical raw restart bounds

The stopped event is chosen before the prefix and the tolerance schedule.
After an observed prefix and orders m,r, a single partition works. For
each subcell and restart pivot, a single centre works for *all* allowed
thresholds, charts, tests and horizons. Tests may record history but
must be supported on genuine crossings. No conditioning is used.

Integration notes (review). Status: sound. stopped_chart_crossings composes Geometry.stopped_windows_of_degree, capture_schedule and SmallCell.detector_le on the single bare-law event E (runProb ≤ e^{−AL}). This closes the composition that CaptureSchedule's notes record as not written. Off E, for every prefix and every m, r, with ε = L^{−(2m+2+r+δ)}, there is one partition into ≤ L^{κ+10+e+6m+3r+3δ} SmallCells. For every cell, every J ⊆ cell and every pivot x there is a centre c, chosen before a, with ≤ 2b+1 near indices and far mass ≤ ε. Every a with 0 < a and a^{-1} ≤ L^m then has 4ε < a, x ∉ T for a ≤ 1, and ChartBudget x T a L^{−r}. ChartBudget is an occupation bound: on the uncut physical slot tree from ANY live slot with pivot x and any erased set, it holds for any PortInj numbering, any enrichment Y projecting to step P, any horizon and any history-dependent test f ≤ 1 positive only at live rows u with G(u.x,S) ≥ a for some S ⊆ T. In that setting raw occupation ≤ G(x,{z : G(z,T) ≥ a}) ≤ L^{−r}, by domination through bare simple-path Green. 'Chart' here is this static raw tree, NOT the paper's chart (fixed prior + binary vacancy mask with lifted fields). No operator, K*, mask or (A4e) occurs, and (H1)/(H1b)/(H2) are untouched. The bound is raw (unnormalised) occupation and dominates the chance of a next crossing. Uniformity over restart states replaces the conditional form. Later restarted subintervals and their new centres stay inside T, so one budget at the first crossing row covers all later crossing rows of that piece. Closes: the single-restart Θ bound (Θ ≤ L^{−r}) on the physical tree with prior erasures, with the centre fixed before the threshold. Still open in D.2: the stage iteration 1+1/(1−Θ) and the positive-side two-way recursion with Θ^{2ϑ}, as a raw stopping decomposition. Also open: the pre-crossing O(a) hit bound and the post-crossing CM_δ visit bound (the raw form G(x,N_I) < a is a one-line corollary of raw_collect, not stated); (H1), (H1b), (H2) and (A1)–(A4e) for lifted charts; transfer of the bare-law event E to the erasure (forecast) word law at density e^{CL}; artificial ends. D.2 is not proved. Enrichments are restricted to Y : Type. No cost model. Contributed through the Dot handoff resumed-forecast-20261213/hc-physical-crossing.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-physical-crossing (sha256 878ad7f2...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace CriticalCounting.ForecastSwap.LiftedPulse
open HardCore.Geometry RawRowTrial
open HardCore.Walk (green)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

/-- Extra flags are allowed to depend on the entire path. They do
not change the projected chart dynamics or the uniform slot average. -/
private theorem raw_project {Y : Type} (P : PortNumbering G d)
    (child : Y → Fin d → Y) (chartView : Y → Slot P)
    (hstep : ∀ y i, chartView (child y i) = step P (chartView y) i)
    {f : Y → ℝ} {g : Slot P → ℝ} (hle : ∀ y, f y ≤ g (chartView y)) (N : ℕ) (y : Y) :
    raw child f N y ≤ raw (step P) g N (chartView y) := by
  induction N generalizing y with
  | zero => exact le_rfl
  | succ N ih =>
    rw [raw, raw]
    refine add_le_add (hle y) (AngularLoss.slotAvg_mono fun i => ?_)
    rw [← hstep]
    exact ih _

/-- Every positive test must be on a live row detecting sufficient
Green mass on a subset of T. The subset can depend on the entire
enriched state y, hence also on a preceding first-entry flag. -/
def CrossingTest {Y : Type} (P : PortNumbering G d) (chartView : Y → Slot P)
    (T : Finset V) (a : ℝ) (f : Y → ℝ) : Prop :=
  (∀ y, f y ≤ 1) ∧
  ∀ y, 0 < f y → ∃ s, (chartView y).val = some s ∧ ∃ S ⊆ T, a ≤ greenN G d s.x S

/-- Green domination for the physical d-ary fixed chart with its own
erased set. The detector sum on the right uses unrestricted paths. -/
theorem raw_detector {Y : Type} (P : PortNumbering G d) (hinj : P.PortInj)
    (child : Y → Fin d → Y) (chartView : Y → Slot P)
    (hstep : ∀ y i, chartView (child y i) = step P (chartView y) i)
    {T : Finset V} {a : ℝ} {f : Y → ℝ} (hf : CrossingTest P chartView T a f)
    (N : ℕ) (y : Y) {s : HState V d} (hs : (chartView y).val = some s) :
    raw child f N y ≤ greenN G d s.x (univ.filter (fun z => a ≤ greenN G d z T)) := by
  let F : V → ℝ := fun z => if a ≤ greenN G d z T then 1 else 0
  have hF : ∀ z, 0 ≤ F z := by intro z; unfold F; split_ifs <;> norm_num
  have hle : ∀ t, f t ≤ collect P F (chartView t) := by
    intro t
    by_cases he : 0 < f t
    · obtain ⟨u, hu, S, hS, hbig⟩ := hf.2 t he
      have huT : a ≤ greenN G d u.x T :=
        hbig.trans (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => HardCore.Walk.green_nonneg _ _)
      unfold collect
      rw [hu]
      change f t ≤ F u.x
      simpa [F, huT] using hf.1 t
    · refine (not_lt.mp he).trans ?_
      unfold collect
      cases (chartView t).val with
      | none => exact le_rfl
      | some u => exact hF u.x
  refine (raw_project P child chartView hstep hle N y).trans
    ((raw_collect P hinj F hF N (chartView y) hs).trans ?_)
  change _ ≤ ∑ z ∈ univ.filter (fun z => a ≤ greenN G d z T), green G d s.x z
  rw [sum_filter]
  refine sum_le_sum fun z _ => ?_
  unfold F
  split_ifs <;> simp

/-- A raw budget controls every physical chart at x, including those
enriched with prefix flags. Choose Y = Slot P, chartView = id to recover the
ordinary raw trial; zero out a test after stopping rather than changing
the transition law. -/
def ChartBudget (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (x : V) (T : Finset V) (a Z : ℝ) : Prop :=
  greenN G d x (univ.filter (fun z => a ≤ greenN G d z T)) ≤ Z ∧
  ∀ (P : PortNumbering G d), P.PortInj →
  ∀ (Y : Type) (child : Y → Fin d → Y) (chartView : Y → Slot P),
    (∀ y i, chartView (child y i) = step P (chartView y) i) →
    ∀ f, CrossingTest P chartView T a f → ∀ (N : ℕ) (y : Y) (s : HState V d),
      (chartView y).val = some s → s.x = x → raw child f N y ≤ Z

theorem chartBudget_of_detector {x : V} {T : Finset V} {a Z : ℝ}
    (hD : greenN G d x (univ.filter (fun z => a ≤ greenN G d z T)) ≤ Z) :
    ChartBudget G d x T a Z := by
  refine ⟨hD, ?_⟩
  intro P hinj Y child chartView hstep f hf N y s hs hx
  have hc := raw_detector P hinj child chartView hstep hf N y hs
  rw [hx] at hc
  exact hc.trans hD

/-- The chart budget at all polynomial scales on one fixed prefix.
The far union T is fixed before the threshold and chart are chosen.
Every later detector may pick its own subset of that union. -/
def CrossingPlan (G : SimpleGraph V) [DecidableRel G.Adj] (d b κ e δ : ℕ)
    (L : ℝ) (w : List V) : Prop :=
  ∀ m r : ℕ,
    let ε := (L^(2*m+2+r+δ))⁻¹
    0 < ε ∧ ∃ (K : ℕ) (u : ℕ → ℕ),
      (K:ℝ) ≤ L^(κ+10+e+6*m+3*r+3*δ) ∧
      u 0 = 0 ∧ u K = w.length ∧ (∀ k < K, u k < u (k+1)) ∧
      ∀ k < K,
        let I := Ico (u k) (u (k+1))
        SmallCell G d b w I ε ∧
        ∀ J ⊆ I, ∀ x, ∃ c,
          (J.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
          (∑ i ∈ J.filter (fun i => Far b c i), greenN G d x (nbAt G w i)) ≤ ε ∧
          let T := (J.filter (fun i => Far b c i)).biUnion (nbAt G w)
          ∀ a : ℝ, 0 < a → a⁻¹ ≤ L^m →
            4*ε < a ∧ (a ≤ 1 → x ∉ T) ∧ ChartBudget G d x T a (L^r)⁻¹

/-- One stopped exception with the original exponent A. All prefixes
and all choices of m, r and threshold are covered off this same event.
This estimates raw occupation on a chart, not normalized transport or
the number of states in an enriched test. -/
theorem stopped_chart_crossings (hd : 2 ≤ d) :
    ∃ (Cb : ℝ) (e δ : ℕ), 0 < Cb ∧
    ∀ A : ℝ, 1 ≤ A → ∃ κ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d+1) →
      ∀ L : ℝ, 2 + log (Fintype.card W + 2) ≤ L →
      ∀ q ∈ SP G, ∃ (E : List W → Prop) (dec : DecidablePred E),
        @runProb W _ _ G _ d q E dec ≤ exp (-(A*L)) ∧
        ∀ l, ¬E l → ∀ p,
          let w := (word q l).take p
          AnytimeWindows G d ⌈Cb * L⌉₊ κ e L w ∧
          CrossingPlan G d ⌈Cb * L⌉₊ κ e δ L w := by
  obtain ⟨Cb, e, hCb, hwin⟩ := stopped_windows_of_degree hd
  obtain ⟨δ, hδ⟩ := capture_schedule d hCb
  refine ⟨Cb, e, δ, hCb, ?_⟩
  intro A hA
  obtain ⟨κ, hκ⟩ := hwin A hA
  refine ⟨κ, ?_⟩
  intro W _ _ G _ hdeg L hL q hq
  have hn : 1 ≤ Fintype.card W := by
    obtain ⟨x, _, _⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_SP hq)
    exact Fintype.card_pos_iff.2 ⟨x⟩
  have hL0 : 0 < L := by
    linarith [log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card W)] :
      (1:ℝ) ≤ Fintype.card W + 2)]
  have hH : 0 ≤ captureH d := by
    unfold captureH captureM HardCore.Walk.g1Const
    positivity
  obtain ⟨hpt, hβ⟩ := (HardCore.Walk.Visits.G1_unconditional hd hdeg).2
  obtain ⟨E, dec, hE, hg⟩ := hκ W G hdeg L hL q hq
  refine ⟨E, dec, hE, ?_⟩
  intro l hl p
  let w := (word q l).take p
  let b := ⌈Cb*L⌉₊
  have hw := hg l hl p
  refine ⟨hw, ?_⟩
  intro m r
  let ε := (L^(2*m+2+r+δ))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K, u, hK, h0, hlen, hinc, hsmall⟩ := hw.2.2 ε hε
  have hsize := hK (2*m+2+r+δ) (inv_inv _).le
  rw [scheduled_exponent] at hsize
  refine ⟨hε, K, u, hsize, h0, hlen, hinc, ?_⟩
  intro k hk
  let I := Ico (u k) (u (k+1))
  have hI : SmallCell G d b w I ε := hsmall k hk
  refine ⟨hI, ?_⟩
  intro J hJ x
  have hcell := hI.of_subset hJ
  obtain ⟨c, hc, hs⟩ := hcell x
  refine ⟨c, hc, hs, ?_⟩
  let F := J.filter (fun i => Far b c i)
  let T := F.biUnion (nbAt G w)
  have hT : T ⊆ J.biUnion (nbAt G w) :=
    biUnion_subset_biUnion_of_subset_left (nbAt G w) (show F ⊆ J from filter_subset _ _)
  have hstart : greenN G d x T ≤ ε :=
    (greenN_le_indexed (J := F) (G := G) (w := w) (show T ⊆ T from Subset.refl _) x d).trans hs
  intro _ a ha hm
  obtain ⟨-, hstrict, -, -, hscale⟩ := hδ (m := m) (r := r) hn hL ha hm
  refine ⟨hstrict, ?_, chartBudget_of_detector ?_⟩
  · intro ha1
    exact no_hit_of_greenN_lt_one (hstart.trans_lt (by
      change 4*ε < a at hstrict
      linarith))
  · have hD : ∀ z ∈ univ.filter (fun z => a ≤ greenN G d z T),
        a ≤ greenN G d z T := fun _ hz => (mem_filter.1 hz).2
    exact (hcell.detector_le hdeg hH hpt hβ hε hstrict hT hstart hD).trans hscale

end CriticalCounting.ForecastSwap.LiftedPulse
