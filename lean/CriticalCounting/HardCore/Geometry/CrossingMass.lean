import CriticalCounting.HardCore.Geometry.G5Capture
import CriticalCounting.HardCore.Geometry.G2Det

/-!
# All-length raw crossing mass in D.2

The endpoint detector is a **vertex set**, not a stopped event.
The bound holds even for a family containing both a prefix and a
strict continuation, counted separately. The family may depend on the
incoming history; distinct labels must still encode distinct paths.

Integration notes (review). Scope: the one-step D.2 next-crossing estimate in occupation form, for the bare ambient Green kernel. For d ≥ 2, maximum degree ≤ d+1, a > 4ε > 0 and a (G5) cell `SmallCell G d b w I ε`, `SmallCell.detector_le` bounds G(x,D) ≤ Θ = 2(R+1)βε/a, where D = {z : G(z,T) ≥ a} is a vertex detector and T is any subset of the cell's neighbourhood union with G(x,T) ≤ ε. It takes no centre and no event, so a consumer can use it for any fixed centre. `raw_restart` and `live_restart` restate the bound as a total over arbitrary injectively indexed ambient simple paths from x (costs ≤ d^{-(len−1)}), or over arbitrary finsets of live bare extensions of x::p (runW weights). Every visit to D is counted, not just the first hit, so these are stronger than `SmallCell.restart`, which bounds the stopped-law probability of an event. The Θ expression is literally that of `SmallCell.restart` and `capture_schedule`, with R = captureRadius d b (captureH d) a and β = 2(captureM d)²(d+2)log(2n). The existential centre c comes from the same `hw x`, together with the conjuncts |near| ≤ 2b+1 and far mass ≤ ε. Separate calls to `restart`, `raw_restart` and `live_restart` produce separate opaque witnesses. A consumer that needs one centre for several of these bounds should take c from `hw x` once and apply `detector_le` with T = the far union of c. `of_subset` is the trivial restriction to subintervals, with the same centre. Duplication: `detector_le` repeats the core of `crossing_le` (capture, then `G3_conv`). `crossing_le` follows from `detector_le` and `ScoreExpectation.runSum_le_green`. The index type in `raw_restart` is restricted to the universe of V. Combined with `ForecastSwap.LiftedPulse.raw_collect` (SlotPath) at f = 1_D, it gives the raw physical-slot-tree crossing bound: the raw occupation of D from any live slot state st is at most G(st.x,D) ≤ Θ. That is the paper's 'sum over raw continuations by (G3)' with prior erasures. This composite is not stated. Still open for D.2: the stage iteration 1 + 1/(1−Θ) (a raw strong-Markov split at successive crossing rows); the pre-crossing O(a) hit bound (it should follow from raw_collect with f = 1 on the masked set and G(x,N_I) < a, but this is not stated); charts, K* sharing, masks, (H1), (H1b), (A4e) and the ϑ-power ratio weighting of the two-way recursion; and the exceptional event of the (G5) partition. There is no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-crossing-mass (sha256 086a6d0b...); rechecked here.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace CriticalCounting.HardCore.Geometry
open CriticalCounting.HardCore.Walk

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d b : ℕ} {w : List V} {I J : Finset ℕ}
  {H ε a : ℝ}

/-- After a split, every subinterval is a cell with the same parameters.
The argument does not require the retained positions to be consecutive. -/
theorem SmallCell.of_subset (hw : SmallCell G d b w I ε) (hJ : J ⊆ I) :
    SmallCell G d b w J ε := by
  intro y
  obtain ⟨c, hc, hs⟩ := hw y
  refine ⟨c, (card_le_card (filter_subset_filter _ hJ)).trans hc, ?_⟩
  refine le_trans ?_ hs
  refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hJ) ?_
  exact fun _ _ _ => sum_nonneg fun _ _ => green_nonneg _ _

/-- All-time Green mass of any vertex detector D for a crossing on
a target T inside one (G5) cell. The start x has small mass on T. -/
theorem SmallCell.detector_le (hw : SmallCell G d b w I ε)
    (hdeg : ∀ v, G.degree v ≤ d+1) (hH : 0 ≤ H)
    (hpt : ∀ j x z, greenJ G d j x z ≤ H / ((j:ℝ)+1)^2)
    {β : ℝ} (hβ : ∀ u, ∑ v, green G d u v ^ 2 ≤ β)
    (hε : 0 < ε) (ha : 4*ε < a) {x : V} {T D : Finset V}
    (hT : T ⊆ I.biUnion (nbAt G w)) (hs : greenN G d x T ≤ ε)
    (hD : ∀ z ∈ D, a ≤ greenN G d z T) :
    greenN G d x D ≤ 2 * ((captureRadius d b H a:ℝ)+1) * β * ε / a := by
  let R := captureRadius d b H a
  have hβ0 : 0 ≤ β := (sum_nonneg fun _ _ => sq_nonneg _).trans (hβ x)
  have hcut : (a/2) * greenN G d x D ≤ ((R:ℝ)+1) * β * ε := by
    rw [greenN, mul_sum]
    calc
      _ ≤ ∑ z ∈ D, green G d x z * ∑ u ∈ T, greenLe G d R z u := by
        refine sum_le_sum fun z hz => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (hw.capture hdeg hH hpt hε ha hT (hD z hz)) (green_nonneg _ _)
      _ ≤ ∑ z, green G d x z * ∑ u ∈ T, greenLe G d R z u :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          mul_nonneg (green_nonneg _ _) (sum_nonneg fun _ _ => greenS_nonneg _ _ _)
      _ ≤ ((R:ℝ)+1) * β * greenN G d x T := by
        unfold greenN
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun u _ => G3_conv hβ R x u
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  apply (le_div_iff₀ (by linarith : 0 < a)).2
  change _ ≤ 2 * ((R:ℝ)+1) * β * ε
  linarith only [hcut]

/-- One centre pays for every finite injectively indexed family of raw
crossing paths. The path from x to z is stored head first, i.e. with z
at its head. The tested target may vary across paths but must be a subset
of the far union at this *same* centre. Take p = id and f = wt d for an
ordinary finset of simple paths. No conditional probability is used. -/
theorem SmallCell.raw_restart (hw : SmallCell G d b w I ε)
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hε : 0 < ε) (ha : 4*ε < a) (x : V) :
    ∃ c, (I.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
      (∑ i ∈ I.filter (fun i => Far b c i), greenN G d x (nbAt G w i)) ≤ ε ∧
      ∀ (ι : Type u) (s : Finset ι) (p : ι → List V) (f : ι → ℝ),
        Set.InjOn p s → (∀ i ∈ s, f i ≤ wt d (p i)) →
        (∀ i ∈ s, p i ∈ SP G ∧ (p i).getLast? = some x ∧
          ∃ z, (p i).head? = some z ∧
            ∃ S ⊆ (I.filter (fun j => Far b c j)).biUnion (nbAt G w), a ≤ greenN G d z S) →
        ∑ i ∈ s, f i ≤
          2 * ((captureRadius d b (captureH d) a:ℝ)+1) *
            (2 * (captureM d)^2 * ((d:ℝ)+2) * log (2*Fintype.card V)) * ε / a := by
  obtain ⟨c, hc, hs⟩ := hw x
  refine ⟨c, hc, hs, ?_⟩
  intro ι s p f hinj hf he
  let F := I.filter (fun j => Far b c j)
  let T := F.biUnion (nbAt G w)
  let D := univ.filter (fun z => a ≤ greenN G d z T)
  have hT : T ⊆ I.biUnion (nbAt G w) :=
    biUnion_subset_biUnion_of_subset_left (nbAt G w) (show F ⊆ I from filter_subset _ _)
  have hstart : greenN G d x T ≤ ε :=
    (greenN_le_indexed (J := F) (G := G) (w := w) (show T ⊆ T from Subset.refl _) x d).trans hs
  have hD : ∀ z ∈ D, a ≤ greenN G d z T := fun _ hz => (mem_filter.1 hz).2
  have hH : 0 ≤ captureH d := by unfold captureH captureM g1Const; positivity
  obtain ⟨hpt, hβ⟩ := (Visits.G1_unconditional hd hdeg).2
  refine le_trans ?_ (hw.detector_le hdeg hH hpt hβ hε ha hT hstart hD)
  rw [greenN_eq_sum_SP, ← sum_filter]
  refine sum_le_sum_of_injOn' p hinj ?_ hf (fun l _ => wt_nonneg d l)
  intro i hi
  obtain ⟨hsp, hx, z, hz, S, hS, haS⟩ := he i hi
  have hzD : z ∈ D := by
    refine mem_filter.2 ⟨mem_univ _, haS.trans ?_⟩
    exact sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => green_nonneg _ _
  exact mem_filter.2 ⟨hsp, hx, by simpa [HeadIn, hz] using hzD⟩

/-- For a fixed simple prior, all live extensions ending at any such
detector have the same bound in runW mass. A family may select any
subset of the extensions, at any lengths, including overlapping prefixes.
A loose initial slot is covered by p = []. -/
theorem SmallCell.live_restart (hw : SmallCell G d b w I ε)
    (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hε : 0 < ε) (ha : 4*ε < a) (x : V) :
    ∃ c, (I.filter (fun i => ¬Far b c i)).card ≤ 2*b+1 ∧
      (∑ i ∈ I.filter (fun i => Far b c i), greenN G d x (nbAt G w i)) ≤ ε ∧
      ∀ (p : List V), x :: p ∈ SP G → ∀ (s : Finset (List V)),
        (∀ l ∈ s, (∃ t, l ∈ ext G t (x :: p)) ∧
          ∃ z, l.head? = some z ∧
            ∃ S ⊆ (I.filter (fun j => Far b c j)).biUnion (nbAt G w), a ≤ greenN G d z S) →
        ∑ l ∈ s, runW d (x :: p) l ≤
          2 * ((captureRadius d b (captureH d) a:ℝ)+1) *
            (2 * (captureM d)^2 * ((d:ℝ)+2) * log (2*Fintype.card V)) * ε / a := by
  obtain ⟨c, hc, hs, hr⟩ := hw.raw_restart hd hdeg hε ha x
  refine ⟨c, hc, hs, ?_⟩
  intro p hq s h
  refine hr (List V) s (fun l => (word (x :: p) l).reverse) (runW d (x :: p)) ?_ ?_ ?_
  · intro l hl k hk he
    obtain ⟨_, ht⟩ := (h l hl).1
    obtain ⟨_, ht'⟩ := (h k hk).1
    exact (ScoreStopped.stem_of_ext hq ht).2.symm.trans
      ((congrArg (fun v : List V => v ++ p) he).trans (ScoreStopped.stem_of_ext hq ht').2)
  · intro l hl
    obtain ⟨t, ht⟩ := (h l hl).1
    have hlen := (mem_spaths_iff_SP.1 (ScoreStopped.stem_of_ext hq ht).1).2.1
    rw [wt, hlen, Nat.add_sub_cancel]
    exact ScoreExpectation.runW_le (by omega : 1 ≤ d) ht
  · intro l hl
    obtain ⟨⟨_, ht⟩, z, hz, hS⟩ := h l hl
    obtain ⟨hsp, -, hx⟩ := mem_spaths_iff_SP.1 (ScoreStopped.stem_of_ext hq ht).1
    have he : (word (x :: p) l).reverse.head? = l.head? := by cases l <;> simp [word]
    exact ⟨hsp, hx, z, he.trans hz, hS⟩

end CriticalCounting.HardCore.Geometry
