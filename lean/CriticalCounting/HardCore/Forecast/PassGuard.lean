import CriticalCounting.HardCore.Forecast.BranchMixed

/-!
# Discard small unary pass probabilities by entire coarse tags

The charge is on live histories under the original nominal seed law.
At a bad tag choose *one* failing cell and bound the original fibre by
its pass probability; thus the loss is at most ξ, not (number of cells) ξ.
The passing product of any positive retained tag is unchanged.

Integration notes (review). Status: sound; exact bookkeeping on the original nominal seed law. narrow E R rejects whole coarse tags (E ≡ False off R). narrow_positive: any positive tag of the narrowed screen lies in R, was positive for E, and keeps exactly the same passTest and passing law. ample E ξ c is ScreenedCells' hpass for every cell with good = passTest E c. discard_ample (PortInj, 1 ≤ d, Good s, ξ ≥ 0): discard(narrow E (ample E ξ)) ≤ discard E + ξ. A non-ample tag is charged through one failing cell's pass probability, and tagWeight sums to 1, so the extra probability is ξ, not (#cells)·ξ or (#tags)·ξ. The squared-error charge is 4M²·ξ per level through BranchMixed.discard_bound. This closes the 'w_c ξ for low-pass tags' discard recorded open in ScreenedCells, the low-pass entry among BranchMixed's tag-level discards, and EndpointGuard's 'Still open: the low-pass discard (hpass)'. Not closed: the endpoint-transition discard (EndpointGuard.small_kernel → kernel narrow, union over cells; hK), the low joint-event discard, nominalHigh, the single per-level E_r built from all guards with ξ = e^{-a'L}, the disc_r sum in Allocation, and Mixed. narrow generalises RejectedTags.retainTicket (same pattern); retained_ticket is the corresponding instance of narrow_positive. The declarations sit in namespace ForecastSwap.LiftedPulse although they concern Branch. Corollary not stated: retained positive tags satisfy ξ ≤ screenMass (passTest (narrow E (ample E ξ)) c) j for all j, the premise form used by nominal_screened_cell and RawWordTilt.transport. Contributed through the Dot handoff resumed-forecast-20261213/hc-pass-guard (2 public declarations, standard axioms). README needs an E row.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-pass-guard (sha256 03933db7...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset ForecastLayers ForecastLayers.Dyadic Chronology Branch Seeds Integration
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)

def narrow (R : Coarse P s t r → Prop) : Extra P s t r :=
  fun c => if R c then E c else fun _ _ => False

omit [DecidableRel G.Adj] in
theorem narrow_positive (R : Coarse P s t r → Prop) (c : Coarse P s t r)
    (hc : positive P s t r (narrow P s t r E R) c) :
    R c ∧ positive P s t r E c ∧
      passTest P s t r (narrow P s t r E R) c = passTest P s t r E c ∧
      passing P s t r (narrow P s t r E R) c = passing P s t r E c := by
  have hr : R c := by
    by_contra h
    exact false_tag P s t r (narrow P s t r E R) c
      (fun _ _ => by simp [narrow,h]) hc
  have he : narrow P s t r E R c = E c := by unfold narrow; exact if_pos hr
  have hg : passTest P s t r (narrow P s t r E R) c = passTest P s t r E c := by
    unfold passTest
    rw [he]
  refine ⟨hr,?_,hg,?_⟩
  · unfold positive at hc ⊢
    rw [hg] at hc
    exact hc
  · unfold passing
    rw [hg]

/-- Exactly the lower bound required by nominal_screened_cell. -/
def ample (ξ : ℝ) (c : Coarse P s t r) : Prop :=
  ∀ j, ξ ≤ screenMass (rawBlocks P s t r) (passTest P s t r E c) j

private def missedPass (ξ : ℝ) (c : Coarse P s t r) (x : Words P s t r) : ℝ :=
  if ¬ ample P s t r E ξ c ∧ (∀ j, passTest P s t r E c j (x j)) then 1 else 0

omit [DecidableRel G.Adj] in
private lemma pass_fibre {ξ : ℝ} (hξ : 0 ≤ ξ) (c : Coarse P s t r) :
    pexp (rawBlocks P s t r) (missedPass P s t r E ξ c) ≤ ξ := by
  have hμ : ∀ j u, 0 ≤ rawBlocks P s t r j u :=
    blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)
  have h1 : ∀ j, ∑ u, rawBlocks P s t r j u = 1 :=
    sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t) (fun i => sum_seedLaw _ _ i)
  by_cases hg : ample P s t r E ξ c
  · simpa [pexp, missedPass, hg] using hξ
  obtain ⟨j,hj⟩ := not_forall.mp hg
  let g := fun u => if passTest P s t r E c j u then (1:ℝ) else 0
  calc
    _ ≤ pexp (rawBlocks P s t r) (fun x => g (x j)) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (pmass_nonneg hμ x)
      unfold missedPass
      split
      · rename_i h; exact (if_pos (h.2 j)).ge
      · dsimp only [g]; split <;> norm_num
    _ = screenMass (rawBlocks P s t r) (passTest P s t r E c) j := by
      rw [pexp_coord h1 j g]
      simp only [g, screenMass, mul_ite, mul_one, mul_zero]
    _ ≤ _ := le_of_not_ge hj

omit [DecidableRel G.Adj] in
private lemma pass_mass {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∑ σ : P.Sd s t, P.wS s t σ * missedPass P s t r E ξ
      (tag (positions r) σ) (groups (positions r) σ)) ≤ ξ := by
  let μ := P.nomSeedLaw (rootDart s) t
  have hμ : ∀ i z, 0 ≤ μ i z := fun i z => (seedLaw_pos _ _ i z).le
  have h1 : ∀ i, ∑ z, μ i z = 1 := fun i => sum_seedLaw _ _ i
  let F := missedPass P s t r E ξ
  calc
    _ ≤ ∑ c, tagWeight (positions r) μ c * ξ := by
      rw [← sum_fiberwise univ (tag (positions r) (Ω := NomAlph P s t))]
      refine sum_le_sum fun c _ => ?_
      calc
        _ = ∑ σ ∈ univ.filter (fun σ => tag (positions r) σ = c),
            pmass μ σ * F c (groups (positions r) σ) := by
          refine sum_congr rfl fun σ hσ => ?_
          have he : tag (positions r) σ = c := (mem_filter.mp hσ).2
          exact congrArg (fun b => pmass μ σ * F b (groups (positions r) σ)) he
        _ = _ := pushforward (positions r) μ c (F c)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pass_fibre P s t r E hξ c)
          (tagWeight_nonneg (positions r) hμ c)
    _ = _ := by rw [← sum_mul, sum_tagWeight (positions r) h1, one_mul]

theorem discard_ample (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Branch.discard P s t r (narrow P s t r E (ample P s t r E ξ)) ≤
      Branch.discard P s t r E + ξ := by
  refine le_trans ?_ (add_le_add le_rfl (pass_mass P s t r E hξ))
  unfold Branch.discard
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ P.wS s t σ :=
    pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t) (fun i z => (seedLaw_pos _ _ i z).le) σ
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  let c := tag (positions r) σ
  let x := groups (positions r) σ
  have hpos : 0 ≤ missedPass P s t r E ξ c x := by unfold missedPass; split <;> norm_num
  split
  · rename_i hold
    by_cases hp : passes P s t r E σ
    · have hk : ¬ ample P s t r E ξ c := by
        intro he
        apply hold.2
        intro j
        change narrow P s t r E (ample P s t r E ξ) c j (x j)
        rw [narrow,if_pos he]
        exact hp j
      have hl : P.liveS s t (draw P s t r (rep P s t r c) x) = true := by
        simpa only [c,x,draw_rep] using hold.1
      have hu : ∀ j, passTest P s t r E c j (x j) :=
        screens_of_holds P s t r (rep P s t r c) _ x
          ((selector_with_start P s t r (rep P s t r c) (E c) hinj hd hs x).mpr ⟨hp,hl⟩)
      have hr : missedPass P s t r E ξ c x = 1 := if_pos ⟨hk,hu⟩
      exact le_add_of_nonneg_of_le (by split <;> norm_num) hr.ge
    · rw [if_pos ⟨hold.1,hp⟩]
      exact le_add_of_nonneg_right hpos
  · exact add_nonneg (by split <;> norm_num) hpos

end CriticalCounting.ForecastSwap.LiftedPulse
