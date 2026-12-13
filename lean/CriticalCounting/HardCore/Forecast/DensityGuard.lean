import CriticalCounting.HardCore.Forecast.PassGuard
import CriticalCounting.HardCore.Seeds.EndpointGuard

/-!
# Admitting all endpoint and local pass denominators

At positive retained tags the original independent passing law is
unchanged and both factors in nominal_screened_cell are at least ξ.
The total nominal loss increases by at most
  ξ + cells * (|V| * (d+1) + 1) * ξ.
There is no term depending on the cardinality of the tag space.

Integration notes (review). Status: sound; exact bookkeeping on the original nominal seed law, no cost model. kernel_grid: the cell endpoint kernel depends only on the coarse tag (endpoints on the grid). discard_kernel: rejecting whole tags with some cellKernel < xi adds at most cells(r) * |NState| * xi of original live mass, through EndpointGuard.small_kernel and a union over cells. enforceDensity E xi = narrow(narrow E (ample E xi)) strongKernel. density_factors: at every positive tag it keeps E's passTest and passing product law exactly and gives, for all cells and one xi, both floors hK (strongKernel) and hpass (ample). These are the premises of ScreenedCells.nominal_screened_cell, RawWordTilt.transport and PositiveSlots.logCost_words. density_cell is the per-cell xi^2 comparison. discard_density: discard(enforceDensity) <= discard E + xi + cells * |NState| * xi. For t < |s.S|, discard_density_card makes the coefficient 1 + 2|V|(|V|(d+1)+1). Closes: EndpointGuard's unwritten instantiation and union over cells (endpoint-transition discard, hK); PassGuard's unstated corollary (xi <= screenMass at retained positive tags); ScreenedCells' 'discard costs that justify hK/hpass' for the state-count-times-threshold and w_c xi low-pass items; RawWordTilt open item (4). Each holds up to the substitution into Allocation's disc_r with BranchMixed's 4M^2 factor and the choice xi = e^{-a'L}. Not closed: joint multi-cell density (single-cell marginal only; a joint density would cost xi^{-2m}); the low joint-event discard (w_c P_c xi); nominalHigh/score caps and the full per-level E_r; the Allocation sum; Mixed. Like PassGuard, the declarations sit in namespace ForecastSwap.LiftedPulse although they concern Dyadic/Branch.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-density-guard (sha256 288f9903...; a no-op change removed); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

open Finset ForecastLayers ForecastLayers.Dyadic Chronology Branch Seeds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t)) (E : Extra P s t r)

def strongKernel (ξ : ℝ) (c : Coarse P s t r) : Prop :=
  ∀ j, ξ ≤ cellKernel P s t r (rep P s t r c) j

omit [DecidableRel G.Adj] in
theorem kernel_grid (σ : P.Sd s t) (j : Fin (cells r)) :
    cellKernel P s t r (rep P s t r (tag (positions r) σ)) j = cellKernel P s t r σ j := by
  have ht : tag (positions r) (rep P s t r (tag (positions r) σ)) =
      tag (positions r) σ := assemble_tag _ _ _
  have hL := decode_grid r ht (origin_dvd r j)
    (Nat.le_trans (Nat.le_add_right _ _) (origin_le r j))
  have hR := decode_grid r ht (dvd_add (origin_dvd r j) (dvd_refl _)) (origin_le r j)
  dsimp only [cellKernel,PortNumbering.nomDecode]
  rw [hL,hR]

private def failure (ξ : ℝ) (σ : P.Sd s t) (j : Fin (cells r)) : ℝ :=
  if cellKernel P s t r σ j < ξ then 1 else 0

private lemma failure_mass (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∑ σ : P.Sd s t, P.wS s t σ * ∑ j, failure P s t r ξ σ j) ≤
      (cells r : ℝ) * (Fintype.card (NState V d) * ξ) := by
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin (cells r), ((Fintype.card (NState V d):ℝ) * ξ) := by
      refine sum_le_sum fun j _ => ?_
      exact EndpointGuard.small_kernel (P.padQ_nonneg t) (P.sum_padQ hd t)
        (rootDart s) (PortNumbering.padExp t) (origin_le r j) hξ
    _ = _ := by simp

theorem discard_kernel (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Branch.discard P s t r (narrow P s t r E (strongKernel P s t r ξ)) ≤
      Branch.discard P s t r E + (cells r : ℝ) * (Fintype.card (NState V d) * ξ) := by
  refine le_trans ?_ (add_le_add le_rfl (failure_mass P s t r hd hξ))
  unfold Branch.discard
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  have hw : 0 ≤ P.wS s t σ :=
    pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t) (fun i z => (seedLaw_pos _ _ i z).le) σ
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  have hf (j : Fin (cells r)) : 0 ≤ failure P s t r ξ σ j :=
    by unfold failure; split <;> norm_num
  have hn := sum_nonneg (s := univ) fun j _ => hf j
  split
  · rename_i hold
    by_cases hp : passes P s t r E σ
    · have hk : ¬ strongKernel P s t r ξ (tag (positions r) σ) := by
        intro he
        apply hold.2
        intro j
        rw [narrow, if_pos he]
        exact hp j
      obtain ⟨j,hj⟩ := not_forall.mp hk
      rw [kernel_grid] at hj
      refine le_add_of_nonneg_of_le (by split <;> norm_num) ?_
      have hj' : failure P s t r ξ σ j = 1 := if_pos (lt_of_not_ge hj)
      exact hj'.ge.trans
        (single_le_sum (f := failure P s t r ξ σ) (fun i _ => hf i) (mem_univ j))
    · rw [if_pos ⟨hold.1,hp⟩]
      exact le_add_of_nonneg_right hn
  · exact add_nonneg (by split <;> norm_num) hn

def enforceDensity (ξ : ℝ) : Extra P s t r :=
  narrow P s t r (narrow P s t r E (ample P s t r E ξ)) (strongKernel P s t r ξ)

omit [DecidableRel G.Adj] in
theorem density_factors {ξ : ℝ} (c : Coarse P s t r)
    (hc : positive P s t r (enforceDensity P s t r E ξ) c) :
    positive P s t r E c ∧
    passing P s t r (enforceDensity P s t r E ξ) c = passing P s t r E c ∧
    strongKernel P s t r ξ c ∧ ample P s t r (enforceDensity P s t r E ξ) ξ c := by
  obtain ⟨hk,hc',hg,hπ⟩ :=
    narrow_positive P s t r (narrow P s t r E (ample P s t r E ξ)) (strongKernel P s t r ξ) c hc
  obtain ⟨ha,hc'',hg',hπ'⟩ := narrow_positive P s t r E (ample P s t r E ξ) c hc'
  refine ⟨hc'',hπ.trans hπ',hk,?_⟩
  unfold ample enforceDensity
  rw [hg,hg']
  exact ha

/-- The two marginal floors in the exact screened-cell comparison
are consequences of one positive retained tag. -/
theorem density_cell (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (c : Coarse P s t r) (hc : positive P s t r (enforceDensity P s t r E ξ) c)
    (j : Fin (cells r)) (p : ℕ → NState V d) :
    ξ^2 * (∑ z, passing P s t r (enforceDensity P s t r E ξ) c j z *
        cellTest r (rep P s t r c) p j z) ≤
      pathW (P.padQ t) (origin r j) (2 ^ (r.val + 1)) p := by
  obtain ⟨_,_,hk,hp⟩ := density_factors P s t r E c hc
  exact nominal_screened_cell P s t r (passTest P s t r (enforceDensity P s t r E ξ) c)
    hd (rep P s t r c) j p hξ (hk j) (hp j)

theorem discard_density (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Branch.discard P s t r (enforceDensity P s t r E ξ) ≤
      Branch.discard P s t r E + ξ + (cells r : ℝ) * (Fintype.card (NState V d) * ξ) :=
  (discard_kernel P s t r _ hd hξ).trans
    (add_le_add (discard_ample P s t r E hinj hd hs hξ) le_rfl)

/-- The coefficient is polynomial without reference to a seed's
minimum mass. When t < |S| the number of cells is at most 2|V|. -/
theorem discard_density_card (hinj : P.PortInj) (hd : 1 ≤ d) (hs : P.Good s)
    (ht : t < s.S.card) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Branch.discard P s t r (enforceDensity P s t r E ξ) ≤
      Branch.discard P s t r E + ξ + (2 * (Fintype.card V:ℝ)) *
        (((Fintype.card V:ℝ) * (d+1) + 1) * ξ) := by
  have hn := s.S.card_le_univ
  have hcells : cells r ≤ 2 * Fintype.card V := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le (PortNumbering.padExp t) (r.val+1))).trans ?_
    exact (PortNumbering.two_pow_padExp_le t).trans (by omega)
  have hcard : Fintype.card (NState V d) = Fintype.card V * (d+1) + 1 :=
    by simp [NState]
  refine (discard_density P s t r E hinj hd hs hξ).trans (add_le_add le_rfl ?_)
  rw [hcard]
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcells) (by positivity)

end CriticalCounting.ForecastSwap.LiftedPulse
