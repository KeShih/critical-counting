import CritFPTAS.WalksLostD
import CritFPTAS.WalksUpperC

/-!
# Lower and upper flux bounds and their combination (green.tex §`sec:greenrows`)

* `lowerflow` (green.tex Lemma `lem:lowerflow`, walks.md (T7)) — proved from Lemma
  `lem:goodrows` (`goodrows_bad`, `goodrows_row` in `WalksLostD.lean`): the iterate, band
  restriction, Jensen/Cauchy–Schwarz with (T3), (T4), the choice of `K₀, α, D₀`
  (`WalksLower*.lean`) and eq. `lostflow` (two-point bound, Markov, symmetrization;
  `WalksLost*.lean`) are formal.
* `upperflow` (green.tex Lemma `lem:upperflow`, walks.md (T8)) — proved from `upperflow_core`
  (`WalksUpperC.lean`): the true-continuation bound `eq:truecontinuation` (`WalksUpperB.lean`),
  the near-end bound `eq:nearend` (`WalksUpperA.lean`) and the decreasing-index count
  (`WalksUpperC.lean`).
* `bound_of_flux` and `max_visit_bound` (the final combination) — **proved**.
-/

namespace CritFPTAS
namespace Walks

open Finset

universe u

/-- **Lemma `lem:lowerflow`** (walks.md (T7)): for suitable `K₀`, then `D₀`, and every graph of
maximum degree `≤ d+1`, slot labelling and start `a` maximizing `B = Σ_v h_a(v)²`,
`c_d B - C ≤ Φ`. -/
theorem lowerflow (d : ℕ) (hd : 2 ≤ d) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (a : V),
        (∀ a', ∑ v, visit G d a' v ^ 2 ≤ ∑ v, visit G d a v ^ 2) →
        c * ∑ v, visit G d a v ^ 2 - C ≤ Phi σ a K₀ D₀ :=
  lowerflow_of_lostflow.{u} d hd (lostflow_of_goodrows.{u} d hd)

/-- **Lemma `lem:upperflow`** (walks.md (T8)): for fixed `K₀ ≥ 1`, `D₀ ≥ 1`,
`Φ ≤ C √B log(B+2)` with `B = Σ_v h_a(v)²`, for every start. -/
theorem upperflow (d : ℕ) (hd : 2 ≤ d) (K₀ : ℝ) (hK : 1 ≤ K₀) (D₀ : ℕ) (hD : 1 ≤ D₀) :
    ∃ C : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (a : V),
      Phi σ a K₀ D₀ ≤
        C * Real.sqrt (∑ v, visit G d a v ^ 2) * Real.log (∑ v, visit G d a v ^ 2 + 2) := by
  refine ⟨2 * (((d : ℝ) + 1) * ((1 + 1 / (d : ℝ)) * K₀)) * (88 + 80 * Real.exp 1),
    fun V _ _ G _ hdeg σ a => ?_⟩
  exact upperflow_core hd hdeg σ a (by linarith) hD

/-- The final combination: `c B - C₁ ≤ C₂ √B log(B+2)` forces `B` to be bounded. -/
lemma bound_of_flux {c C₁ C₂ B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (h : c * B - C₁ ≤ C₂ * Real.sqrt B * Real.log (B + 2)) :
    B ≤ ((4 * |C₂| + 2 * c + |C₁|) / c + 1) ^ 4 := by
  set y := B + 2 with hy
  have hy1 : 1 ≤ y := by linarith
  set s := Real.sqrt (Real.sqrt y) with hs
  have hs2 : s ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy2 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hs4 : s ^ 4 = y := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2, hy2]
  have hs1 : 1 ≤ s := by
    rw [hs, Real.one_le_sqrt, Real.one_le_sqrt]; exact hy1
  have hlog : Real.log y ≤ 4 * s := by
    have h1 : Real.log y = 4 * Real.log s := by
      rw [← hs4, Real.log_pow]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    rw [h1]; linarith
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hsB : Real.sqrt B ≤ s ^ 2 := by rw [hs2]; exact Real.sqrt_le_sqrt (by linarith)
  have hR : C₂ * Real.sqrt B * Real.log y ≤ 4 * |C₂| * s ^ 3 := by
    calc C₂ * Real.sqrt B * Real.log y ≤ |C₂| * Real.sqrt B * Real.log y := by
          gcongr; exact le_abs_self _
      _ ≤ |C₂| * s ^ 2 * (4 * s) := by
          gcongr
      _ = 4 * |C₂| * s ^ 3 := by ring
  have hmain : c * s ^ 4 ≤ (4 * |C₂| + 2 * c + |C₁|) * s ^ 3 := by
    have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
    have : c * (s ^ 4 - 2) - C₁ ≤ 4 * |C₂| * s ^ 3 := by rw [hs4]; linarith
    nlinarith [le_abs_self C₁, abs_nonneg C₁, abs_nonneg C₂]
  have hsm : s ≤ (4 * |C₂| + 2 * c + |C₁|) / c := by
    rw [le_div_iff₀ hc]
    have hs3 : 0 < s ^ 3 := by positivity
    nlinarith
  calc B ≤ y := by linarith
    _ = s ^ 4 := hs4.symm
    _ ≤ ((4 * |C₂| + 2 * c + |C₁|) / c + 1) ^ 4 := by
        apply pow_le_pow_left₀ (by linarith); linarith

/-- `max_a Σ_v h_a(v)² ≤ C_d`, from `lowerflow` and `upperflow`. -/
theorem max_visit_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ M : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∑ v, visit G d a v ^ 2 ≤ M := by
  obtain ⟨K₀, hK, D₀, hD, c, hc, C₁, hlow⟩ := lowerflow.{u} d hd
  obtain ⟨C₂, hup⟩ := upperflow.{u} d hd K₀ hK D₀ hD
  refine ⟨((4 * |C₂| + 2 * c + |C₁|) / c + 1) ^ 4, fun V _ _ G _ hdeg a => ?_⟩
  obtain ⟨σ⟩ := exists_slotLabel G d hdeg
  obtain ⟨a', -, ha'⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun x => ∑ v, visit G d x v ^ 2) ⟨a, Finset.mem_univ a⟩
  have hmax : ∀ x, ∑ v, visit G d x v ^ 2 ≤ ∑ v, visit G d a' v ^ 2 :=
    fun x => ha' x (Finset.mem_univ x)
  have hB0 : 0 ≤ ∑ v, visit G d a' v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have h1 := hlow V G hdeg σ a' hmax
  have h2 := hup V G hdeg σ a'
  exact (hmax a).trans (bound_of_flux hc hB0 (h1.trans h2))

end Walks
end CritFPTAS
