import CritFPTAS.Stability
import CritFPTAS.Instances
import CritFPTAS.Counting

/-!
# The conditional counting theorem

Source: `proof/algorithm.md` §§3, 5 and `paper/parts/ratios.tex`.

This file composes the formal pieces into the mathematical (not complexity-theoretic) form of
`proof/algorithm.md`'s Proposition. Two inputs of the candidate proof appear as explicit hypotheses.

* **HYP-M** (`MomentBound`): for each directed problem there are step factors `b ≥ K⁻¹` with
  `‖A^∨/D‖_{L²(μ_t)} ≤ K` at every level. This is the adjoint half of `proof/scale.md` Theorem 3 (6),
  with a constant `K` depending only on `d`. It is **not** proved here.
* **HYP-FIT**: on every directed problem the learner returns the root value `v(∅)` of predictions
  `(a, v)` with `a(∅) = 1` that are accurate (either in residual loss or level by level). In the
  candidate proof this is the output of the convex fitting of `proof/algorithm.md` §4, which needs
  the approximation hypothesis (readout/combination/pivots) and deterministic integration. It is
  **not** proved here, and the running time of producing it is outside this file.

Under these hypotheses the estimator `zEst` built from the answers has relative error `≤ ε`.
-/

namespace CritFPTAS

open Finset

/-- HYP-M on a deletion tree: step factors bounded below by `K⁻¹` and the adjoint moment bound. -/
def MomentBound {d N : ℕ} (T : DeletionTree d N) (K : ℝ) (b : Factor d) : Prop :=
  (∀ t w ℓ, K⁻¹ ≤ b t w ℓ) ∧ ∀ t < N, T.levelNormSq (T.W b) t ≤ K ^ 2

/-- Both unknowns approximated within `s` in every level norm. -/
def LevelApprox {d N : ℕ} (T : DeletionTree d N) (b : Factor d) (a v : Fn d) (s : ℝ) : Prop :=
  ∀ t < N, T.levelNormSq (a - T.exactA b) t ≤ s ^ 2 ∧ T.levelNormSq (v - T.exactV b) t ≤ s ^ 2

/-- (A4) in loss form on an abstract tree. -/
theorem root_error_of_loss {d N : ℕ} (hd : 2 ≤ d) (T : DeletionTree d N) {K : ℝ} (hK : 1 ≤ K)
    (b : Factor d) (hM : MomentBound T K b) (a v : Fn d) (ha : a 0 (hroot d) = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hloss : T.loss b a v ≤ ρ ^ 2) :
    |v 0 (hroot d) - T.z (hroot d)| ≤ (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * ρ := by
  have hKpos : 0 < K := by linarith
  have hb : ∀ t w ℓ, 0 < b t w ℓ := fun t w ℓ => lt_of_lt_of_le (inv_pos.2 hKpos) (hM.1 t w ℓ)
  have h := T.stability hd b hb a v ha hKpos.le hM.2
  have hsq : Real.sqrt (T.loss b a v) ≤ ρ := by
    calc Real.sqrt (T.loss b a v) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt hloss
      _ = ρ := Real.sqrt_sq hρ
  have hq := qd_pos hd
  have hc : 0 ≤ (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N := by positivity
  exact h.trans (mul_le_mul_of_nonneg_left hsq hc)

/-- Level accuracy `s` gives root accuracy `C K N s`, with `C` depending only on `d` and `K`. -/
theorem root_error_of_levelApprox {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T : DeletionTree d N) (b : Factor d), MomentBound T K b →
      ∀ (a v : Fn d) (s : ℝ), 0 ≤ s → a 0 (hroot d) = 1 → LevelApprox T b a v s →
        |v 0 (hroot d) - T.z (hroot d)| ≤ C * K * N * s := by
  obtain ⟨C0, hC0, hL⟩ := DeletionTree.loss_le_dist hd hK
  have hq := qd_pos hd
  refine ⟨(qd d)⁻¹ ^ d * Real.sqrt (d + 1) * Real.sqrt (2 * C0), by positivity, ?_⟩
  intro N T b hM a v s hs ha hA
  have hloss : T.loss b a v ≤ (Real.sqrt (2 * C0 * N) * s) ^ 2 := by
    have h1 := hL N T b hM.1 a v
    have h2 : ∑ t ∈ Finset.range N,
        (T.levelNormSq (a - T.exactA b) t + T.levelNormSq (v - T.exactV b) t) ≤
        ∑ _t ∈ Finset.range N, (s ^ 2 + s ^ 2) :=
      Finset.sum_le_sum fun t ht =>
        add_le_add (hA t (Finset.mem_range.1 ht)).1 (hA t (Finset.mem_range.1 ht)).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc T.loss b a v ≤ C0 * (N * (s ^ 2 + s ^ 2)) := h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
      _ = 2 * C0 * N * s ^ 2 := by ring
  have h := root_error_of_loss hd T hK b hM a v ha (by positivity) hloss
  have hN : Real.sqrt N * Real.sqrt (2 * C0 * N) = Real.sqrt (2 * C0) * N := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N), show (N : ℝ) * (2 * C0 * N) = (2 * C0) * (N * N) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg N)]
  calc |v 0 (hroot d) - T.z (hroot d)|
      ≤ (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt N * (Real.sqrt (2 * C0 * N) * s) := h
    _ = (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * (Real.sqrt N * Real.sqrt (2 * C0 * N)) * s := by ring
    _ = (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * Real.sqrt (2 * C0) * K * N * s := by rw [hN]; ring

/-- **Conditional counting theorem (loss form).** -/
theorem conditional_counting_loss {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K)
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
    (hdeg : ∀ v, (nbl v).length ≤ d + 1) (zhat : Finset V → V → ℝ) {ρ ε : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfit : ∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
      ∃ (b : Factor d) (a v : Fn d),
        MomentBound ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd) K b ∧
        a 0 (hroot d) = 1 ∧
        ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd).loss b a v ≤ ρ ^ 2 ∧
        v 0 (hroot d) = zhat T u)
    (hsmall : lamc d * (d + 1) * Fintype.card V *
        ((qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (Fintype.card V) * ρ) ≤ ε / 2) :
    |zEst (lamc d) nbl zhat Finset.univ Finset.univ.toList / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  have hq := qd_pos hd
  have hKpos : 0 < K := by linarith
  set τ := (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (Fintype.card V) * ρ with hτdef
  have hτ : 0 ≤ τ := by positivity
  have horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ d + 1 →
      |zhat T u - vac G (lamc d) T u| ≤ τ := by
    intro T u hu hdir'
    have hdir : (T.filter (G.Adj u)).card ≤ d := by omega
    obtain ⟨b, a, v, hM, ha, hloss, hv⟩ := hfit T u hu hdir
    set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir
    have h := root_error_of_loss hd (P.toTree hd) hK b hM a v ha hρ hloss
    rw [DirectedProblem.toTree_z_root, hv] at h
    have hcard : (P.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    calc |zhat T u - vac G (lamc d) T u|
        ≤ (qd d)⁻¹ ^ d * Real.sqrt (d + 1) * K * Real.sqrt (P.S.card) * ρ := h
      _ ≤ τ := by
        rw [hτdef]
        gcongr
  have hlen : (Finset.univ.toList : List V).length = Fintype.card V := by simp
  refine relative_error_of_oracle (lamc_pos hd).le nbl hnbl (Δ := d + 1) hdeg zhat hτ hε hε1
    horacle Finset.univ Finset.univ.toList (by simp) ?_
  rw [hlen]
  push_cast
  linarith [hsmall]

/-- **Conditional counting theorem (level form).** The constant `C` depends only on `d` and `K`. -/
theorem conditional_counting {d : ℕ} (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u)
      (hnodup : ∀ v, (nbl v).Nodup) (hdeg : ∀ v, (nbl v).length ≤ d + 1)
      (zhat : Finset V → V → ℝ) {s ε : ℝ}, 0 ≤ s → 0 < ε → ε ≤ 1 →
      (∀ (T : Finset V) (u : V) (hu : u ∈ T) (hdir : (T.filter (G.Adj u)).card ≤ d),
        ∃ (b : Factor d) (a v : Fn d),
          MomentBound ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd) K b ∧
          a 0 (hroot d) = 1 ∧
          LevelApprox ((DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir).toTree hd)
            b a v s ∧
          v 0 (hroot d) = zhat T u) →
      lamc d * (d + 1) * Fintype.card V * (C * K * Fintype.card V * s) ≤ ε / 2 →
      |zEst (lamc d) nbl zhat Finset.univ Finset.univ.toList / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨C, hC, hroot'⟩ := root_error_of_levelApprox hd hK
  refine ⟨C, hC, ?_⟩
  intro V _ _ G _ nbl hnbl hnodup hdeg zhat s ε hs hε hε1 hfit hsmall
  have hKpos : 0 < K := by linarith
  set τ := C * K * Fintype.card V * s with hτdef
  have hτ : 0 ≤ τ := by positivity
  have horacle : ∀ T u, u ∈ T → (T.filter (G.Adj u)).card + 1 ≤ d + 1 →
      |zhat T u - vac G (lamc d) T u| ≤ τ := by
    intro T u hu hdir'
    have hdir : (T.filter (G.Adj u)).card ≤ d := by omega
    obtain ⟨b, a, v, hM, ha, hA, hv⟩ := hfit T u hu hdir
    set P := DirectedProblem.ofLists G nbl hnbl hnodup hdeg T u hu hdir
    have h := hroot' P.S.card (P.toTree hd) b hM a v s hs ha hA
    rw [DirectedProblem.toTree_z_root, hv] at h
    have hcard : (P.S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
    calc |zhat T u - vac G (lamc d) T u| ≤ C * K * P.S.card * s := h
      _ ≤ τ := by rw [hτdef]; gcongr
  have hlen : (Finset.univ.toList : List V).length = Fintype.card V := by simp
  refine relative_error_of_oracle (lamc_pos hd).le nbl hnbl (Δ := d + 1) hdeg zhat hτ hε hε1
    horacle Finset.univ Finset.univ.toList (by simp) ?_
  rw [hlen]
  push_cast
  linarith [hsmall]

end CritFPTAS
