import CriticalCounting.HardCore.Walk.Darts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The Ihara–Hashimoto block algebra of the nonbacktracking kernel (Appendix C.1, "Heat")

Paper, Appendix C.1:

> Furthermore `‖P^j − P^{j−2}‖_{2→2} ≤ C/j`. Indeed the tail and head lifts of each adjacency
> eigenvector span an invariant block, mutually orthogonal across eigenvectors; on the
> complementary zero incoming/outgoing sums `P` is minus reversal divided by `d`. The two roots
> in a block solve `u² − λu/d + 1/d = 0`. Near `λ = ±Δ` the roots separate and the slow real
> root satisfies `|u|^{j−2}(1 − u²) ≤ C/j`; the one-dimensional endpoint blocks act as `±1`.
> Elsewhere both moduli are uniformly below one; the triangular block power contributes at most
> `C j ρ^{j−1}`. Contractivity and the explicit two-root projectors bound the block constants.

This file proves the exact algebra of that decomposition (the analytic block-norm estimate and
the assembly into `‖P^j − P^{j−2}‖ ≤ C/j` are stated as the Prop `HeatBound` in
`Walk/Heat.lean`):

* `nbK_mulVec`: for every graph, `(P g)(e) = d^{−1} (Σ_{f.fst = e.snd} g(f) − g(ē))`, i.e.
  `P = d^{−1}(H Sᵀ − R)` with tail/head lifts `S, H` and reversal `R`;
* `nbK_mulVec_tailLift`: `P (Sφ) = Hφ` on a `(d+1)`-regular graph;
* `nbK_mulVec_headLift`: `P (Hφ) = (λ/d) Hφ − (1/d) Sφ` for an adjacency eigenvector `φ`
  (so the block matrix is `[[0, −1/d], [1, λ/d]]`, characteristic polynomial
  `u² − λu/d + 1/d`, `block_charpoly`);
* `nbK_mulVec_of_outSum_zero`: on functions with zero outgoing sums `P = −R/d`;
* `inner_tailLift_tailLift`, `inner_tailLift_headLift`, `inner_outSum_zero_tailLift`,
  `inner_inSum_zero_headLift`: the Gram relations behind "mutually orthogonal across
  eigenvectors" and the orthogonality of the complement;
* `abs_le_one_of_root`: for `|λ| ≤ d + 1` every real root has `|u| ≤ 1`;
  `normSq_root_of_not_real`: a nonreal root has `|u|² = 1/d`;
* `pow_mul_one_sub_sq_le`: the slow-root estimate `|u|^j (1 − u²) ≤ 2/(j + 1)` for `|u| ≤ 1`.

No deviation from the paper in what is proved; the norm assembly is not proved here.

Update (wave-4 integration, 2026-12-13): `HeatBound` is proved for every `(d+1)`-regular graph with `d ≥ 2` in `Walk/HeatProof/Main.lean` (`heatBound_regular`, constant `≤ 242`; `heatBound_regular_242`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- The tail lift `(Sφ)(e) = φ(e.fst)`. -/
def tailLift (φ : V → ℝ) : G.Dart → ℝ := fun e => φ e.fst

/-- The head lift `(Hφ)(e) = φ(e.snd)`. -/
def headLift (φ : V → ℝ) : G.Dart → ℝ := fun e => φ e.snd

/-- Sums over the darts leaving `v` are sums over the neighbours of `v`. -/
lemma sum_dart_fst (v : V) (F : V → ℝ) :
    ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), F f.snd = ∑ w ∈ G.neighborFinset v, F w := by
  refine sum_bij (fun f _ => f.snd) ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_filter] at hf
    rw [G.mem_neighborFinset, ← hf.2]
    exact f.adj
  · intro f hf f' hf' h
    rw [mem_filter] at hf hf'
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (hf.2.trans hf'.2.symm) h)
  · intro w hw
    exact ⟨⟨(v, w), (G.mem_neighborFinset _ _).1 hw⟩, by simp, rfl⟩
  · intro _ _; rfl

/-- **`P = d^{−1}(H Sᵀ − R)`:** `(P g)(e) = d^{−1}(Σ_{f.fst = e.snd} g f − g ē)`, any graph. -/
theorem nbK_mulVec (g : G.Dart → ℝ) (e : G.Dart) :
    (nbK G d).mulVec g e =
      (d : ℝ)⁻¹ * (∑ f ∈ univ.filter (fun f : G.Dart => f.fst = e.snd), g f - g e.symm) := by
  have hmem : e.symm ∈ univ.filter (fun f : G.Dart => f.fst = e.snd) := by
    rw [mem_filter]; exact ⟨mem_univ _, by simp [SimpleGraph.Dart.symm]⟩
  rw [← sum_erase_add _ _ hmem, add_sub_cancel_right, mul_sum]
  simp only [Matrix.mulVec, dotProduct, nbK, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1.symm⟩
    rintro rfl
    exact h2 (by simp [SimpleGraph.Dart.symm])
  · rintro ⟨h1, h2⟩
    refine ⟨h2.symm, ?_⟩
    intro h3
    exact h1 (SimpleGraph.Dart.ext _ _ (Prod.ext (by simp [SimpleGraph.Dart.symm, h2])
      (by simp [SimpleGraph.Dart.symm, h3])))

/-- On a `(d + 1)`-regular graph, `P (Sφ) = Hφ`. -/
theorem nbK_mulVec_tailLift (hd : 1 ≤ d) (hreg : ∀ v, G.degree v = d + 1) (φ : V → ℝ) :
    (nbK G d).mulVec (tailLift φ) = headLift φ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  funext e
  rw [nbK_mulVec]
  simp only [tailLift, headLift]
  have : ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = e.snd), φ f.fst =
      ∑ _f ∈ univ.filter (fun f : G.Dart => f.fst = e.snd), φ e.snd :=
    sum_congr rfl fun f hf => by rw [(mem_filter.1 hf).2]
  rw [this, sum_const, G.dart_fst_fiber_card_eq_degree, hreg, nsmul_eq_mul]
  have : (e.symm).fst = e.snd := by simp [SimpleGraph.Dart.symm]
  rw [this]
  push_cast
  field_simp
  ring

/-- For an adjacency eigenvector `Σ_{w ∼ v} φ w = λ φ v`: `P (Hφ) = (λ/d) Hφ − (1/d) Sφ`
(any graph). -/
theorem nbK_mulVec_headLift (φ : V → ℝ) (lam : ℝ)
    (hφ : ∀ v, ∑ w ∈ G.neighborFinset v, φ w = lam * φ v) :
    (nbK G d).mulVec (headLift φ) = fun e => lam / d * headLift φ e - (d : ℝ)⁻¹ * tailLift φ e := by
  funext e
  rw [nbK_mulVec]
  simp only [headLift, tailLift]
  rw [sum_dart_fst e.snd φ, hφ]
  have : (e.symm).snd = e.fst := by simp [SimpleGraph.Dart.symm]
  rw [this]
  ring

/-- The block matrix `[[0, −1/d], [1, λ/d]]` satisfies `M² = (λ/d) M − (1/d) I`: the two roots
in a block solve `u² − λu/d + 1/d = 0`. -/
theorem block_charpoly (lam : ℝ) (a b : ℝ) :
    -- one application of the block: `(a, b) ↦ (−b/d, a + λ b/d)`; two applications:
    let M : ℝ × ℝ → ℝ × ℝ := fun x => (-(x.2 / d), x.1 + lam * x.2 / d)
    M (M (a, b)) = (lam / d * (M (a, b)).1 - (a / d), lam / d * (M (a, b)).2 - b / d) := by
  simp only [Prod.mk.injEq]
  constructor <;> ring

/-- On functions with zero outgoing sums, `P = −R/d` (any graph). -/
theorem nbK_mulVec_of_outSum_zero (g : G.Dart → ℝ)
    (hg : ∀ v, ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), g f = 0) :
    (nbK G d).mulVec g = fun e => -((d : ℝ)⁻¹ * g e.symm) := by
  funext e
  rw [nbK_mulVec, hg]
  ring

/-! ### Gram relations -/

/-- Summing a function of the tail over all darts. -/
lemma sum_darts_eq_sum_fst (F : G.Dart → ℝ) :
    ∑ e, F e = ∑ v, ∑ e ∈ univ.filter (fun e : G.Dart => e.fst = v), F e := by
  rw [← sum_fiberwise univ (fun e : G.Dart => e.fst) F]

/-- `⟨Sφ, Sψ⟩ = (d + 1)⟨φ, ψ⟩` on a `(d + 1)`-regular graph. -/
theorem inner_tailLift_tailLift (hreg : ∀ v, G.degree v = d + 1) (φ ψ : V → ℝ) :
    ∑ e : G.Dart, tailLift φ e * tailLift ψ e = ((d : ℝ) + 1) * ∑ v, φ v * ψ v := by
  rw [sum_darts_eq_sum_fst, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [tailLift]
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const,
    G.dart_fst_fiber_card_eq_degree, hreg, nsmul_eq_mul]
  push_cast; ring

/-- `⟨Sφ, Hψ⟩ = ⟨φ, Aψ⟩` (any graph). -/
theorem inner_tailLift_headLift (φ ψ : V → ℝ) :
    ∑ e : G.Dart, tailLift φ e * headLift ψ e = ∑ v, φ v * ∑ w ∈ G.neighborFinset v, ψ w := by
  rw [sum_darts_eq_sum_fst]
  refine sum_congr rfl fun v _ => ?_
  simp only [tailLift, headLift]
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], ← mul_sum,
    sum_dart_fst v ψ]

/-- Functions with zero outgoing sums are orthogonal to all tail lifts. -/
theorem inner_outSum_zero_tailLift (g : G.Dart → ℝ)
    (hg : ∀ v, ∑ f ∈ univ.filter (fun f : G.Dart => f.fst = v), g f = 0) (φ : V → ℝ) :
    ∑ e : G.Dart, g e * tailLift φ e = 0 := by
  rw [sum_darts_eq_sum_fst]
  refine sum_eq_zero fun v _ => ?_
  simp only [tailLift]
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], ← sum_mul, hg, zero_mul]

/-- Functions with zero incoming sums are orthogonal to all head lifts. -/
theorem inner_inSum_zero_headLift (g : G.Dart → ℝ)
    (hg : ∀ v, ∑ f ∈ univ.filter (fun f : G.Dart => f.snd = v), g f = 0) (φ : V → ℝ) :
    ∑ e : G.Dart, g e * headLift φ e = 0 := by
  rw [← sum_fiberwise univ (fun e : G.Dart => e.snd) _]
  refine sum_eq_zero fun v _ => ?_
  simp only [headLift]
  rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], ← sum_mul, hg, zero_mul]

/-! ### The roots of `u² − λu/d + 1/d` -/

/-- For `|λ| ≤ d + 1` every real root of `u² − λu/d + 1/d` has `|u| ≤ 1`. -/
theorem abs_le_one_of_root (hd : 1 ≤ d) {lam u : ℝ} (hlam : |lam| ≤ d + 1)
    (hu : u ^ 2 - lam * u / d + 1 / d = 0) : |u| ≤ 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : d * u ^ 2 - lam * u + 1 = 0 := by
    field_simp at hu; linarith
  rw [abs_le] at hlam
  by_contra hc
  have hc' : 1 < |u| := lt_of_not_ge hc
  rcases lt_abs.1 hc' with h1 | h1
  · have hlu : lam * u ≤ (d + 1) * u := mul_le_mul_of_nonneg_right hlam.2 (by linarith)
    have hp : 0 < (d * u - 1) * (u - 1) := mul_pos (by nlinarith) (by linarith)
    nlinarith
  · have hlu : -lam * -u ≤ (d + 1) * -u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hp : 0 < (d * -u - 1) * (-u - 1) := mul_pos (by nlinarith) (by linarith)
    nlinarith

/-- A nonreal root of `u² − λu/d + 1/d` (real `λ`) has `|u|² = 1/d`. -/
theorem normSq_root_of_not_real (hd : 1 ≤ d) {lam : ℝ} {u : ℂ}
    (hu : u ^ 2 - lam * u / d + 1 / d = 0) (hre : u.im ≠ 0) : Complex.normSq u = 1 / d := by
  have hd0 : (d : ℂ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    exact_mod_cast this.ne'
  -- the conjugate is also a root; subtracting gives `u + ū = λ/d`, then `u ū = 1/d`
  have hc : (starRingEnd ℂ u) ^ 2 - lam * (starRingEnd ℂ u) / d + 1 / d = 0 := by
    have := congrArg (starRingEnd ℂ) hu
    simpa [map_sub, map_add, map_div₀, map_mul, map_pow, Complex.conj_ofReal] using this
  have hne : u - starRingEnd ℂ u ≠ 0 := by
    rw [Complex.sub_conj]
    intro h
    apply hre
    have := congrArg Complex.im h
    simpa using this
  have hsum : u + starRingEnd ℂ u = lam / d := by
    have h1 : (u - starRingEnd ℂ u) * (u + starRingEnd ℂ u - lam / d) = 0 := by
      linear_combination hu - hc
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hne
    · exact sub_eq_zero.1 h
  have hprod : u * starRingEnd ℂ u = 1 / d := by
    have : u ^ 2 - (u + starRingEnd ℂ u) * u + 1 / d = 0 := by
      rw [hsum]; linear_combination hu
    linear_combination -this
  have : (Complex.normSq u : ℂ) = ((1 / d : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, hprod]; push_cast; ring
  exact_mod_cast this

/-- `(m + 1) s^m (1 − s) ≤ 1` for `0 ≤ s ≤ 1`. -/
lemma succ_mul_pow_mul_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m : ℕ) :
    ((m : ℝ) + 1) * (s ^ m * (1 - s)) ≤ 1 := by
  -- `(m+1) s^m ≤ Σ_{i ≤ m} s^i` and `(Σ_{i≤m} s^i)(1 − s) = 1 − s^{m+1}`
  have hgeom : (∑ i ∈ range (m + 1), s ^ i) * (1 - s) = 1 - s ^ (m + 1) := by
    rw [mul_comm, ← mul_neg_geom_sum s (m + 1)]
  have hle : ((m : ℝ) + 1) * s ^ m ≤ ∑ i ∈ range (m + 1), s ^ i := by
    calc ((m : ℝ) + 1) * s ^ m = ∑ _i ∈ range (m + 1), s ^ m := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i ∈ range (m + 1), s ^ i := sum_le_sum fun i hi =>
          pow_le_pow_of_le_one hs0 hs1 (Nat.lt_succ_iff.1 (mem_range.1 hi))
  have h1s : 0 ≤ 1 - s := by linarith
  calc ((m : ℝ) + 1) * (s ^ m * (1 - s)) = ((m : ℝ) + 1) * s ^ m * (1 - s) := by ring
    _ ≤ (∑ i ∈ range (m + 1), s ^ i) * (1 - s) := mul_le_mul_of_nonneg_right hle h1s
    _ = 1 - s ^ (m + 1) := hgeom
    _ ≤ 1 := by linarith [pow_nonneg hs0 (m + 1)]

/-- **The slow-root estimate:** `|u|^j (1 − u²) ≤ 2/(j + 1)` for `|u| ≤ 1`. -/
theorem pow_mul_one_sub_sq_le {u : ℝ} (hu : |u| ≤ 1) (j : ℕ) :
    |u| ^ j * (1 - u ^ 2) ≤ 2 / ((j : ℝ) + 1) := by
  have hs0 : 0 ≤ u ^ 2 := sq_nonneg u
  have hs1 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have h1s : 0 ≤ 1 - u ^ 2 := by linarith
  -- `|u|^j ≤ (u²)^(j/2)`
  have hpow : |u| ^ j ≤ (u ^ 2) ^ (j / 2) := by
    rw [← sq_abs, ← pow_mul]
    exact pow_le_pow_of_le_one (abs_nonneg u) hu (Nat.mul_div_le j 2 |>.trans_eq' (by ring))
  have key := succ_mul_pow_mul_one_sub_le hs0 hs1 (j / 2)
  have hm : ((j : ℝ) + 1) / 2 ≤ ((j / 2 : ℕ) : ℝ) + 1 := by
    have : j ≤ 2 * (j / 2) + 1 := by omega
    have : (j : ℝ) ≤ 2 * ((j / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hpos]
  calc |u| ^ j * (1 - u ^ 2) * ((j : ℝ) + 1)
      ≤ (u ^ 2) ^ (j / 2) * (1 - u ^ 2) * ((j : ℝ) + 1) := by
        gcongr
    _ = 2 * ((((j : ℝ) + 1) / 2) * ((u ^ 2) ^ (j / 2) * (1 - u ^ 2))) := by ring
    _ ≤ 2 * ((((j / 2 : ℕ) : ℝ) + 1) * ((u ^ 2) ^ (j / 2) * (1 - u ^ 2))) := by
        gcongr
    _ ≤ 2 * 1 := by gcongr
    _ = 2 := by ring

end CriticalCounting.HardCore.Walk
