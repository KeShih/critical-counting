import CriticalCounting.HardCore.Walk.HeatProof.Lift
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Eigen-coordinates of the lift coefficients (Appendix C.1, "Heat")

Paper, Appendix C.1:

> Indeed the tail and head lifts of each adjacency eigenvector span an invariant block, mutually
> orthogonal across eigenvectors; [...] The two roots in a block solve `u² − λu/d + 1/d = 0`.
> [...] Contractivity and the explicit two-root projectors bound the block constants.

Let `φ_k` be an orthonormal eigenbasis of the adjacency matrix `A` (`Matrix.IsHermitian.
eigenvectorBasis`), with eigenvalues `λ_k`, and write `⟨x, φ_k⟩` for the eigen-coordinates
(`coord`). By `A`-symmetry the coordinates of the lift coefficients `x_m` of
`HeatProof/Lift.lean` solve the scalar block recursion of `HeatProof/Scalar.lean` with
`λ = λ_k`, whose input at time `j` is `d^{−1}(−1/d)^j ⟨Sᵀ R^j g, φ_k⟩`. Hence (`coord_xs_sub`)

  `⟨x_m − x_{m−2}, φ_k⟩ = Σ_{j<m} (a_{m−j}(λ_k) − a_{m−j−2}(λ_k)) d^{−1}(−1/d)^j ⟨Sᵀ R^j g, φ_k⟩`,

and Parseval (`l2_coord`), `|λ_k| ≤ d + 1` (`abs_eval_le`) and the scalar estimate give
(`l2_xs_sub_le`)

  `‖x_m − x_{m−2}‖₂ ≤ 20 √(d+1) · d/(d−1)² · ‖g‖₂ / m`   (`m ≥ 1`, `d ≥ 2`).

## Deviations

* "Mutually orthogonal across eigenvectors" is used only in the form of Parseval for the
  eigen-coordinates of vertex functions; the two-root projectors are not formed (the scalar
  coefficient `a_n − a_{n−2}` is bounded directly, `HeatProof/Scalar.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Walk.HeatProof

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {d : ℕ}

theorem adj_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  simp [G.isSymm_adjMatrix]

/-- The `k`-th vector of the orthonormal eigenbasis of `A`, as a function on vertices. -/
def ev (k : V) : V → ℝ := ((adj_isHermitian G).eigenvectorBasis k).ofLp

/-- The eigenvalue `λ_k`. -/
def eval (k : V) : ℝ := (adj_isHermitian G).eigenvalues k

/-- The eigen-coordinate `⟨x, φ_k⟩`. -/
def coord (k : V) (x : V → ℝ) : ℝ := x ⬝ᵥ ev G k

lemma mulVec_ev (k : V) : (G.adjMatrix ℝ).mulVec (ev G k) = eval G k • ev G k :=
  (adj_isHermitian G).mulVec_eigenvectorBasis k

/-- `⟨A x, φ_k⟩ = λ_k ⟨x, φ_k⟩`. -/
lemma coord_adj (k : V) (x : V → ℝ) :
    coord G k ((G.adjMatrix ℝ).mulVec x) = eval G k * coord G k x := by
  unfold coord
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    G.transpose_adjMatrix, mulVec_ev, smul_dotProduct, dotProduct_comm, smul_eq_mul]

lemma coord_add (k : V) (x y : V → ℝ) : coord G k (x + y) = coord G k x + coord G k y :=
  add_dotProduct _ _ _

lemma coord_sub (k : V) (x y : V → ℝ) : coord G k (x - y) = coord G k x - coord G k y :=
  sub_dotProduct _ _ _

lemma coord_smul (k : V) (c : ℝ) (x : V → ℝ) : coord G k (c • x) = c * coord G k x := by
  unfold coord; rw [smul_dotProduct, smul_eq_mul]

lemma coord_neg (k : V) (x : V → ℝ) : coord G k (-x) = -coord G k x :=
  neg_dotProduct _ _

lemma coord_zero (k : V) : coord G k 0 = 0 := zero_dotProduct _

/-- **Parseval:** `Σ_k ⟨x, φ_k⟩² = Σ_v x(v)²`. -/
lemma l2_coord (x : V → ℝ) : l2 (fun k => coord G k x) = l2 x := by
  have h := (adj_isHermitian G).eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 x)
  have hc : ∀ k, inner ℝ ((adj_isHermitian G).eigenvectorBasis k) (WithLp.toLp 2 x) =
      coord G k x := by
    intro k; simp [PiLp.inner_apply, dotProduct, coord, ev]
  simp only [hc] at h
  rw [l2, h, ← l2_eq_norm, sqrt_sq (l2_nonneg x)]

/-- **Eigenvalue bound:** `|λ_k| ≤ d + 1` on a `(d + 1)`-regular graph. -/
lemma abs_eval_le (hreg : ∀ v, G.degree v = d + 1) (k : V) : |eval G k| ≤ d + 1 := by
  set φ := ev G k with hφdef
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun v => |φ v|) ⟨k, mem_univ k⟩
  have hφ : ∑ w ∈ G.neighborFinset v₀, φ w = eval G k * φ v₀ := by
    rw [← SimpleGraph.adjMatrix_mulVec_apply, hφdef, mulVec_ev]; rfl
  have hsum : |∑ w ∈ G.neighborFinset v₀, φ w| ≤ ((d : ℝ) + 1) * |φ v₀| := by
    calc |∑ w ∈ G.neighborFinset v₀, φ w| ≤ ∑ w ∈ G.neighborFinset v₀, |φ w| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ G.neighborFinset v₀, |φ v₀| := sum_le_sum fun w _ => hv₀ w (mem_univ w)
      _ = ((d : ℝ) + 1) * |φ v₀| := by
          rw [sum_const, G.card_neighborFinset_eq_degree, hreg, nsmul_eq_mul]; push_cast; ring
  have hpos : 0 < |φ v₀| := by
    by_contra h
    push Not at h
    have h0 : ∀ v, φ v = 0 := fun v => abs_nonpos_iff.1 ((hv₀ v (mem_univ v)).trans h)
    have hb : (adj_isHermitian G).eigenvectorBasis k = 0 := by
      ext v; simpa [hφdef, ev] using h0 v
    have hn := (adj_isHermitian G).eigenvectorBasis.orthonormal.1 k
    rw [hb, norm_zero] at hn
    exact zero_ne_one hn
  rw [hφ, abs_mul] at hsum
  exact le_of_mul_le_mul_right hsum hpos

/-! ### A weighted `ℓ²` bound and a geometric sum -/

lemma l2_le_of_abs_le {ι : Type*} [Fintype ι] (f w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |f i| ≤ C * |w i|) : l2 f ≤ C * l2 w := by
  unfold l2
  rw [← sqrt_sq hC, ← sqrt_mul (sq_nonneg C), mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  rw [← sq_abs (f i), ← sq_abs (w i), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

lemma sum_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ j ∈ range m, ((j : ℝ) + 1) * x ^ (j + 1) ≤ x / (1 - x) ^ 2 := by
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0]
  have hs : Summable (fun n : ℕ => (n : ℝ) * x ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hxn
  calc ∑ j ∈ range m, ((j : ℝ) + 1) * x ^ (j + 1) = ∑ n ∈ range (m + 1), (n : ℝ) * x ^ n := by
        rw [sum_range_succ']; simp
    _ ≤ ∑' n : ℕ, (n : ℝ) * x ^ n := hs.sum_le_tsum _ (fun n _ => by positivity)
    _ = x / (1 - x) ^ 2 := tsum_coe_mul_geometric_of_norm_lt_one hxn

/-- `Σ_{j<m} d^{−(j+1)}/(m − j) ≤ (d/(d−1)²)/m` for `d ≥ 2`, `m ≥ 1`. -/
lemma sum_pow_div_le (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ range m, ((d : ℝ)⁻¹) ^ (j + 1) / ((m - j : ℕ) : ℝ) ≤
      (d / ((d : ℝ) - 1) ^ 2) / m := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set x : ℝ := (d : ℝ)⁻¹ with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [hx]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hterm : ∀ j ∈ range m, x ^ (j + 1) / ((m - j : ℕ) : ℝ) ≤
      (((j : ℝ) + 1) * x ^ (j + 1)) / m := by
    intro j hj
    have hj := mem_range.1 hj
    have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := by rw [Nat.cast_sub hj.le]
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have hpos : (0 : ℝ) < (m : ℝ) - j := by linarith
    rw [hmj, div_le_div_iff₀ hpos hm0]
    have hp : 0 ≤ x ^ (j + 1) := by positivity
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : (m : ℝ) ≤ ((j : ℝ) + 1) * ((m : ℝ) - j) := by nlinarith
    nlinarith
  calc ∑ j ∈ range m, x ^ (j + 1) / ((m - j : ℕ) : ℝ)
      ≤ ∑ j ∈ range m, (((j : ℝ) + 1) * x ^ (j + 1)) / m := sum_le_sum hterm
    _ = (∑ j ∈ range m, ((j : ℝ) + 1) * x ^ (j + 1)) / m := by rw [sum_div]
    _ ≤ (x / (1 - x) ^ 2) / m :=
        div_le_div_of_nonneg_right (sum_succ_mul_pow_le hx0 hx1 m) hm0.le
    _ = (d / ((d : ℝ) - 1) ^ 2) / m := by
        congr 1
        have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
        have hd0 : (d : ℝ) ≠ 0 := by linarith
        rw [hx]; field_simp

/-! ### The eigen-coordinates of the lift coefficients -/

variable {G}

/-- The input of the block recursion in eigen-coordinate `k` at time `j`. -/
def injc (g : G.Dart → ℝ) (k : V) (j : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * (-(d : ℝ)⁻¹) ^ j * coord G k (outSum (revPow g j))

variable (d) in
lemma coord_xs_rec (g : G.Dart → ℝ) (k : V) (m : ℕ) :
    coord G k (liftXY G d g (m + 2)).1 =
      eval G k / d * coord G k (liftXY G d g (m + 1)).1 - coord G k (liftXY G d g m).1 / d +
        injc (d := d) g k (m + 1) := by
  rw [liftXY_succ_fst, liftXY_succ_snd, coord_add, coord_add, coord_smul, coord_adj, coord_neg,
    coord_smul, coord_smul]
  unfold injc
  ring

/-- `⟨x_m − x_{m−2}, φ_k⟩ = Σ_{j<m} (a_{m−j}(λ_k) − a_{m−j−2}(λ_k)) · input_j`. -/
theorem coord_xs_sub (g : G.Dart → ℝ) (k : V) (m : ℕ) :
    coord G k ((liftXY G d g m).1 - (liftXY G d g (m - 2)).1) =
      ∑ j ∈ range m, (aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)) *
        injc (d := d) g k j := by
  rw [coord_sub]
  refine conv_sub (fun m => coord G k (liftXY G d g m).1) (injc (d := d) g k) ?_ ?_ ?_ m
  · simp [liftXY_zero, coord_zero]
  · show coord G k (liftXY G d g (0 + 1)).1 = _
    rw [liftXY_succ_fst, liftXY_zero]
    simp only [Matrix.mulVec_zero, smul_zero, add_zero, zero_add, coord_smul]
    unfold injc
    simp only [pow_zero, mul_one]
  · exact coord_xs_rec d g k

/-- **The lift-coefficient estimate:** `‖x_m − x_{m−2}‖₂ ≤ 20 √(d+1) (d/(d−1)²) ‖g‖₂ / m`
for `m ≥ 1` on a `(d + 1)`-regular graph, `d ≥ 2`. -/
theorem l2_xs_sub_le (hd : 2 ≤ d) (hreg : ∀ v, G.degree v = d + 1) (g : G.Dart → ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    l2 ((liftXY G d g m).1 - (liftXY G d g (m - 2)).1) ≤
      20 * √((d : ℝ) + 1) * ((d / ((d : ℝ) - 1) ^ 2) / m) * l2 g := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdeg : ∀ v, G.degree v ≤ d + 1 := fun v => (hreg v).le
  set Δ := (liftXY G d g m).1 - (liftXY G d g (m - 2)).1
  -- the bound for one time `j`
  have hj : ∀ j ∈ range m,
      l2 (fun k => (aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)) *
        injc (d := d) g k j) ≤
      20 * √((d : ℝ) + 1) * l2 g * (((d : ℝ)⁻¹) ^ (j + 1) / ((m - j : ℕ) : ℝ)) := by
    intro j hjm
    have hjm' := mem_range.1 hjm
    have hmj : 1 ≤ m - j := by omega
    have hmj0 : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
    set C := 20 / ((m - j : ℕ) : ℝ) * ((d : ℝ)⁻¹) ^ (j + 1) with hC
    have hC0 : 0 ≤ C := by positivity
    have hk : ∀ k, |(aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)) *
        injc (d := d) g k j| ≤ C * |coord G k (outSum (revPow g j))| := by
      intro k
      have hD := abs_aSeq_sub_le hd (abs_eval_le G hreg k) hmj
      unfold injc
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_inv, Nat.abs_cast]
      calc |aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)| *
            ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ j * |coord G k (outSum (revPow g j))|)
          ≤ 20 / ((m - j : ℕ) : ℝ) *
            ((d : ℝ)⁻¹ * (d : ℝ)⁻¹ ^ j * |coord G k (outSum (revPow g j))|) :=
            mul_le_mul_of_nonneg_right hD (by positivity)
        _ = C * |coord G k (outSum (revPow g j))| := by rw [hC, pow_succ]; ring
    calc l2 (fun k => (aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)) *
          injc (d := d) g k j)
        ≤ C * l2 (fun k => coord G k (outSum (revPow g j))) := l2_le_of_abs_le _ _ hC0 hk
      _ = C * l2 (outSum (revPow g j)) := by rw [l2_coord]
      _ ≤ C * (√((d : ℝ) + 1) * l2 (revPow g j)) :=
          mul_le_mul_of_nonneg_left (l2_outSum_le hdeg _) hC0
      _ = 20 * √((d : ℝ) + 1) * l2 g * (((d : ℝ)⁻¹) ^ (j + 1) / ((m - j : ℕ) : ℝ)) := by
          rw [l2_revPow, hC]; ring
  have hfun : (fun k => coord G k Δ) = ∑ j ∈ range m,
      (fun k => (aSeq d (eval G k) (m - j) - aSeq d (eval G k) (m - j - 2)) *
        injc (d := d) g k j) := by
    funext k
    rw [Finset.sum_apply]
    exact coord_xs_sub g k m
  have hpre : 0 ≤ 20 * √((d : ℝ) + 1) * l2 g := by
    have := l2_nonneg g; positivity
  calc l2 Δ = l2 (fun k => coord G k Δ) := (l2_coord G Δ).symm
    _ = l2 (∑ j ∈ range m, (fun k => (aSeq d (eval G k) (m - j) -
          aSeq d (eval G k) (m - j - 2)) * injc (d := d) g k j)) := by rw [hfun]
    _ ≤ ∑ j ∈ range m, l2 (fun k => (aSeq d (eval G k) (m - j) -
          aSeq d (eval G k) (m - j - 2)) * injc (d := d) g k j) := l2_sum_le _ _
    _ ≤ ∑ j ∈ range m, 20 * √((d : ℝ) + 1) * l2 g *
          (((d : ℝ)⁻¹) ^ (j + 1) / ((m - j : ℕ) : ℝ)) := sum_le_sum hj
    _ = 20 * √((d : ℝ) + 1) * l2 g *
          ∑ j ∈ range m, ((d : ℝ)⁻¹) ^ (j + 1) / ((m - j : ℕ) : ℝ) := by rw [mul_sum]
    _ ≤ 20 * √((d : ℝ) + 1) * l2 g * ((d / ((d : ℝ) - 1) ^ 2) / m) :=
        mul_le_mul_of_nonneg_left (sum_pow_div_le hd hm) hpre
    _ = 20 * √((d : ℝ) + 1) * ((d / ((d : ℝ) - 1) ^ 2) / m) * l2 g := by ring

end CriticalCounting.HardCore.Walk.HeatProof
