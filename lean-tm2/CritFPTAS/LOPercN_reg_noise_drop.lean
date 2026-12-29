import CritFPTAS.LOPercLemmas

/-!
# loperc node A16 `reg_noise_drop` (noise drop along the genuine chain)

Frozen statement: `LOPercNodes.lean` (`CritFPTAS.LOPerc.reg_noise_drop`, v0); design report
`formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 4, "*Comparison with the genuine chain.* Let `agg_0 = f⊗u` and `agg_{j+1}
= Λ_j(M) agg_j`. The difference `D_j := Z_j − agg_j` satisfies `D_0 = 0` and `D_{j+1} = Λ_j(M)(D_j +
√ε n_j)`. Hence `‖D_{j+1}‖ ≤ θ(‖D_j‖ + √(εr))`, so `‖D_t‖ ≤ √(εr) Σ_{k=1}^t θ^k ≤ tθ^t√(εr)`."

## Proof

`layerApply` is additive in the vector (`layerApply_sub`); `agg (j+1) = layerApply j M (agg j)`
(`ObjRepT.agg_succ_eq_layerApply`, `rfl`); the ℓ² norm is the `PiLp 2` norm
(`PiLp.norm_sq_eq_of_L2`); `LayerCCP` bounds one layer; induction `‖D_j‖ ≤ j θ^j s`.
-/

namespace CritFPTAS.LOPerc.N

open scoped RealInnerProductSpace

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The layer map is additive in the vector. -/
theorem layerApply_sub (o : ObjRepT V d) (j : ℕ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E) (z w : Fin o.r → E) :
    o.layerApply j M z - o.layerApply j M w = o.layerApply j M (z - w) := by
  funext p
  simp only [ObjRepT.layerApply, Pi.sub_apply, ← Finset.sum_sub_distrib, map_sub, smul_sub]

/-- The ℓ² norm of a vector family. -/
noncomputable def l2 {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Fin r → E) : ℝ :=
  ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin r => E)‖

theorem l2_sq {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : Fin r → E) :
    l2 z ^ 2 = ∑ q, ‖z q‖ ^ 2 := by
  unfold l2; rw [PiLp.norm_sq_eq_of_L2]

theorem l2_nonneg {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Fin r → E) : 0 ≤ l2 z := norm_nonneg _

theorem l2_add_le {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z w : Fin r → E) : l2 (z + w) ≤ l2 z + l2 w := by
  unfold l2; rw [WithLp.toLp_add]; exact norm_add_le _ _

/-- **[PROVED] A16.** (Statement verbatim from `LOPercNodes.lean`.) -/
theorem reg_noise_drop (o : ObjRepT V d) (t : ℕ) (hccp : o.LayerCCP t) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : TKey V d → E →L[ℝ] E)
    (hM : ∀ κ, ‖M κ‖ ≤ 1) (u : E) (Z n : ℕ → Fin o.r → E) (h0 : ∀ q, Z 0 q = ((o.f q : ℚ) : ℝ) • u)
    (hstep : ∀ j < t, Z (j + 1) = o.layerApply j M (fun q => Z j q + n j q)) {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ j < t, ∑ q, ‖n j q‖ ^ 2 ≤ s ^ 2) :
    Real.sqrt (∑ q, ‖Z t q - agg o.cores o.fR (o.keyOps M) u t q‖ ^ 2) ≤
      t * (1 + 1 / ((t : ℝ) + 1)) ^ t * s := by
  set θ : ℝ := 1 + 1 / ((t : ℝ) + 1) with hθ
  have hθ1 : 1 ≤ θ := ObjRepT.one_le_ccpBound t
  set A := agg o.cores o.fR (o.keyOps M) u
  set D : ℕ → Fin o.r → E := fun j => Z j - A j with hDdef
  -- one layer of CCP in ℓ² form
  have hlay : ∀ j < t, ∀ w : Fin o.r → E, l2 (o.layerApply j M w) ≤ θ * l2 w := by
    intro j hj w
    have h := hccp j hj E M hM w
    rw [← l2_sq, ← l2_sq, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (l2_nonneg _) (mul_nonneg (by linarith) (l2_nonneg _))
      two_ne_zero).1 h
  have hnn : ∀ j < t, l2 (n j) ≤ s := by
    intro j hj
    have h := hn j hj
    rw [← l2_sq] at h
    exact (pow_le_pow_iff_left₀ (l2_nonneg _) hs two_ne_zero).1 h
  have hD0 : D 0 = 0 := by
    funext q
    simp only [hDdef, Pi.sub_apply, Pi.zero_apply, h0 q, A, agg, ObjRepT.fR, sub_self]
  have hDs : ∀ j < t, D (j + 1) = o.layerApply j M (D j + n j) := by
    intro j hj
    have hA : A (j + 1) = o.layerApply j M (A j) := ObjRepT.agg_succ_eq_layerApply o j M u
    simp only [hDdef]
    rw [hstep j hj, hA, layerApply_sub]
    congr 1
    funext q
    simp only [Pi.sub_apply, Pi.add_apply]
    abel
  have key : ∀ j ≤ t, l2 (D j) ≤ j * θ ^ j * s := by
    intro j
    induction j with
    | zero => intro _; rw [hD0]; simp [l2]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      rw [hDs j (by omega)]
      have h1 := hlay j (by omega) (D j + n j)
      have h2 := l2_add_le (D j) (n j)
      have h3 := hnn j (by omega)
      have hθj : 1 ≤ θ ^ j := one_le_pow₀ hθ1
      have hθ0 : 0 ≤ θ := by linarith
      calc l2 (o.layerApply j M (D j + n j)) ≤ θ * l2 (D j + n j) := h1
        _ ≤ θ * (j * θ ^ j * s + s) := by
          apply mul_le_mul_of_nonneg_left _ hθ0; linarith
        _ = j * θ ^ (j + 1) * s + θ * s := by ring
        _ ≤ j * θ ^ (j + 1) * s + θ ^ (j + 1) * s := by
          have : θ ≤ θ ^ (j + 1) := by
            rw [pow_succ]; nlinarith
          nlinarith
        _ = ((j + 1 : ℕ) : ℝ) * θ ^ (j + 1) * s := by push_cast; ring
  have hfin := key t le_rfl
  have e : Real.sqrt (∑ q, ‖Z t q - A t q‖ ^ 2) = l2 (D t) := by
    rw [← l2_sq, Real.sqrt_sq (l2_nonneg _)]
    rfl
  rw [e]
  exact hfin

end CritFPTAS.LOPerc.N
