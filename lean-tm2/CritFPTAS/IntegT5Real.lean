import CritFPTAS.IntegT5Sub

/-!
# Satisfiability of `CompressSpecT`, part 2b: the proof of REAL (round 1)

Design: `formalization/reports/I5-design.md` (§3 REAL, steps 1–5; §R1).  Source: integration.md §5
(first paragraph, and (I18)): "At cut `j`, include the orthogonal projections already inserted at
earlier cuts … Finally express the product in orthonormal bases of the retained spaces."

The node REAL (`IntegT5Nodes.compress_real`) is proved here as `compress_real_proof`, from CUTSQ
(`cut_sq_err`), ETRUNC (`etrunc`), TELE (`echain_tele`) and BASIS (`exists_small_basis`), all in
`IntegT5Sub.lean`.

* `liveμ` — the live prefix measure at a cut; `sum_liveμ_le` (`∑ ≤ 1`, from `I4.card_word_mass`).
* `truncSub` / `truncSub_spec` — a fixed choice of the ETRUNC subspace.
* `preV` — **the sequential projections** (plain `Nat` recursion): the pre-projection vectors at
  cut `s` are the prefix vectors with the projections of all earlier cuts inserted; the subspace of
  cut `s` (`cutSub`) is ETRUNC of the vectors at cut `s`, at threshold `g = γ⁴`.
* `projAt` — the projections at the cuts: `cutSub` before `t`, the line of `v` at `t`, `0` after.
* `echain_projAt` — TELE's chain with these projections is the pre-projection chain.
* `echain_cut_le` — **one cut**: the discarded part `y = (1 − Π_s) x` lies in `W_sᗮ`, so
  `⟨y(P), y(P')⟩ = ⟨y(P), x(P')⟩` and ETRUNC gives `Γ ≤ g`; CUTSQ then bounds the change.
* `tableStep_conj`, `tableAgg_proj`, `levelNormSq_proj_eq` — the projected product
  `M̃ κ = Π_{κ.1+1} M κ Π_{κ.1}` with start `Π_0 u` reads, on live histories of length `t`, like the
  fully projected chain (dead histories are not seen by the live norm).
* `finrank_cutSub_mul_le`, `finrank_retained_le` — the width: `finrank W_j · g² ≤ 1` and
  `finrank (⨆_{j<t} W_j ⊔ span v) ≤ ∑_j finrank W_j + 1`.
* `cut_arith`, `dim_arith`, `finrank_arith`, `eta_arith` — the parameter arithmetic with
  `X = (n + t + 2)/η`, `ε = 1/(2X⁴)`, `γ = 1/(2X^{6C_S+4})`: each cut costs `≤ 1/X` in norm,
  `t/X ≤ η`, and the width is `≤ t (2X^{6C_S+4})⁸ + 1 ≤ X^{48 C_S + 42}`.

Everything in this file is proved (standard axioms).
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS

namespace I5

variable {d : ℕ}

/-! ## The sequential projections of REAL -/

section RealDefs

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The live prefix measure at cut `s`. -/
noncomputable def liveμ (P : DirectedProblem V d) (s : ℕ) (p : Word d s) : ℝ :=
  if P.live p then mass d s else 0

theorem liveμ_nonneg (P : DirectedProblem V d) (s : ℕ) (p : Word d s) : 0 ≤ liveμ P s p := by
  unfold liveμ; split_ifs
  · unfold mass; positivity
  · exact le_rfl

theorem sum_liveμ_le (hd : 1 ≤ d) (P : DirectedProblem V d) (s : ℕ) :
    ∑ p, liveμ P s p ≤ 1 := by
  calc ∑ p, liveμ P s p ≤ ∑ _p : Word d s, mass d s := Finset.sum_le_sum fun p _ => by
        unfold liveμ; split_ifs
        · exact le_rfl
        · unfold mass; positivity
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, I4.card_word_mass hd]

variable {r : ℕ}

/-- The retained subspace given by ETRUNC (a fixed choice). -/
noncomputable def truncSub {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (x : ι → EuclideanSpace ℝ (Fin r)) {g : ℝ} (hg : 0 < g) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  Classical.choose (etrunc μ hμ x hg)

theorem truncSub_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (hμ : ∀ p, 0 ≤ μ p) (x : ι → EuclideanSpace ℝ (Fin r)) {g : ℝ} (hg : 0 < g) :
    (Module.finrank ℝ (truncSub μ hμ x hg) : ℝ) * g ^ 2 ≤
        ∑ p, ∑ p', μ p * μ p' * ⟪x p, x p'⟫ ^ 2 ∧
      ∀ e ∈ (truncSub μ hμ x hg)ᗮ, ∑ p, μ p * ⟪e, x p⟫ ^ 2 ≤ g * ‖e‖ ^ 2 :=
  Classical.choose_spec (etrunc μ hμ x hg)

/-- **The pre-projection vectors**: the prefix vectors with the projections of all earlier cuts
inserted (integration.md §5: "At cut `j`, include the orthogonal projections already inserted at
earlier cuts"); the projection at cut `s` is the ETRUNC subspace of the vectors at cut `s`. -/
noncomputable def preV (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
    (hg : 0 < g) : (s : ℕ) → Word d s → EuclideanSpace ℝ (Fin r)
  | 0 => fun _ => u
  | s + 1 => fun w => tableStep P 𝔗 M (Fin.tail w) (w 0)
      ((truncSub (liveμ P s) (liveμ_nonneg P s) (preV P 𝔗 M u hg s) hg).starProjection
        (preV P 𝔗 M u hg s (Fin.tail w)))

/-- The retained subspace at cut `s`. -/
noncomputable def cutSub (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
    (hg : 0 < g) (s : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  truncSub (liveμ P s) (liveμ_nonneg P s) (preV P 𝔗 M u hg s) hg

theorem preV_succ (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
    (hg : 0 < g) (s : ℕ) (w : Word d (s + 1)) :
    preV P 𝔗 M u hg (s + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0)
      ((cutSub P 𝔗 M u hg s).starProjection (preV P 𝔗 M u hg s (Fin.tail w))) := rfl

/-- The projections at the cuts: `cutSub` before `t`, the line of `v` at `t`, `0` after. -/
noncomputable def projAt (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
    (hg : 0 < g) (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) (j : ℕ) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  if j < t then (cutSub P 𝔗 M u hg j).starProjection
  else if j = t then (Submodule.span ℝ {v}).starProjection else 0

/-- The sum of the retained subspaces of the cuts `< j`. -/
noncomputable def cutSup (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
    (hg : 0 < g) : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin r))
  | 0 => ⊥
  | j + 1 => cutSup P 𝔗 M u hg j ⊔ cutSub P 𝔗 M u hg j

end RealDefs

section RealLemmas

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
  (M : TableMats V d 𝔗.k (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r)) {g : ℝ}
  (hg : 0 < g)

theorem norm_projAt_le (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) (j : ℕ) :
    ‖projAt P 𝔗 M u hg t v j‖ ≤ 1 := by
  unfold projAt
  split_ifs
  · exact Submodule.starProjection_norm_le _
  · exact Submodule.starProjection_norm_le _
  · rw [norm_zero]; exact zero_le_one

theorem norm_preV_le (hM : ∀ j p c ℓ o, ‖M j p c ℓ o‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ∀ (s : ℕ) (w : Word d s), ‖preV P 𝔗 M u hg s w‖ ≤ 1
  | 0, _ => hu
  | s + 1, w => by
    rw [preV_succ]
    calc _ ≤ 1 * ‖(cutSub P 𝔗 M u hg s).starProjection (preV P 𝔗 M u hg s (Fin.tail w))‖ :=
          (tableStep P 𝔗 M (Fin.tail w) (w 0)).le_of_opNorm_le
            (tableStep_norm_le P 𝔗 hM _ _) _
      _ ≤ 1 * ‖preV P 𝔗 M u hg s (Fin.tail w)‖ := by
          rw [one_mul, one_mul]; exact Submodule.norm_starProjection_apply_le _ _
      _ ≤ 1 := by rw [one_mul]; exact norm_preV_le hM hu s (Fin.tail w)

theorem cutSub_le_cutSup : ∀ (t j : ℕ), j < t → cutSub P 𝔗 M u hg j ≤ cutSup P 𝔗 M u hg t
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | t + 1, j, h => by
    simp only [cutSup]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact (cutSub_le_cutSup t j h').trans le_sup_left
    · rw [h']; exact le_sup_right

theorem finrank_cutSup_le :
    ∀ t : ℕ, Module.finrank ℝ (cutSup P 𝔗 M u hg t) ≤
      ∑ j ∈ Finset.range t, Module.finrank ℝ (cutSub P 𝔗 M u hg j)
  | 0 => by
    show Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≤ _
    rw [finrank_bot]; exact Nat.zero_le _
  | t + 1 => by
    simp only [cutSup, Finset.sum_range_succ]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_right (finrank_cutSup_le t) _)

/-- The chain of TELE with the projections `projAt` is the pre-projection chain. -/
theorem echain_projAt (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) :
    ∀ (j s : ℕ), s ≤ t → j ≤ s → ∀ w : Word d j,
      echain P 𝔗 M (projAt P 𝔗 M u hg t v) u s j w =
        (if j < s then projAt P 𝔗 M u hg t v j else ContinuousLinearMap.id ℝ _)
          (preV P 𝔗 M u hg j w)
  | 0, s, _, _, w => by
    simp only [echain, preV]
    split_ifs <;> rfl
  | j + 1, s, hs, hj, w => by
    have ih := echain_projAt t v j s hs (by omega) (Fin.tail w)
    have hj' : j < s := by omega
    have hjt : j < t := by omega
    rw [if_pos hj'] at ih
    have hP : projAt P 𝔗 M u hg t v j = (cutSub P 𝔗 M u hg j).starProjection := by
      simp only [projAt, if_pos hjt]
    simp only [echain]
    rw [ih, hP, ← preV_succ]

/-- One step of the conjugated product `B_{j+1} N B_j` on a live history. -/
theorem tableStep_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℕ → E →L[ℝ] E) (N : TKey V d → E →L[ℝ] E) {j : ℕ} (w : Word d j) (hw : P.live w)
    (ℓ : Letter d) (y : E) :
    tableStep P 𝔗 (toTM (fun κ => B (κ.1 + 1) ∘L N κ ∘L B κ.1) 𝔗.k) w ℓ y =
      B (j + 1) (tableStep P 𝔗 (toTM N 𝔗.k) w ℓ (B j y)) := by
  unfold tableStep
  split
  · simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, map_sum, map_smul, toTM, ContinuousLinearMap.comp_apply]
  · rename_i h
    exfalso
    unfold DirectedProblem.live at hw
    rw [h] at hw
    exact absurd hw (by simp)

end RealLemmas

section RealProj

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
  (N : TKey V d → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
  (u : EuclideanSpace ℝ (Fin r)) {g : ℝ} (hg : 0 < g)

/-- **The projected product on live histories**: with `M̃ κ = Π_{κ.1+1} N κ Π_{κ.1}` and start
`Π_0 u`, the aggregate on a live history of length `j ≤ t` is `Π_j` of the pre-projection vector. -/
theorem tableAgg_proj (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) :
    ∀ (j : ℕ), j ≤ t → ∀ w : Word d j, P.live w →
      tableAgg P 𝔗 (projAt P 𝔗 (toTM N 𝔗.k) u hg t v 0 u)
          (toTM (fun κ => projAt P 𝔗 (toTM N 𝔗.k) u hg t v (κ.1 + 1) ∘L N κ ∘L
            projAt P 𝔗 (toTM N 𝔗.k) u hg t v κ.1) 𝔗.k) j w =
        projAt P 𝔗 (toTM N 𝔗.k) u hg t v j (preV P 𝔗 (toTM N 𝔗.k) u hg j w)
  | 0, _, _, _ => rfl
  | j + 1, hj, w, hw => by
    have hw' : P.live (Fin.tail w) := by
      refine P.live_of_ext (Fin.tail w) (w 0) ?_
      have e : (Fin.cons (w 0) (Fin.tail w) : Word d (j + 1)) = w := Fin.cons_self_tail w
      show P.live (Fin.cons (w 0) (Fin.tail w) : Word d (j + 1))
      rw [e]; exact hw
    have ih := tableAgg_proj t v j (by omega) (Fin.tail w) hw'
    have hjt : j < t := by omega
    have hP : projAt P 𝔗 (toTM N 𝔗.k) u hg t v j =
        (cutSub P 𝔗 (toTM N 𝔗.k) u hg j).starProjection := by
      simp only [projAt, if_pos hjt]
    simp only [tableAgg]
    rw [ih, tableStep_conj P 𝔗 _ N (Fin.tail w) hw' (w 0), hP,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _),
      ← preV_succ]

end RealProj

section RealArith

theorem cut_arith {n CS : ℕ} {X : ℝ} (hX2 : 2 ≤ X) (hXn : (n : ℝ) + 2 ≤ X) :
    ((n : ℝ) + 1) ^ 2 * (1 / (2 * X ^ 4) +
      (((n : ℝ) + 2) / (1 / (2 * X ^ 4))) ^ CS * (1 / (2 * X ^ (6 * CS + 4)))) ≤
      (1 / X) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((n : ℝ) + 2) / (1 / (2 * X ^ 4)) ≤ X ^ 6 := by
    rw [div_div_eq_mul_div, div_one]
    calc ((n : ℝ) + 2) * (2 * X ^ 4) ≤ X * (X * X ^ 4) :=
          mul_le_mul hXn (mul_le_mul_of_nonneg_right hX2 (by positivity)) (by positivity) hX0.le
      _ = X ^ 6 := by ring
  have h2 : (((n : ℝ) + 2) / (1 / (2 * X ^ 4))) ^ CS ≤ X ^ (6 * CS) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 CS
  have h3 : X ^ (6 * CS) * (1 / (2 * X ^ (6 * CS + 4))) = 1 / (2 * X ^ 4) := by
    rw [pow_add]; field_simp
  have h4 : 1 / (2 * X ^ 4) + (((n : ℝ) + 2) / (1 / (2 * X ^ 4))) ^ CS *
      (1 / (2 * X ^ (6 * CS + 4))) ≤ 1 / X ^ 4 := by
    have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 / (2 * X ^ (6 * CS + 4)) by positivity)
    rw [h3] at this
    have e : 1 / (2 * X ^ 4) + 1 / (2 * X ^ 4) = 1 / X ^ 4 := by field_simp; ring
    linarith
  have h5 : ((n : ℝ) + 1) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ((n : ℝ) + 1) ^ 2 * (1 / (2 * X ^ 4) +
        (((n : ℝ) + 2) / (1 / (2 * X ^ 4))) ^ CS * (1 / (2 * X ^ (6 * CS + 4))))
      ≤ X ^ 2 * (1 / X ^ 4) := mul_le_mul h5 h4 (by positivity) (by positivity)
    _ = (1 / X) ^ 2 := by field_simp

theorem dim_arith {t CS : ℕ} {X : ℝ} (hX2 : 2 ≤ X) (ht : (t : ℝ) ≤ X) :
    (t : ℝ) * (2 * X ^ (6 * CS + 4)) ^ 8 + 1 ≤ X ^ (48 * CS + 42) := by
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1 : 2 * X ^ (6 * CS + 4) ≤ X ^ (6 * CS + 5) := by
    have e : X ^ (6 * CS + 5) = X ^ (6 * CS + 4) * X := by ring
    rw [e]
    nlinarith [pow_pos hX0 (6 * CS + 4)]
  have h2 : (2 * X ^ (6 * CS + 4)) ^ 8 ≤ X ^ (48 * CS + 40) := by
    calc _ ≤ (X ^ (6 * CS + 5)) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
      _ = X ^ (48 * CS + 40) := by ring
  have h3 : (t : ℝ) * (2 * X ^ (6 * CS + 4)) ^ 8 ≤ X * X ^ (48 * CS + 40) :=
    mul_le_mul ht h2 (by positivity) hX0.le
  have h4 : (1 : ℝ) ≤ X * X ^ (48 * CS + 40) :=
    one_le_mul_of_one_le_of_one_le hX1 (one_le_pow₀ hX1)
  calc _ ≤ X * X ^ (48 * CS + 40) + X * X ^ (48 * CS + 40) := add_le_add h3 h4
    _ ≤ X * (X * X ^ (48 * CS + 40)) := by nlinarith [pow_pos hX0 (48 * CS + 40)]
    _ = X ^ (48 * CS + 42) := by ring

end RealArith

section RealSteps

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
variable (P : DirectedProblem V d) (𝔗 : PublicTable V d)
  (N : TKey V d → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r))
  (u : EuclideanSpace ℝ (Fin r)) {g : ℝ} (hg : 0 < g)

/-- The ETRUNC count at each cut: `finrank W_j · g² ≤ 1`. -/
theorem finrank_cutSub_mul_le (hd1 : 1 ≤ d) (hN : ∀ κ, ‖N κ‖ ≤ 1) (hu : ‖u‖ ≤ 1) (j : ℕ) :
    (Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j) : ℝ) * g ^ 2 ≤ 1 := by
  set x := preV P 𝔗 (toTM N 𝔗.k) u hg j with hx
  have h1 : (Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j) : ℝ) * g ^ 2 ≤
      ∑ p, ∑ p', liveμ P j p * liveμ P j p' * ⟪x p, x p'⟫ ^ 2 :=
    (truncSub_spec (liveμ P j) (liveμ_nonneg P j) x hg).1
  have hpre : ∀ p, ‖x p‖ ≤ 1 :=
    norm_preV_le P 𝔗 (toTM N 𝔗.k) u hg (fun _ _ _ _ _ => hN _) hu j
  have hxx : ∀ p p', ⟪x p, x p'⟫ ^ 2 ≤ 1 := by
    intro p p'
    have e1 : |⟪x p, x p'⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by
        nlinarith [hpre p, hpre p', norm_nonneg (x p), norm_nonneg (x p')])
    exact (sq_le_one_iff_abs_le_one _).2 e1
  refine h1.trans ?_
  calc _ ≤ ∑ p, ∑ p', liveμ P j p * liveμ P j p' * 1 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ =>
          mul_le_mul_of_nonneg_left (hxx p p')
            (mul_nonneg (liveμ_nonneg P j p) (liveμ_nonneg P j p'))
    _ = (∑ p, liveμ P j p) * (∑ p', liveμ P j p') := by
        rw [Finset.sum_mul_sum]; simp only [mul_one]
    _ ≤ 1 * 1 := mul_le_mul (sum_liveμ_le hd1 P j) (sum_liveμ_le hd1 P j)
        (Finset.sum_nonneg fun p _ => liveμ_nonneg P j p) zero_le_one
    _ = 1 := one_mul 1

/-- The width of the retained space. -/
theorem finrank_retained_le (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) :
    Module.finrank ℝ (cutSup P 𝔗 (toTM N 𝔗.k) u hg t ⊔ Submodule.span ℝ {v} :
        Submodule ℝ (EuclideanSpace ℝ (Fin r))) ≤
      (∑ j ∈ Finset.range t, Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j)) + 1 := by
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add (finrank_cutSup_le P 𝔗 (toTM N 𝔗.k) u hg t) ?_)
  have := finrank_span_le_card (R := ℝ) ({v} : Set (EuclideanSpace ℝ (Fin r)))
  simpa using this

open Classical in
/-- **The error of one cut**, from a CUTSQ instance for the given product (`B` its bound). -/
theorem echain_cut_le (hd1 : 1 ≤ d) (hN : ∀ κ, ‖N κ‖ ≤ 1) (hu : ‖u‖ ≤ 1) (t : ℕ)
    (v : EuclideanSpace ℝ (Fin r)) {B : ℝ}
    (hC : ∀ (s : ℕ) (Y : (t : ℕ) → Word d t → EuclideanSpace ℝ (Fin r)),
      (∀ t, s ≤ t → ∀ w : Word d (t + 1),
        Y (t + 1) w = tableStep P 𝔗 (toTM N 𝔗.k) (Fin.tail w) (w 0) (Y t (Fin.tail w))) →
      (∀ p, ‖Y s p‖ ≤ 1) →
      ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
          (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2 ≤ g →
      ∀ m : ℕ, ∑ w : Word d (s + m), (if P.live w then mass d (s + m) else 0) *
          ⟪v, Y (s + m) w⟫ ^ 2 ≤ B) :
    ∀ s < t, ∑ w : Word d t, (if P.live w then mass d t else 0) *
      ⟪v, echain P 𝔗 (toTM N 𝔗.k) (projAt P 𝔗 (toTM N 𝔗.k) u hg t v) u s t w -
        echain P 𝔗 (toTM N 𝔗.k) (projAt P 𝔗 (toTM N 𝔗.k) u hg t v) u (s + 1) t w⟫ ^ 2 ≤ B := by
  intro s hs
  set M := toTM N 𝔗.k with hMdef
  set Pr := projAt P 𝔗 M u hg t v with hPr
  set Y : (j : ℕ) → Word d j → EuclideanSpace ℝ (Fin r) :=
    fun j w => echain P 𝔗 M Pr u s j w - echain P 𝔗 M Pr u (s + 1) j w with hY
  have hYstep : ∀ j, s ≤ j → ∀ w : Word d (j + 1),
      Y (j + 1) w = tableStep P 𝔗 M (Fin.tail w) (w 0) (Y j (Fin.tail w)) := by
    intro j hj w
    simp only [hY, echain, if_neg (show ¬ (j + 1 < s) by omega),
      if_neg (show ¬ (j + 1 < s + 1) by omega), ContinuousLinearMap.id_apply, map_sub]
  set K := cutSub P 𝔗 M u hg s with hK
  have hPs : Pr s = K.starProjection := by simp only [hPr, projAt, if_pos hs, hK]
  have hYs : ∀ p, Y s p = preV P 𝔗 M u hg s p - K.starProjection (preV P 𝔗 M u hg s p) := by
    intro p
    simp only [hY]
    rw [echain_projAt P 𝔗 M u hg t v s s hs.le le_rfl p,
      echain_projAt P 𝔗 M u hg t v s (s + 1) (by omega) (by omega) p,
      if_neg (lt_irrefl s), if_pos (Nat.lt_succ_self s), ContinuousLinearMap.id_apply, ← hPr,
      hPs]
  have hYorth : ∀ p, Y s p ∈ Kᗮ := fun p => by
    rw [hYs]; exact K.sub_starProjection_mem_orthogonal _
  have hpre1 : ∀ p, ‖preV P 𝔗 M u hg s p‖ ≤ 1 :=
    norm_preV_le P 𝔗 M u hg (fun _ _ _ _ _ => hN _) hu s
  have hY1 : ∀ p, ‖Y s p‖ ≤ 1 := by
    intro p
    rw [hYs, ← Submodule.starProjection_orthogonal_val]
    exact (Submodule.norm_starProjection_apply_le _ _).trans (hpre1 p)
  have hΓ : ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
      (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2 ≤ g := by
    have hspec := (truncSub_spec (liveμ P s) (liveμ_nonneg P s) (preV P 𝔗 M u hg s) hg).2
    have hin : ∀ p p', ⟪Y s p, Y s p'⟫ = ⟪Y s p, preV P 𝔗 M u hg s p'⟫ := by
      intro p p'
      rw [hYs p', inner_sub_right]
      have : ⟪Y s p, K.starProjection (preV P 𝔗 M u hg s p')⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) (hYorth p)
      rw [this, sub_zero]
    calc ∑ p : Word d s, ∑ p' : Word d s, (if P.live p then mass d s else 0) *
          (if P.live p' then mass d s else 0) * ⟪Y s p, Y s p'⟫ ^ 2
        = ∑ p, liveμ P s p * ∑ p', liveμ P s p' * ⟪Y s p, preV P 𝔗 M u hg s p'⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [hin]; simp only [liveμ]; ring
      _ ≤ ∑ p, liveμ P s p * (g * 1) := by
          refine Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left ?_ (liveμ_nonneg P s p)
          refine (hspec _ (hYorth p)).trans (mul_le_mul_of_nonneg_left ?_ hg.le)
          nlinarith [hY1 p, norm_nonneg (Y s p)]
      _ = g * ∑ p, liveμ P s p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ g * 1 := mul_le_mul_of_nonneg_left (sum_liveμ_le hd1 P s) hg.le
      _ = g := mul_one _
  have h := hC s Y hYstep hY1 hΓ (t - s)
  rw [Nat.add_sub_cancel' hs.le] at h
  exact h

/-- **The projected product reads like the fully projected chain** on live histories of
length `t`, so the two level-`t` live norms agree. -/
theorem levelNormSq_proj_eq (hd : 2 ≤ d) (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) :
    (P.toTree hd).levelNormSq (readFn P 𝔗 u v N -
        readFn P 𝔗 (projAt P 𝔗 (toTM N 𝔗.k) u hg t v 0 u) v
          (fun κ => projAt P 𝔗 (toTM N 𝔗.k) u hg t v (κ.1 + 1) ∘L N κ ∘L
            projAt P 𝔗 (toTM N 𝔗.k) u hg t v κ.1)) t =
      (P.toTree hd).levelNormSq (fun t' w => ⟪v, tableAgg P 𝔗 u (toTM N 𝔗.k) t' w⟫ -
        ⟪v, echain P 𝔗 (toTM N 𝔗.k) (projAt P 𝔗 (toTM N 𝔗.k) u hg t v) u t t' w⟫) t := by
  have hlast : ∀ w : Word d t, P.live w →
      readFn P 𝔗 (projAt P 𝔗 (toTM N 𝔗.k) u hg t v 0 u) v
          (fun κ => projAt P 𝔗 (toTM N 𝔗.k) u hg t v (κ.1 + 1) ∘L N κ ∘L
            projAt P 𝔗 (toTM N 𝔗.k) u hg t v κ.1) t w =
        ⟪v, echain P 𝔗 (toTM N 𝔗.k) (projAt P 𝔗 (toTM N 𝔗.k) u hg t v) u t t w⟫ := by
    intro w hw
    unfold readFn
    rw [tableAgg_proj P 𝔗 N u hg t v t le_rfl w hw,
      echain_projAt P 𝔗 (toTM N 𝔗.k) u hg t v t t le_rfl le_rfl w, if_neg (lt_irrefl t),
      ContinuousLinearMap.id_apply]
    have hPt : projAt P 𝔗 (toTM N 𝔗.k) u hg t v t = (Submodule.span ℝ {v}).starProjection := by
      simp only [projAt, lt_irrefl, if_false, if_true]
    rw [hPt, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self v)]
  unfold DeletionTree.levelNormSq
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : P.live w
  · have h' : (P.toTree hd).live w := h
    rw [if_pos h', if_pos h']
    simp only [Pi.sub_apply]
    rw [hlast w h]
    rfl
  · have h' : ¬ (P.toTree hd).live w := h
    rw [if_neg h', if_neg h']

/-- The projected data are unit data inside the retained space. -/
theorem proj_unitData (hN : ∀ κ, ‖N κ‖ ≤ 1) (hu : ‖u‖ ≤ 1) (t : ℕ)
    {v : EuclideanSpace ℝ (Fin r)} (hv : ‖v‖ ≤ 1) :
    UnitData (projAt P 𝔗 (toTM N 𝔗.k) u hg t v 0 u) v
      (fun κ => projAt P 𝔗 (toTM N 𝔗.k) u hg t v (κ.1 + 1) ∘L N κ ∘L
        projAt P 𝔗 (toTM N 𝔗.k) u hg t v κ.1) := by
  set Pr := projAt P 𝔗 (toTM N 𝔗.k) u hg t v with hPr
  have hPrn : ∀ j, ‖Pr j‖ ≤ 1 := fun j => norm_projAt_le P 𝔗 (toTM N 𝔗.k) u hg t v j
  refine ⟨?_, hv, fun κ => ?_⟩
  · calc ‖Pr 0 u‖ ≤ 1 * ‖u‖ := (Pr 0).le_of_opNorm_le (hPrn 0) u
      _ ≤ 1 := by rw [one_mul]; exact hu
  · calc ‖Pr (κ.1 + 1) ∘L N κ ∘L Pr κ.1‖ ≤ ‖Pr (κ.1 + 1)‖ * (‖N κ‖ * ‖Pr κ.1‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (1 * 1) := by
          gcongr
          · exact hPrn _
          · exact hN κ
          · exact hPrn _
      _ = 1 := by norm_num

theorem projAt_mem_retained (t : ℕ) (v : EuclideanSpace ℝ (Fin r)) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin r)) :
    projAt P 𝔗 (toTM N 𝔗.k) u hg t v j x ∈
      (cutSup P 𝔗 (toTM N 𝔗.k) u hg t ⊔ Submodule.span ℝ {v} :
        Submodule ℝ (EuclideanSpace ℝ (Fin r))) := by
  unfold projAt
  split_ifs with h1 h2
  · exact Submodule.mem_sup_left
      (cutSub_le_cutSup P 𝔗 (toTM N 𝔗.k) u hg t j h1 (Submodule.starProjection_apply_mem _ x))
  · exact Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ x)
  · exact Submodule.zero_mem _

end RealSteps

section RealArith2

theorem finrank_arith {CS : ℕ} {X f : ℝ} (hX : 0 < X)
    (h : f * ((1 / (2 * X ^ (6 * CS + 4))) ^ 4) ^ 2 ≤ 1) : f ≤ (2 * X ^ (6 * CS + 4)) ^ 8 := by
  have hY : 0 < 2 * X ^ (6 * CS + 4) := by positivity
  set Y := 2 * X ^ (6 * CS + 4) with hYdef
  have e : ((1 / Y) ^ 4) ^ 2 = 1 / Y ^ 8 := by rw [← pow_mul, one_div_pow]
  rw [e, mul_one_div, div_le_one (by positivity)] at h
  exact h

theorem eta_arith {n t : ℕ} {η X : ℝ} (hη : 0 < η) (hX : X = ((n : ℝ) + t + 2) / η) :
    (∑ _s ∈ Finset.range t, (1 / X)) ^ 2 ≤ η ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hX0 : 0 < X := by rw [hX]; positivity
  have hXη : X * η = (n : ℝ) + t + 2 := by rw [hX]; field_simp
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [mul_one_div, div_le_iff₀ hX0]
  nlinarith

end RealArith2

section RealMain

open Classical in
theorem compress_real_proof (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 → ∀ (t : ℕ) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ (r : ℕ) (u v : EuclideanSpace ℝ (Fin r)) (A : TKey V d → Matrix (Fin r) (Fin r) ℚ),
        (∀ κ, IsContrQ (A κ)) → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        ∃ (D : ℕ) (u' v' : EuclideanSpace ℝ (Fin D))
          (M' : TKey V d → EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D)),
          UnitData u' v' M' ∧ (D : ℝ) ≤ (((Fintype.card V : ℝ) + t + 2) / η) ^ C ∧
          (P.toTree hd).levelNormSq
            (readFn P 𝔗 u v (fun κ => ratOp (A κ)) - readFn P 𝔗 u' v' M') t ≤ η ^ 2 := by
  obtain ⟨CS, hCUT⟩ := cut_sq_err hd a CJ k₀ ha hCJ
  refine ⟨48 * CS + 42, fun V _ _ P 𝔗 htc t η hη hη1 r u v A hA hu hv => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((Fintype.card V : ℝ) + t + 2) / η := ⟨_, rfl⟩
  have hXge : (Fintype.card V : ℝ) + t + 2 ≤ X := by
    rw [hX, le_div_iff₀ hη]; nlinarith
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hXn : (Fintype.card V : ℝ) + 2 ≤ X := by linarith
  have hXt : (t : ℝ) ≤ X := by linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 / (2 * X ^ (6 * CS + 4)) := ⟨_, rfl⟩
  have hε0 : (0 : ℝ) < 1 / (2 * X ^ 4) := by positivity
  have hε1 : 1 / (2 * X ^ 4) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hg : 0 < γ ^ 4 := by positivity
  set N : TKey V d → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    fun κ => ratOp (A κ) with hNdef
  have hN : ∀ κ, ‖N κ‖ ≤ 1 := fun κ => (hA κ).norm_le
  -- the error of each cut (CUTSQ)
  have hcut := echain_cut_le P 𝔗 N u hg hd1 hN hu t v
    (B := (1 / X) ^ 2) (fun s Y h1 h2 h3 m =>
      (hCUT V P 𝔗 htc r A hA v hv s Y h1 h2 (1 / (2 * X ^ 4)) γ hε0 hε1 hγ0.le h3 m).trans
        (by rw [hγ]; exact cut_arith hX2 hXn))
  -- telescoping (TELE)
  have htele := echain_tele hd P 𝔗 (toTM N 𝔗.k) (projAt P 𝔗 (toTM N 𝔗.k) u hg t v) u v t
    (fun _ => 1 / X) (fun _ => by positivity) hcut
  -- the retained space and BASIS
  obtain ⟨D, u', v', M', hD, hU', hread⟩ := exists_small_basis
    (cutSup P 𝔗 (toTM N 𝔗.k) u hg t ⊔ Submodule.span ℝ {v})
    (proj_unitData P 𝔗 N u hg hN hu t hv) (projAt_mem_retained P 𝔗 N u hg t v 0 u)
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    (fun κ x => projAt_mem_retained P 𝔗 N u hg t v (κ.1 + 1) _)
  refine ⟨D, u', v', M', hU', ?_, ?_⟩
  · -- the width
    have hfr : ∀ j, (Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j) : ℝ) ≤
        (2 * X ^ (6 * CS + 4)) ^ 8 := fun j =>
      finrank_arith hX0 (by rw [← hγ]; exact finrank_cutSub_mul_le P 𝔗 N u hg hd1 hN hu j)
    have e1 := finrank_retained_le P 𝔗 N u hg t v
    rw [← hD] at e1
    have e1' : (D : ℝ) ≤
        ((∑ j ∈ Finset.range t, Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j) : ℕ) : ℝ)
          + 1 := by exact_mod_cast e1
    have e2 : ((∑ j ∈ Finset.range t, Module.finrank ℝ (cutSub P 𝔗 (toTM N 𝔗.k) u hg j) : ℕ) :
        ℝ) ≤ t * (2 * X ^ (6 * CS + 4)) ^ 8 := by
      push_cast
      calc _ ≤ ∑ _j ∈ Finset.range t, (2 * X ^ (6 * CS + 4)) ^ 8 :=
            Finset.sum_le_sum fun j _ => hfr j
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hX]
    calc (D : ℝ) ≤ t * (2 * X ^ (6 * CS + 4)) ^ 8 + 1 := by linarith
      _ ≤ X ^ (48 * CS + 42) := dim_arith hX2 hXt
  · -- the error
    rw [hread P 𝔗, levelNormSq_proj_eq P 𝔗 N u hg hd t v]
    exact htele.trans (eta_arith hη hX)

end RealMain

end I5

end CritFPTAS
