import CriticalCounting.Walks.Ising.RatioQ

/-!
# Walks/Ising/RatioBound: the insertion ratio is `1 + t_e E_before[σ_u σ_v] ∈ [1 − 1/d, 1 + 1/d]`

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2
(`paper/critical-counting-walks.tex`, lines ~88–89):

> Insert one edge `e = uv` at a time, starting with the empty edge set. The ratio for the new
> edge is `1 + t_e E_before[σ_u σ_v] ∈ [1−1/d, 1+1/d]`.

combined with Lemma 2.1 (the ratio is `1 + Q_{c₀b₀} [F_{b₀}({x})]_{c₀}`), in the insertion form of
`RatioInsert.lean` / `RatioFront.lean` / `RatioQ.lean`; and, from the paragraph "The walk"
(line ~97): "A closed sequence of turns has probability equal to the product of the edge weights."

## Definitions

* `spinProd H e₀ σ = σ_u σ_v` for the endpoints `u = fst e₀`, `v = snd e₀`.
* `corrBefore H e₀ = E_before[σ_u σ_v]`: the expectation of `σ_u σ_v` under the Ising weights
  `∏_e (1 + t_e σσ)` of the graph before the insertion (`withoutEdge H e₀`, i.e. `t_{e₀} = 0`).
  It is `0` if the total weight vanishes (Lean's `x / 0 = 0`; this does not happen for
  `|t_e| ≤ 1/d`, `d ≥ 2`).

## Main results

* `portNet_closed_turns`: for a closed sequence of allowed turns `b = π₀ → ⋯ → π_k → b` in the
  port network, `Q_{π_k b} ∏ Q_{π_i π_{i+1}} = ∏ w_{π_i}`; `portNet_Q_ge_of_ne_zero`: every
  allowed turn has `Q ≥ 1/d`.
* `Z_eq_withoutEdge_mul`: `Z_I(H) = Z_I(H with t_{e₀} = 0) · (1 + t_{e₀} E_before[σ_u σ_v])`
  whenever `|t_e| ≤ 1` for every edge; `abs_corrBefore_le`: `|E_before[σ_u σ_v]| ≤ 1`.
* `portNet_ratio_insert_front_eq`: the ratio (2.5) of the insertion of `e₀` (front-swapped ports)
  equals `1 + t_{e₀} E_before[σ_u σ_v]`; `portNet_ratio_insert_front_mem`: it lies in
  `[1 − 1/d, 1 + 1/d]` (`d = Δ − 1`), in fact `|ratio − 1| ≤ |t_{e₀}|`.
* `insRatio_eq`, `abs_insRatio_sub_one_le`, `insRatio_mem`: the same for the `k`-th insertion of
  the telescoping product (`RatioFront.lean`), and `insNetQ_ratio_eq`, `insNetQ_ratio_mem` for
  the cast of the rational insertion network (`RatioQ.lean`).

## Deviations

* "`E_before`" is the expectation under the normalized Ising weights of the graph with
  `t_{e₀} = 0` (the paper's graph before inserting `e`, see `RatioInsert.lean`).
* The paper's bound `[1 − 1/d, 1 + 1/d]` is proved in the slightly stronger form
  `|ratio − 1| ≤ |t_{e₀}|`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

section Corr

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (H : WeightedMultigraph V E) (e₀ : E)

/-- The product of the spins at the endpoints of `e₀`. -/
def spinProd (σ : V → Bool) : ℝ := spin (σ (H.fst e₀)) * spin (σ (H.snd e₀))

/-- The correlation `E_before[σ_u σ_v]` of the endpoints of `e₀` in the graph before inserting
`e₀` (`t_{e₀} = 0`). -/
def corrBefore : ℝ :=
  (∑ σ : V → Bool, spinProd H e₀ σ * ∏ e, (withoutEdge H e₀).edgeFactor σ e) /
    ∑ σ : V → Bool, ∏ e, (withoutEdge H e₀).edgeFactor σ e

lemma abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

lemma abs_spinProd (σ : V → Bool) : |spinProd H e₀ σ| = 1 := by
  rw [spinProd, abs_mul, abs_spin, abs_spin, one_mul]

lemma edgeFactor_withoutEdge_self (σ : V → Bool) : (withoutEdge H e₀).edgeFactor σ e₀ = 1 := by
  simp [edgeFactor, withoutEdge]

lemma edgeFactor_withoutEdge_of_ne (σ : V → Bool) {e : E} (he : e ≠ e₀) :
    (withoutEdge H e₀).edgeFactor σ e = H.edgeFactor σ e := by
  simp only [edgeFactor, withoutEdge, Function.update_of_ne he]

/-- The weight of a configuration factors as `(1 + t_{e₀} σ_u σ_v)` times the weight before. -/
lemma prod_edgeFactor_eq (σ : V → Bool) :
    ∏ e, H.edgeFactor σ e =
      (1 + H.t e₀ * spinProd H e₀ σ) * ∏ e, (withoutEdge H e₀).edgeFactor σ e := by
  rw [← mul_prod_erase univ _ (mem_univ e₀), ← mul_prod_erase univ _ (mem_univ e₀),
    edgeFactor_withoutEdge_self, one_mul]
  congr 1
  · simp only [edgeFactor, spinProd]; ring
  · exact prod_congr rfl fun e he => (edgeFactor_withoutEdge_of_ne H e₀ σ (ne_of_mem_erase he)).symm

lemma withoutEdge_t_abs (h1 : ∀ e, |H.t e| ≤ 1) (e : E) : |(withoutEdge H e₀).t e| ≤ 1 := by
  by_cases he : e = e₀
  · subst he; simp [withoutEdge]
  · change |Function.update H.t e₀ 0 e| ≤ 1
    rw [Function.update_of_ne he]; exact h1 e

/-- `|E_before[σ_u σ_v]| ≤ 1` (for `|t_e| ≤ 1`, so that all weights are nonnegative). -/
theorem abs_corrBefore_le (h1 : ∀ e, |H.t e| ≤ 1) : |corrBefore H e₀| ≤ 1 := by
  have hW : ∀ σ : V → Bool, 0 ≤ ∏ e, (withoutEdge H e₀).edgeFactor σ e := fun σ =>
    prod_nonneg fun e _ => (withoutEdge H e₀).edgeFactor_nonneg (withoutEdge_t_abs H e₀ h1 e)
  have hnum : |∑ σ : V → Bool, spinProd H e₀ σ * ∏ e, (withoutEdge H e₀).edgeFactor σ e| ≤
      ∑ σ : V → Bool, ∏ e, (withoutEdge H e₀).edgeFactor σ e := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun σ _ => ?_))
    rw [abs_mul, abs_spinProd, one_mul, abs_of_nonneg (hW σ)]
  have hden : 0 ≤ ∑ σ : V → Bool, ∏ e, (withoutEdge H e₀).edgeFactor σ e :=
    sum_nonneg fun σ _ => hW σ
  rw [corrBefore, abs_div, abs_of_nonneg hden]
  exact div_le_one_of_le₀ hnum hden

/-- **The insertion identity in spin form.** `Z_I(H) = Z_I(before) · (1 + t_{e₀} E_before[σ_uσ_v])`
(for `|t_e| ≤ 1`). -/
theorem Z_eq_withoutEdge_mul (h1 : ∀ e, |H.t e| ≤ 1) :
    H.Z = (withoutEdge H e₀).Z * (1 + H.t e₀ * corrBefore H e₀) := by
  set P := fun σ : V → Bool => ∏ e, (withoutEdge H e₀).edgeFactor σ e with hP
  set D := ∑ σ : V → Bool, P σ with hD
  set A := ∑ σ : V → Bool, spinProd H e₀ σ * P σ with hA
  have hW : ∀ σ : V → Bool, 0 ≤ P σ := fun σ =>
    prod_nonneg fun e _ => (withoutEdge H e₀).edgeFactor_nonneg (withoutEdge_t_abs H e₀ h1 e)
  have hAD : |A| ≤ D := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun σ _ => ?_))
    rw [abs_mul, abs_spinProd, one_mul, abs_of_nonneg (hW σ)]
  have hZ : H.Z = ((2 : ℝ) ^ Fintype.card V)⁻¹ * (D + H.t e₀ * A) := by
    have hsum : D + H.t e₀ * A = ∑ σ : V → Bool, ∏ e, H.edgeFactor σ e := by
      rw [hD, hA, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ => ?_
      rw [prod_edgeFactor_eq H e₀ σ]
      ring
    rw [Z, hsum]
  have hZ' : (withoutEdge H e₀).Z = ((2 : ℝ) ^ Fintype.card V)⁻¹ * D := rfl
  have hcorr : corrBefore H e₀ = A / D := rfl
  rw [hZ, hZ', hcorr]
  by_cases hD0 : D = 0
  · have hA0 : A = 0 := abs_nonpos_iff.1 (hD0 ▸ hAD)
    rw [hD0, hA0]; ring
  · field_simp

end Corr

/-! ### Closed sequences of turns -/

section Closed

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

open CriticalCounting.Ising.WalkNorm in
/-- **"A closed sequence of turns has probability equal to the product of the edge weights."**
(§2, "The walk".)  For darts `b = π₀, π₁, …, π_k` with allowed turns `π_i → π_{i+1}` and the
closing turn `π_k → b` allowed, `Q_{π_k b} ∏_i Q_{π_i π_{i+1}} = ∏_i w_{π_i}`. -/
theorem portNet_closed_turns (hΔ : 2 ≤ Δ) (b : XDart V E Δ) (m : List (XDart V E Δ))
    (hchain : (b :: m).IsChain fun x y => (portNet H pf ps).Q x y ≠ 0)
    (hclose : (portNet H pf ps).Q ((b :: m).getLast (List.cons_ne_nil b m)) b ≠ 0) :
    (portNet H pf ps).Q ((b :: m).getLast (List.cons_ne_nil b m)) b *
        (portNet H pf ps).qprod (b :: m) = ((b :: m).map w).prod := by
  have hw : IsWord H pf ps univ b m :=
    isWord_of_chain H pf ps b m
      (hchain.imp fun x y hxy => (link_iff_Q_ne_zero H pf ps hΔ x y).2 hxy)
      fun f _ => by simp [Present]
  set c := (b :: m).getLast (List.cons_ne_nil b m) with hc
  have hQ : (portNet H pf ps).Q c b = w b * h b / h c := by
    rw [portNet_Q_eq, if_pos ((portNet_Q_ne_zero_iff H pf ps hΔ c b).1 hclose)]
  rw [qprod_eq_wordProb, wordProb_eq H pf ps hΔ univ b m hw, hQ, ← hc, List.map_cons,
    List.prod_cons, wordWeight]
  have hbpos := (h_pos hΔ b).ne'
  have hcpos := (h_pos hΔ c).ne'
  field_simp

/-- **"Every allowed turn has probability at least `1/d`"** (§2, "The walk"; `d = Δ − 1`). -/
theorem portNet_Q_ge_of_ne_zero (hΔ : 2 ≤ Δ) {a b : XDart V E Δ}
    (hq : (portNet H pf ps).Q a b ≠ 0) : 1 / dR Δ ≤ (portNet H pf ps).Q a b := by
  have hs : Step H pf ps univ a b := (step_univ_iff H pf ps).2
    ((portNet_Q_ne_zero_iff H pf ps hΔ a b).1 hq)
  exact inv_le_proposal H pf ps hΔ univ a b hs

end Closed

/-! ### The insertion ratio -/

section Ratio

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Δ : ℕ}
variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)

lemma abs_le_one_of_le_inv_dR (hΔ : 3 ≤ Δ) {s : ℝ} (hs : |s| ≤ 1 / dR Δ) : |s| ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ dR Δ := by
    unfold dR; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have : 1 / dR Δ ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

variable (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

include hΔ hinj ht

/-- **The insertion ratio is `1 + t_{e₀} E_before[σ_u σ_v]`** (Lemma 2.1 in insertion form, with
the front-swapped ports of `RatioFront.lean`). -/
theorem portNet_ratio_insert_front_eq (e₀ : E) :
    (portNet H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)).ratio
        (H.fst e₀, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) = 1 + H.t e₀ * corrBefore H e₀ := by
  obtain ⟨h, hpos⟩ := portNet_ratio_insert_front H pf ps hΔ hinj ht e₀
  have hZ := Z_eq_withoutEdge_mul H e₀ fun e => abs_le_one_of_le_inv_dR hΔ (ht e)
  rw [hZ, mul_comm ((withoutEdge H e₀).Z)] at h
  exact mul_right_cancel₀ hpos.ne' h

/-- **`|ratio − 1| ≤ |t_{e₀}|`.** -/
theorem abs_portNet_ratio_insert_front_sub_one_le (e₀ : E) :
    |(portNet H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)).ratio
        (H.fst e₀, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) - 1| ≤ |H.t e₀| := by
  rw [portNet_ratio_insert_front_eq H pf ps hΔ hinj ht e₀, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (abs_corrBefore_le H e₀ fun e => abs_le_one_of_le_inv_dR hΔ (ht e))

/-- **The insertion ratio lies in `[1 − 1/d, 1 + 1/d]`** (`d = Δ − 1`). -/
theorem portNet_ratio_insert_front_mem (e₀ : E) :
    1 - 1 / dR Δ ≤ (portNet H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)).ratio
        (H.fst e₀, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) ∧
    (portNet H (frontPf H.fst pf e₀) (frontPs H.fst H.snd pf ps e₀)).ratio
        (H.fst e₀, ⟨0, by omega⟩) (Sum.inr e₀, false)
        (Sum.inl (H.fst e₀, ⟨0, by omega⟩), true) ≤ 1 + 1 / dR Δ := by
  have h := (abs_portNet_ratio_insert_front_sub_one_le H pf ps hΔ hinj ht e₀).trans (ht e₀)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Ratio

/-! ### The insertions of the telescoping product -/

section Prefix

variable {V : Type*} [Fintype V] [DecidableEq V] {m Δ : ℕ}
variable (H : WeightedMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ)

lemma prefixGraph_succ_t_self (k : Fin m) : (prefixGraph H (k + 1)).t k = H.t k := by
  change (if (k : ℕ) < k + 1 then H.t k else 0) = H.t k
  rw [if_pos (Nat.lt_succ_self _)]

variable (hΔ : 3 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)

include hΔ hinj ht

/-- **The `k`-th insertion ratio is `1 + t_k E_k[σ_u σ_v]`**, the correlation taken in the graph
after the insertions `0, …, k − 1` (`withoutEdge (prefixGraph H (k+1)) k = prefixGraph H k`). -/
theorem insRatio_eq (k : Fin m) :
    insRatio H pf ps (by omega) k = 1 + H.t k * corrBefore (prefixGraph H (k + 1)) k := by
  have h := portNet_ratio_insert_front_eq (prefixGraph H (k + 1)) pf ps hΔ hinj
    (prefixGraph_t_abs H ht (by omega) (k + 1)) k
  rw [prefixGraph_succ_t_self] at h
  exact h

/-- `|insRatio k − 1| ≤ |t_k|`. -/
theorem abs_insRatio_sub_one_le (k : Fin m) :
    |insRatio H pf ps (by omega) k - 1| ≤ |H.t k| := by
  have h := abs_portNet_ratio_insert_front_sub_one_le (prefixGraph H (k + 1)) pf ps hΔ hinj
    (prefixGraph_t_abs H ht (by omega) (k + 1)) k
  rw [prefixGraph_succ_t_self] at h
  exact h

/-- **The `k`-th insertion ratio lies in `[1 − 1/d, 1 + 1/d]`.** -/
theorem insRatio_mem (k : Fin m) :
    1 - 1 / dR Δ ≤ insRatio H pf ps (by omega) k ∧ insRatio H pf ps (by omega) k ≤ 1 + 1 / dR Δ := by
  have h := (abs_insRatio_sub_one_le H pf ps hΔ hinj ht k).trans (ht k)
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Prefix

/-! ### The rational insertion networks -/

section Rational

variable {V : Type*} [Fintype V] [DecidableEq V] {m Δ : ℕ}
variable (G : QMultigraph V (Fin m)) (pf ps : Fin m → Fin Δ)
  (hΔ : 3 ≤ Δ) (hinj : Function.Injective (G.toReal.endPort pf ps))
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ hinj ht

/-- The ratio of the cast `k`-th rational insertion network is `1 + t_k E_k[σ_u σ_v]`. -/
theorem insNetQ_ratio_eq (k : Fin m) :
    ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) =
      1 + (G.t k : ℝ) * corrBefore (prefixGraph G.toReal (k + 1)) k := by
  rw [insNetQ_ratio, insRatio_eq G.toReal pf ps hΔ hinj (toReal_t_abs G ht) k]
  rfl

/-- The ratio of the cast `k`-th rational insertion network lies in `[1 − 1/d, 1 + 1/d]`, and
`|ratio − 1| ≤ |t_k|`. -/
theorem insNetQ_ratio_mem (k : Fin m) :
    |((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) - 1| ≤ |(G.t k : ℝ)| ∧
    1 - 1 / dR Δ ≤ ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio
        (insPort G (by omega) k) (insArr k) (insDep G (by omega) k) ∧
    ((insNetQ G pf ps k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G (by omega) k) (insArr k)
        (insDep G (by omega) k) ≤ 1 + 1 / dR Δ := by
  rw [insNetQ_ratio]
  exact ⟨abs_insRatio_sub_one_le G.toReal pf ps hΔ hinj (toReal_t_abs G ht) k,
    insRatio_mem G.toReal pf ps hΔ hinj (toReal_t_abs G ht) k⟩

end Rational

end CriticalCounting.Walks.Ising
