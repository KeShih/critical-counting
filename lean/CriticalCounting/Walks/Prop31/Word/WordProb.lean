import CriticalCounting.Walks.Prop31.Word.Runs

/-!
# Walks Prop 3.1, lane L13: one word on the raw word space (B4.2.9–B4.2.11)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 791–812):

> In these estimates and the next paragraph, first work on the unconditioned raw walk for fixed
> `p` and word type, stopping at internal failure. Take unions over deterministic starting and
> ending times before paying the density `e^{2L²}`. In particular predictions never condition on
> future legality or the prescribed terminal dart. [...] Except on raw mass `e^{−cL⁴}`,
> `(Σ_{t<σ₀} b'_t)² ⪯ Σ_{t<σ₀} M_t^{2−r} Q_t + δ` (eq:predict) [...] The centered corrected summands
> are martingale differences of norm `O(M_t)`. [...] The squared centered sum is `⪯ Σ M_t² + δ`
> off the same exceptional mass. [...] Sum over the polynomially many runs by Cauchy–Schwarz.

Blueprint B4.2.9–B4.2.11 with the raw probability space of Rep-3: `Ω = Word d ℓ` with the raw law
`wordFilt d ℓ` (uniform slots, prefix filtration). The node data at departure `t` (ordinary flag
`o t`, parent and child vectors `Dv t`, `ev t i`, `β_t = b'_t`, `μ_t = M_t`) are `ℱ_t`-measurable
(they depend on the slots before `t`); runs start at deterministic times `k₀ < ℓ` and end at the
stopping time `runEnd`; the centred slot-corrected summands `ξ_t` are martingale differences
(L11 `word_isMartDiff`). L11's `predict_union` and `crossing_union` give the exceptional events
`predBad`, `crossBad` (all starts at once), and off them the deterministic bound of `Runs.lean`
applies.

## Main statements

* `runEnd_isStop`: the run end from a deterministic start is a stopping time.
* `predData`, `crossData`: L11's `PredictData`, `CrossData` for every start.
* `bad_prob_le`: `P_raw(predBad ∨ crossBad) ≤ ℓ(m+1)²(⌊log₂ℓ⌋+1)2^{−k} + ℓ(m'+1)·2·2^{−j}`.
* `word_good_bound`: off `predBad ∪ crossBad`, with at most `N` exceptional departures and
  `M_t^{2−r} Q_t ≤ R_t` on the runs, the bound of `word_det_bound` holds with
  `A_p = 384k(m+1)²`, `B_p = 2ℓ²η_p²`, `A_c = 18C_ξ²j²`.

## Deviations
Vectors live in `EuclideanSpace ℂ ι'` (the concrete `ℋ_s` is mapped there by L6's isometry `toE`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting.Walks.Prop31.Predict CriticalCounting.Walks.Prop31.Predict.FinFilt

variable {d ℓ : ℕ} (hd : 0 < d) {ι' : Type*} [Fintype ι']

local notation "Ωw" => Fin ℓ → Fin d
local notation "Fw" => wordFilt d ℓ hd

/-- The slot of the raw word at departure `t` (`0` beyond the length; never used there). -/
def slotW (t : ℕ) (ω : Fin ℓ → Fin d) : Fin d := if h : t < ℓ then ω ⟨t, h⟩ else ⟨0, hd⟩

variable (o : ℕ → (Fin ℓ → Fin d) → Prop) [∀ t, DecidablePred (o t)]

/-- The run end from the start `k₀`, for the raw word `ω`. -/
abbrev tauR (k₀ : ℕ) (ω : Fin ℓ → Fin d) : ℕ := runEnd ℓ (fun t => o t ω) k₀

variable {o}

lemma runEnd_le_iff {k₀ t : ℕ} (ω : Fin ℓ → Fin d) :
    tauR o k₀ ω ≤ t ↔ ∃ s ≤ t, s = ℓ ∨ (k₀ ≤ s ∧ ¬ o s ω) := by
  unfold tauR runEnd hitTime
  exact Nat.find_le_iff _ _

/-- **The run end is a stopping time** (for adapted ordinary flags). -/
lemma runEnd_isStop (ho : ∀ t, (Fw).Meas t (o t)) (k₀ : ℕ) : (Fw).IsStop (tauR o k₀) := by
  intro t ω ω' h
  rw [runEnd_le_iff, runEnd_le_iff]
  have hs : ∀ s ≤ t, (o s ω ↔ o s ω') := fun s hs => by
    rw [(ho s).mono hs ω ω' h]
  constructor
  · rintro ⟨s, hst, hs'⟩
    refine ⟨s, hst, ?_⟩
    rcases hs' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.1, fun h2 => h1.2 ((hs s hst).2 h2)⟩
  · rintro ⟨s, hst, hs'⟩
    refine ⟨s, hst, ?_⟩
    rcases hs' with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.1, fun h2 => h1.2 ((hs s hst).1 h2)⟩

lemma lt_of_mem_tauR {k₀ t : ℕ} {ω : Fin ℓ → Fin d} (h : t < tauR o k₀ ω) : t < ℓ :=
  lt_of_lt_of_le h (runEnd_le k₀)

lemma ord_of_mem_tauR {k₀ t : ℕ} {ω : Fin ℓ → Fin d} (h1 : k₀ ≤ t) (h : t < tauR o k₀ ω) :
    o t ω :=
  ord_of_mem_run (o := fun t => o t ω) h1 h

/-! ### The prediction data -/

variable (β μ : ℕ → (Fin ℓ → Fin d) → ℝ) {Cβ CM : ℝ}

/-- L11's `PredictData` for the run from `k₀`, with `β = b'` and `μ = M`. -/
lemma predData (ho : ∀ t, (Fw).Meas t (o t)) (hβm : ∀ t, (Fw).Meas t (β t))
    (hμm : ∀ t, (Fw).Meas t (μ t)) (hβ0 : ∀ t ω, t < ℓ → o t ω → 0 ≤ β t ω)
    (hμ0 : ∀ t ω, 0 ≤ μ t ω) (hβμ : ∀ t ω, t < ℓ → o t ω → β t ω ≤ Cβ * μ t ω)
    (hμC : ∀ t ω, t < ℓ → o t ω → μ t ω ≤ CM) (hCβ : 0 < Cβ) (k₀ : ℕ) :
    PredictData (Fw) ℓ (tauR o k₀) k₀ β μ Cβ CM where
  stop := runEnd_isStop hd ho k₀
  le_T _ := runEnd_le k₀
  β_meas := hβm
  μ_meas := hμm
  β_nonneg t ω h1 h2 := hβ0 t ω (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2)
  μ_nonneg t ω _ _ := hμ0 t ω
  β_le t ω h1 h2 := hβμ t ω (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2)
  μ_le t ω h1 h2 := hμC t ω (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2)
  Cβ_pos := hCβ

/-! ### The crossing data -/

variable (Dv : ℕ → (Fin ℓ → Fin d) → EuclideanSpace ℂ ι')
  (ev : ℕ → (Fin ℓ → Fin d) → Fin d → EuclideanSpace ℂ ι')

/-- The centred slot-corrected summand `ξ_t = s_t(j_t) − E_j s_t(j)` of the raw word. -/
def xiW (t : ℕ) (ω : Fin ℓ → Fin d) : EuclideanSpace ℂ ι' :=
  xiV (fun t => Dv t ω) (fun t => ev t ω) (fun t => slotW hd t ω) t

lemma real_smul_eq (c : ℝ) (x : EuclideanSpace ℂ ι') : c • x = (c : ℂ) • x := by
  ext i; simp [Complex.real_smul]

/-- `ξ_t` is a martingale difference (L11 `word_isMartDiff`). -/
lemma xiW_mart (hDm : ∀ t, (Fw).Meas t (Dv t)) (hem : ∀ t, (Fw).Meas t (ev t)) {t : ℕ}
    (ht : t < ℓ) : IsMartDiff ℂ (Fw) t (xiW hd Dv ev t) := by
  have h := word_isMartDiff (𝕜 := ℂ) hd ht (fun j ω => slotCorr d (Dv t ω) (ev t ω) j)
    (fun j => ((hDm t).comp₂ (hem t) (fun a b => slotCorr d a b j)))
  convert h using 2 with ω
  simp only [xiW, xiV, meanV, slotW, dif_pos ht, real_smul_eq, Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- The constant of `‖ξ_t‖ ≤ C_ξ M_t`. -/
def cXi (d : ℕ) (C : ℝ) : ℝ := 2 * (1 + 2 * |kappa d| + d) * C

lemma norm_slotCorr_le' {D : EuclideanSpace ℂ ι'} {e : Fin d → EuclideanSpace ℂ ι'} {C m : ℝ}
    (hD : ‖D‖ ≤ C * m) (he : ∀ i, ‖e i‖ ≤ C * m) (j : Fin d) :
    ‖slotCorr d D e j‖ ≤ (1 + 2 * |kappa d| + d) * (C * m) := by
  refine (norm_slotCorr_le D e j).trans ?_
  have h1 : ∑ i : Fin d, ‖e i‖ ≤ d * (C * m) := by
    refine (sum_le_sum fun i _ => he i).trans ?_
    simp
  have hk := abs_nonneg (kappa d)
  have hj := he j
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 1 + |kappa d|),
    mul_le_mul_of_nonneg_left hj hk]

lemma norm_xiV_le {Dv' : ℕ → EuclideanSpace ℂ ι'} {ev' : ℕ → Fin d → EuclideanSpace ℂ ι'}
    {j : ℕ → Fin d} {C m : ℝ} {t : ℕ} (hm : 0 ≤ C * m) (hD : ‖Dv' t‖ ≤ C * m)
    (he : ∀ i, ‖ev' t i‖ ≤ C * m) : ‖xiV Dv' ev' j t‖ ≤ cXi d C * m := by
  have hs := fun j' => norm_slotCorr_le' hD he j'
  have hK : 0 ≤ (1 + 2 * |kappa d| + d) * (C * m) := by positivity
  have hmean : ‖meanV Dv' ev' t‖ ≤ (1 + 2 * |kappa d| + d) * (C * m) := by
    unfold meanV
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · subst h0; simpa using hK
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hpos
    rw [inv_mul_le_iff₀ hd']
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun j' _ => hs j').trans ?_
    simp [mul_comm]
  unfold xiV cXi
  refine (norm_sub_le _ _).trans ?_
  nlinarith [hs (j t)]

/-- L11's `CrossData` for the run from `k₀`, with `ξ = xiW` and `μ = M`. -/
lemma crossData (ho : ∀ t, (Fw).Meas t (o t)) (hDm : ∀ t, (Fw).Meas t (Dv t))
    (hem : ∀ t, (Fw).Meas t (ev t)) (hμm : ∀ t, (Fw).Meas t (μ t)) (hμ0 : ∀ t ω, 0 ≤ μ t ω)
    {C : ℝ} (hC : 0 < C) (hμC : ∀ t ω, t < ℓ → o t ω → μ t ω ≤ CM)
    (hD : ∀ t ω, t < ℓ → o t ω → ‖Dv t ω‖ ≤ C * μ t ω)
    (he : ∀ t ω i, t < ℓ → o t ω → ‖ev t ω i‖ ≤ C * μ t ω) (k₀ : ℕ) : CrossData ℂ (Fw) ℓ (tauR o k₀) k₀ (xiW hd Dv ev) μ (cXi d C) CM where
  stop := runEnd_isStop hd ho k₀
  le_T _ := runEnd_le k₀
  mart t ht := xiW_mart hd Dv ev hDm hem ht
  μ_meas := hμm
  μ_nonneg t ω _ _ := hμ0 t ω
  μ_le t ω h1 h2 := hμC t ω (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2)
  ξ_le t ω h1 h2 := norm_xiV_le (mul_nonneg hC.le (hμ0 t ω))
    (hD t ω (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2))
    (fun i => he t ω i (lt_of_mem_tauR h2) (ord_of_mem_tauR h1 h2))
  C_pos := by unfold cXi; have := abs_nonneg (kappa d); positivity

/-! ### The exceptional events and the bound off them -/

variable (o)

/-- The prediction fails for some start (L11 `predict_union`'s event). -/
def predBad (Cβ CM η r : ℝ) (k : ℕ) (ω : Fin ℓ → Fin d) : Prop :=
  ∃ k₀ ∈ range ℓ, 384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2 *
    ∑ t ∈ Ico k₀ (tauR o k₀ ω), μ t ω ^ (2 - r) * (Fw).predQ (tauR o k₀) β μ r t ω +
      2 * (ℓ : ℝ) ^ 2 * η ^ 2 < (∑ t ∈ Ico k₀ (tauR o k₀ ω), β t ω) ^ 2

/-- The crossing bound fails for some start (L11 `crossing_union`'s event). -/
def crossBad (C η : ℝ) (jc : ℕ) (ω : Fin ℓ → Fin d) : Prop :=
  ∃ k₀ ∈ range ℓ, 18 * cXi d C ^ 2 * jc ^ 2 * (∑ t ∈ Ico k₀ (tauR o k₀ ω), μ t ω ^ 2 + η) <
    ‖∑ t ∈ Ico k₀ (tauR o k₀ ω), xiW hd Dv ev t ω‖ ^ 2

variable {o}

lemma prob_or_le {A B : (Fin ℓ → Fin d) → Prop} : (Fw).prob (fun ω => A ω ∨ B ω) ≤
    (Fw).prob A + (Fw).prob B := by
  classical
  unfold FinFilt.prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := (Fw).p_pos ω
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB, this.le]

/-- **The exceptional raw mass** of one word type (B4.2.9 + B4.2.10, all starts). -/
theorem bad_prob_le (ho : ∀ t, (Fw).Meas t (o t)) (hβm : ∀ t, (Fw).Meas t (β t))
    (hμm : ∀ t, (Fw).Meas t (μ t)) (hDm : ∀ t, (Fw).Meas t (Dv t))
    (hem : ∀ t, (Fw).Meas t (ev t)) (hβ0 : ∀ t ω, t < ℓ → o t ω → 0 ≤ β t ω)
    (hμ0 : ∀ t ω, 0 ≤ μ t ω) (hβμ : ∀ t ω, t < ℓ → o t ω → β t ω ≤ Cβ * μ t ω)
    (hμC : ∀ t ω, t < ℓ → o t ω → μ t ω ≤ CM) (hCβ : 0 < Cβ) {C : ℝ} (hC : 0 < C)
    (hD : ∀ t ω, t < ℓ → o t ω → ‖Dv t ω‖ ≤ C * μ t ω)
    (he : ∀ t ω i, t < ℓ → o t ω → ‖ev t ω i‖ ≤ C * μ t ω) {η r : ℝ} (hη : 0 < η) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) {k : ℕ} (hk : 1 ≤ k) (jc : ℕ) :
    (Fw).prob (fun ω => predBad hd o β μ Cβ CM η r k ω ∨ crossBad hd o μ Dv ev C η jc ω) ≤
      ℓ * (((binCount η Cβ CM : ℝ) + 1) ^ 2 * (Nat.log 2 ℓ + 1) * (1 / 2 : ℝ) ^ k) +
      ℓ * ((crossLevels η CM ℓ + 1) * (2 * (1 / 2 : ℝ) ^ jc)) := by
  refine prob_or_le hd |>.trans (add_le_add ?_ ?_)
  · exact predict_union (fun k₀ => predData hd β μ ho hβm hμm hβ0 hμ0 hβμ hμC hCβ k₀) hη hr1 hr2 hk
  · exact crossing_union (fun k₀ => crossData hd μ Dv ev ho hDm hem hμm hμ0 hC hμC hD he k₀) hη jc

/-- **B4.2.11 (one word)** off the exceptional events. -/
theorem word_good_bound {Cβ CM C η r cm : ℝ} {k jc N : ℕ} (R : ℕ → ℝ) (ω : Fin ℓ → Fin d)
    (hgood : ¬ (predBad hd o β μ Cβ CM η r k ω ∨ crossBad hd o μ Dv ev C η jc ω))
    (htele : ∀ t, t + 1 < ℓ → ev t ω (slotW hd t ω) = Dv (t + 1) ω)
    (hμ0 : ∀ t, 0 ≤ μ t ω) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hmean : ∀ t, t < ℓ → o t ω → ‖meanV (fun t => Dv t ω) (fun t => ev t ω) t‖ ≤ cm * β t ω)
    (hD : ∀ t, t < ℓ → ‖Dv t ω‖ ≤ C * μ t ω) (he : ∀ t i, t < ℓ → ‖ev t ω i‖ ≤ C * μ t ω)
    (hR : ∀ k₀ ∈ starts ℓ (fun t => o t ω), ∀ t ∈ Ico k₀ (tauR o k₀ ω),
      μ t ω ^ (2 - r) * (Fw).predQ (tauR o k₀) β μ r t ω ≤ R t)
    (Tb : ℕ) (hTb : ∀ t, Tb ≤ t → t < ℓ → ¬ o t ω ∧
      depV (fun t => Dv t ω) (fun t => ev t ω) (fun t => slotW hd t ω) t = 0)
    (hN : ((range ℓ).filter (fun t => ¬ o t ω ∧ t < Tb)).card ≤ N) :
    ‖∑ t ∈ range ℓ, depV (fun t => Dv t ω) (fun t => ev t ω) (fun t => slotW hd t ω) t‖ ^ 2 ≤
      6 * (N + 1) * (cm ^ 2 * (384 * k * ((binCount η Cβ CM : ℝ) + 1) ^ 2) *
          ∑ t ∈ (range ℓ).filter (fun t => o t ω), R t +
        ((1 + d) ^ 2 * C ^ 2 + 18 * cXi d C ^ 2 * jc ^ 2 + 4 * kappa d ^ 2 * C ^ 2) *
          ∑ t ∈ range ℓ, μ t ω ^ 2 +
        (N + 1) * (cm ^ 2 * (2 * (ℓ : ℝ) ^ 2 * η ^ 2) + 18 * cXi d C ^ 2 * jc ^ 2 * η)) := by
  have hp : ¬ predBad hd o β μ Cβ CM η r k ω := fun h => hgood (Or.inl h)
  have hc : ¬ crossBad hd o μ Dv ev C η jc ω := fun h => hgood (Or.inr h)
  have hsub : ∀ k₀ ∈ starts ℓ (fun t => o t ω), k₀ ∈ range ℓ := fun k₀ hk =>
    (mem_filter.1 hk).1
  refine word_det_bound ℓ (fun t => o t ω) hd _ _ _ (fun t => β t ω) (fun t => μ t ω)
    (fun k₀ t => (Fw).predQ (tauR o k₀) β μ r t ω) R htele hμ0 hC
    (by positivity) hη (by positivity) hmean hD he ?_ hR ?_ Tb hTb hN (by positivity)
  · intro k₀ hk
    by_contra hlt
    exact hp ⟨k₀, hsub k₀ hk, lt_of_not_ge hlt⟩
  · intro k₀ hk
    by_contra hlt
    exact hc ⟨k₀, hsub k₀ hk, lt_of_not_ge hlt⟩

end CriticalCounting.Walks.Prop31.Word
