import CritFPTAS.SCPhi2Vals
import CritFPTAS.SCWordsRun

/-!
# D6 round 3: the integrated (W8) run factor in D6-VALS (`SCPhi3Vals`)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  Versioned definitions alongside v2
`SCPhi2Vals` (never edited).  This module is **sorry-free**.

## D3-6 (R-W3-1): the run factor by its closed formula, and the check of `Vals2`

W3X-VERDICT §5.2 item 9: "**Run factor (R-W3-1).** Defined by the closed formula
`(−1)^a V_u ∏A(S_j)/Z_a(β) × end factor`. The probe Lean already does this. D coefficients are then
description-only at every formal position"; derivation A §2.3 (i): "The integrated success factor is
therefore `F_a := (−1)^a V_{x₀} [∏_{j≤a}A(S_j)/Z_a(β)] Σ_B c_B(V_{x_{a+2}})∏_{z∈B}Y_{x_{a+1},z}` …
Exhaustion is the same with `a − 1` integrated pivots"; `words.md:104`: "Integrate the `a`
intervening pivots with all other spins held fixed. This replaces their vacancy product by the
reciprocal of the partition function of the intervening path with vacant ends and given sides."

* `RunW`: the data of one run — the vacancy site `x₀ = u`, the **integrated** pivots `x₁ … x_b`, the
  kind (success: `a = b`; exhaustion: `a = b + 1`, the last pivot unresolved) and the end factor `T`
  (success: `Σ_B c_B(V_y)∏_{z∈B}Y_{x,z}`; exhaustion: the remaining `A(S)·Y`) as a function of the
  spins.
* `runFac d G ρ σ = (−1)^a · V_{x₀}(σ) · runRatio d (blockedPat G xs (σ ∖ xs)) · T(σ)`: the closed
  formula, with the run ratio `∏A/Z_a(β)` and the blocked pattern of the **SC-WORDS** definitions
  (`SC.Words.runRatio`, `SC.Words.blockedPat`, `SCWordsRun`, promoted verbatim from the W3X probe):
  one definition of the run factor shared by D6-VALS and SC-WORDS (L-RUN identifies
  `E[∏ V | rest] = 1 / pathZb (blockedPat …)` on clean segments; that identity is SC-WORDS's node, and
  under R-W3-1 it is needed only for K-ID on valid items).  It reads the spins off the integrated
  pivots only (`σ ∖ xs`, "with all other spins held fixed").
* **The check of `Vals2`** (PROBE3-SYNTHESIS D3-6 "Check `Vals2` against it"): v2's `Vals.wordVal`
  is an abstract field whose docstring requires "integrated (W8) run factors, FIX-3: one function with
  sup norm `≤ Cθ^a` per run".  The v3 bundle `Vals3.Vals` carries the run data instead, and
  `Vals3.Vals.toVals2` **defines** the v2 field `wordVal` as (formal coefficient) × (spin multipliers) ×
  ∏ (closed-formula run factors): the agreement is `toVals2_wordVal` (by definition), and FIX-3's sup
  norm bound is `runFac_abs_le` / `runPart_abs_le` (proved from SC-WORDS's `runRatio_le`).

Reused (exact names): `SC.Words.runRatio`, `SC.Words.runRatio_le`, `SC.Words.blockedPat`
(`SCWordsRun`, sha256 `5e338c66…`, line scwords); `CritFPTAS.thetaW`, `thetaW_pos` (`WordsRate`);
`Vals2.Vals` (`SCPhi2Vals`).
-/

namespace CritFPTAS.SC.Phi

namespace Vals3

open Finset

variable {V : Type} [DecidableEq V]

/-- **The data of one integrated (W8) run** (`words.md:104`): the vacancy site `x₀ = u` (the factor
`V_u`), the integrated pivots `x₁ … x_b`, whether the run ends by exhaustion (then `a = b + 1`
continuations, the last `Y` unresolved) or by success (`a = b`), and the end factor `T` as a function
of the spins (success: `Σ_B c_B(V_{x_{a+2}})∏_{z∈B}Y_{x_{a+1},z}`; exhaustion: the remaining
`A(S_a)·Y_{x_a,x_{a+1}}`). -/
structure RunW (V : Type) where
  x0 : V
  piv : List V
  exh : Bool
  tail : Finset V → ℝ

/-- The number `a` of continuations of a run. -/
def RunW.a (ρ : RunW V) : ℕ := ρ.piv.length + if ρ.exh then 1 else 0

/-- The vacancy indicator `V_x = 1 − σ_x`. -/
def vacR (σ : Finset V) (x : V) : ℝ := if x ∈ σ then 0 else 1

/-- **The run factor by its closed formula** (D3-6, R-W3-1): `(−1)^a · V_{x₀} · ∏A/Z_a(β) · T`, with
the blocked pattern of the integrated pivots given the rest `σ ∖ {x₁ … x_b}`. -/
noncomputable def runFac (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : RunW V)
    (σ : Finset V) : ℝ :=
  (-1) ^ ρ.a * vacR σ ρ.x0 * SC.Words.runRatio d (SC.Words.blockedPat G ρ.piv (σ \ ρ.piv.toFinset)) *
    ρ.tail σ

theorem abs_vacR_le (σ : Finset V) (x : V) : |vacR σ x| ≤ 1 := by
  unfold vacR; split_ifs <;> norm_num

/-- **FIX-3's sup-norm bound for one run** (**proved**, from SC-WORDS's `runRatio_le`; derivation A
§2.3 (ii): "`‖F_a‖_∞ ≤ 2^{d−1} max|c_B| · θ^a`"): if the end factor is bounded by `K_T`, the run
factor is bounded by `K_T θ^b`, `b` the number of integrated pivots. -/
theorem runFac_abs_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : RunW V)
    (σ : Finset V) {KT : ℝ} (hT : |ρ.tail σ| ≤ KT) :
    |runFac d G ρ σ| ≤ KT * thetaW d ^ ρ.piv.length := by
  unfold runFac
  set β := SC.Words.blockedPat G ρ.piv (σ \ ρ.piv.toFinset)
  have hβ : β.length = ρ.piv.length := by simp [β, SC.Words.blockedPat]
  obtain ⟨h0, h1⟩ := SC.Words.runRatio_le (d := d) hd β
  have hK : 0 ≤ KT := le_trans (abs_nonneg _) hT
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg h0, ← hβ]
  have hv := abs_vacR_le σ ρ.x0
  have hθ : 0 ≤ thetaW d ^ β.length := pow_nonneg (thetaW_pos hd).le _
  calc |vacR σ ρ.x0| * SC.Words.runRatio d β * |ρ.tail σ|
      ≤ 1 * thetaW d ^ β.length * KT := by
        apply mul_le_mul (mul_le_mul hv h1 h0 zero_le_one) hT (abs_nonneg _)
        exact mul_nonneg zero_le_one hθ
    _ = KT * thetaW d ^ β.length := by ring

/-- **The run part of a word factor** (one closed-formula factor per run). -/
noncomputable def runPart (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (rs : List (RunW V))
    (σ : Finset V) : ℂ :=
  (rs.map fun ρ => (runFac d G ρ σ : ℂ)).prod

/-- **FIX-3 for the run part** (**proved**): with end factors bounded by `K_T ρ`, the run part is
bounded by `∏_ρ K_T(ρ) θ^{b(ρ)}`. -/
theorem runPart_abs_le {d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph V) [DecidableRel G.Adj]
    (rs : List (RunW V)) (σ : Finset V) (KT : RunW V → ℝ) (hT : ∀ ρ ∈ rs, |ρ.tail σ| ≤ KT ρ) :
    ‖runPart d G rs σ‖ ≤ (rs.map fun ρ => KT ρ * thetaW d ^ ρ.piv.length).prod := by
  induction rs with
  | nil => simp [runPart]
  | cons ρ rs ih =>
    have h1 : |runFac d G ρ σ| ≤ KT ρ * thetaW d ^ ρ.piv.length :=
      runFac_abs_le hd G ρ σ (hT ρ (List.mem_cons_self))
    have h2 := ih fun ρ' hρ' => hT ρ' (List.mem_cons_of_mem _ hρ')
    unfold runPart at h2 ⊢
    rw [List.map_cons, List.prod_cons, norm_mul, Complex.norm_real, Real.norm_eq_abs, List.map_cons,
      List.prod_cons]
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (abs_nonneg _) h1)

/-! ## The value bundle v3 and the check of `Vals2` -/

variable {d m t : ℕ} {Hd Tag : Type}

/-- **The local values of Φ, version 3** (D3-6): the v2 bundle `base` (all fields except `wordVal`
are used as they are) and the word-factor data of R-W3-1: the β-averaged formal coefficient, the spin
multipliers, the runs of each record on the path, and the spin read by the runs (the original Gibbs
spins, `words.md:93`: "Under the original Gibbs law"). -/
structure Vals (d m t : ℕ) (Hd Tag V : Type) where
  base : Vals2.Vals d m t Hd Tag
  coefW : base.Beta → Word d t × (Fin t → Fin m) → IRec2 d → ℂ → ℂ
  multW : base.Beta → Word d t × (Fin t → Fin m) → Hd → IRec2 d → ℂ → ℂ
  runs : Word d t × (Fin t → Fin m) → IRec2 d → List (RunW V)
  spin : Hd → Finset V

/-- **The v2 bundle of a v3 bundle**: the v2 field `wordVal` is **defined** as formal coefficient ×
spin multipliers × the closed-formula run factors (R-W3-1). -/
noncomputable def Vals.toVals2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Vals d m t Hd Tag V) : Vals2.Vals d m t Hd Tag :=
  { W.base with
    wordVal := fun β p η I v =>
      W.coefW β p I v * W.multW β p η I v * runPart d G (W.runs p I) (W.spin η) }

/-- **The check: `Vals2`'s word factor agrees with the closed formula** (**proved**, by definition). -/
theorem toVals2_wordVal (G : SimpleGraph V) [DecidableRel G.Adj] (W : Vals d m t Hd Tag V)
    (β : W.base.Beta) (p : Word d t × (Fin t → Fin m)) (η : Hd) (I : IRec2 d) (v : ℂ) :
    (W.toVals2 G).wordVal β p η I v =
      W.coefW β p I v * W.multW β p η I v * runPart d G (W.runs p I) (W.spin η) := rfl

/-- The other v2 fields are unchanged (**proved**, by definition). -/
theorem toVals2_rowVal (G : SimpleGraph V) [DecidableRel G.Adj] (W : Vals d m t Hd Tag V) :
    (W.toVals2 G).rowVal = W.base.rowVal := rfl

end Vals3

end CritFPTAS.SC.Phi
