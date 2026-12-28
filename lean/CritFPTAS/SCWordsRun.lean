import CritFPTAS.WordsRate
import CritFPTAS.PartitionFunction

/-!
# SC-WORDS: the integrated (W8) run factor (R-W3-1) and the L-RUN objects (`SCWordsRun`)

Obligation `scwords`. Design log: `reports/SCWORDS-design.md`. This module is **sorry-free**.

## Source

`proof/words.md` §3 (`words.md:81–104`): "`A(S)=θ(1+(ρ-1)∏_{z∈S}V_z)` … After `a` continuations with
success at the next pivot the multiplier contributed by the run includes
`(-1)^a V_u c_B(V_{x_{a+2}}) ∏_{j=1}^a V_{x_j}A(S_j)`. The success forces `x_{a+1}` vacant in any
nonzero term. Integrate the `a` intervening pivots with all other spins held fixed. This replaces
their vacancy product by the reciprocal of the partition function of the intervening path with
vacant ends and given sides. The unblocked sites split into path segments of lengths `b`. Each
contributes at least `ρ^b` to that partition function by the path recurrence
`Z_b=Z_{b-1}+λ_c Z_{b-2}` … Exactly those sites have `A=θρ`. Thus the resulting function has norm at
most `Cθ^a`."

## Contents

* §1 (**promoted verbatim** from the probe module `Probe3W3XRun.lean`, sha256 `60f97685…`, W3X track
  of probe round 3; only the namespace changed): the per-site activity `act`, the blocked-pattern
  path partition function `pathZb`, the run multiplier `aFac`, the **run factor defined by its closed
  formula** `runRatio d β = ∏_j A(S_j) / Z_a(β)` (freeze R-W3-1, W3X-VERDICT §5.2 item 9), and the
  proved `rhoW_pow_le_pathZb` (`Z_a(β) ≥ ρ^{#unblocked}`), `prod_aFac`, `runRatio_le`
  (`0 ≤ ∏A/Z ≤ θ^a`), `runRatio_all_blocked` (sharpness), `runFactor_abs_le`, and the necessity
  witnesses `one_lt_thetaW_mul_rhoW_two` (`θρ > 1` at `d = 2`),
  `one_lt_thetaW_mul_rhoW_three_mul_sqrt` (`θρ√3 > 1` at `d = 3`): per-step resolution fails.
* §2 (new): the objects of **L-RUN** (`words.md:104`: "the reciprocal of the partition function of
  the intervening path with vacant ends and given sides"): `InducedPath` (the clean-segment condition
  "induced pivot path", `words.md:15`), `blockedPat` (a pivot is blocked iff an outside occupied site
  is adjacent to it), `condSum` (the unnormalized conditional law of the path spins given the rest
  `τ`), `condVac` (the conditional probability that every intervening pivot is vacant).

Reused (exact names): `CritFPTAS.{rhoW, thetaW, rhoW_sq, one_lt_rhoW, thetaW_pos, thetaW_two, lamc,
lamc_pos, qd}` (`WordsRate`, `Basic`), `CritFPTAS.{indepSets, IsIndep}` (`PartitionFunction`); the
proved content of `CritFPTAS.Probe3W3X` in `Probe3W3XRun.lean` (not in the root; promoted here).
-/

namespace CritFPTAS.SC.Words

open Real

variable {d : ℕ}

/-! ## 1. The integrated run factor (promoted from the probe) -/
/-- The activity of an integrated site: `0` if blocked (`true`: an occupied side), `λ_c` if
unblocked (all sides vacant). -/
noncomputable def act (d : ℕ) (b : Bool) : ℝ := if b then 0 else lamc d

/-- The hard-core partition function of the path `x₁ … x_a` with blocked pattern `β`, both ends
vacant (derivation A Lemma R (i)), by the path recurrence. -/
noncomputable def pathZb (d : ℕ) : List Bool → ℝ
  | [] => 1
  | [b] => 1 + act d b
  | b :: c :: rest => pathZb d (c :: rest) + act d b * pathZb d rest

/-- The run multiplier `A(S_j) = θ(1 + (ρ-1)∏_{z∈S_j} V_z)`: `∏V = 0` at a blocked site and `1`
at an unblocked one (`words.md` §3). -/
noncomputable def aFac (d : ℕ) (b : Bool) : ℝ :=
  thetaW d * (1 + (rhoW d - 1) * (if b then 0 else 1))

theorem aFac_blocked : aFac d true = thetaW d := by simp [aFac]

theorem aFac_unblocked : aFac d false = thetaW d * rhoW d := by simp [aFac]

/-- The integrated run factor `∏_{j≤a} A(S_j) / Z_a(β)` (closed formula, R-W3-1). -/
noncomputable def runRatio (d : ℕ) (β : List Bool) : ℝ := (β.map (aFac d)).prod / pathZb d β

theorem rhoW_le_one_add_lamc (hd : 2 ≤ d) : rhoW d ≤ 1 + lamc d := by
  have hl := lamc_pos hd
  have hs : Real.sqrt (1 + 4 * lamc d) ^ 2 = 1 + 4 * lamc d := Real.sq_sqrt (by linarith)
  have hs0 := Real.sqrt_nonneg (1 + 4 * lamc d)
  have : Real.sqrt (1 + 4 * lamc d) ≤ 1 + 2 * lamc d := by nlinarith
  unfold rhoW
  linarith

/-- **`Z_a(β) ≥ ρ^{#unblocked}`** (derivation A Lemma R (ii); derivation B (K1): "`Z_b ≥ ρ^b` with
constant 1 … Blocked sites split the unblocked ones into segments"), proved directly on the
recurrence with per-site activities. -/
theorem rhoW_pow_le_pathZb (hd : 2 ≤ d) : ∀ β : List Bool, rhoW d ^ (β.count false) ≤ pathZb d β
  | [] => by simp [pathZb]
  | [b] => by
    cases b
    · simp [pathZb, act, rhoW_le_one_add_lamc hd]
    · simp [pathZb, act]
  | b :: c :: rest => by
    have hl := lamc_pos hd
    have hr := one_lt_rhoW hd
    have hsq := rhoW_sq hd
    have h1 := rhoW_pow_le_pathZb hd (c :: rest)
    have h2 := rhoW_pow_le_pathZb hd rest
    have hρ0 : 0 ≤ rhoW d := by linarith
    cases b
    · -- `b` unblocked
      show rhoW d ^ ((false :: c :: rest).count false) ≤
        pathZb d (c :: rest) + act d false * pathZb d rest
      simp only [act, if_neg (Bool.false_ne_true), List.count_cons_self]
      cases c
      · simp only [List.count_cons_self] at h1 ⊢
        have e : rhoW d ^ (rest.count false + 1 + 1) =
            rhoW d ^ (rest.count false + 1) + lamc d * rhoW d ^ rest.count false := by
          have : rhoW d ^ (rest.count false + 1 + 1) = rhoW d ^ rest.count false * rhoW d ^ 2 := by
            ring
          rw [this, hsq]; ring
        rw [e]
        have := mul_le_mul_of_nonneg_left h2 hl.le
        linarith
      · have hc : (true :: rest).count false = rest.count false := by simp
        rw [hc] at h1
        have hc' : (true :: rest).count false + 1 = rest.count false + 1 := by rw [hc]
        rw [hc']
        have hp : 0 ≤ rhoW d ^ rest.count false := pow_nonneg hρ0 _
        have e : rhoW d ^ (rest.count false + 1) = rhoW d ^ rest.count false * rhoW d := by ring
        rw [e]
        have := mul_le_mul_of_nonneg_left h2 hl.le
        have h3 : rhoW d ^ rest.count false * rhoW d ≤
            rhoW d ^ rest.count false * (1 + lamc d) :=
          mul_le_mul_of_nonneg_left (rhoW_le_one_add_lamc hd) hp
        nlinarith
    · -- `b` blocked
      have hc : (true :: c :: rest).count false = (c :: rest).count false := by simp
      show rhoW d ^ ((true :: c :: rest).count false) ≤
        pathZb d (c :: rest) + act d true * pathZb d rest
      rw [hc]
      have ha : act d true = 0 := by simp [act]
      rw [ha, zero_mul, add_zero]
      exact h1

theorem pathZb_pos (hd : 2 ≤ d) (β : List Bool) : 0 < pathZb d β :=
  lt_of_lt_of_le (pow_pos (by linarith [one_lt_rhoW hd]) _) (rhoW_pow_le_pathZb hd β)

/-- `∏_{j} A(S_j) = θ^a ρ^{#unblocked}`. -/
theorem prod_aFac (β : List Bool) :
    (β.map (aFac d)).prod = thetaW d ^ β.length * rhoW d ^ (β.count false) := by
  induction β with
  | nil => simp
  | cons b rest ih =>
    cases b
    · simp only [List.map_cons, List.prod_cons, ih, aFac_unblocked, List.length_cons,
        List.count_cons_self]
      ring
    · have hc : (true :: rest).count false = rest.count false := by simp
      simp only [List.map_cons, List.prod_cons, ih, aFac_blocked, List.length_cons, hc]
      ring

/-- **The integrated run bound** (derivation A Lemma R (ii), derivation B (K1)):
`0 ≤ ∏_{j≤a} A(S_j)/Z_a(β) ≤ θ^a` for every blocked pattern `β` of length `a`. -/
theorem runRatio_le (hd : 2 ≤ d) (β : List Bool) :
    0 ≤ runRatio d β ∧ runRatio d β ≤ thetaW d ^ β.length := by
  have hθ := thetaW_pos hd
  have hr := one_lt_rhoW hd
  have hZ := pathZb_pos hd β
  have hZ' := rhoW_pow_le_pathZb hd β
  unfold runRatio
  rw [prod_aFac]
  have hθp : 0 ≤ thetaW d ^ β.length := pow_nonneg hθ.le _
  have hρp : 0 < rhoW d ^ β.count false := pow_pos (by linarith) _
  refine ⟨div_nonneg (mul_nonneg hθp hρp.le) hZ.le, ?_⟩
  rw [div_le_iff₀ hZ]
  exact mul_le_mul_of_nonneg_left hZ' hθp

/-- **Sharpness** (derivation A: "Both are sharp: equality holds when every side is blocked"). -/
theorem runRatio_all_blocked (a : ℕ) : runRatio d (List.replicate a true) = thetaW d ^ a := by
  have hZ : pathZb d (List.replicate a true) = 1 := by
    induction a using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [pathZb]
      | 1, _ => simp [pathZb, act]
      | n + 2, ih =>
        have e : List.replicate (n + 2) true = true :: true :: List.replicate n true := rfl
        rw [e]
        show pathZb d (true :: List.replicate n true) + act d true *
            pathZb d (List.replicate n true) = 1
        have := ih (n + 1) (by omega)
        rw [show List.replicate (n + 1) true = true :: List.replicate n true from rfl] at this
        simp [act, this]
  unfold runRatio
  rw [hZ, prod_aFac]
  simp [List.count_replicate]

/-- **The integrated success factor** `F_a = (-1)^a V_{x₀} [∏A/Z] T`, with `|V_{x₀}| ≤ 1` and the
success tail `T = Σ_B c_B(V) ∏_{z∈B} Y` bounded by `K` (`K = 2^{d-1} max|c_B|`, or `ρ` for the
exhaustion end factor): `|F_a| ≤ K θ^a` (derivation A Lemma R (ii); derivation B (K1)). -/
theorem runFactor_abs_le (hd : 2 ≤ d) (β : List Bool) {V T K : ℝ} (hV : |V| ≤ 1) (hT : |T| ≤ K) :
    |(-1) ^ β.length * V * runRatio d β * T| ≤ K * thetaW d ^ β.length := by
  obtain ⟨h0, h1⟩ := runRatio_le hd β
  have hK : 0 ≤ K := le_trans (abs_nonneg _) hT
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
  calc |V| * runRatio d β * |T| ≤ 1 * thetaW d ^ β.length * K := by
        apply mul_le_mul (mul_le_mul hV h1 h0 zero_le_one) hT (abs_nonneg _)
        exact mul_nonneg zero_le_one (pow_nonneg (thetaW_pos hd).le _)
    _ = K * thetaW d ^ β.length := by ring

/-! ## Per-step resolution: the rate `θρ` -/

theorem lamc_two : lamc 2 = 4 := by norm_num [lamc]

theorem rhoW_two : rhoW 2 = (1 + Real.sqrt 17) / 2 := by
  unfold rhoW; rw [lamc_two]; norm_num

/-- `θρ = (7-√17)/2` at `d = 2`. -/
theorem thetaW_mul_rhoW_two : thetaW 2 * rhoW 2 = (7 - Real.sqrt 17) / 2 := by
  rw [thetaW_two, rhoW_two]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  nlinarith [h]

/-- **Per-step resolution diverges on the B side at `d = 2`** (derivation A §2.3 (iii): "θρ =
1.438 > 1"): the per-step sup norm `‖V A‖_∞ = θρ` exceeds `1`. -/
theorem one_lt_thetaW_mul_rhoW_two : 1 < thetaW 2 * rhoW 2 := by
  rw [thetaW_mul_rhoW_two]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have h0 := Real.sqrt_nonneg 17
  nlinarith

theorem lamc_three : lamc 3 = 27 / 16 := by norm_num [lamc]

theorem qd_three : qd 3 = 2 / 3 := by norm_num [qd]

/-- **Per-step resolution breaks the readout rate at `d = 3`** (derivation A §2.3 (iii): "θρ = 0.677
> d^{-1/2} = 0.577"): `θρ·√3 > 1`. -/
theorem one_lt_thetaW_mul_rhoW_three_mul_sqrt : 1 < thetaW 3 * rhoW 3 * Real.sqrt 3 := by
  set s := Real.sqrt (1 + 4 * lamc 3) with hs
  have hl : lamc 3 = 27 / 16 := lamc_three
  have hs2 : s ^ 2 = 31 / 4 := by
    rw [hs, Real.sq_sqrt (by rw [hl]; norm_num)]; rw [hl]; norm_num
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs27 : 27 / 10 < s := by nlinarith
  have hr3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hr0 := Real.sqrt_nonneg (3 : ℝ)
  have hr173 : 173 / 100 < Real.sqrt 3 := by nlinarith
  have hρ : rhoW 3 = (1 + s) / 2 := rfl
  have hθ : thetaW 3 = ((1 / (3 : ℝ)) / qd 3) / (1 + (rhoW 3 - 1) * qd 3 ^ (3 - 1)) := rfl
  rw [hθ, hρ, qd_three]
  have hden : 0 < 1 + ((1 + s) / 2 - 1) * (2 / 3 : ℝ) ^ (3 - 1) := by
    norm_num; nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, lt_div_iff₀ hden]
  norm_num
  nlinarith [mul_pos (show (0 : ℝ) < s - 27 / 10 by linarith)
    (show (0 : ℝ) < Real.sqrt 3 - 173 / 100 by linarith)]


/-! ## 2. The objects of L-RUN -/

section LRun

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **A clean intervening segment** (`words.md:15`: "The stars of every remaining interval are
complete, with induced pivot path"; derivation B §2.4 K2: "each integrated pivot has exactly the
neighbours `{x_{j−1}, x_{j+1}} ∪ S_j`"): the pivots `xs = [x₁, …, x_a]` are distinct, consecutive ones
are adjacent, and no other two are adjacent. Their other neighbours (the two outer path neighbours
and the sides) are arbitrary vertices off the list. -/
def InducedPath (xs : List V) : Prop :=
  xs.Nodup ∧ ∀ (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length),
    (G.Adj xs[i] xs[j] ↔ (i + 1 = j ∨ j + 1 = i))

/-- **The blocked pattern** of the segment given the rest `τ`: `x_j` is blocked (`true`, `A = θ`,
activity `0`) iff some occupied site of `τ` is adjacent to it — an occupied side, or an occupied
outer path neighbour (`words.md:104`: "The unblocked sites split into path segments"). -/
def blockedPat (xs : List V) (τ : Finset V) : List Bool :=
  xs.map fun x => decide (∃ z ∈ τ, G.Adj x z)

/-- **The unnormalized conditional law of the segment given the rest**: the hard-core weight
`λ^{|I|}` summed over the independent subsets `I` of the site set `S` that agree with `τ` off the
segment. -/
noncomputable def condSum (lam : ℝ) (S : Finset V) (xs : List V) (τ : Finset V) : ℝ :=
  ∑ I ∈ (indepSets G S).filter (fun I => I \ xs.toFinset = τ), lam ^ I.card

/-- **The conditional probability that every intervening pivot is vacant** given the rest `τ`:
`E[∏_{j ≤ a} V_{x_j} | rest]` under the hard-core law of `G[S]` at activity `λ`. -/
noncomputable def condVac (lam : ℝ) (S : Finset V) (xs : List V) (τ : Finset V) : ℝ :=
  (∑ I ∈ (indepSets G S).filter (fun I => I \ xs.toFinset = τ ∧ Disjoint I xs.toFinset),
      lam ^ I.card) / condSum G lam S xs τ

end LRun

end CritFPTAS.SC.Words
