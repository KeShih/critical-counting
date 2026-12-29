import CritFPTAS.ConcreteCA1L_K
import CritFPTAS.SCPhi3Vals
import CritFPTAS.ConcreteDDefs

/-!
# CA-1 node W8: the (W8) continuation rate, the coefficients `c_B` and the run data

Node W8 of `reports/CA1-DEFS-plan.md` (§1 row 6, §2 N6). Source `proof/words.md` §3 (`:79–106`).

* `thetaRun d` is the root rate `CritFPTAS.thetaW d` (`WordsRate.lean:18`, `words.md:84`).
* `cBT d B Vy` is the coefficient of `∏_{z∈B}(p − σ_z)` in the expansion of the (W8) conditional sum
  `p − qλ_c V_y ∏_{z∈S}V_z + A(S)(p − σ_y)` (`words.md:95–97`), in closed form. Sanity: the expansion
  identity `cB_expand`, `cB_empty` (`c_∅ = 0`) and the zero mean `cB_sum_zero` (W8-1).
* The run geometry: `RunDesc` (direction, start pivot, continuations, success label or exhaustion) and
  `runOfDesc P w δ : Vals3.RunW V`, with `x₀`, the integrated pivots, the kind and the end factor of
  `words.md:99–104` (success: `Σ_{B∋ℓ} |B|⁻¹ c_B(V_{x_{a+2}}) ∏_{z∈B} Y_{x_{a+1},z}`, the retention rule
  (R5) of `SCPhiWords.lean:279`; exhaustion: `A(S_a) Y_{x_a,x_{a+1}}`; `a = 0` exhaustion: the original `Y`).
  Sanity: `runOfDesc_a`, `runOfDesc_tail_le`, `runs_bound` (W8-2).

## The isolated piece: the start pivots of the runs of a record (finding W8-S)

The planned `runsTrue : Word d t × (Fin t → Fin m) → IRec2 d → List (Vals3.RunW V)` is **not definable**
as "the runs of the record": a record stores each run as `Ev.succ dir a ℓ` / `Ev.exh dir a`
(`SCPhiWords.lean:136`), without its start pivot, and the start pivot is not a function of the record.
`W8X.runStart_not_determined` (proved below, by `decide`) exhibits two initial configurations of
different shapes (`d = 2`, `g = 6`, `c₁ = 2`) whose reductions reach **the same** final configuration
through a row-C4 stage whose left run starts at pivot 18 in one and at pivot 19 in the other
(`doPair … (some (w.s, 0))`, `SCPhiWords.lean:470`). This is consistent with the root's Lemma B, whose
injectivity needs equal shapes (`lemmaB_inj`, hypothesis `hsh`, `SCPhiNodes.lean:98`).
So this file defines everything else and takes the start pivots as the explicit datum `st` of
`runsAt P st`; `runsAt P st` has exactly the planned type once `st : IRec2 d → List ℕ` is supplied.
A root fix (start offsets in the run events, or original shapes in the record, or `Vals3.runs` keyed by
the original placement) is the coordinator's decision.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace CritFPTAS.ConcreteCA1.L

open Finset CritFPTAS.SC.Phi

/-! ## 1. The rate and the coefficients `c_B` -/

/-- The (W8) continuation rate `θ = (p/q)/(1+(ρ−1)q^{d−1})` (`proof/words.md:84`; root `thetaW`). -/
def thetaRun (d : ℕ) : ℝ := thetaW d

theorem thetaRun_pos {d : ℕ} (hd : 2 ≤ d) : 0 < thetaRun d := thetaW_pos hd

/-- `θ √d < 1` (`proof/words.md:87`; root `thetaW_mul_sqrt_lt_one`). -/
theorem thetaRun_mul_sqrt_lt_one {d : ℕ} (hd : 2 ≤ d) : thetaRun d * Real.sqrt d < 1 :=
  thetaW_mul_sqrt_lt_one hd

/-- The leaf occupation `p = 1/d` (`proof/words.md:7`). -/
def pW (d : ℕ) : ℝ := 1 / (d : ℝ)

/-- The (W8) unnormalized conditional sum at `V_u = 1`, side spins `s`, `σ_y = 1 − V_y` (`proof/words.md:95`). -/
def w8Sum (d : ℕ) (s : Fin (d - 1) → ℝ) (Vy : ℝ) : ℝ :=
  pW d - qd d * lamc d * Vy * ∏ z, (1 - s z) +
    thetaW d * (1 + (rhoW d - 1) * ∏ z, (1 - s z)) * (pW d - (1 - Vy))

/-- The (W8) coefficient `c_B(V_y)` of `∏_{z∈B}(p−σ_z)` in `w8Sum` (`proof/words.md:89–97`). -/
def cBT (d : ℕ) (B : Finset (Fin (d - 1))) (Vy : ℝ) : ℝ :=
  (if B = ∅ then pW d + thetaW d * (pW d - (1 - Vy)) else 0) +
    qd d ^ (d - 1 - B.card) * (thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy)

theorem qd_eq_one_sub_pW {d : ℕ} (hd : 1 ≤ d) : qd d = 1 - pW d := by
  have h : (d : ℝ) ≠ 0 := by positivity
  unfold qd pW; field_simp

/-- **(W8-1a) The expansion identity** in products of `p − σ_z` (`proof/words.md:97`). -/
theorem cB_expand {d : ℕ} (hd : 1 ≤ d) (s : Fin (d - 1) → ℝ) (Vy : ℝ) :
    w8Sum d s Vy = ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, cBT d B Vy * ∏ z ∈ B, (pW d - s z) := by
  have hq := qd_eq_one_sub_pW hd
  have hexp : ∏ z, (1 - s z) =
      ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, qd d ^ (d - 1 - B.card) * ∏ z ∈ B, (pW d - s z) := by
    calc ∏ z, (1 - s z) = ∏ z ∈ (univ : Finset (Fin (d - 1))), ((pW d - s z) + qd d) := by
          refine Finset.prod_congr rfl fun z _ => ?_; rw [hq]; ring
      _ = ∑ t ∈ (univ : Finset (Fin (d - 1))).powerset, (∏ z ∈ t, (pW d - s z)) * ∏ _z ∈ univ \ t, qd d :=
          Finset.prod_add _ _ _
      _ = _ := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ,
            Fintype.card_fin]
          ring
  have hR : ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, cBT d B Vy * ∏ z ∈ B, (pW d - s z) =
      (pW d + thetaW d * (pW d - (1 - Vy))) +
        (thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy) *
          ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset, qd d ^ (d - 1 - B.card) * ∏ z ∈ B, (pW d - s z) := by
    unfold cBT
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (∅ : Finset (Fin (d - 1)))]
      · simp
      · intro B _ hB; rw [if_neg hB, zero_mul]
      · intro h; exact absurd (Finset.empty_mem_powerset _) h
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by ring
  rw [hR]
  unfold w8Sum
  rw [hexp]
  ring

/-- **(W8-1b)** `c_∅ = 0`, from `E A = p/q` and `λ_c q^d = p/q` (`proof/words.md:97`). -/
theorem cB_empty {d : ℕ} (hd : 2 ≤ d) (Vy : ℝ) : cBT d ∅ Vy = 0 := by
  have hq0 := qd_pos hd
  have hr := one_lt_rhoW hd
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 1 + (rhoW d - 1) * qd d ^ (d - 1) := by
    have : 0 < (rhoW d - 1) * qd d ^ (d - 1) := mul_pos (by linarith) (pow_pos hq0 _)
    linarith
  have h1 : thetaW d * (1 + (rhoW d - 1) * qd d ^ (d - 1)) = 1 / ((d : ℝ) - 1) := by
    unfold thetaW; rw [div_mul_cancel₀ _ hden.ne', p_div_q hd]
  have h3 : lamc d * qd d ^ (d - 1) * qd d = 1 / ((d : ℝ) - 1) := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]; exact lamc_mul_qd_pow hd
  have h4 : pW d + (pW d - 1) / ((d : ℝ) - 1) = 0 := by
    have : (d : ℝ) - 1 ≠ 0 := by linarith
    have : (d : ℝ) ≠ 0 := by linarith
    unfold pW; field_simp; ring
  simp only [cBT, if_true, Finset.card_empty, Nat.sub_zero]
  have e1 : pW d + thetaW d * (pW d - (1 - Vy)) +
      qd d ^ (d - 1) * (thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy) =
      (pW d - (1 - Vy)) * (thetaW d * (1 + (rhoW d - 1) * qd d ^ (d - 1))) -
        Vy * (lamc d * qd d ^ (d - 1) * qd d) + pW d := by ring
  rw [e1, h1, h3]
  have : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  field_simp at h4
  linarith

/-- The factor of one side in the Bernoulli-`p` mean of `∏_{z∈B}(p−σ_z)` (`proof/words.md:97`). -/
def bernF (d : ℕ) (B : Finset (Fin (d - 1))) (z : Fin (d - 1)) (b : Bool) : ℝ :=
  (if b then pW d else qd d) * (if z ∈ B then (pW d - if b then 1 else 0) else 1)

/-- The Bernoulli-`p` side weight and the inner product mean: `E ∏_{z∈B}(p−σ_z) = 0` for `B ≠ ∅` (`proof/words.md:97`). -/
theorem bern_prod_zero {d : ℕ} (hd : 1 ≤ d) {B : Finset (Fin (d - 1))} (hB : B.Nonempty) :
    ∑ s : Fin (d - 1) → Bool, (∏ z, if s z then pW d else qd d) *
      ∏ z ∈ B, (pW d - if s z then 1 else 0) = 0 := by
  have hq := qd_eq_one_sub_pW hd
  have hprod : ∀ s : Fin (d - 1) → Bool,
      (∏ z, if s z then pW d else qd d) * ∏ z ∈ B, (pW d - if s z then 1 else 0) =
        ∏ z, bernF d B z (s z) := by
    intro s
    simp only [bernF]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun s _ => hprod s, ← Fintype.prod_sum]
  obtain ⟨z0, hz0⟩ := hB
  refine Finset.prod_eq_zero (Finset.mem_univ z0) ?_
  rw [Fintype.sum_bool]
  simp only [bernF, if_true, hz0, if_false, Bool.false_eq_true]
  rw [hq]; ring

/-- **(W8-1c) Zero mean** of the (W8) conditional sum under Bernoulli-`p` side spins (`proof/words.md:97`). -/
theorem cB_sum_zero {d : ℕ} (hd : 2 ≤ d) (Vy : ℝ) :
    ∑ s : Fin (d - 1) → Bool, (∏ z, if s z then pW d else qd d) *
      w8Sum d (fun z => if s z then 1 else 0) Vy = 0 := by
  simp_rw [cB_expand (by omega : 1 ≤ d), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun B _ => ?_
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [cB_empty hd]
  · have : ∀ s : Fin (d - 1) → Bool, (∏ z, if s z then pW d else qd d) *
        (cBT d B Vy * ∏ z ∈ B, (pW d - if s z then 1 else 0)) =
        cBT d B Vy * ((∏ z, if s z then pW d else qd d) * ∏ z ∈ B, (pW d - if s z then 1 else 0)) :=
      fun s => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, bern_prod_zero (by omega) hB, mul_zero]

/-! ## 2. The run geometry on the path -/

section Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The path vertex `v_i` at position `i`, oldest first (root `ConcreteD.bbOf`, `ConcreteDDefs.lean:202`). -/
abbrev vAt (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) : V := ConcreteD.bbOf P w i

/-- The side leaves of the pivot `v_i` in slot order: slots off the arrival, minus `v_{i+1}` (`proof/words.md:7`). -/
def sideList (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) : List V :=
  (List.finRange d).filterMap fun j =>
    match P.slots (vAt P w i) (if i = 0 then none else some (vAt P w (i - 1))) j with
    | some u => if u = vAt P w (i + 1) then none else some u
    | none => none

/-- The side with formal label `k` (fixed slot-order labelling; `none` = missing; `SCPhiWords.lean:68`). -/
def sideV (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) (k : Fin (d - 1)) : Option V :=
  (sideList P w i)[k.1]?

/-- The occupation `σ_z` of an optional site ("missing spins are zero", `proof/words.md:13`). -/
def occO (σ : Finset V) : Option V → ℝ
  | some z => if z ∈ σ then 1 else 0
  | none => 0

/-- The incidence `Y_{u,x} = p(1−σ_u) − σ_x` (`proof/words.md:7`). -/
def yW (d : ℕ) (σ : Finset V) (u : V) (x : Option V) : ℝ := pW d * Vals3.vacR σ u - occO σ x

/-- The run multiplier `A(S_i) = θ(1+(ρ−1)∏_{z∈S_i}V_z)` at pivot `v_i` (`proof/words.md:85`). -/
def aSW (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) (σ : Finset V) : ℝ :=
  thetaW d * (1 + (rhoW d - 1) * ∏ k : Fin (d - 1), (1 - occO σ (sideV P w i k)))

/-- A run of an outward incidence: direction, start pivot `x₀`, continuations `a`, success label (`proof/words.md:99`). -/
structure RunDesc (d : ℕ) where
  dir : Dir
  p : ℕ
  a : ℕ
  succ : Option (Fin (d - 1))
  deriving DecidableEq

/-- The position of `x_j` along the run (`proof/words.md:81`: "orienting the argument in the continuation direction"). -/
def RunDesc.pos {d : ℕ} (δ : RunDesc d) (j : ℕ) : ℕ :=
  match δ.dir with
  | .R => δ.p + j
  | .L => δ.p - j

/-- The success end factor with retained label `ℓ` (R5 weight `1/|B|`): `Σ_{B∋ℓ} c_B(V_y)∏Y_{x,z}/|B|` (`proof/words.md:91`). -/
def succTail (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (q y : ℕ) (ℓ : Fin (d - 1))
    (σ : Finset V) : ℝ :=
  ∑ B ∈ (univ : Finset (Fin (d - 1))).powerset.filter (fun B => ℓ ∈ B),
    (1 / (B.card : ℝ)) * cBT d B (Vals3.vacR σ (vAt P w y)) *
      ∏ k ∈ B, yW d σ (vAt P w q) (sideV P w q k)

/-- **The run data of one (W8) run** (`proof/words.md:99–104`; `SCPhi3Vals.lean:56`). -/
def runOfDesc (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (δ : RunDesc d) : Vals3.RunW V :=
  match δ.succ with
  | some ℓ =>
      ⟨vAt P w (δ.pos 0), (List.range δ.a).map (fun j => vAt P w (δ.pos (j + 1))), false,
        succTail P w (δ.pos (δ.a + 1)) (δ.pos (δ.a + 2)) ℓ⟩
  | none =>
      if δ.a = 0 then
        ⟨vAt P w (δ.pos 0), [], false, fun σ => yW d σ (vAt P w (δ.pos 0)) (some (vAt P w (δ.pos 1)))⟩
      else
        ⟨vAt P w (δ.pos 0), (List.range (δ.a - 1)).map (fun j => vAt P w (δ.pos (j + 1))), true,
          fun σ => aSW P w (δ.pos δ.a) σ * yW d σ (vAt P w (δ.pos δ.a)) (some (vAt P w (δ.pos (δ.a + 1))))⟩

/-- The run's continuation count is the recorded `a` (so the sign `(−1)^a` of `runFac` is right; `SCPhi3Vals.lean:63`). -/
theorem runOfDesc_a (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (δ : RunDesc d) :
    (runOfDesc P w δ).a = δ.a := by
  unfold runOfDesc
  rcases δ with ⟨dir, p, a, _ | ℓ⟩
  · by_cases ha : a = 0
    · simp [ha, Vals3.RunW.a]
    · simp [ha, Vals3.RunW.a]; omega
  · simp [Vals3.RunW.a]

/-! ### Bounds (W8-2) -/

/-- The end-factor bound `K_T = 2^{d−1}(1 + θρ + λ_c)` (`proof/words.md:104`: "norm at most `Cθ^a`"). -/
def KtailT (d : ℕ) : ℝ := 2 ^ (d - 1) * (1 + thetaW d * rhoW d + lamc d)

theorem occO_mem (σ : Finset V) (x : Option V) : 0 ≤ occO σ x ∧ occO σ x ≤ 1 := by
  cases x with
  | none => simp [occO]
  | some z => simp only [occO]; split_ifs <;> norm_num

theorem vacR_mem (σ : Finset V) (u : V) : 0 ≤ Vals3.vacR σ u ∧ Vals3.vacR σ u ≤ 1 := by
  unfold Vals3.vacR; split_ifs <;> norm_num

theorem pW_mem (hd : 1 ≤ d) : 0 < pW d ∧ pW d ≤ 1 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨by unfold pW; positivity, ?_⟩
  unfold pW; rw [div_le_one (by linarith)]; exact h

theorem abs_yW_le (hd : 1 ≤ d) (σ : Finset V) (u : V) (x : Option V) : |yW d σ u x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := occO_mem σ x
  obtain ⟨v0, v1⟩ := vacR_mem σ u
  obtain ⟨p0, p1⟩ := pW_mem hd
  have a0 : 0 ≤ pW d * Vals3.vacR σ u := mul_nonneg p0.le v0
  have a1 : pW d * Vals3.vacR σ u ≤ 1 := by nlinarith
  unfold yW; rw [abs_le]; constructor <;> linarith

theorem abs_cBT_le (hd : 2 ≤ d) (B : Finset (Fin (d - 1))) {Vy : ℝ} (h0 : 0 ≤ Vy) (h1 : Vy ≤ 1) :
    |cBT d B Vy| ≤ 1 + thetaW d * rhoW d + lamc d := by
  obtain ⟨p0, p1⟩ := pW_mem (by omega : 1 ≤ d)
  have hθ := thetaW_pos hd
  have hr := one_lt_rhoW hd
  have hl := lamc_pos hd
  have hq0 := qd_pos hd
  have hq1 := (qd_lt_one hd).le
  have hpk : qd d ^ (d - 1 - B.card) ≤ 1 := pow_le_one₀ hq0.le hq1
  have hpk0 : 0 ≤ qd d ^ (d - 1 - B.card) := pow_nonneg hq0.le _
  have hx : |pW d - (1 - Vy)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hA : |(if B = ∅ then pW d + thetaW d * (pW d - (1 - Vy)) else 0)| ≤ 1 + thetaW d := by
    split_ifs
    · calc |pW d + thetaW d * (pW d - (1 - Vy))| ≤ |pW d| + |thetaW d * (pW d - (1 - Vy))| :=
            abs_add_le _ _
        _ ≤ 1 + thetaW d * 1 := by
            rw [abs_of_pos p0, abs_mul, abs_of_pos hθ]
            exact add_le_add p1 (mul_le_mul_of_nonneg_left hx hθ.le)
        _ = 1 + thetaW d := by ring
    · simp; linarith
  have hB : |qd d ^ (d - 1 - B.card) *
      (thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy)| ≤
      thetaW d * (rhoW d - 1) + lamc d := by
    rw [abs_mul, abs_of_nonneg hpk0]
    have hin : |thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy| ≤
        thetaW d * (rhoW d - 1) + lamc d := by
      calc _ ≤ |thetaW d * (rhoW d - 1) * (pW d - (1 - Vy))| + |qd d * lamc d * Vy| := abs_sub _ _
        _ ≤ thetaW d * (rhoW d - 1) * 1 + 1 * lamc d * 1 := by
            have e1 : |thetaW d * (rhoW d - 1) * (pW d - (1 - Vy))| =
                thetaW d * (rhoW d - 1) * |pW d - (1 - Vy)| := by
              rw [abs_mul, abs_of_pos (mul_pos hθ (by linarith))]
            have e2 : |qd d * lamc d * Vy| = qd d * lamc d * Vy := by
              rw [abs_of_nonneg (mul_nonneg (mul_nonneg hq0.le hl.le) h0)]
            rw [e1, e2]
            refine add_le_add (mul_le_mul_of_nonneg_left hx (mul_pos hθ (by linarith)).le) ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_right hq1 hl.le) h1 h0 (by positivity)
        _ = _ := by ring
    have : 0 ≤ |thetaW d * (rhoW d - 1) * (pW d - (1 - Vy)) - qd d * lamc d * Vy| := abs_nonneg _
    nlinarith
  calc |cBT d B Vy| ≤ _ := abs_add_le _ _
    _ ≤ (1 + thetaW d) + (thetaW d * (rhoW d - 1) + lamc d) := add_le_add hA hB
    _ = 1 + thetaW d * rhoW d + lamc d := by ring

theorem one_le_KtailT (hd : 2 ≤ d) : 1 + thetaW d * rhoW d + lamc d ≤ KtailT d := by
  have hθ := thetaW_pos hd
  have hr := one_lt_rhoW hd
  have hl := lamc_pos hd
  have h2 : (1 : ℝ) ≤ 2 ^ (d - 1) := one_le_pow₀ (by norm_num)
  have : 0 ≤ 1 + thetaW d * rhoW d + lamc d := by positivity
  unfold KtailT; nlinarith

theorem abs_succTail_le (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (q y : ℕ)
    (ℓ : Fin (d - 1)) (σ : Finset V) : |succTail P w q y ℓ σ| ≤ KtailT d := by
  unfold succTail
  set F := (univ : Finset (Fin (d - 1))).powerset.filter (fun B => ℓ ∈ B)
  have hterm : ∀ B ∈ F, |(1 / (B.card : ℝ)) * cBT d B (Vals3.vacR σ (vAt P w y)) *
      ∏ k ∈ B, yW d σ (vAt P w q) (sideV P w q k)| ≤ 1 + thetaW d * rhoW d + lamc d := by
    intro B _
    obtain ⟨v0, v1⟩ := vacR_mem σ (vAt P w y)
    have hc := abs_cBT_le hd B v0 v1
    have hk : |(1 / (B.card : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos B.card with h | h
      · simp [h]
      · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    have hy : |∏ k ∈ B, yW d σ (vAt P w q) (sideV P w q k)| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => abs_yW_le (by omega) _ _ _)
    rw [abs_mul, abs_mul]
    calc |(1 / (B.card : ℝ))| * |cBT d B (Vals3.vacR σ (vAt P w y))| *
          |∏ k ∈ B, yW d σ (vAt P w q) (sideV P w q k)|
        ≤ 1 * (1 + thetaW d * rhoW d + lamc d) * 1 := by
          apply mul_le_mul (mul_le_mul hk hc (abs_nonneg _) zero_le_one) hy (abs_nonneg _)
          have := abs_nonneg (cBT d B (Vals3.vacR σ (vAt P w y))); linarith
      _ = _ := by ring
  have hcard : (F.card : ℝ) ≤ 2 ^ (d - 1) := by
    have : F.card ≤ 2 ^ (d - 1) := by
      calc F.card ≤ (univ : Finset (Fin (d - 1))).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (d - 1) := by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast this
  have hpos : 0 ≤ 1 + thetaW d * rhoW d + lamc d := by
    have := thetaW_pos hd; have := one_lt_rhoW hd; have := lamc_pos hd; positivity
  calc _ ≤ ∑ B ∈ F, |(1 / (B.card : ℝ)) * cBT d B (Vals3.vacR σ (vAt P w y)) *
          ∏ k ∈ B, yW d σ (vAt P w q) (sideV P w q k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ F, (1 + thetaW d * rhoW d + lamc d) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * (1 + thetaW d * rhoW d + lamc d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ KtailT d := by unfold KtailT; exact mul_le_mul_of_nonneg_right hcard hpos

theorem abs_aSW_le (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ)
    (σ : Finset V) : |aSW P w i σ| ≤ thetaW d * rhoW d := by
  have hθ := thetaW_pos hd
  have hr := one_lt_rhoW hd
  set P0 := ∏ k : Fin (d - 1), (1 - occO σ (sideV P w i k))
  have hP0 : 0 ≤ P0 := Finset.prod_nonneg fun k _ => by
    have := (occO_mem σ (sideV P w i k)).2; linarith
  have hP1 : P0 ≤ 1 := Finset.prod_le_one₀ (fun k _ => by
    have := (occO_mem σ (sideV P w i k)).2; linarith) (fun k _ => by
    have := (occO_mem σ (sideV P w i k)).1; linarith)
  unfold aSW
  rw [abs_of_nonneg (mul_nonneg hθ.le (by nlinarith))]
  have : 1 + (rhoW d - 1) * P0 ≤ rhoW d := by nlinarith
  calc thetaW d * (1 + (rhoW d - 1) * P0) ≤ thetaW d * rhoW d := mul_le_mul_of_nonneg_left this hθ.le

/-- **The end factor of every run is bounded by `KtailT d`** (`proof/words.md:104`). -/
theorem runOfDesc_tail_le (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t)
    (δ : RunDesc d) (σ : Finset V) : |(runOfDesc P w δ).tail σ| ≤ KtailT d := by
  have hK := one_le_KtailT hd
  have hθ := thetaW_pos hd
  have hl := lamc_pos hd
  unfold runOfDesc
  have hθρ : 0 ≤ thetaW d * rhoW d := by have := one_lt_rhoW hd; positivity
  rcases δ with ⟨dir, p, a, _ | ℓ⟩
  · by_cases ha : a = 0
    · simp only [ha, if_true]
      exact (abs_yW_le (by omega) _ _ _).trans (by linarith)
    · simp only [ha, if_false]
      rw [abs_mul]
      exact (mul_le_mul (abs_aSW_le hd P w _ σ) (abs_yW_le (by omega) _ _ _) (abs_nonneg _) hθρ).trans
        (by linarith)
  · exact abs_succTail_le hd P w _ _ ℓ σ

/-- **(W8-2) The run bound** `|runFac| ≤ K_T θ^b` (`proof/words.md:104`; root `Vals3.runFac_abs_le`). -/
theorem runs_bound (hd : 2 ≤ d) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (δ : RunDesc d)
    (σ : Finset V) :
    |Vals3.runFac d P.G (runOfDesc P w δ) σ| ≤ KtailT d * thetaRun d ^ (runOfDesc P w δ).piv.length :=
  Vals3.runFac_abs_le hd P.G _ σ (runOfDesc_tail_le hd P w δ σ)

end Geometry

/-! ## 3. The runs of a record, given the start pivots -/

section Records

variable {d : ℕ}

/-- The run outcome recorded by a history event (`SCPhiWords.lean:136–137`): direction, `a`, success label. -/
def evRun : Ev d → Option (Dir × ℕ × Option (Fin (d - 1)))
  | .succ dir a ℓ => some (dir, a, some ℓ)
  | .exh dir a => some (dir, a, none)
  | _ => none

/-- The run events of a record: the histories of its stretch members and terminal (`SCPhiPlace.lean:238`). -/
def recRunEvs (I : IRec2 d) : List (Dir × ℕ × Option (Fin (d - 1))) :=
  (I.base.str ++ [I.base.term]).flatMap fun r => r.hist.filterMap evRun

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The runs of a record on the path, given start pivots `st I`** (`proof/words.md:99–106`); `st` is finding W8-S. -/
def runsAt (P : DirectedProblem V d) (st : IRec2 d → List ℕ) {t m : ℕ} :
    Word d t × (Fin t → Fin m) → IRec2 d → List (Vals3.RunW V) :=
  fun p I => ((recRunEvs I).zip (st I)).map fun e => runOfDesc P p.1 ⟨e.1.1, e.2, e.1.2.1, e.1.2.2⟩

/-- **(W8-3)** A record without run events (no outward incidence continued) has no runs (`proof/words.md:99`). -/
theorem runs_nil_of_no_outward (P : DirectedProblem V d) (st : IRec2 d → List ℕ) {t m : ℕ}
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (h : recRunEvs I = []) : runsAt P st p I = [] := by
  simp [runsAt, h]

/-- **(W8-4)** With a run event and a start pivot, the run list is nonempty (`proof/words.md:99`). -/
theorem runsAt_ne_nil (P : DirectedProblem V d) (st : IRec2 d → List ℕ) {t m : ℕ}
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (h : recRunEvs I ≠ []) (hs : st I ≠ []) :
    runsAt P st p I ≠ [] := by
  unfold runsAt
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨s, ss, hs'⟩ := List.exists_cons_of_ne_nil hs
  rw [he, hs']; simp

/-- A record with one run event (an exhaustion to the right after one continuation), at `d = 2` (`SCPhiWords.lean:137`). -/
def recOneRun : IRec2 2 :=
  ⟨⟨[], [], ⟨0, 0, 1, 1, 1, 1, 0, 0, 1, 1, [.rowB3, .exh .R 1], []⟩, .D, 0, 0, [], 0, (1, 0, 0), 0, false⟩, []⟩

theorem recOneRun_evs : recRunEvs recOneRun = [(.R, 1, none)] := by decide

/-- **(W8-4, instance)** `recOneRun` has a nonempty run list as soon as its start pivot is supplied (`proof/words.md:99`). -/
theorem runsTrue_nontrivial (P : DirectedProblem V 2) (st : IRec2 2 → List ℕ) {t m : ℕ}
    (p : Word 2 t × (Fin t → Fin m)) (hs : st recOneRun ≠ []) : runsAt P st p recOneRun ≠ [] :=
  runsAt_ne_nil P st p recOneRun (by rw [recOneRun_evs]; simp) hs

/-- **(W8-2) for the run part of a record** (root `Vals3.runPart_abs_le`, `SCPhi3Vals.lean:106`). -/
theorem runsAt_bound (hd : 2 ≤ d) (P : DirectedProblem V d) (st : IRec2 d → List ℕ) {t m : ℕ}
    (p : Word d t × (Fin t → Fin m)) (I : IRec2 d) (σ : Finset V) :
    ‖Vals3.runPart d P.G (runsAt P st p I) σ‖ ≤
      ((runsAt P st p I).map fun ρ => KtailT d * thetaW d ^ ρ.piv.length).prod := by
  refine Vals3.runPart_abs_le hd P.G _ σ (fun _ => KtailT d) fun ρ hρ => ?_
  unfold runsAt at hρ
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hρ
  exact runOfDesc_tail_le hd P p.1 _ σ

end Records

/-! ## 4. Finding W8-S: the start pivot of a run is not a function of the record -/

namespace W8X

/-- An untouched original record `[s, e]` of degree 1 (`OrigOK`, `SCPhiWords.lean:571`). -/
def w8xO (s e : ℕ) : Rec 2 := ⟨s, e, 1, e + 1 - s, 1, 0, 0, 0, 0, 0, [], []⟩

/-- The original word `U2(e, F)` on `[s, e]` (`SCPhiWords.lean:563`). -/
def w8xU2 (s e : ℕ) : Item 2 := .wd ⟨w8xO s e, .U2 e .F, false⟩

/-- The right neighbour after its own stage (row C0, `S.M`): the completed `CD(27)` (`SCPhiWords.lean:436`). -/
def w8xCD : Item 2 := .wd ⟨{ w8xO 27 27 with stg := 1, hist := [.rowC0, .sM] }, .CD 27, false⟩

def w8xC1₀ : List (Item 2) := [.ob 0 0 [], w8xU2 10 10, w8xU2 18 19, w8xU2 27 27, .ob 100 100 []]
def w8xC2₀ : List (Item 2) := [.ob 0 0 [], w8xU2 10 11, w8xU2 19 19, w8xU2 27 27, .ob 100 100 []]
def w8xC1 : List (Item 2) := [.ob 0 0 [], w8xU2 10 10, w8xU2 18 19, w8xCD, .ob 100 100 []]
def w8xC2 : List (Item 2) := [.ob 0 0 [], w8xU2 10 11, w8xU2 19 19, w8xCD, .ob 100 100 []]

/-- The common merged word after the row-C4 stage with both runs exhausted after one continuation (`SCPhiWords.lean:366`). -/
def w8xM : Rec 2 :=
  ⟨10, 27, 3, 4, 3, 2, 2, 0, 2, 2, [.rowC4, .exh .L 1, .exh .R 1, .absorb .R 2, .rowC0, .sM, .absorb .L 0], []⟩

def w8xF : List (Item 2) := [.ob 0 0 [], .wd ⟨w8xM, .U2 27 .M, false⟩, .ob 100 100 []]

/-- **Finding W8-S**: different-shape originals reach the same `w8xF` via row-C4 left runs from 18 vs 19 (`SCPhiWords.lean:470`). -/
theorem runStart_not_determined :
    InitOK 6 2 w8xC1₀ ∧ InitOK 6 2 w8xC2₀ ∧ w8xC1₀ ≠ w8xC2₀ ∧
      some w8xC1 ∈ step 6 w8xC1₀ ∧ some w8xC2 ∈ step 6 w8xC2₀ ∧
      some w8xF ∈ step 6 w8xC1 ∧ some w8xF ∈ step 6 w8xC2 ∧
      focus w8xC1 = some ([.ob 0 0 []], w8xU2 10 10, ⟨w8xO 18 19, .U2 19 .F, false⟩, w8xCD, [.ob 100 100 []]) ∧
      focus w8xC2 = some ([.ob 0 0 []], w8xU2 10 11, ⟨w8xO 19 19, .U2 19 .F, false⟩, w8xCD, [.ob 100 100 []]) ∧
      some [Item.wd ⟨w8xM, .U2 27 .M, false⟩] ∈
        doPair 6 (w8xU2 10 10) ⟨w8xO 18 19, .U2 19 .F, false⟩ w8xCD
          { w8xO 18 19 with stg := 1, hist := [.rowC4] } [] (some (18, 0)) (some (19, 0)) ∧
      some [Item.wd ⟨w8xM, .U2 27 .M, false⟩] ∈
        doPair 6 (w8xU2 10 11) ⟨w8xO 19 19, .U2 19 .F, false⟩ w8xCD
          { w8xO 19 19 with stg := 1, hist := [.rowC4] } [] (some (19, 0)) (some (19, 0)) := by
  have hI : ∀ (s e : ℕ), s ≤ e → e + 1 - s ≤ 2 → InitItem 2 (w8xU2 s e) := by
    intro s e h1 h2
    exact ⟨rfl, h1, rfl, le_rfl, by simpa [w8xO] using h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  refine ⟨⟨⟨0, 0, rfl⟩, ⟨100, 100, rfl⟩, ?_, ?_⟩, ⟨⟨0, 0, rfl⟩, ⟨100, 100, rfl⟩, ?_, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · simp [w8xC1₀, GapRule, w8xU2, w8xO, Item.lo, Item.hi]
  · intro it hit
    simp only [w8xC1₀, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, rfl⟩
    · exact hI 10 10 (by norm_num) (by norm_num)
    · exact hI 18 19 (by norm_num) (by norm_num)
    · exact hI 27 27 (by norm_num) (by norm_num)
    · exact ⟨le_rfl, rfl⟩
  · simp [w8xC2₀, GapRule, w8xU2, w8xO, Item.lo, Item.hi]
  · intro it hit
    simp only [w8xC2₀, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, rfl⟩
    · exact hI 10 11 (by norm_num) (by norm_num)
    · exact hI 19 19 (by norm_num) (by norm_num)
    · exact hI 27 27 (by norm_num) (by norm_num)
    · exact ⟨le_rfl, rfl⟩

end W8X

end CritFPTAS.ConcreteCA1.L
