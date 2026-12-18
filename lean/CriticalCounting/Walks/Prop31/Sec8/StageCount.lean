import CriticalCounting.Walks.Prop31.Sec8.StageProps

/-!
# Sec8/StageCount: the expected number of stages (B3 S8.22(d)) and summing over stages

Lane L8. Paper (§8, proof of Lemma 8.1, tex 687):

> A fixed target follows one interval at a time. From any subtree its expected number of stages is
> at most `2 + (1-Θ_0)^{-1}`. Summing conditionally at stage starts proves (eq:car) for these
> differences …

B3 S8.22(d): "from any row, the expected number of stages of a fixed `j` that are current or
still to start is `≤ 2 + 1/(1-Θ_0) ≤ 4`".

* `nX j y` — the conditional probability that the stage of `j` changes at the next step (a crossing
  of its interval stage at a child of `y`); `tS ostop (nX j) v` is the expected number of stage
  changes of `j` strictly after `v`;
* `pot ε₀ j y = s(I)(y)/(a-ε₀)` in an interval stage on `I`, `0` in the individual stage: a
  potential with `nX + E_i pot(y·i) ≤ pot(y)` (`pot_step`, from the martingale property of `s(I)` and
  S8.22(a));
* **`stage_count`** (**S8.22(d)**): from every reachable row, `E[#stage changes] ≤ a/(a-ε₀)`
  `= 1/(1-Θ₀)`; `stage_count_le4`: with `ε₀ ≤ a/4`, `1 + E[#changes] ≤ 4`;
* **`stage_sum_cost`** (summing conditionally at stage starts, for S8.23): for a stopping rule
  `stop ≥ ostop` and a row cost `f ≥ 0`, if from every reachable row `y` the expected cost until the
  stage of `j` changes (or `stop`) is `≤ c`, then the total expected cost from `v` is
  `≤ c (1 + a/(a-ε₀))`.

Deviation (sharper, no weakening): `1 + 1/(1-Θ₀)` in place of `2 + 1/(1-Θ₀)` (an individual stage
starts only at a crossing, which is counted once); requires `0 ≤ ε₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {κ : Type*} [DecidableEq κ]

namespace StageData

variable (S : StageData d ι κ)

/-- Crossing indicator of the current interval stage of `j` at the child `y·i`. -/
def xc (j : κ) (y : Word d) (i : Fin d) : ℝ :=
  match S.stage j y with
  | .inter I => if S.a ≤ S.sI I (y ++ [i]) then 1 else 0
  | .indiv => 0

/-- Conditional probability of a stage change of `j` at the next step. -/
def nX (j : κ) (y : Word d) : ℝ := (∑ i, S.xc j y i) / d

/-- The potential `s(I)/(a-ε₀)` (interval stage), `0` (individual stage). -/
def pot (ε0 : ℝ) (j : κ) (y : Word d) : ℝ :=
  match S.stage j y with
  | .inter I => S.sI I y / (S.a - ε0)
  | .indiv => 0

open scoped Classical in
/-- The stopping rule "`stop`, or the stage of `j` differs from its stage at `y`". -/
def chgS (stop : Word d → Bool) (j : κ) (y z : Word d) : Bool :=
  stop z || decide (S.stage j z ≠ S.stage j y)

lemma xc_nonneg (j : κ) (y : Word d) (i : Fin d) : 0 ≤ S.xc j y i := by
  unfold xc
  cases S.stage j y with
  | inter I => simp only; split_ifs <;> norm_num
  | indiv => exact le_rfl

lemma nX_nonneg (j : κ) (y : Word d) : 0 ≤ S.nX j y :=
  div_nonneg (sum_nonneg fun i _ => S.xc_nonneg j y i) (Nat.cast_nonneg _)

/-- A stage change at a child is a crossing. -/
lemma xc_of_change {j : κ} {y : Word d} {i : Fin d} (h : S.stage j (y ++ [i]) ≠ S.stage j y) :
    S.xc j y i = 1 := by
  rw [S.stage_snoc] at h
  unfold xc
  revert h
  cases S.stage j y with
  | indiv => intro h; exact absurd rfl h
  | inter I =>
    intro h
    simp only
    by_cases hc : S.a ≤ S.sI I (y ++ [i])
    · rw [if_pos hc]
    · rw [S.tr_inter_of_lt (not_le.mp hc)] at h; exact absurd rfl h

end StageData

section count

variable (S : StageData d ι κ)

lemma pot_nonneg {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (j : κ) (y : Word d) : 0 ≤ S.pot ε0 j y := by
  unfold StageData.pot
  cases S.stage j y with
  | indiv => exact le_rfl
  | inter I => exact div_nonneg (H.sI_nonneg I y) (by linarith [H.eps_lt])

/-- The potential at a reachable row is at most `a/(a-ε₀)`. -/
lemma pot_le {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {j : κ} (hj : j ∈ J) {y : Word d}
    (hy : ∀ k < y.length, S.ostop (y.take k) = false) : S.pot ε0 j y ≤ S.a / (S.a - ε0) := by
  have ha : 0 < S.a - ε0 := by linarith [H.eps_lt]
  unfold StageData.pot
  cases hs : S.stage j y with
  | indiv => exact div_nonneg H.a_pos.le ha.le
  | inter I =>
    simp only
    exact div_le_div_of_nonneg_right (stage_inter_props S H hj hy hs).2.2.1.le ha.le

/-- **The potential inequality** at a reachable non-`ostop` row of depth `< n`. -/
theorem pot_step {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J) {y : Word d}
    (hy : ∀ k < y.length, S.ostop (y.take k) = false) (hyo : S.ostop y = false)
    (hyn : y.length < n) :
    S.nX j y + (∑ i, S.pot ε0 j (y ++ [i])) / d ≤ S.pot ε0 j y := by
  have ha : 0 < S.a - ε0 := by linarith [H.eps_lt]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hinv := stage_inv S H hj y hy
  unfold StageData.nX
  rw [← add_div]
  have hreach : ∀ i : Fin d, ∀ k < (y ++ [i]).length, S.ostop ((y ++ [i]).take k) = false := by
    intro i k hk
    rcases lt_or_eq_of_le (show k ≤ y.length by simp at hk; omega) with hk | hk
    · rw [List.take_append_of_le_length hk.le]; exact hy k hk
    · rw [hk, List.take_left' rfl]; exact hyo
  unfold StageData.Inv at hinv
  revert hinv
  cases hs : S.stage j y with
  | indiv =>
    intro _
    have hz : ∀ i, S.xc j y i + S.pot ε0 j (y ++ [i]) = 0 := by
      intro i
      simp only [StageData.xc, StageData.pot, hs, S.stage_snoc, StageData.tr_indiv]; ring
    rw [← sum_add_distrib, sum_congr rfl fun i _ => hz i]
    simp [StageData.pot, hs]
  | inter I =>
    rintro ⟨hjI, hPc, hpre⟩
    have hpt : ∀ i, S.xc j y i + S.pot ε0 j (y ++ [i]) ≤ S.sI I (y ++ [i]) / (S.a - ε0) := by
      intro i
      simp only [StageData.xc, hs]
      by_cases hc : S.a ≤ S.sI I (y ++ [i])
      · rw [if_pos hc]
        have hpre' : ∀ k < (y ++ [i]).length, S.sI I ((y ++ [i]).take k) < S.a := by
          intro k hk
          rw [List.take_append_of_le_length (by simp at hk; omega)]
          exact hpre k (by simp at hk; omega)
        have hic := S.inv_cross H hjI hPc hc hpre' (hreach i) (j := j)
        have hpot : S.pot ε0 j (y ++ [i]) ≤ ε0 / (S.a - ε0) := by
          unfold StageData.pot
          rw [S.stage_snoc, hs]
          revert hic
          cases S.tr j (y ++ [i]) (.inter I) with
          | indiv => intro _; exact div_nonneg hε0 ha.le
          | inter I' => intro h; exact div_le_div_of_nonneg_right h.2.2.2.1 ha.le
        have e : 1 + ε0 / (S.a - ε0) = S.a / (S.a - ε0) := by field_simp; ring
        calc 1 + S.pot ε0 j (y ++ [i]) ≤ 1 + ε0 / (S.a - ε0) := by linarith
          _ = S.a / (S.a - ε0) := e
          _ ≤ _ := div_le_div_of_nonneg_right hc ha.le
      · rw [if_neg hc, zero_add]
        simp only [StageData.pot, S.stage_snoc, hs, S.tr_inter_of_lt (not_le.mp hc)]
        exact le_rfl
    rw [← sum_add_distrib]
    have hm := H.mI I y hyn hyo
    calc (∑ i, (S.xc j y i + S.pot ε0 j (y ++ [i]))) / d
        ≤ (∑ i, S.sI I (y ++ [i]) / (S.a - ε0)) / d :=
          div_le_div_of_nonneg_right (sum_le_sum fun i _ => hpt i) hd0
      _ = S.sI I y / (S.a - ε0) := by rw [← sum_div, hm]; ring
      _ = S.pot ε0 j y := by simp [StageData.pot, hs]

/-- Expected number of stage changes is bounded by the potential. -/
theorem stage_count_pot {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J) :
    ∀ (m : ℕ) (v : Word d), v.length + m ≤ n → (∀ k < v.length, S.ostop (v.take k) = false) →
      tS S.ostop (S.nX j) v m ≤ S.pot ε0 j v := by
  intro m
  induction m with
  | zero => intro v _ _; simpa using pot_nonneg S H j v
  | succ m ih =>
    intro v hvn hv
    by_cases ho : S.ostop v = true
    · rw [tS_of_stop _ ho]; exact pot_nonneg S H j v
    · have hof : S.ostop v = false := by simpa using ho
      rw [tS_succ_of_not _ _ hof]
      have hc : ∀ i : Fin d, tS S.ostop (S.nX j) (v ++ [i]) m ≤ S.pot ε0 j (v ++ [i]) := by
        intro i
        refine ih (v ++ [i]) (by simp; omega) fun k hk => ?_
        rcases lt_or_eq_of_le (show k ≤ v.length by simp at hk; omega) with hk | hk
        · rw [List.take_append_of_le_length hk.le]; exact hv k hk
        · rw [hk, List.take_left' rfl]; exact hof
      have := pot_step S H hε0 hj hv hof (by omega)
      have h2 : (∑ i, tS S.ostop (S.nX j) (v ++ [i]) m) / d ≤ (∑ i, S.pot ε0 j (v ++ [i])) / d :=
        div_le_div_of_nonneg_right (sum_le_sum fun i _ => hc i) (Nat.cast_nonneg _)
      linarith

/-- **S8.22(d)**: from every reachable row the expected number of stage changes of `j` is at
most `a/(a-ε₀) = 1/(1-Θ₀)`. -/
theorem stage_count {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J) (v : Word d)
    (hv : ∀ k < v.length, S.ostop (v.take k) = false) :
    tS S.ostop (S.nX j) v (n - v.length) ≤ S.a / (S.a - ε0) := by
  by_cases hvn : v.length ≤ n
  · exact (stage_count_pot S H hε0 hj (n - v.length) v (by omega) hv).trans
      (pot_le S H hj hv)
  · rw [show n - v.length = 0 by omega, tS_zero]
    exact div_nonneg H.a_pos.le (by linarith [H.eps_lt])

/-- **S8.22(d), numerical form**: with `Θ₀ = ε₀/a ≤ 1/4`, the expected number of stages of `j`
that are current or still to start is at most `4`. -/
theorem stage_count_le4 {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (hε0 : 0 ≤ ε0) (hΘ : ε0 ≤ S.a / 4) {j : κ} (hj : j ∈ J)
    (v : Word d) (hv : ∀ k < v.length, S.ostop (v.take k) = false) :
    1 + tS S.ostop (S.nX j) v (n - v.length) ≤ 4 := by
  have h := stage_count S H hε0 hj v hv
  have ha : 0 < S.a - ε0 := by linarith [H.eps_lt]
  have : S.a / (S.a - ε0) ≤ 4 / 3 := by
    rw [div_le_iff₀ ha]; linarith
  linarith

/-- **Summing conditionally at stage starts** (for S8.23). -/
theorem stage_sum_cost {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (hε0 : 0 ≤ ε0) {j : κ} (hj : j ∈ J)
    (stop : Word d → Bool) (hstop : ∀ y, S.ostop y = true → stop y = true)
    {f : Word d → ℝ} (hf : ∀ y, 0 ≤ f y) {c : ℝ}
    (hA : ∀ y : Word d, (∀ k < y.length, stop (y.take k) = false) → y.length ≤ n →
      tS (S.chgS stop j y) f y (n - y.length) ≤ c)
    (v : Word d) (hv : ∀ k < v.length, stop (v.take k) = false) (hvn : v.length ≤ n) :
    tS stop f v (n - v.length) ≤ c * (1 + S.a / (S.a - ε0)) := by
  have hc0 : 0 ≤ c := (tS_nonneg' _ hf _ _).trans (hA v hv hvn)
  have hos : ∀ y : Word d, (∀ k < y.length, stop (y.take k) = false) →
      ∀ k < y.length, S.ostop (y.take k) = false := by
    intro y hy k hk
    cases ho : S.ostop (y.take k)
    · rfl
    · have := hy k hk; rw [hstop _ ho] at this; exact absurd this (by simp)
  -- the key inequality, by induction on the remaining fuel
  have key : ∀ (m : ℕ) (v : Word d), v.length + m = n →
      (∀ k < v.length, stop (v.take k) = false) →
      tS stop f v m ≤ tS (S.chgS stop j v) f v m + c * tS stop (S.nX j) v m := by
    intro m
    induction m with
    | zero => intro v _ _; simp
    | succ m ih =>
      intro v hvn hv
      by_cases hs : stop v = true
      · have h1 : S.chgS stop j v v = true := by simp [StageData.chgS, hs]
        rw [tS_of_stop _ hs, tS_of_stop _ hs, tS_of_stop _ h1]; simp
      · have hsf : stop v = false := by simpa using hs
        have h1 : S.chgS stop j v v = false := by simp [StageData.chgS, hsf]
        rw [tS_succ_of_not _ _ hsf, tS_succ_of_not _ _ hsf, tS_succ_of_not _ _ h1]
        have hreach : ∀ i : Fin d, ∀ k < (v ++ [i]).length, stop ((v ++ [i]).take k) = false := by
          intro i k hk
          rcases lt_or_eq_of_le (show k ≤ v.length by simp at hk; omega) with hk | hk
          · rw [List.take_append_of_le_length hk.le]; exact hv k hk
          · rw [hk, List.take_left' rfl]; exact hsf
        have hci : ∀ i : Fin d, tS stop f (v ++ [i]) m ≤ tS (S.chgS stop j v) f (v ++ [i]) m +
            c * S.xc j v i + c * tS stop (S.nX j) (v ++ [i]) m := by
          intro i
          have hih := ih (v ++ [i]) (by simp; omega) (hreach i)
          by_cases hch : S.stage j (v ++ [i]) = S.stage j v
          · have e : S.chgS stop j (v ++ [i]) = S.chgS stop j v := by
              funext z; simp only [StageData.chgS]; rw [hch]
            rw [e] at hih
            have := mul_nonneg hc0 (S.xc_nonneg j v i)
            linarith
          · have hx := S.xc_of_change hch
            have hA' := hA (v ++ [i]) (hreach i) (by simp; omega)
            rw [show n - (v ++ [i]).length = m by simp; omega] at hA'
            have h0 : 0 ≤ tS (S.chgS stop j v) f (v ++ [i]) m := tS_nonneg' _ hf _ _
            rw [hx]
            linarith
        have hsum := sum_le_sum fun i (_ : i ∈ univ) => hci i
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
        have hd := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) d)
        rw [show S.nX j v = (∑ i, S.xc j v i) / d from rfl]
        rw [add_div, add_div] at hd
        have e1 : c * (∑ i, S.xc j v i) / d = c * ((∑ i, S.xc j v i) / d) := by ring
        have e2 : c * (∑ i, tS stop (S.nX j) (v ++ [i]) m) / d =
            c * ((∑ i, tS stop (S.nX j) (v ++ [i]) m) / d) := by ring
        rw [e1, e2] at hd
        rw [mul_add]
        linarith
  have hk := key (n - v.length) v (by omega) hv
  have hN : tS stop (S.nX j) v (n - v.length) ≤ S.a / (S.a - ε0) :=
    (tS_le_of_le_stop S.ostop hstop (S.nX_nonneg j) v _).trans
      (stage_count S H hε0 hj v (hos v hv))
  have := hA v hv hvn
  have := mul_le_mul_of_nonneg_left hN hc0
  nlinarith

end count

end CriticalCounting.Walks.Prop31.Sec8
