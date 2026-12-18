import CriticalCounting.Walks.Prop31.Sec8.StageTop

/-!
# Sec8/Stage81: Lemma 8.1 with the stage sum and the target probability proved (B3 S8.11)

Lane L8. Paper (§8, Lemma 8.1 and its proof, tex 637–643, 685, 688):

> `Σ_j ‖U_j u‖²/(h_j+δ) ≼ ‖u‖²`. (eq:sharing) … A target stop requires `max s_j ≥ a` on the original
> path, of probability at most `h_j/a`. … Including the initial polynomial number of pieces, the sum
> of the first-product squares on `u` at all target stops is `≼ ‖u‖²`. Earlier target-specific
> failures only remove terms.

`lemma81_stage` is `lemma81_split` (`Lemma81b.lean`) with
* the first factor `Kst j := S.Kst j` (the stage first factor of `Stage.lean`: `K^*` of the reference
  system of the stage of `j` at the row) and the second factor `Q j := QS (P j) (ref of the stage)`;
  the factorization `K^{ch} = K^* Q` (S8.19) is **proved** (`KstS_mul_QS`);
* `hFs` (S8.26) **proved** from the stage model (`stage_first_sum`, with `P_F = 3 C_E² C_L M`) and
  the transfer from the comparison's stopping rule to `ostop ∨ s_j ≥ a` ("earlier target-specific
  failures only remove terms": `tE_le_transfer`);
* `hp` (S8.13(a,d)) **proved** by optional stopping (`prob_le_mart`) from: `s_j ≥ 0`, `s_j` a
  martingale at non-`ostop` rows, a target stop has `s_j ≥ a`, and `s_j(root) ≤ h_j`.

Remaining hypotheses (all explicit), beyond those of `lemma81_split` other than `hFs`, `hp`, `hfac`:
* graph-level (stage model): `StageHyp S n ε₀ C_L Pc J`; `hYj` (the individual reference is the
  prior `D^{(j)}` of the comparison: `S.Yj j = (P j).Y1`); `hstopO`, `hstopT` (the comparison of `j`
  stops at `ostop` and at `s_j ≥ a`); `htgtT` (a target stop has `s_j ≥ a`); `hsj0`, `hmj` (`s_j ≥ 0`,
  martingale); `hsjh` (`s_j(root) ≤ h_j`); `hM` (number of initial pieces `≤ M`); `ha1` (`a ≤ 1`);
* cross-lane (first factors): `hboxI`, `htrI` (I-Trial for the interval references), `hpertI`,
  `hpertj` (analytic observation for the first rows), `γ₁`-smallness `hγ1`, `hγ1s`, `hsm1`;
* constants: `hΘ : C_E Θ₀^{2θ} ≤ 1/4` (B3 S8.27 step 4).
`hPert2`, `hCar2` (second factor, S8.21 (pert), S8.23) are kept as in `lemma81_split`, now for the
stage second factor `Q`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- The stage second factor `Q_{j,y,i} = K^{ch}_i / K^*_i`. -/
def StageData.Qst (S : StageData d ι κ) (P : κ → CmpData d ι) (j : κ) :
    Word d → Fin d → ι → ℝ :=
  fun y i => QS (P j) (S.refOf j (S.stage j y)) y i

/-- **S8.19 for the stage factors**: `K^{ch}_{j} = K^*_{j} · Q_{j}`. -/
lemma StageData.fac (hd : 2 ≤ d) (S : StageData d ι κ) (P : κ → CmpData d ι)
    (H : ∀ j, CmpHyp (P j)) (hYj : ∀ j, S.Yj j = (P j).Y1)
    (hboxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2) (j : κ) (y : Word d) (i : Fin d) :
    (P j).Kch y i = S.Kst j y i * S.Qst P j y i := by
  have hbox : ∀ y' x, S.refOf j (S.stage j y) y' x ∈ Set.Icc (0 : ℝ) 2 := by
    intro y' x
    cases S.stage j y with
    | inter I => exact hboxI I y' x
    | indiv => simp only [StageData.refOf, hYj]; exact (H j).box1 y' x
  rw [S.Kst_eq]
  exact KstS_mul_QS hd (P j) hbox y i

/-- **S8.13(a,d)**: the target probability is at most `h_j/a`. -/
theorem stage_target_prob (S : StageData d ι κ) {stop : Word d → Bool} {tgt : Word d → ℝ}
    {j : κ} (n : ℕ) (ha : 0 < S.a) (htgt : ∀ y, tgt y = 0 ∨ tgt y = 1)
    (hstopO : ∀ y, S.ostop y = true → stop y = true)
    (htgtT : ∀ y, tgt y = 1 → S.a ≤ S.sj j y) (hsj0 : ∀ y, 0 ≤ S.sj j y)
    (hmj : ∀ y : Word d, y.length < n → S.ostop y = false →
      S.sj j y = (∑ i, S.sj j (y ++ [i])) / d)
    {hj : ℝ} (hsjh : S.sj j [] ≤ hj) :
    tE stop tgt [] n ≤ hj / S.a := by
  refine (prob_le_mart stop ha [] n (fun x hx hs => ?_) (fun y => ?_)).trans
    (div_le_div_of_nonneg_right hsjh ha.le)
  · refine hmj _ (by simpa using hx) ?_
    cases h : S.ostop ([] ++ x)
    · rfl
    · rw [hstopO _ h] at hs; exact absurd hs (by simp)
  · rcases htgt y with h | h
    · rw [h]; exact div_nonneg (hsj0 y) ha.le
    · rw [h, le_div_iff₀ ha, one_mul]; exact htgtT y h

/-- Transfer from the comparison's stopping rule to `ostop ∨ s_j ≥ a`. -/
theorem stage_transfer (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (S : StageData d ι κ)
    {stop : Word d → Bool} {tgt : Word d → ℝ} {j : κ} (htgt : ∀ y, tgt y = 0 ∨ tgt y = 1)
    (hstopO : ∀ y, S.ostop y = true → stop y = true)
    (hstopT : ∀ y, S.a ≤ S.sj j y → stop y = true)
    (htgtT : ∀ y, tgt y = 1 → S.a ≤ S.sj j y) (X : Word d → ι → ℂ) (n : ℕ) :
    tE stop (fun y => tgt y * nsq w (X y)) [] n ≤
      tE (S.ts j) (fun y => S.Tj j y * nsq w (X y)) [] n := by
  have : NeZero d := ⟨by omega⟩
  refine tE_le_transfer stop (S.ts j) (fun y => mul_nonneg (by
    rcases S.Tj01 j y with h | h <;> rw [h] <;> norm_num) (nsq_nonneg hw _)) n []
    fun x _ hp _ => ?_
  rcases htgt ([] ++ x) with h | h
  · left; rw [h, zero_mul]
  · right
    have hT : S.a ≤ S.sj j ([] ++ x) := htgtT _ h
    refine ⟨fun k hk => ?_, Or.inr ?_, ?_⟩
    · have hs := hp k hk
      simp only [StageData.ts, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      constructor
      · cases ho : S.ostop ([] ++ x.take k)
        · rfl
        · rw [hstopO _ ho] at hs; exact absurd hs (by simp)
      · by_contra hc
        rw [hstopT _ (not_lt.mp hc)] at hs; exact absurd hs (by simp)
    · simp only [List.nil_append] at hT
      simp [StageData.ts, hT]
    · simp only [h, StageData.Tj, if_pos hT, le_refl]

/-- **Lemma 8.1 (eq:sharing)** with the stage construction: the first-factor sum (S8.26), the
target probability (S8.13) and the factorization (S8.19) are proved from the stage model. -/
theorem lemma81_stage (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool)
    (J : Finset κ) (P : κ → CmpData d ι) (H : ∀ j, CmpHyp (P j))
    {β γJ Cp γ : ℝ} (hβ : 0 ≤ β)
    (h1 : ∀ j, TrialSub Λ (P j).Y1 β) (h2 : ∀ j, TrialSub Λ (P j).Y2 β)
    (hJ : ∀ j, TrialSub Λ (P j).J γJ)
    (hAO : ∀ j p, (P j).stop p = false → PertHyp w Cp γ (chordR hw Λ s (P j) p))
    (hγ0 : 0 ≤ γ) (hγ : (2 * (2 * (d : ℝ) + 1)) ^ 2 * (d * β ^ 2 + γJ ^ 2) ≤ γ ^ 2)
    (n : ℕ) (hsmall : T71Small n (max (CCh d) Cp) (cCh d) γ)
    -- the stage model (graph level)
    (S : StageData d ι κ) {ε0 CL : ℝ} {Pc : Finset κ → Prop} (HS : StageHyp S n ε0 CL Pc J)
    (hYj : ∀ j, S.Yj j = (P j).Y1) {M : ℝ} (hM : ((J.image S.piece0).card : ℝ) ≤ M)
    -- first factors of the stage references (cross-lane)
    {Cp1 γ1 : ℝ} (hboxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2)
    (htrI : ∀ I, Pc I → TrialSub Λ (S.YI I) β)
    (hpertI : ∀ I, Pc I → FstPert hw Λ (!s) (S.YI I) Cp1 γ1)
    (hpertj : ∀ j ∈ J, FstPert hw Λ (!s) (P j).Y1 Cp1 γ1)
    (hγ1 : 0 ≤ γ1) (hγ1s : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2)
    (hsm1 : T71Small n (max (C1F d) Cp1) (c1F d) γ1)
    (hΘ : CE d Cp1 * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4)
    -- classification of the stops
    (tgt ct : κ → Word d → ℝ) (htgt : ∀ j y, tgt j y = 0 ∨ tgt j y = 1)
    (hct : ∀ j y, ct j y = 0 ∨ ct j y = 1)
    (hclass : ∀ j y, tgt j y = 0 → nzStop (P j) y = 1 → ct j y = 1)
    -- the comparison stops and target stops vs. the stage model (graph level)
    (hstopO : ∀ j ∈ J, ∀ y, S.ostop y = true → (P j).stop y = true)
    (hstopT : ∀ j ∈ J, ∀ y, S.a ≤ S.sj j y → (P j).stop y = true)
    (htgtT : ∀ j ∈ J, ∀ y, tgt j y = 1 → S.a ≤ S.sj j y)
    (hsj0 : ∀ j ∈ J, ∀ y, 0 ≤ S.sj j y)
    (hmj : ∀ j ∈ J, ∀ y : Word d, y.length < n → S.ostop y = false →
      S.sj j y = (∑ i, S.sj j (y ++ [i])) / d)
    (h : κ → ℝ) (hsjh : ∀ j ∈ J, S.sj j [] ≤ h j) (hh : ∀ j ∈ J, 0 ≤ h j)
    -- second factor (S8.21 pert: cross-lane; S8.23 car: open, other sub-lane)
    {σ1 Cp2 γ2 : ℝ} (hσ : 0 < σ1) (hσ1 : σ1 < 1 / 2) (D2 : κ → Word d → Seminorm ℂ (ι → ℂ))
    (hPert2 : ∀ j ∈ J, ∀ x : Word d, x.length < n → (P j).stop x = false →
      PertHyp w Cp2 γ2 (secRow Λ s (S.Qst P j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n)) (D2 j) x))
    (hCar2 : ∀ j ∈ J, ∀ x : Word d, x.length ≤ n → ∀ u : ι → ℂ,
      tS (P j).stop (fun y => (secRow Λ s (S.Qst P j) (QdS (P j))
        (fun y i => tilt (P j).stop (tgt j) [] n y i ^ σ1)
        (BS (P j) (tilt (P j).stop (tgt j) [] n)) (D2 j) y).D u ^ 2) x (n - x.length)
        ≤ γ2 ^ 2 * nsq w u)
    (hγ2 : 0 ≤ γ2) (hsm2 : T71Small n (max (C2S d) Cp2) (c2S d σ1) γ2)
    -- cutoff
    (u : ι → ℂ) {δ εc : ℝ} (ha1 : S.a ≤ 1) (hδ : 0 < δ)
    (hPc : ∀ j ∈ J, tE (P j).stop (ct j) [] n ≤ εc)
    (hcut : (J.card : ℝ) * (2 * (2 + 2 * β) ^ 2 * CprCh d Cp * εc) ≤ δ) :
    ∑ j ∈ J, nsq w (Zc Λ s (P j) u []) / (h j + δ) ≤
      (1 + 2 * (2 + 2 * β) ^ 2 * (32 * max (C2S d) Cp2 / c2S d σ1) * S.a⁻¹ *
        δ ^ (2 * σ1 - 1) * (3 * CE d Cp1 ^ 2 * CL * M)) * nsq w u := by
  have F : FstRefHyp hw Λ s S J Pc β Cp1 γ1 n :=
    { boxI := hboxI
      boxj := fun j _ y x => by rw [hYj]; exact (H j).box1 y x
      trI := htrI
      trj := fun j _ => by rw [hYj]; exact h1 j
      pertI := hpertI
      pertj := fun j hj => by rw [hYj]; exact hpertj j hj
      γ_nonneg := hγ1
      γ_ge := hγ1s
      small := hsm1 }
  have hFs : ∑ j ∈ J, tE (P j).stop (fun y => tgt j y * nsq w (fwdProc Λ s (S.Kst j) [] u y)) [] n
      ≤ 3 * CE d Cp1 ^ 2 * CL * M * nsq w u := by
    refine le_trans (sum_le_sum fun j hj => stage_transfer hd hw S (htgt j) (hstopO j hj)
      (hstopT j hj) (htgtT j hj) _ n) ?_
    exact stage_first_sum hd hw Λ s S HS F hΘ hM u
  have hp : ∀ j ∈ J, tE (P j).stop (tgt j) [] n ≤ h j / S.a := fun j hj =>
    stage_target_prob S n HS.a_pos (htgt j) (hstopO j hj) (htgtT j hj) (hsj0 j hj) (hmj j hj)
      (hsjh j hj)
  exact lemma81_split hd hw Λ s J P H hβ h1 h2 hJ hAO hγ0 hγ n hsmall S.Kst (S.Qst P)
    (S.fac hd P H hYj hboxI) tgt ct htgt hct hclass hσ hσ1 D2 hPert2 hCar2 hγ2 hsm2 u hFs h hh
    HS.a_pos ha1 hδ hp hPc hcut

end CriticalCounting.Walks.Prop31.Sec8
