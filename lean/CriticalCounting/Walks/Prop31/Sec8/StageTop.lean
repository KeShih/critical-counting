import CriticalCounting.Walks.Prop31.Sec8.StageSum

/-!
# Sec8/StageTop: the sum of first-product squares at target stops (B3 S8.26)

Lane L8. Paper (§8, proof of Lemma 8.1, "Summation", tex 688):

> For the first product the total expected square at crossings in all restarted intervals forms a
> geometric sum by (eq:event). Each crossing launches at most `O(L)` individual stages. Including
> the initial polynomial number of pieces, the sum of the first-product squares on `u` at all
> target stops is `≼ ‖u‖²`.

and (tex 685) "Choose … `ε_0` so small that `2CΘ_0^{2θ} < 1/2`. The first product constant is
independent of these choices."

Formalization (stage model of `Stage.lean`, hypotheses `StageHyp`, `FstRefHyp` of `StageSum.lean`):
* `RClaim … I` — for a **restarted** interval stage on `I` started at `q` (`s(I)(q) ≤ ε₀`, all strict
  prefixes of `q` non-`ostop` with `s(I) < a`), for every target set `T ⊆ I ∩ J` and every `ũ`:
  `Σ_{j∈T} E_q[𝟙{s_j ≥ a} ‖(∏ K̃^*_j) ũ‖²] ≤ C_E C_L ‖ũ‖²`;
* `cross_bound`: at a crossing of `I` at `ρ`, the continuations (individual stages for `J'`,
  restarted stages on `I'_L`, `I'_R`) sum to `≤ 3 C_E C_L ‖ũ_ρ‖²` (S8.18 with `p ≤ 1` for the
  `≤ C_L` individual stages; `RClaim` for the two strictly smaller pieces);
* `restart_bound` (induction on `|I|`): `RClaim` holds for every piece, using `stage_step`, Doob
  (`cross_prob`: `p ≤ ε₀/a = Θ₀`) and `C_E Θ₀^{2θ} ≤ 1/4` (B3 S8.27 step 4: `2C_EΘ₀^{2θ} ≤ 1/2`);
* **`stage_first_sum`** (**S8.26**): with `M ≥` the number of initial pieces of the targets,
  `Σ_{j∈J} E[𝟙{s_j ≥ a} ‖(∏_{k} K̃^{*}_{j,k}) u‖²] ≤ 3 C_E² C_L M ‖u‖²` (stopping rule
  `ostop ∨ s_j ≥ a`; the stage first factors `Kst j` of `Stage.lean`).

Deviation (improvement of the constant, no weakening): the geometric sum is organised as an
induction on the size of the piece, which gives `P_F = 3 C_E² C_L M` instead of the blueprint's
`C_E² C_L (1 + 4C_E) M`; `Θ₀ ≤ 1/4` is not needed here.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

/-- The restart claim for a piece `I` with constant `CB`. -/
def RClaim (Λ : LiftSys ι w) (s : Bool) (S : StageData d ι κ) (n : ℕ) (J : Finset κ)
    (Pc : Finset κ → Prop) (ε0 CB : ℝ) (I : Finset κ) : Prop :=
  Pc I → ∀ q : Word d, S.sI I q ≤ ε0 → (∀ k < q.length, S.sI I (q.take k) < S.a) →
    (∀ k < q.length, S.ostop (q.take k) = false) → ∀ T : Finset κ, T ⊆ I → T ⊆ J →
    ∀ u : ι → ℂ, Phi S Λ s n T (fun _ => .inter I) q u ≤ CB * nsq w u

section main

variable (hd : 2 ≤ d) (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (S : StageData d ι κ)
include hd

/-- **Crossing bound**: at a crossing of `I` at `ρ` the continuations of the targets sum to at
most `3 C_E C_L ‖ũ‖²`, given the restart claim for strictly smaller pieces. -/
theorem cross_bound {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {β Cp γ1 : ℝ} (F : FstRefHyp hw Λ s S J Pc β Cp γ1 n)
    {I : Finset κ} (hI : Pc I)
    (hR : ∀ I' : Finset κ, I'.card < I.card → RClaim Λ s S n J Pc ε0 (CE d Cp * CL) I')
    {ρ : Word d} (hc : S.a ≤ S.sI I ρ) (hpre : ∀ k < ρ.length, S.sI I (ρ.take k) < S.a)
    (hqo : ∀ k < ρ.length, S.ostop (ρ.take k) = false) {T : Finset κ} (hTI : T ⊆ I)
    (hTJ : T ⊆ J) (u : ι → ℂ) :
    Phi S Λ s n T (fun j => S.tr j ρ (.inter I)) ρ u ≤ 3 * (CE d Cp * CL) * nsq w u := by
  obtain ⟨hJ'I, hLI, hJ'c, hL, hRr, hPL, hPR⟩ := H.split I ρ hI hc hpre hqo
  set J' := (S.spl I ρ).1 with hJ'
  set L := (S.spl I ρ).2 with hLd
  set R := S.rest I ρ with hRd
  have hu := nsq_nonneg hw u
  have hCE := one_le_CE hd Cp
  have hCL := H.CL_nonneg
  set φ : κ → ℝ := fun j => tE (S.ts j) (fun y => S.Tj j y *
    nsq w (fwdProc Λ s (S.KQ j (S.tr j ρ (.inter I)) ρ) ρ u y)) ρ (n - ρ.length) with hφ
  change ∑ j ∈ T, φ j ≤ _
  rw [← sum_filter_add_sum_filter_not T (· ∈ J'),
    ← sum_filter_add_sum_filter_not (T.filter (· ∉ J')) (· ∈ L)]
  -- individual stages
  have h1 : ∑ j ∈ T.filter (· ∈ J'), φ j ≤ CL * CE d Cp * nsq w u := by
    calc ∑ j ∈ T.filter (· ∈ J'), φ j ≤ ∑ _j ∈ T.filter (· ∈ J'), CE d Cp * nsq w u := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjT, hjJ'⟩ := mem_filter.mp hj
          simp only [φ]
          rw [S.tr_cross hc, if_pos hjJ']
          exact indiv_bound hw Λ s S hd F (hTJ hjT) ρ u
      _ = (T.filter (· ∈ J')).card * (CE d Cp * nsq w u) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ CL * (CE d Cp * nsq w u) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ hJ'c
          exact_mod_cast card_le_card fun j hj => (mem_filter.mp hj).2
      _ = _ := by ring
  -- restarted stages
  have hne : ∀ K : Finset κ, K ⊆ I → S.sI K ρ ≤ ε0 → K.card < I.card := by
    intro K hK hs
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK, fun h => ?_⟩)
    rw [h] at hs; linarith [H.eps_lt]
  have hpreK : ∀ K : Finset κ, K ⊆ I → ∀ k < ρ.length, S.sI K (ρ.take k) < S.a :=
    fun K hK k hk => lt_of_le_of_lt (H.mono K I _ hK) (hpre k hk)
  have h2 : ∑ j ∈ (T.filter (· ∉ J')).filter (· ∈ L), φ j ≤ CE d Cp * CL * nsq w u := by
    have e : ∑ j ∈ (T.filter (· ∉ J')).filter (· ∈ L), φ j =
        Phi S Λ s n ((T.filter (· ∉ J')).filter (· ∈ L)) (fun _ => .inter L) ρ u := by
      unfold Phi
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjL⟩ := mem_filter.mp hj
      obtain ⟨_, hjJ'⟩ := mem_filter.mp hj1
      simp only [φ]
      rw [S.tr_cross hc, if_neg hjJ', if_pos hjL]
    rw [e]
    refine hR L (hne L hLI hL) hPL ρ hL (hpreK L hLI) hqo _ (fun j hj => ?_) (fun j hj => ?_) u
    · exact (mem_filter.mp hj).2
    · exact hTJ (mem_filter.mp (mem_filter.mp hj).1).1
  have hRI : R ⊆ I := fun j hj => by
    simp only [hRd, StageData.rest, mem_sdiff] at hj; exact hj.1.1
  have h3 : ∑ j ∈ (T.filter (· ∉ J')).filter (· ∉ L), φ j ≤ CE d Cp * CL * nsq w u := by
    have e : ∑ j ∈ (T.filter (· ∉ J')).filter (· ∉ L), φ j =
        Phi S Λ s n ((T.filter (· ∉ J')).filter (· ∉ L)) (fun _ => .inter R) ρ u := by
      unfold Phi
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj1, hjL⟩ := mem_filter.mp hj
      obtain ⟨_, hjJ'⟩ := mem_filter.mp hj1
      simp only [φ]
      rw [S.tr_cross hc, if_neg hjJ', if_neg hjL]
    rw [e]
    refine hR R (hne R hRI hRr) hPR ρ hRr (hpreK R hRI) hqo _ (fun j hj => ?_) (fun j hj => ?_) u
    · obtain ⟨hj1, hjL⟩ := mem_filter.mp hj
      obtain ⟨hjT, hjJ'⟩ := mem_filter.mp hj1
      simp only [hRd, StageData.rest, mem_sdiff]
      exact ⟨⟨hTI hjT, hjJ'⟩, hjL⟩
    · exact hTJ (mem_filter.mp (mem_filter.mp hj).1).1
  linarith

/-- **Restart bound** (geometric sum over restarted stages, by induction on the piece size). -/
theorem restart_bound {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {β Cp γ1 : ℝ} (F : FstRefHyp hw Λ s S J Pc β Cp γ1 n)
    (hΘ : CE d Cp * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4) :
    ∀ N : ℕ, ∀ I : Finset κ, I.card ≤ N → RClaim Λ s S n J Pc ε0 (CE d Cp * CL) I := by
  have hCE := one_le_CE hd Cp
  have hCL := H.CL_nonneg
  intro N
  induction N with
  | zero =>
    intro I hI0 _ q _ _ _ T hTI _ u
    have hI : I = ∅ := card_eq_zero.mp (by omega)
    have hT : T = ∅ := subset_empty.mp (hI ▸ hTI)
    subst hT
    simp only [Phi, sum_empty]
    exact mul_nonneg (by positivity) (nsq_nonneg hw u)
  | succ N ih =>
    intro I hcard hPc q hq hpre hqo T hTI hTJ u
    have hq' : S.sI I q < S.a := lt_of_le_of_lt hq H.eps_lt
    have hR : ∀ I' : Finset κ, I'.card < I.card → RClaim Λ s S n J Pc ε0 (CE d Cp * CL) I' :=
      fun I' h => ih I' (by omega)
    have hB : (0 : ℝ) ≤ 3 * (CE d Cp * CL) := by positivity
    have hst := stage_step hw Λ s S hd H F hPc hq' hTI hTJ hB (fun x _ hc hpre' u' =>
      cross_bound hd hw Λ s S H F hPc hR hc
        (StageData.prefix_concat (P := fun y => S.sI I y < S.a) hpre
          (fun k hk => ((S.crS_false).mp (hpre' k hk)).2))
        (StageData.prefix_concat (P := fun y => S.ostop y = false) hqo
          (fun k hk => ((S.crS_false).mp (hpre' k hk)).1)) hTI hTJ u') u
    set p := tE (S.crS I) (S.Ecr I) q (n - q.length)
    have hp0 : 0 ≤ p := tE_nonneg' _ (fun y => by
      rcases S.Ecr01 I y with h | h <;> rw [h] <;> norm_num) _ _
    have hp1 : p ≤ ε0 / S.a :=
      (cross_prob S H I q).trans (div_le_div_of_nonneg_right hq H.a_pos.le)
    have hθ : 0 ≤ 2 * thetaF d := by have := thetaF_pos hd; positivity
    have hpp : p ^ (2 * thetaF d) ≤ (ε0 / S.a) ^ (2 * thetaF d) :=
      Real.rpow_le_rpow hp0 hp1 hθ
    have hu := nsq_nonneg hw u
    have h4 : p ^ (2 * thetaF d) * CE d Cp * nsq w u ≤ 1 / 4 * nsq w u := by
      have := mul_le_mul_of_nonneg_left hpp (by linarith : (0 : ℝ) ≤ CE d Cp)
      nlinarith
    calc Phi S Λ s n T (fun _ => .inter I) q u
        ≤ 3 * (CE d Cp * CL) * (p ^ (2 * thetaF d) * CE d Cp * nsq w u) := hst
      _ ≤ 3 * (CE d Cp * CL) * (1 / 4 * nsq w u) := mul_le_mul_of_nonneg_left h4 hB
      _ ≤ CE d Cp * CL * nsq w u := by
          have h0 : (0 : ℝ) ≤ CE d Cp := by linarith
          nlinarith [mul_nonneg (mul_nonneg h0 hCL) hu]

/-- **S8.26 (sum of first-product squares at target stops).** -/
theorem stage_first_sum {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {β Cp γ1 : ℝ} (F : FstRefHyp hw Λ s S J Pc β Cp γ1 n)
    (hΘ : CE d Cp * (ε0 / S.a) ^ (2 * thetaF d) ≤ 1 / 4) {M : ℝ}
    (hM : ((J.image S.piece0).card : ℝ) ≤ M) (u : ι → ℂ) :
    ∑ j ∈ J, tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.Kst j) [] u y)) [] n ≤
      3 * CE d Cp ^ 2 * CL * M * nsq w u := by
  have hCE := one_le_CE hd Cp
  have hCL := H.CL_nonneg
  have hu := nsq_nonneg hw u
  have hRall : ∀ I' : Finset κ, RClaim Λ s S n J Pc ε0 (CE d Cp * CL) I' :=
    fun I' => restart_bound hd hw Λ s S H F hΘ I'.card I' le_rfl
  have hB : (0 : ℝ) ≤ 3 * (CE d Cp * CL) := by positivity
  have hpiece : ∀ I0 ∈ J.image S.piece0,
      ∑ j ∈ J.filter (fun j => S.piece0 j = I0),
        tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.Kst j) [] u y)) [] n ≤
        3 * CE d Cp ^ 2 * CL * nsq w u := by
    intro I0 hI0
    obtain ⟨j0, hj0, hj0I⟩ := mem_image.mp hI0
    have hPc : Pc I0 := hj0I ▸ H.piece0_pc j0 hj0
    set T := J.filter (fun j => S.piece0 j = I0)
    have hTI : T ⊆ I0 := fun j hj => by
      obtain ⟨hjJ, hjI⟩ := mem_filter.mp hj
      exact hjI ▸ H.piece0_mem j hjJ
    have hTJ : T ⊆ J := filter_subset _ _
    have e : ∑ j ∈ T, tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.Kst j) [] u y)) [] n
        = Phi S Λ s n T (fun j => S.tr j [] (.inter I0)) [] u := by
      unfold Phi
      refine sum_congr rfl fun j hj => ?_
      have hjI : S.piece0 j = I0 := (mem_filter.mp hj).2
      simp only [StageData.Kst, hjI, List.length_nil, Nat.sub_zero]
    rw [e]
    by_cases hc : S.a ≤ S.sI I0 []
    · have := cross_bound hd hw Λ s S H F hPc (fun I' _ => hRall I') hc (by simp) (by simp)
        hTI hTJ u
      have h2 : 3 * (CE d Cp * CL) * nsq w u ≤ 3 * CE d Cp ^ 2 * CL * nsq w u := by
        have : 0 ≤ 3 * CE d Cp * CL * nsq w u := by positivity
        nlinarith
      linarith
    · have hc' : S.sI I0 [] < S.a := not_le.mp hc
      have e2 : (fun j => S.tr j [] (.inter I0)) = fun _ => (.inter I0 : Stg κ) :=
        funext fun j => S.tr_inter_of_lt hc'
      rw [e2]
      have hst := stage_step hw Λ s S hd H F hPc hc' hTI hTJ hB (fun x _ hc2 hpre' u' =>
        cross_bound hd hw Λ s S H F hPc (fun I' _ => hRall I') hc2
          (StageData.prefix_concat (P := fun y => S.sI I0 y < S.a) (by simp)
            (fun k hk => ((S.crS_false).mp (hpre' k hk)).2))
          (StageData.prefix_concat (P := fun y => S.ostop y = false) (by simp)
            (fun k hk => ((S.crS_false).mp (hpre' k hk)).1)) hTI hTJ u') u
      set p := tE (S.crS I0) (S.Ecr I0) [] (n - ([] : Word d).length)
      have hNE : NeZero d := ⟨by omega⟩
      have hp0 : 0 ≤ p := tE_nonneg' _ (fun y => by
        rcases S.Ecr01 I0 y with h | h <;> rw [h] <;> norm_num) _ _
      have hp1 : p ≤ 1 := tE_le_one _ (fun y => by
        rcases S.Ecr01 I0 y with h | h <;> rw [h] <;> norm_num) _ _
      have hpp : p ^ (2 * thetaF d) ≤ 1 :=
        Real.rpow_le_one hp0 hp1 (by have := thetaF_pos hd; positivity)
      have h4 : p ^ (2 * thetaF d) * CE d Cp * nsq w u ≤ CE d Cp * nsq w u := by
        have : 0 ≤ CE d Cp * nsq w u := by positivity
        nlinarith
      calc Phi S Λ s n T (fun _ => .inter I0) [] u
          ≤ 3 * (CE d Cp * CL) * (p ^ (2 * thetaF d) * CE d Cp * nsq w u) := hst
        _ ≤ 3 * (CE d Cp * CL) * (CE d Cp * nsq w u) := mul_le_mul_of_nonneg_left h4 hB
        _ = 3 * CE d Cp ^ 2 * CL * nsq w u := by ring
  rw [← sum_fiberwise_of_maps_to (g := S.piece0) (t := J.image S.piece0)
    (fun j hj => mem_image_of_mem _ hj)]
  calc ∑ I0 ∈ J.image S.piece0, ∑ j ∈ J.filter (fun j => S.piece0 j = I0),
        tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.Kst j) [] u y)) [] n
      ≤ ∑ _I0 ∈ J.image S.piece0, 3 * CE d Cp ^ 2 * CL * nsq w u := sum_le_sum hpiece
    _ = (J.image S.piece0).card * (3 * CE d Cp ^ 2 * CL * nsq w u) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ M * (3 * CE d Cp ^ 2 * CL * nsq w u) :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by ring

end main

end CriticalCounting.Walks.Prop31.Sec8
