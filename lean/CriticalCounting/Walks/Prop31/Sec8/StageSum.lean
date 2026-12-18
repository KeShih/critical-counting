import CriticalCounting.Walks.Prop31.Sec8.Stage

/-!
# Sec8/StageSum: one stage of the first-product sum (B3 S8.18 inside S8.26, S8.22(c))

Lane L8. Paper (§8, proof of Lemma 8.1, tex 685, 688):

> Recompute the hitting probability from the restart. It is at most `ε_0`, so another crossing has
> conditional probability at most `Θ_0 = ε_0/a` by stopping the martingale. …
> For the first product the total expected square at crossings in all restarted intervals forms a
> geometric sum by (eq:event).

## Hypotheses
* `StageHyp S n ε₀ C_L Pc J` — the **graph-level facts** of the stage model (B3 S8.13(b–d), S8.22,
  I-52), as properties of functions on the prefix tree:
  `0 < a`, `ε₀ < a`, `0 ≤ C_L`; `s(I) ≥ 0`; `s(I)` is a martingale at every non-`ostop` row of depth
  `< n`; `s_j ≤ s(I)` for `j ∈ I` (`j ∈ J`); `s(K) ≤ s(K')` for `K ⊆ K'`; `j ∈ piece0 j` and
  `Pc (piece0 j)` (`j ∈ J`); and the **Lemma 5.2 split** at every *first* crossing `ρ` of an
  admissible piece `I` (`a ≤ s(I)(ρ)`, all strict prefixes non-`ostop` with `s(I) < a`):
  `J' ⊆ I`, `I'_L ⊆ I`, `|J'| ≤ C_L`, `s(I'_L)(ρ) ≤ ε₀`, `s(rest)(ρ) ≤ ε₀`, both admissible.
  (`Pc` = "sub-interval of a Lemma 5.2 piece"; on a first crossing `N_I` was not hit before `ρ`, so
  `s(I'_L)(ρ) ≤ G(v_ρ, N_{I'_L}) ≤ ε₀` by S8.13(b) and I-52.)
* `FstRefHyp … n` — the **cross-lane** inputs for the first factors of all references:
  angles in `[0,2]`, `TrialSub` (I-Trial at subtree roots), `FstPert` (analytic observation),
  and the Lemma 7.1 smallness for the first rows (`γ₁`, `T71Small`).

## Statements
* `Phi … T st q ũ` — `Σ_{j∈T} E_q[𝟙{s_j ≥ a} ‖(∏ K̃^*) ũ‖²]` on the tree stopped by `ostop ∨ s_j ≥ a`,
  with the stage first factors of `j` from `q` (stage `st j` at `q`);
* `indiv_bound` (S8.18 for an individual stage, `p ≤ 1`): `≤ C_E ‖ũ‖²` for one target;
* `cross_prob` (**S8.22(c)**, S8.13(d)): `P_q(crossing of I) ≤ s(I)(q)/a`;
* **`stage_step`**: for an interval stage on `I` started at `q` (`s(I)(q) < a`): if at every crossing
  `ρ` the continuation sum is `≤ B ‖ũ_ρ‖²`, then `Phi ≤ B · p^{2θ} C_E ‖ũ‖²`, `p = P_q(crossing)`
  (S8.18 applied to the stage with the crossing event).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {w : ι → ℝ} {κ : Type*} [DecidableEq κ]

lemma T71Small.mono {n m : ℕ} {C c γ : ℝ} (h : T71Small n C c γ) (hmn : m ≤ n) :
    T71Small m C c γ := by
  obtain ⟨K, hK, hs⟩ := h; exact ⟨K, hmn.trans hK, hs⟩

/-- Graph-level facts of the stage model. -/
structure StageHyp (S : StageData d ι κ) (n : ℕ) (ε0 CL : ℝ) (Pc : Finset κ → Prop)
    (J : Finset κ) : Prop where
  a_pos : 0 < S.a
  eps_lt : ε0 < S.a
  CL_nonneg : 0 ≤ CL
  sI_nonneg : ∀ I y, 0 ≤ S.sI I y
  mI : ∀ I (y : Word d), y.length < n → S.ostop y = false →
    S.sI I y = (∑ i, S.sI I (y ++ [i])) / d
  sj_le : ∀ I, ∀ j ∈ J, ∀ y, j ∈ I → S.sj j y ≤ S.sI I y
  mono : ∀ K K' y, K ⊆ K' → S.sI K y ≤ S.sI K' y
  piece0_mem : ∀ j ∈ J, j ∈ S.piece0 j
  piece0_pc : ∀ j ∈ J, Pc (S.piece0 j)
  split : ∀ I (ρ : Word d), Pc I → S.a ≤ S.sI I ρ →
    (∀ k < ρ.length, S.sI I (ρ.take k) < S.a) → (∀ k < ρ.length, S.ostop (ρ.take k) = false) →
    (S.spl I ρ).1 ⊆ I ∧ (S.spl I ρ).2 ⊆ I ∧ ((S.spl I ρ).1.card : ℝ) ≤ CL ∧
    S.sI (S.spl I ρ).2 ρ ≤ ε0 ∧ S.sI (S.rest I ρ) ρ ≤ ε0 ∧ Pc (S.spl I ρ).2 ∧ Pc (S.rest I ρ)

/-- Cross-lane inputs for the first factors of all stage references. -/
structure FstRefHyp (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (S : StageData d ι κ)
    (J : Finset κ) (Pc : Finset κ → Prop) (β Cp γ1 : ℝ) (n : ℕ) : Prop where
  boxI : ∀ I y x, S.YI I y x ∈ Set.Icc (0 : ℝ) 2
  boxj : ∀ j ∈ J, ∀ y x, S.Yj j y x ∈ Set.Icc (0 : ℝ) 2
  trI : ∀ I, Pc I → TrialSub Λ (S.YI I) β
  trj : ∀ j ∈ J, TrialSub Λ (S.Yj j) β
  pertI : ∀ I, Pc I → FstPert hw Λ (!s) (S.YI I) Cp γ1
  pertj : ∀ j ∈ J, FstPert hw Λ (!s) (S.Yj j) Cp γ1
  γ_nonneg : 0 ≤ γ1
  γ_ge : (2 * (d : ℝ)) ^ 2 * (d * β ^ 2) ≤ γ1 ^ 2
  small : T71Small n (max (C1F d) Cp) (c1F d) γ1

/-- The sum over targets `T` of the first-product squares at target stops, from `q`. -/
def Phi (S : StageData d ι κ) (Λ : LiftSys ι w) (s : Bool) (n : ℕ) (T : Finset κ)
    (st : κ → Stg κ) (q : Word d) (u : ι → ℂ) : ℝ :=
  ∑ j ∈ T, tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.KQ j (st j) q) q u y)) q
    (n - q.length)

namespace StageData

variable (S : StageData d ι κ)

lemma Tj01 (j : κ) (y : Word d) : S.Tj j y = 0 ∨ S.Tj j y = 1 := by
  unfold Tj; split_ifs <;> simp

lemma Ecr01 (I : Finset κ) (y : Word d) : S.Ecr I y = 0 ∨ S.Ecr I y = 1 := by
  unfold Ecr; split_ifs <;> simp

lemma crS_false {I : Finset κ} {y : Word d} :
    S.crS I y = false ↔ S.ostop y = false ∧ S.sI I y < S.a := by
  simp [crS, not_le]

lemma ts_true_of_ostop {j : κ} {y : Word d} (h : S.ostop y = true) : S.ts j y = true := by
  simp [ts, h]

/-- Along a crossing-free path the interval stage persists. -/
lemma runQ_take_lt {j : κ} {I : Finset κ} {q : Word d} {x : List (Fin d)}
    (hpre : ∀ k < x.length, S.crS I (q ++ x.take k) = false) :
    ∀ k < x.length, S.runQ j (.inter I) q (x.take k) = .inter I := by
  intro k hk
  refine S.runQ_inter_of_lt j I (x.take k) q fun k' hk' => ?_
  have hk'' : k' + 1 ≤ k := by simp at hk'; omega
  have e : (x.take k).take (k' + 1) = x.take (k' + 1) := by
    rw [List.take_take]; congr 1; omega
  rw [e]
  exact ((S.crS_false).mp (hpre (k' + 1) (by omega))).2

/-- At the first crossing the stage is the transition of the interval stage. -/
lemma runQ_cross {j : κ} {I : Finset κ} {q : Word d} {x : List (Fin d)} (hx : x ≠ [])
    (hpre : ∀ k < x.length, S.crS I (q ++ x.take k) = false) :
    S.runQ j (.inter I) q x = S.tr j (q ++ x) (.inter I) := by
  rcases List.eq_nil_or_concat x with h | ⟨x0, i0, rfl⟩
  · exact absurd h hx
  · simp only [List.concat_eq_append] at hpre ⊢
    rw [S.runQ_snoc]
    have := S.runQ_take_lt (j := j) hpre x0.length (by simp)
    rw [List.take_left'] at this
    · rw [this, List.append_assoc]
    · rfl

/-- Prefix conditions concatenate. -/
lemma prefix_concat {P : Word d → Prop} {q : Word d} {x : List (Fin d)}
    (hq : ∀ k < q.length, P (q.take k)) (hx : ∀ k < x.length, P (q ++ x.take k)) :
    ∀ k < (q ++ x).length, P ((q ++ x).take k) := by
  intro k hk
  rw [List.take_append]
  rcases lt_or_ge k q.length with h | h
  · have : k - q.length = 0 := by omega
    rw [this, List.take_zero, List.append_nil]; exact hq k h
  · rw [List.take_of_length_le h]
    exact hx (k - q.length) (by simp at hk; omega)

end StageData

section bounds

variable (hw : ∀ x, 0 ≤ w x) (Λ : LiftSys ι w) (s : Bool) (S : StageData d ι κ)

/-- **S8.18 for an individual stage** (event `s_j ≥ a`, `p ≤ 1`). -/
theorem indiv_bound (hd : 2 ≤ d) {n : ℕ} {J : Finset κ} {Pc : Finset κ → Prop} {β Cp γ1 : ℝ}
    (F : FstRefHyp hw Λ s S J Pc β Cp γ1 n) {j : κ} (hj : j ∈ J) (ρ : Word d) (u : ι → ℂ) :
    tE (S.ts j) (fun y => S.Tj j y * nsq w (fwdProc Λ s (S.KQ j .indiv ρ) ρ u y)) ρ
      (n - ρ.length) ≤ CE d Cp * nsq w u := by
  have e : S.KQ j .indiv ρ = KstS d (S.Yj j) := funext fun y => S.KQ_indiv j ρ y
  rw [e]
  exact first_event_one hd hw Λ s (F.boxj j hj) (F.trj j hj) F.γ_nonneg F.γ_ge (F.pertj j hj)
    (S.ts j) (S.Tj01 j) ρ (n - ρ.length) (F.small.mono (Nat.sub_le _ _)) u

/-- **S8.22(c)** (Doob, S8.13(d)): the crossing probability of a stage on `I` from `q` is at
most `s(I)(q)/a`. -/
theorem cross_prob {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) (I : Finset κ) (q : Word d) :
    tE (S.crS I) (S.Ecr I) q (n - q.length) ≤ S.sI I q / S.a := by
  refine prob_le_mart (S.crS I) H.a_pos q (n - q.length) (fun x hx hs => ?_) (fun y => ?_)
  · exact H.mI I _ (by simp; omega) ((S.crS_false).mp hs).1
  · unfold StageData.Ecr
    split_ifs with h
    · rw [le_div_iff₀ H.a_pos]; linarith
    · exact div_nonneg (H.sI_nonneg I y) H.a_pos.le

/-- **One interval stage** (S8.26, inner step): the sum over the targets of a stage on `I` started
at `q` is controlled by the crossing bound `B` and S8.18 for the stage with the crossing event. -/
theorem stage_step (hd : 2 ≤ d) {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {β Cp γ1 : ℝ} (F : FstRefHyp hw Λ s S J Pc β Cp γ1 n)
    {I : Finset κ} (hI : Pc I) {q : Word d} (hq : S.sI I q < S.a) {T : Finset κ}
    (hTI : T ⊆ I) (hTJ : T ⊆ J) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ x : List (Fin d), x ≠ [] → S.a ≤ S.sI I (q ++ x) →
      (∀ k < x.length, S.crS I (q ++ x.take k) = false) → ∀ u' : ι → ℂ,
      Phi S Λ s n T (fun j => S.tr j (q ++ x) (.inter I)) (q ++ x) u' ≤ B * nsq w u')
    (u : ι → ℂ) :
    Phi S Λ s n T (fun _ => .inter I) q u ≤
      B * (tE (S.crS I) (S.Ecr I) q (n - q.length) ^ (2 * thetaF d) * CE d Cp * nsq w u) := by
  set m := n - q.length with hm
  set X := fwdProc Λ s (KstS d (S.YI I)) q u with hX_def
  have hstep : Phi S Λ s n T (fun _ => .inter I) q u ≤
      tE (S.crS I) (fun y => S.Ecr I y * (B * nsq w (X y))) q m := by
    unfold Phi
    refine sum_tE_le T (fun j => S.ts j) _ (S.crS I) (fun j hj y hy => ?_) _ m q
      (fun x hx hpre hterm => ?_)
    · simp only [StageData.ts, StageData.crS, Bool.or_eq_true, decide_eq_true_eq] at hy ⊢
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (hy.trans (H.sj_le I j (hTJ hj) y (hTI hj)))
    · by_cases hc : S.a ≤ S.sI I (q ++ x)
      · have hx0 : x ≠ [] := by
          rintro rfl; simp at hc; linarith
        have key := hX x hx0 hc hpre (X (q ++ x))
        unfold Phi at key
        simp only [StageData.Ecr, if_pos hc, one_mul]
        refine le_of_eq_of_le ?_ key
        have hlen : n - (q ++ x).length = m - x.length := by simp [hm]; omega
        rw [hlen]
        refine sum_congr rfl fun j _ => tE_congr _ fun x' _ _ => ?_
        congr 2
        rw [fwdProc_cocycle]
        have hin : fwdProc Λ s (S.KQ j (.inter I) q) q u (q ++ x) = X (q ++ x) := by
          refine fwdProc_congr Λ s q u x fun k hk => ?_
          funext i
          simp only [StageData.KQ, List.drop_left, S.runQ_take_lt hpre k hk, StageData.refOf]
        rw [hin]
        refine fwdProc_congr Λ s (q ++ x) _ x' fun k _ => ?_
        rw [S.KQ_restart j _ q x, S.runQ_cross hx0 hpre]
      · simp only [StageData.Ecr, if_neg hc, zero_mul]
        refine le_of_eq (sum_eq_zero fun j hj => ?_)
        have hT0 : S.Tj j (q ++ x) = 0 := by
          unfold StageData.Tj
          rw [if_neg]
          intro h
          exact hc (h.trans (H.sj_le I j (hTJ hj) _ (hTI hj)))
        rcases hterm with ht | ht
        · rw [ht, Nat.sub_self, tE_zero, hT0, zero_mul]
        · have ho : S.ostop (q ++ x) = true := by
            simp only [StageData.crS, Bool.or_eq_true, decide_eq_true_eq] at ht
            rcases ht with ht | ht
            · exact ht
            · exact absurd ht hc
          rw [tE_of_stop _ (S.ts_true_of_ostop ho), hT0, zero_mul]
  have hmul : tE (S.crS I) (fun y => S.Ecr I y * (B * nsq w (X y))) q m =
      B * tE (S.crS I) (fun y => S.Ecr I y * nsq w (X y)) q m := by
    rw [← tE_mul_left]; congr 1; funext y; ring
  have hev := first_event hd hw Λ s (F.boxI I) (F.trI I hI) F.γ_nonneg F.γ_ge (F.pertI I hI)
    (S.crS I) (S.Ecr01 I) q m (F.small.mono (Nat.sub_le _ _)) u
  have hcp : condP (S.crS I) (S.Ecr I) q m q = tE (S.crS I) (S.Ecr I) q m := by
    simp [condP]
  rw [hcp] at hev
  calc Phi S Λ s n T (fun _ => .inter I) q u
      ≤ tE (S.crS I) (fun y => S.Ecr I y * (B * nsq w (X y))) q m := hstep
    _ = B * tE (S.crS I) (fun y => S.Ecr I y * nsq w (X y)) q m := hmul
    _ ≤ _ := mul_le_mul_of_nonneg_left hev hB

end bounds

end CriticalCounting.Walks.Prop31.Sec8
