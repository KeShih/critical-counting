import CriticalCounting.Walks.Prop31.Sec8.StageSum

/-!
# Sec8/StageProps: properties (a), (b), (c), (e) of the stage construction (B3 S8.22)

Lane L8. B3 S8.22 (from the paper, tex 684–686: "Recompute the hitting probability from the
restart. It is at most `ε_0`, so another crossing has conditional probability at most
`Θ_0 = ε_0/a` by stopping the martingale. No restarted interval contains a target at the current
site."):

> (a) at a crossing at row `r`, `s(I'_L)(r), s(I'_R)(r) ≤ ε_0 < a`, so restarted stages start
> pre-crossing; (b) while `j` is in an interval stage on `I'`, `s_j ≤ s(I') < a`; hence `τ_j` lies in
> `j`'s individual stage; (c) a restarted stage crosses with conditional probability `≤ Θ_0`;
> (e) at every row `r` strictly inside a stage of `j`: `s(I')(r) < a`, resp. `s_j(r) < a`, and
> `D^{(j)} △ D^{ref} ⊆ N_{I'}` (resp. `= ∅`).

All statements are about the stage process of `Stage.lean` at **reachable** rows `y` (all strict
prefixes of `y` are not `ostop`), under the graph-level hypotheses `StageHyp`.

* `stage_inv` (invariant): if `j ∈ J` is in the interval stage on `I` at `y` then `j ∈ I`, `I` is
  admissible (`Pc`), and `s(I) < a` at `y` **and at every prefix of `y`**;
* `stage_inter_props` (**(b)**, first half of **(e)**): `j ∈ I`, `s(I)(y) < a`, `s_j(y) < a`;
  the abstract content of `D^{(j)} △ D^{ref}_{I} ⊆ N_I` is `j ∈ I` (with `D^{ref}_I = D_0 ∪ E_{<min I}`
  and `D^{(j)} = D_0 ∪ E_{<j} ∪ X'_j` the assembly gets `D^{(j)} \ D^{ref}_I ⊆ E_{[min I, j)} ∪ X'_j ⊆ N_I`);
  in the individual stage the reference is `Yj j` (`= D^{(j)}`, `stage_ref`);
* `stage_restart_small` (**(a)**): a stage started at a crossing row `ρ` on a piece `I'` has
  `s(I')(ρ) ≤ ε₀ < a`, `I' ⊊ I`, `j ∈ I'`;
* `stage_indiv_lt` (**(e)**, individual stage): `s_j < a` at every row before the comparison's stop;
* `restart_cross_prob` (**(c)**): `P_q(crossing of I) ≤ ε₀/a = Θ₀` when `s(I)(q) ≤ ε₀`.
(d) is in `StageCount.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.Walks.Prop31.Sec8

open Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {κ : Type*} [DecidableEq κ]

namespace StageData

variable (S : StageData d ι κ)

/-- The stage invariant at a row. -/
def Inv (Pc : Finset κ → Prop) (j : κ) (y : Word d) : Prop :=
  match S.stage j y with
  | .inter I => j ∈ I ∧ Pc I ∧ ∀ k ≤ y.length, S.sI I (y.take k) < S.a
  | .indiv => True

/-- The transition at a first crossing preserves the invariant (used at the root and at children). -/
lemma inv_cross {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {j : κ} {I : Finset κ} (hjI : j ∈ I) (hPc : Pc I)
    {ρ : Word d} (hc : S.a ≤ S.sI I ρ) (hpre : ∀ k < ρ.length, S.sI I (ρ.take k) < S.a)
    (hqo : ∀ k < ρ.length, S.ostop (ρ.take k) = false) :
    match S.tr j ρ (.inter I) with
    | .inter I' => j ∈ I' ∧ Pc I' ∧ (∀ k ≤ ρ.length, S.sI I' (ρ.take k) < S.a) ∧
        S.sI I' ρ ≤ ε0 ∧ I' ⊆ I
    | .indiv => True := by
  obtain ⟨hJ'I, hLI, _, hL, hRr, hPL, hPR⟩ := H.split I ρ hPc hc hpre hqo
  have hRI : S.rest I ρ ⊆ I := fun x hx => by
    simp only [rest, mem_sdiff] at hx; exact hx.1.1
  have hK : ∀ K : Finset κ, K ⊆ I → S.sI K ρ ≤ ε0 → ∀ k ≤ ρ.length, S.sI K (ρ.take k) < S.a := by
    intro K hKI hs k hk
    rcases lt_or_eq_of_le hk with hk | hk
    · exact lt_of_le_of_lt (H.mono K I _ hKI) (hpre k hk)
    · rw [hk, List.take_length]; exact lt_of_le_of_lt hs H.eps_lt
  rw [S.tr_cross hc]
  split_ifs with h1 h2
  · trivial
  · exact ⟨h2, hPL, hK _ hLI hL, hL, hLI⟩
  · refine ⟨?_, hPR, hK _ hRI hRr, hRr, hRI⟩
    simp only [rest, mem_sdiff]; exact ⟨⟨hjI, h1⟩, h2⟩

end StageData

section props

variable (S : StageData d ι κ)

/-- **The stage invariant** along reachable rows. -/
theorem stage_inv {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {j : κ} (hj : j ∈ J) :
    ∀ y : Word d, (∀ k < y.length, S.ostop (y.take k) = false) → S.Inv Pc j y := by
  intro y
  induction y using List.reverseRecOn with
  | nil =>
    intro _
    have hjI := H.piece0_mem j hj
    have hPc := H.piece0_pc j hj
    unfold StageData.Inv
    rw [S.stage_nil]
    by_cases hc : S.a ≤ S.sI (S.piece0 j) []
    · have := S.inv_cross H hjI hPc hc (by simp) (by simp) (j := j)
      revert this
      cases S.tr j [] (.inter (S.piece0 j)) with
      | inter I' => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
      | indiv => intro _; trivial
    · rw [S.tr_inter_of_lt (not_le.mp hc)]
      refine ⟨hjI, hPc, fun k _ => ?_⟩
      simpa using not_le.mp hc
  | append_singleton y i ih =>
    intro hreach
    have hy : ∀ k < y.length, S.ostop (y.take k) = false := fun k hk => by
      have := hreach k (by simp; omega)
      rwa [List.take_append_of_le_length (by omega)] at this
    have hinv := ih hy
    unfold StageData.Inv at hinv ⊢
    rw [S.stage_snoc]
    revert hinv
    cases S.stage j y with
    | indiv => intro _; simp
    | inter I =>
      rintro ⟨hjI, hPc, hpre⟩
      have hpre' : ∀ k < (y ++ [i]).length, S.sI I ((y ++ [i]).take k) < S.a := by
        intro k hk
        rw [List.take_append_of_le_length (by simp at hk; omega)]
        exact hpre k (by simp at hk; omega)
      by_cases hc : S.a ≤ S.sI I (y ++ [i])
      · have := S.inv_cross H hjI hPc hc hpre' hreach (j := j)
        revert this
        cases S.tr j (y ++ [i]) (.inter I) with
        | inter I' => intro h; exact ⟨h.1, h.2.1, h.2.2.1⟩
        | indiv => intro _; trivial
      · rw [S.tr_inter_of_lt (not_le.mp hc)]
        refine ⟨hjI, hPc, fun k hk => ?_⟩
        rcases lt_or_eq_of_le hk with hk | hk
        · exact hpre' k hk
        · rw [hk, List.take_length]; exact not_le.mp hc

/-- **S8.22(b), (e)**: at a reachable row inside an interval stage on `I`: `j ∈ I`, `I` admissible,
`s(I) < a` and `s_j < a`. -/
theorem stage_inter_props {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {j : κ} (hj : j ∈ J) {y : Word d}
    (hy : ∀ k < y.length, S.ostop (y.take k) = false) {I : Finset κ}
    (hs : S.stage j y = .inter I) :
    j ∈ I ∧ Pc I ∧ S.sI I y < S.a ∧ S.sj j y < S.a := by
  have h := stage_inv S H hj y hy
  unfold StageData.Inv at h
  rw [hs] at h
  obtain ⟨hjI, hPc, hpre⟩ := h
  have hlt : S.sI I y < S.a := by simpa using hpre y.length le_rfl
  exact ⟨hjI, hPc, hlt, lt_of_le_of_lt (H.sj_le I j hj y hjI) hlt⟩

/-- The reference of the stage (S8.22 rules 2, 3): `D_0 ∪ E_{<min I}` resp. `D^{(j)}`. -/
lemma stage_ref (j : κ) (y : Word d) :
    S.refOf j (S.stage j y) = match S.stage j y with
      | .inter I => S.YI I
      | .indiv => S.Yj j := by
  cases S.stage j y <;> rfl

/-- **S8.22(a)**: a stage restarted at a crossing row `ρ` on a piece `I'` starts pre-crossing:
`s(I')(ρ) ≤ ε₀ < a`, `I' ⊆ I`, `j ∈ I'`. -/
theorem stage_restart_small {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {j : κ} {I I' : Finset κ} (hjI : j ∈ I) (hPc : Pc I)
    {ρ : Word d} (hc : S.a ≤ S.sI I ρ) (hpre : ∀ k < ρ.length, S.sI I (ρ.take k) < S.a)
    (hqo : ∀ k < ρ.length, S.ostop (ρ.take k) = false)
    (hst : S.tr j ρ (.inter I) = .inter I') :
    S.sI I' ρ ≤ ε0 ∧ ε0 < S.a ∧ I' ⊆ I ∧ j ∈ I' ∧ Pc I' := by
  have h := S.inv_cross H hjI hPc hc hpre hqo (j := j)
  rw [hst] at h
  exact ⟨h.2.2.2.1, H.eps_lt, h.2.2.2.2, h.1, h.2.1⟩

/-- **S8.22(e)**, individual stage: at every row before the target's comparison stops (which it
does at `s_j ≥ a`), `s_j < a`. -/
lemma stage_indiv_lt {stop : Word d → Bool} {j : κ}
    (hstopT : ∀ y, S.a ≤ S.sj j y → stop y = true) {y : Word d} (hy : stop y = false) :
    S.sj j y < S.a := by
  by_contra h
  rw [hstopT y (not_lt.mp h)] at hy
  exact absurd hy (by simp)

/-- **S8.22(c)**: a restarted stage crosses with conditional probability `≤ Θ₀ = ε₀/a`. -/
theorem restart_cross_prob {n : ℕ} {ε0 CL : ℝ} {Pc : Finset κ → Prop} {J : Finset κ}
    (H : StageHyp S n ε0 CL Pc J) {I : Finset κ} {q : Word d} (hq : S.sI I q ≤ ε0) :
    tE (S.crS I) (S.Ecr I) q (n - q.length) ≤ ε0 / S.a :=
  (cross_prob S H I q).trans (div_le_div_of_nonneg_right hq H.a_pos.le)

end props

end CriticalCounting.Walks.Prop31.Sec8
