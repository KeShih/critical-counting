import CriticalCounting.HardCore.Main

/-!
# The hypotheses of the hard-core algorithm theorem are satisfiable

A conditional correctness theorem is vacuous if its hypotheses are contradictory.  This file
shows that, for every graph, every port numbering, every good directed root `st`, every horizon
`H ≥ |S|` and every ridge penalty `τ > 0`, there is a regression run satisfying `RootRun` with
Gram error `εG = 0`, nonlinear-identity error `κ = 0`, rounding `δr = 0`, forecast error `δF = 0`
and `H η = H √τ BF` (`rootRun_exists`).  It uses the exponentially large family of indicator tests
of prefix classes (one test per record class) and the exact law as `ν`, so it says nothing about
running time; it is only a consistency check of the hypotheses of `hardcore_algorithm_correct`.

`hardcore_exact_instance`: consequently the conclusion of `hardcore_algorithm_correct` holds with
error `2 n (d+1) H √τ · 2|Rec|`, for every `τ > 0`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset Real

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace PortNumbering

variable (P : PortNumbering G d)

/-- Canonical representative of a record: keep the first `t` letters, pad with `0`. -/
def canon (hd : 1 ≤ d) {H : ℕ} (ω : Rec H d) : Rec H d :=
  (ω.1, fun i => if (i : ℕ) < ω.1 then ω.2 i else ⟨0, by omega⟩)

lemma recState_canon (hd : 1 ≤ d) (s : HState V d) {H : ℕ} (ω : Rec H d) :
    P.recState s H (canon hd ω) = P.recState s H ω := by
  simp only [recState, canon]
  congr 1
  funext i
  simp [pre, i.2]

/-- Indicator tests of prefix classes at time `t`. -/
def exTest (hd : 1 ≤ d) (H t : ℕ) (a ω : Rec H d) : ℝ :=
  if (ω.1 : ℕ) = t ∧ a = canon hd ω then 1 else 0

lemma fit_exTest (hd : 1 ≤ d) {H : ℕ} (t : ℕ) (c : Rec H d → ℝ) (ω : Rec H d) :
    fit (exTest hd H t) c ω = if (ω.1 : ℕ) = t then c (canon hd ω) else 0 := by
  unfold fit exTest
  by_cases h : (ω.1 : ℕ) = t
  · simp only [h, true_and, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  · simp [h]

variable (G) in
/-- The comparator: the true angle on time-`t` classes. -/
def exComp (lam : ℝ) (s : HState V d) (H t : ℕ) (a : Rec H d) : ℝ :=
  if (a.1 : ℕ) = t then P.Yrec G lam s H a else 0

lemma fit_exComp (hd : 1 ≤ d) (lam : ℝ) (s : HState V d) {H : ℕ} (t : ℕ) (ω : Rec H d) :
    fit (exTest hd H t) (P.exComp G lam s H t) ω
      = if (ω.1 : ℕ) = t then P.Yrec G lam s H ω else 0 := by
  rw [fit_exTest]
  by_cases h : (ω.1 : ℕ) = t
  · have hc : (canon hd ω).1 = ω.1 := rfl
    rw [if_pos h, if_pos h]
    unfold exComp
    rw [if_pos (by rw [hc]; exact h)]
    unfold Yrec
    rw [P.recState_canon]
  · simp [h]

lemma truePull_fst {s : HState V d} {H : ℕ} {ω ω' : Rec H d} {k : Fin d}
    (h : P.truePull s H ω k = some ω') : (ω'.1 : ℕ) = ω.1 + 1 := by
  unfold truePull at h
  split_ifs at h with h1 h2
  cases h
  rfl

lemma Yrec_abs_le (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s) {H : ℕ} (ω : Rec H d) :
    |P.Yrec G (lamC d) s H ω| ≤ 2 := by
  have := P.stAngle_mem hd (o := P.recState s H ω) fun s' h => P.runF_good hs _ _ h
  unfold Yrec
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma trueLaw_le_one (s : HState V d) {H : ℕ} (t : ℕ) (ω : Rec H d) :
    P.trueLaw s H t ω ≤ 1 := by
  unfold trueLaw
  split_ifs
  · rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp; rcases H with _ | H <;> simp
    · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast h))
  · norm_num

/-- Backward ridge minimisers, by recursion on `H − t`. -/
def cAux (hd : 1 ≤ d) (s : HState V d) (H : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ℕ → (Rec H d → ℝ)
  | 0 => 0
  | k + 1 => Classical.choose (exists_ridge_minimizer (P.trueLaw s H (H - (k + 1)))
      (P.trueLaw_nonneg s H _) (exTest hd H (H - (k + 1))) hτ
      (response d (P.truePull s H) (fit (exTest hd H (H - k)) (cAux hd s H hτ k))))

lemma cAux_spec (hd : 1 ≤ d) (s : HState V d) (H : ℕ) {τ : ℝ} (hτ : 0 < τ) (k : ℕ) (c) :
    ridgeObj (P.trueLaw s H (H - (k + 1))) (exTest hd H (H - (k + 1))) τ
        (response d (P.truePull s H) (fit (exTest hd H (H - k)) (P.cAux hd s H hτ k)))
        (P.cAux hd s H hτ (k + 1))
      ≤ ridgeObj (P.trueLaw s H (H - (k + 1))) (exTest hd H (H - (k + 1))) τ
        (response d (P.truePull s H) (fit (exTest hd H (H - k)) (P.cAux hd s H hτ k))) c :=
  Classical.choose_spec (exists_ridge_minimizer (P.trueLaw s H (H - (k + 1)))
      (P.trueLaw_nonneg s H _) (exTest hd H (H - (k + 1))) hτ
      (response d (P.truePull s H) (fit (exTest hd H (H - k)) (P.cAux hd s H hτ k)))) c

/-- **Consistency of the hypotheses**: a valid regression run exists at every good root. -/
theorem rootRun_exists (hd : 2 ≤ d) {st : HState V d} (hst : P.Good st) {H : ℕ}
    (hH : st.S.card ≤ H) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R : RegressionRun d (Rec H d) (Rec H d),
      RootRun P hd H st R 0 (H * (√τ * (2 * Fintype.card (Rec H d)))) := by
  have hd1 : 1 ≤ d := by omega
  let cB : ℕ → Rec H d → ℝ := fun t => P.cAux hd1 st H hτ (H - t)
  let R : RegressionRun d (Rec H d) (Rec H d) :=
    { H := H
      μ := P.trueLaw st H
      ν := P.trueLaw st H
      μ_nonneg := P.trueLaw_nonneg st H
      ν_nonneg := P.trueLaw_nonneg st H
      m := Fintype.card (Rec H d)
      ν_mass := fun t => by
        calc ∑ ω, P.trueLaw st H t ω ≤ ∑ _ω : Rec H d, (1 : ℝ) :=
              Finset.sum_le_sum fun ω _ => P.trueLaw_le_one st t ω
          _ = Fintype.card (Rec H d) := by simp
      pull := P.truePull st H
      φ := fun t => exTest hd1 H t
      τ := τ
      τ_pos := hτ
      δr := 0
      ĉ := cB
      ĉ_H := by simp [cB, cAux]
      rr := fun t => response d (P.truePull st H) (fit (exTest hd1 H (t + 1)) (cB (t + 1)))
      rr_round := fun t _ ω => by simp
      ĉ_min := fun t ht c => by
        obtain ⟨k, hk⟩ : ∃ k, H - t = k + 1 := ⟨H - t - 1, by omega⟩
        have h1 : H - (k + 1) = t := by omega
        have h2 : H - k = t + 1 := by omega
        have h3 : H - (t + 1) = k := by omega
        have := P.cAux_spec hd1 st H hτ k c
        rw [h1, h2] at this
        simp only [cB, hk, h3]
        exact this
      cF := fun t => P.exComp G (lamC d) st H t
      BF := 2 * Fintype.card (Rec H d)
      cF_l1 := fun t => by
        calc ∑ a, |P.exComp G (lamC d) st H t a| ≤ ∑ _a : Rec H d, (2 : ℝ) := by
              refine Finset.sum_le_sum fun a _ => ?_
              unfold exComp; split_ifs
              · exact P.Yrec_abs_le hd hst a
              · simp
          _ = 2 * Fintype.card (Rec H d) := by simp; ring
      εG := 0
      gram_cur := fun t _ a b => by simp
      gram_pull := fun t _ a b => by simp
      push := fun t ht c => P.truePush (by omega) st H ht _
      κ := 0
      nonlin := fun t ht => by
        -- the integrand vanishes on the support of the law
        have key : ∀ ω, P.trueLaw st H t ω
            * (response d (P.truePull st H)
                (fit (exTest hd1 H (t + 1)) (P.exComp G (lamC d) st H (t + 1))) ω
              - fit (exTest hd1 H t) (P.exComp G (lamC d) st H t) ω) ^ 2 = 0 := by
          intro ω
          by_cases hω : P.trueLaw st H t ω = 0
          · rw [hω, zero_mul]
          · have hcond : (ω.1 : ℕ) = t ∧ (P.recState st H ω).isSome := by
              by_contra hc; exact hω (by unfold trueLaw; rw [if_neg hc])
            obtain ⟨htω, hlive⟩ := hcond
            obtain ⟨stω, hstω⟩ := Option.isSome_iff_exists.mp hlive
            have hg := P.trueGibbs hd hst H (by rw [htω]; exact ht) hstω
            have hresp : response d (P.truePull st H)
                (fit (exTest hd1 H (t + 1)) (P.exComp G (lamC d) st H (t + 1))) ω
                = response d (P.truePull st H) (P.Yrec G (lamC d) st H) ω := by
              unfold response
              congr 1; funext k; congr 1
              unfold pullFn
              rcases hp : P.truePull st H ω k with _ | ω'
              · rfl
              · show fit (exTest hd1 H (t + 1)) (P.exComp G (lamC d) st H (t + 1)) ω'
                  = P.Yrec G (lamC d) st H ω'
                rw [P.fit_exComp hd1, if_pos (by rw [P.truePull_fst hp, htω])]
            have hcur : fit (exTest hd1 H t) (P.exComp G (lamC d) st H t) ω
                = P.Yrec G (lamC d) st H ω := by
              rw [P.fit_exComp hd1, if_pos htω]
            rw [hresp, hcur, ← hg, sub_self]
            ring
        unfold wnorm
        simp only [key, Finset.sum_const_zero, sqrt_zero, le_refl] }
  refine ⟨R, ?_⟩
  exact
    { card_le := hH
      horizon := rfl
      law := rfl
      pull := rfl
      const0 := fun a w w' => by simp [R, exTest, canon]
      round_nonneg := le_refl 0
      forecast_root := by
        simp only [R, RegressionRun.pF]
        rw [P.fit_exComp hd1]
        simp [ω0, Yrec, recState, runF, stAngle]
      small := by
        apply le_of_eq
        simp [R, RegressionRun.eta] }

end PortNumbering

/-- A trivial run with horizon `0` (all hypotheses are vacuous). -/
instance {Ω ι : Type*} [Fintype Ω] [Fintype ι] : Inhabited (RegressionRun d Ω ι) :=
  ⟨{ H := 0, μ := 0, ν := 0, μ_nonneg := fun _ _ => le_rfl, ν_nonneg := fun _ _ => le_rfl,
     m := 0, ν_mass := fun _ => by simp, pull := fun _ _ => none, φ := 0, τ := 1,
     τ_pos := one_pos, δr := 0, ĉ := 0, ĉ_H := rfl, rr := 0,
     rr_round := fun _ h => absurd h (Nat.not_lt_zero _), ĉ_min := fun _ h => absurd h (Nat.not_lt_zero _),
     cF := 0, BF := 0, cF_l1 := fun _ => by simp, εG := 0,
     gram_cur := fun _ h => absurd h (Nat.not_lt_zero _),
     gram_pull := fun _ h => absurd h (Nat.not_lt_zero _),
     push := fun _ h => absurd h (Nat.not_lt_zero _), κ := 0,
     nonlin := fun _ h => absurd h (Nat.not_lt_zero _) }⟩

open PortNumbering in
/-- **The hypotheses of `hardcore_algorithm_correct` are jointly satisfiable for every graph**:
with the exact-information runs of `rootRun_exists` (horizon `n = |V|`), the algorithm's output
is within `2 n (d+1) · n √τ · 2|Rec|` of `log Z`, for every `τ > 0`. -/
theorem hardcore_hypotheses_consistent (hd : 2 ≤ d) (P : PortNumbering G d) (l : List V)
    (hl : l.Nodup) (hcov : l.toFinset = univ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ runs : Finset V → V → Fin (d + 1) →
        RegressionRun d (Rec (Fintype.card V) d) (Rec (Fintype.card V) d),
      |log (hcEstimate (lamC d) (estAngle P hd (Fintype.card V) runs) l univ)
          - log (hcZ G (lamC d) univ)|
        ≤ 2 * Fintype.card V * (d + 1) * (Fintype.card V * (√τ
            * (2 * Fintype.card (Rec (Fintype.card V) d))) + 0) := by
  classical
  set n := Fintype.card V
  set ε₁ : ℝ := n * (√τ * (2 * Fintype.card (Rec n d)))
  let runs : Finset V → V → Fin (d + 1) → RegressionRun d (Rec n d) (Rec n d) :=
    fun S v i => if h : ∃ (R : RegressionRun d (Rec n d) (Rec n d)) (st : HState V d),
        P.rootChild S v i = some st ∧ RootRun P hd n st R 0 ε₁
      then Classical.choose h else default
  refine ⟨runs, hardcore_algorithm_correct hd P l hl hcov n runs le_rfl (by positivity) ?_⟩
  intro p _ i st hc
  have hex : ∃ (R : RegressionRun d (Rec n d) (Rec n d)) (st' : HState V d),
      P.rootChild p.1 p.2 i = some st' ∧ RootRun P hd n st' R 0 ε₁ := by
    obtain ⟨R, hR⟩ := P.rootRun_exists hd (P.rootChild_good hc) (card_le_univ st.S) hτ
    exact ⟨R, st, hc, hR⟩
  have hspec := Classical.choose_spec hex
  obtain ⟨st', hc', hR'⟩ := hspec
  rw [hc] at hc'
  cases hc'
  simp only [runs, dif_pos hex]
  exact hR'

end CriticalCounting
