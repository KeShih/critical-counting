import CriticalCounting.HardCore.Seeds.Forecast

/-!
# Non-vacuity of `ForecastEstimate`

Paper, §2: "Let `D_t(h)` consist of indicators specifying values of at most `h` seeds,
including `1`. ... `‖f − proj_{span D_t(h)} f‖₂ ≤ e^{−L}`, `h = L^{O_Δ(1)}`."

The forecast estimate is a statement about *small* `h`: once `h` is at least the number of seeds
at every live time, `span D_t(h)` contains every function of the seeds and the estimate holds
exactly.  This file proves that (so the hypothesis `ForecastEstimate` is satisfiable for every
graph and root), and thereby locates the content of `ForecastTheorem` in the size
`h = ⌈L^C⌉ = (log n)^{O(1)}`, far below the `≈ 2t` seeds at time `t`.

* `histOf_card`: a replayed live history at time `t` from a good root has `|S_t| + t ≤ |S|`; in
  particular no replayed history is alive at time `t ≥ |S|`.
* `two_pow_padExp_le`: there are at most `max(1, 2t)` seeds at time `t`.
* `spanApprox_of_card_le`: with `h ≥` the number of seeds, every function is in `span D(h)`.
* `forecastEstimate_of_card_le`: `h ≥ 2|S|` ⇒ `ForecastEstimate P s L h U B` for all `L, U, B`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting

open Finset

namespace Seeds

variable {M : ℕ} {Ω : Fin M → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]

/-- The full specification of the seed vector `x` (a base test once `M ≤ h`). -/
def fullTest (h : ℕ) (hM : M ≤ h) (x : ∀ i, Ω i) : BaseTest Ω h :=
  ⟨fun i => some (x i), le_trans (card_le_univ _) (by simpa using hM)⟩

lemma testFn_fullTest (h : ℕ) (hM : M ≤ h) (x y : ∀ i, Ω i) :
    testFn (fullTest h hM x).1 y = if y = x then 1 else 0 := by
  rw [testFn_eq_ind]
  congr 1
  apply propext
  constructor
  · intro H; funext i; exact H i (x i) rfl
  · rintro rfl i b hb; simp only [fullTest, Option.some.injEq] at hb; rw [hb]

/-- With at least as many allowed specifications as seeds, `span D(h)` contains every function
(exactly, in every weighted `L²`). -/
theorem spanApprox_of_card_le (h : ℕ) (hM : M ≤ h) (w : (∀ i, Ω i) → ℝ) (f : (∀ i, Ω i) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    SpanApprox w (fun τ : BaseTest Ω h => testFn τ.1) f δ := by
  classical
  refine ⟨fun τ => if hτ : ∀ i, (τ.1 i).isSome then f (fun i => (τ.1 i).get (hτ i)) else 0, ?_⟩
  have hsum : ∀ y : ∀ i, Ω i, (∑ τ : BaseTest Ω h,
      (if hτ : ∀ i, (τ.1 i).isSome then f (fun i => (τ.1 i).get (hτ i)) else 0)
        * ((testFn τ.1 y : ℝ) : ℂ)) = f y := by
    intro y
    rw [Finset.sum_eq_single (fullTest h hM y)]
    · have hfull : ∀ i, ((fullTest h hM y).1 i).isSome := fun i => rfl
      rw [dif_pos hfull, testFn_fullTest, if_pos rfl]
      simp [fullTest]
    · intro τ _ hτne
      by_cases hτ : ∀ i, (τ.1 i).isSome
      · rw [dif_pos hτ]
        have hne : y ≠ fun i => (τ.1 i).get (hτ i) := by
          intro hy
          apply hτne
          apply Subtype.ext
          funext i
          simp [fullTest, hy]
        have hval : testFn τ.1 y = 0 := by
          rw [testFn_eq_ind, if_neg]
          intro H
          apply hne
          funext i
          exact H i _ (Option.some_get (hτ i)).symm
        rw [hval]
        simp
      · rw [dif_neg hτ, zero_mul]
    · intro hmem; exact absurd (mem_univ _) hmem
  simp_rw [hsum, sub_self, norm_zero]
  simpa using hδ

end Seeds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace PortNumbering

variable (P : PortNumbering G d)

/-- A replayed live history from a good root is good and has `|S_t| + t ≤ |S|`. -/
lemma histOf_card {s : HState V d} (hs : P.Good s) (p : ℕ → NState V d) :
    ∀ t {st : HState V d}, P.histOf s p t = some st → P.Good st ∧ st.S.card + t ≤ s.S.card := by
  intro t
  induction t with
  | zero => intro st h; cases h; exact ⟨hs, le_refl _⟩
  | succ t ih =>
    intro st h
    simp only [histOf] at h
    rcases h1 : P.histOf s p t with _ | st'
    · rw [h1] at h; cases h
    · rw [h1] at h
      simp only [Option.bind_some] at h
      have ⟨hg, hc⟩ := ih h1
      rcases hq : p (t + 1) with _ | q
      · rw [hq] at h; cases h
      · rw [hq] at h
        simp only [histStep] at h
        rcases hk : P.slotOf st' q.1 with _ | k
        · rw [hk] at h; cases h
        · rw [hk] at h
          simp only [Option.bind_some] at h
          have := P.child_card_lt hg h
          exact ⟨P.child_good h, by omega⟩

lemma histOf_eq_none {s : HState V d} (hs : P.Good s) (p : ℕ → NState V d) {t : ℕ}
    (ht : s.S.card ≤ t) : P.histOf s p t = none := by
  rcases h : P.histOf s p t with _ | st
  · rfl
  · have ⟨hg, hc⟩ := P.histOf_card hs p t h
    have : 0 < st.S.card := card_pos.mpr ⟨_, hg.1⟩
    omega

/-- There are at most `max(1, 2t)` seeds at time `t`. -/
lemma two_pow_padExp_le (t : ℕ) : 2 ^ padExp t ≤ max 1 (2 * t) := by
  unfold padExp
  rcases Nat.lt_or_ge 1 t with ht | ht
  · have h := Nat.pow_pred_clog_lt_self one_lt_two ht
    have hc : Nat.clog 2 t ≠ 0 := by
      intro h0
      have := Nat.le_pow_clog one_lt_two t
      rw [h0, pow_zero] at this
      omega
    obtain ⟨c, hc'⟩ := Nat.exists_eq_succ_of_ne_zero hc
    rw [hc'] at h ⊢
    rw [pow_succ]
    simp only [Nat.pred_succ] at h
    omega
  · rw [Nat.clog_of_right_le_one ht, pow_zero]
    exact le_max_left _ _

/-- **Non-vacuity**: if `h ≥ 2|S|`, the forecast estimate holds exactly (for every `L`, `U`,
`B`): at live times `t < |S|` all functions of the at most `2|S|` seeds lie in `span D_t(h)`,
and at times `t ≥ |S|` both targets vanish. -/
theorem forecastEstimate_of_card_le {s : HState V d} (hs : P.Good s) {h : ℕ}
    (hh : 2 * s.S.card ≤ h) (L : ℝ) (U : Set (Fin d → ℂ)) (B : ℝ) :
    P.ForecastEstimate s L h U B := by
  intro t
  have hδ : 0 ≤ Real.exp (-L) := (Real.exp_pos _).le
  have hS : 0 < s.S.card := card_pos.mpr ⟨_, hs.1⟩
  rcases Nat.lt_or_ge t s.S.card with ht | ht
  · have hM : 2 ^ padExp t ≤ h := by
      have := two_pow_padExp_le t
      have : max 1 (2 * t) ≤ h := max_le (by omega) (by omega)
      omega
    exact ⟨Seeds.spanApprox_of_card_le h hM _ _ hδ,
      fun Gf _ => Seeds.spanApprox_of_card_le h hM _ _ hδ⟩
  · have hnone : ∀ p, P.histOf s p t = none := fun p => P.histOf_eq_none hs p ht
    refine ⟨⟨0, ?_⟩, fun Gf _ => ⟨0, ?_⟩⟩
    · simp only [curAngle, hnone, stAngle, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, sub_zero, norm_zero]
      simpa using hδ
    · simp only [readoutVal, hnone, Option.isSome_none, Bool.false_eq_true, if_false,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, norm_zero]
      simpa using hδ

end PortNumbering

end CriticalCounting
