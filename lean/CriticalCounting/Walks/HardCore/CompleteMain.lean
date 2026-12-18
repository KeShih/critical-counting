import CriticalCounting.Walks.HardCore.CompleteParams

/-!
# Walks/HardCore/CompleteMain: "Why a small trial succeeds" (main theorems)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3:

> **Why a small trial succeeds.** Use Proposition 3.1 to choose `h` polynomially large in
> `1 + log((n+2)/ε)` so that at each level `F(y)` has an order-`h` reference `p⁰_t` ... This proves
> (3.11) for sufficiently large polynomial `h`, since `J = O_Δ(1 + log(1/θ) + log(h+1))` and
> `τ = θ²/(h+1)`.
> **Two shortcuts.** If no prefix law was changed in constructing `ν_t`, then `ν_t = µ_t`. In that
> case one may replace (3.11) by `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ`. ... it also passes for the
> sufficient orders.
> Put `θ = ε/(16Δ(n+2)²)`. Try `l = 1, 2, 4, …`, and for each `l` try `1 ≤ h ≤ l`. Use
> `τ = θ²/(h+1)`, `R = 4(1+A_l)²`, `ζ = (τ/R)²`.

## Main results (Proposition 3.1 is the only hypothesis)

* `ExactFits P s h l τ ζ H cp ν r`: the analysis-level description of a trial's fits on one
  directed query: at every level `t < H` the sample `ν_t` is nonnegative of mass `≤ 1` and matches
  the moments of `µ_t` (order `l`, tolerance `ζ`), the responses are rounded within `τ`
  (`|r_t − F(pulls of Ŷ_{t+1})| ≤ τ` on the sample) and `Ŷ_t = linCyl (cp t)` with `cp t` an
  **exact minimiser** of the ridge objective (3.4) (order `≤ h`); the last prediction `cp H` has
  order `≤ h` and coefficient sum `≤ A_h` (e.g. the paper's `Ŷ_H = 0`).
* `LevelChecksPass P s n ε h l m b₀ cp ν r`: at every level `t < n + 1`, (3.11) holds for every
  `σ ≥ 0` not exceeding the exact minimum of (3.10), and if `ν_t = µ_t` the exact-sample test
  `‖Ŷ_t − r_t‖_{ν_t} + τ ≤ θ` holds (`τ = tauOf d n ε h`, `θ = thetaPar d n ε`, `J = 2m + 1`).
* `small_trial_succeeds_at` (**deliverable 2**): under `Prop31At d (U0 d)` (Proposition 3.1 for
  the one fixed neighbourhood `U0 d` of the box, which is all the proof uses) there are constants
  `c₁, c₂` and exponents `k₁, k₂` (depending only on `d`, i.e. `Δ`, and the constants of
  Proposition 3.1 for `U0 d`) such that for every graph, injective port numbering, good directed
  query with a predecessor, and `0 < ε ≤ 1`: whenever `h ≥ c₁ L^{k₁}`, `l ≥ c₂ ((h+1) L)^{k₂}`,
  `h ≤ l` (`L = 1 + log((n+2)/ε)`), `m` is the least truncation order for `τ = θ²/(h+1)`,
  `b₀ ∈ [√λ − τ, √λ]`, `ζ = (τ/R)²` with `R = 4(1+A_l)²`, and the fits are exact (`ExactFits`),
  then `LevelChecksPass` holds. `small_trial_succeeds` is the same under `Prop31 d`
  (via `prop31At_U0`).
* `trial_accepted_at` (**deliverable 3**, for the cost lane): under `Prop31At d (U0 d)` there are
  `C', K'` such that for every `n` and `0 < ε ≤ 1` there is **one** trial `(l, h) = (2^k, h)`,
  chosen from `(n, ε)` only, with `1 ≤ h ≤ l ≤ C' (1 + log((n+2)/ε))^{K'}`, such that for every
  graph with `n` vertices, every injective port numbering and every good directed query with a
  predecessor, every level check of that trial passes (`LevelChecksPass`). Since the trial does
  not depend on the query, it passes for all directed queries of an instance simultaneously,
  which is what the algorithm's acceptance of a trial requires. `trial_accepted` is the same
  under `Prop31 d`.

## Interface notes for the algorithm and cost lanes

* The theorems are stated for a real accuracy `ε`; a driver that runs at a rational accuracy
  `ε' = accQ ε` instantiates them at `ε'`.
* The algorithm lane must show that its computed objects satisfy the hypotheses: `IsRidgeMin` for
  the kernel solve (bridge `ridgeObj_eq_ridgeW` in `CompleteWitness`), `MomentMatch` at
  `ζ = zetaPar τ (Rpar d n l)` for its samples, `|r − F| ≤ τ` on the sample support, that its
  rational least order is the real least `m`, `b₀ ∈ [√λ − τ, √λ]`, that its `σ²` is the attained
  minimum of `checkObj`, and goodness and a predecessor for its queries.

## Deviations

* "Accepted" is formulated at the level of the analysis objects (exact ridge minimisers, exact
  minimum `σ` of (3.10), moment-matching samples); the algorithm lane (`Alg*.lean`) must supply
  these properties of its computed objects.
* `m` is the least truncation order (`m = 4 ∨ τ < 4(2/3)^{m−1}`, with `OrderOK m τ`).
* The constants are explicit functions of `d` and of the constants `C, K` of Proposition 3.1 for
  the fixed neighbourhood `U0 d`; they are crude.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

section Fits

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The fits of one trial on one directed query (analysis level, see the module docstring). -/
structure ExactFits (h l : ℕ) (τ ζ : ℝ) (H : ℕ) (cp : (t : ℕ) → Pat V d t → ℝ)
    (ν r : (t : ℕ) → Word d t → ℝ) : Prop where
  nu_nonneg : ∀ t < H, ∀ w, 0 ≤ ν t w
  nu_mass : ∀ t < H, ∑ w, ν t w ≤ 1
  moments : ∀ t < H, MomentMatch P s t l (Hist.mu P s t) (ν t) ζ
  resp : ∀ t < H, ∀ w, ν t w ≠ 0 →
    |r t w - angF (lamC d) (fun i => Hist.pull P s i (linCyl P s (cp (t + 1))) w)| ≤ τ
  ridge : ∀ t < H, IsRidgeMin P s h (ν t) (r t) (cp t)
  last_order : OrderLE h (cp H)
  last_l1 : l1 (cp H) ≤ Acoef d (Fintype.card V) h

lemma fitAt_of_exact (hd : 2 ≤ d) {h l : ℕ} {τ ζ : ℝ} (hτ1 : τ ≤ 1 / 2)
    {cp : (t : ℕ) → Pat V d t → ℝ} {ν r : (t : ℕ) → Word d t → ℝ}
    (hE : ExactFits P s h l τ ζ (Fintype.card V + 1) cp ν r) :
    ∀ t < Fintype.card V + 1,
      FitAt P s h l τ ζ (Acoef d (Fintype.card V) h) t (ν t) (r t) (cp t) (cp (t + 1)) := by
  have hr3 : ∀ t < Fintype.card V + 1, ∀ w, ν t w ≠ 0 → |r t w| ≤ 3 := by
    intro t ht w hw
    have h1 := hE.resp t ht w hw
    have h2 := angF_mem_Ico hd (fun i => Hist.pull P s i (linCyl P s (cp (t + 1))) w)
    have := abs_sub_abs_le_abs_sub (r t w)
      (angF (lamC d) (fun i => Hist.pull P s i (linCyl P s (cp (t + 1))) w))
    rw [abs_of_nonneg h2.1] at this
    linarith [h2.2]
  have hl1 : ∀ t < Fintype.card V + 1, l1 (cp t) ≤ Acoef d (Fintype.card V) h := fun t ht =>
    ridge_l1_le_A P s (by omega) (hE.nu_nonneg t ht) (hE.nu_mass t ht) (hr3 t ht) (hE.ridge t ht)
  intro t ht
  have hnext : OrderLE h (cp (t + 1)) ∧ l1 (cp (t + 1)) ≤ Acoef d (Fintype.card V) h := by
    by_cases hlast : t + 1 < Fintype.card V + 1
    · exact ⟨(hE.ridge (t + 1) hlast).1, hl1 (t + 1) hlast⟩
    · have e : t + 1 = Fintype.card V + 1 := by omega
      rw [e]; exact ⟨hE.last_order, hE.last_l1⟩
  exact ⟨hE.nu_nonneg t ht, hE.nu_mass t ht, hE.moments t ht, hE.resp t ht, hE.ridge t ht,
    hl1 t ht, hnext.1, hnext.2⟩

end Fits

section Checks

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- The level checks of one trial on one directed query (analysis level). For `n` vertices,
accuracy `ε`, orders `h ≤ l`, truncation order `m` (so `J = 2m + 1`), `τ = tauOf d n ε h` and
`θ = thetaPar d n ε`: at every level `t < n + 1`,
* (3.11) holds for every `σ ≥ 0` not exceeding the exact minimum of (3.10) over auxiliary
  coefficient vectors of order `≤ l`, and
* if `ν_t = µ_t`, the exact-sample test `‖Ŷ_t − r_t‖_{2,ν_t} + τ ≤ θ` holds. -/
def LevelChecksPass (n : ℕ) (ε : ℝ) (h l m : ℕ) (b₀ : ℝ)
    (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ) : Prop :=
  ∀ t < n + 1,
    (∀ σ : ℝ, 0 ≤ σ →
      (∀ c' : AuxCoef V d t, (∀ i j, OrderLE l (c' i j)) →
        σ ^ 2 ≤ checkObj P s (2 * m + 1) l b₀ (linCyl P s (cp t)) (linCyl P s (cp (t + 1)))
          (ν t) c') →
      2 * (d + 1) * tauOf d n ε h + 10 * (d + 1) * (2 * m + 1) ^ 2 * (σ + tauOf d n ε h)
        ≤ thetaPar d n ε) ∧
    ((∀ w, ν t w = Hist.mu P s t w) →
      l2 (ν t) (fun w => linCyl P s (cp t) w - r t w) + tauOf d n ε h ≤ thetaPar d n ε)

end Checks

/-- Proposition 3.1 (for every neighbourhood of the box) gives it for the fixed
neighbourhood `U0 d`, which is all the main theorems use. -/
lemma prop31At_U0 {d : ℕ} (hd : 2 ≤ d) (hP : Prop31 d) : Prop31At d (U0 d) :=
  hP (U0 d) (isOpen_U0 d) (fun _ hy => ofRealVec_mem_U0 hd hy)

/-- **Why a small trial succeeds** (§3.3), conditional on Proposition 3.1 for the fixed
neighbourhood `U0 d` only. The constants `c₁, c₂, k₁, k₂` are chosen before the instance. -/
theorem small_trial_succeeds_at {d : ℕ} (hd : 2 ≤ d) (hP : Prop31At d (U0 d)) :
    ∃ (c₁ c₂ : ℝ) (k₁ k₂ : ℕ), 1 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), PortInj P → P.Good s →
      (∃ u, P.nbr s.x s.inc = some u) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (h l m : ℕ), c₁ * Lpar (Fintype.card V) ε ^ k₁ ≤ h →
      c₂ * (((h : ℝ) + 1) * Lpar (Fintype.card V) ε) ^ k₂ ≤ l → h ≤ l →
      OrderOK m (tauOf d (Fintype.card V) ε h) →
      (m = 4 ∨ tauOf d (Fintype.card V) ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) →
    ∀ b₀ : ℝ, 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ tauOf d (Fintype.card V) ε h →
    ∀ (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ),
      ExactFits P s h l (tauOf d (Fintype.card V) ε h)
        (zetaPar (tauOf d (Fintype.card V) ε h) (Rpar d (Fintype.card V) l))
        (Fintype.card V + 1) cp ν r →
      LevelChecksPass P s (Fintype.card V) ε h l m b₀ cp ν r := by
  obtain ⟨C, K, hCK⟩ := Prop31At.real_approx hd hP
  refine ⟨c1par d C K, c2par d C K, NK K, K + 1, one_le_c1par d C K, c2par_nonneg d C K, ?_⟩
  intro V _ _ G _ P s hinj hs hpred ε hε0 hε1 h l m hh hl hhl hm hmin b₀ hb0 hb1 hb2 cp ν r hE
  set n := Fintype.card V with hn
  set τ := tauOf d n ε h with hτdef
  have hτ0 : 0 < τ := tauOf_pos d hε0 h
  have hτ1 : τ ≤ 1 / 2 := tauOf_le d hε0 hε1 h
  obtain ⟨hFref, hKacc⟩ := params_h (d := d) C K n hε0 hε1 hh
  have hUref := params_l (d := d) C K n hε0 hε1 hl
  have hb2' : b₀ ≤ 2 := hb1.trans (sqrt_lamC_le_two hd)
  have hA0 : 0 ≤ Acoef d n h := by have := three_le_Acoef d n h; linarith
  obtain ⟨α, c0, hR⟩ := refs_of_prop31 hd hCK P s hinj hs hpred (m := m) (b₀ := b₀) hτ0 hτ1 hb0
    hb2' hA0 hFref hUref
  -- the trial parameters
  have hT : TrialParams d m h l τ (zetaPar τ (Rpar d n l)) b₀ (Acoef d n h) (Acoef d n l)
      (Rpar d n l) := by
    have hA3 := three_le_Acoef d n l
    refine ⟨hm, hτ1, hb0, hb1, hb2, hhl, by linarith, Acoef_mono d n hhl, ?_, ?_, ?_, ?_⟩
    · unfold Acoef
      have : (1 : ℝ) ≤ (((d + 1) * (n + 2)) ^ (2 * h + 2) : ℕ) := by exact_mod_cast Dnat_pos d n h
      have : (0 : ℝ) < 2 ^ h := by positivity
      nlinarith
    · unfold Acoef
      have : (1 : ℝ) ≤ (((d + 1) * (n + 2)) ^ (2 * l + 2) : ℕ) := by exact_mod_cast Dnat_pos d n l
      have : (0 : ℝ) < 2 ^ l := by positivity
      nlinarith
    · unfold Rpar; nlinarith
    · rw [R_zeta_eq hτ0.le (Rpar_pos d n l)]
  have hF := fitAt_of_exact P s hd hτ1 hE
  have hH : s.S.card ≤ n + 1 := (card_le_univ _).trans (by omega)
  have hacc := query_accept P s hd hs hH hT α c0 cp ν r (fun t _ => hR t) hF (hKacc m hmin)
  intro t ht
  exact ⟨hacc.1 t ht, hacc.2 t ht⟩

/-- **Why a small trial succeeds** (§3.3), conditional on Proposition 3.1 (`Prop31 d`); a
corollary of `small_trial_succeeds_at`. -/
theorem small_trial_succeeds {d : ℕ} (hd : 2 ≤ d) (hP : Prop31 d) :
    ∃ (c₁ c₂ : ℝ) (k₁ k₂ : ℕ), 1 ≤ c₁ ∧ 0 ≤ c₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d) (s : HState V d), PortInj P → P.Good s →
      (∃ u, P.nbr s.x s.inc = some u) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (h l m : ℕ), c₁ * Lpar (Fintype.card V) ε ^ k₁ ≤ h →
      c₂ * (((h : ℝ) + 1) * Lpar (Fintype.card V) ε) ^ k₂ ≤ l → h ≤ l →
      OrderOK m (tauOf d (Fintype.card V) ε h) →
      (m = 4 ∨ tauOf d (Fintype.card V) ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) →
    ∀ b₀ : ℝ, 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ tauOf d (Fintype.card V) ε h →
    ∀ (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ),
      ExactFits P s h l (tauOf d (Fintype.card V) ε h)
        (zetaPar (tauOf d (Fintype.card V) ε h) (Rpar d (Fintype.card V) l))
        (Fintype.card V + 1) cp ν r →
      LevelChecksPass P s (Fintype.card V) ε h l m b₀ cp ν r :=
  small_trial_succeeds_at hd (prop31At_U0 hd hP)

lemma two_pow_clog_le {x : ℕ} (hx : 1 ≤ x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  rcases Nat.eq_or_lt_of_le hx with rfl | hx1
  · simp [Nat.clog_one_right]
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hx1
    have h2 := Nat.clog_pos (b := 2) (by norm_num) hx1
    have e : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x).pred := by
      rw [← pow_succ', show (Nat.clog 2 x).pred + 1 = Nat.clog 2 x from Nat.succ_pred_eq_of_pos h2]
    omega

/-- The orders of the accepted trial, from the thresholds of `small_trial_succeeds_at` alone:
`h = ⌈c₁ L^{k₁}⌉` and `l = 2^k` the least power of two `≥ max(h, c₂((h+1)L)^{k₂})`. They depend
only on `L` (i.e. on `n` and `ε`), not on the graph or the query. -/
lemma exists_trial_orders {c₁ c₂ : ℝ} {k₁ k₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 0 ≤ c₂) {L : ℝ}
    (hL1 : 1 ≤ L) :
    ∃ h k : ℕ, 1 ≤ h ∧ h ≤ 2 ^ k ∧ c₁ * L ^ k₁ ≤ h ∧
      c₂ * (((h : ℝ) + 1) * L) ^ k₂ ≤ ((2 ^ k : ℕ) : ℝ) ∧
      ((2 ^ k : ℕ) : ℝ) ≤ 2 * (c₁ + 2 + c₂ * (c₁ + 2) ^ k₂) * L ^ ((k₁ + 1) * k₂ + k₁) := by
  set h : ℕ := ⌈c₁ * L ^ k₁⌉₊ with hhdef
  have hLk1 : 1 ≤ L ^ k₁ := one_le_pow₀ hL1
  have hh1 : c₁ * L ^ k₁ ≤ h := Nat.le_ceil _
  have hh2 : (h : ℝ) ≤ c₁ * L ^ k₁ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hhpos : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := le_trans (by nlinarith) hh1
    exact_mod_cast this
  set y : ℝ := c₂ * (((h : ℝ) + 1) * L) ^ k₂ with hy
  have hy0 : 0 ≤ y := by positivity
  set x : ℕ := max h ⌈y⌉₊ with hx
  set k : ℕ := Nat.clog 2 x with hk
  have hx1 : 1 ≤ x := le_trans hhpos (le_max_left _ _)
  have hxk : x ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) x
  have hk2 : 2 ^ k ≤ 2 * x := two_pow_clog_le hx1
  refine ⟨h, k, hhpos, (le_max_left _ _).trans hxk, hh1, ?_, ?_⟩
  · have h1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    have h2 : (⌈y⌉₊ : ℝ) ≤ x := by exact_mod_cast le_max_right h ⌈y⌉₊
    have h3 : (x : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hxk
    linarith
  · -- the polynomial bound
    have hxle : (x : ℝ) ≤ h + y + 1 := by
      rw [hx]
      rcases le_total h ⌈y⌉₊ with hc | hc
      · rw [max_eq_right hc]
        have := (Nat.ceil_lt_add_one hy0).le
        have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        linarith
      · rw [max_eq_left hc]; linarith
    have hK : ∀ j ≤ (k₁ + 1) * k₂ + k₁, L ^ j ≤ L ^ ((k₁ + 1) * k₂ + k₁) :=
      fun j hj => pow_le_pow_right₀ hL1 hj
    have hhL : (h : ℝ) + 1 ≤ (c₁ + 2) * L ^ k₁ := by nlinarith
    have hyL : y ≤ c₂ * (c₁ + 2) ^ k₂ * L ^ ((k₁ + 1) * k₂) := by
      rw [hy]
      have h1 : ((h : ℝ) + 1) * L ≤ (c₁ + 2) * L ^ (k₁ + 1) := by
        rw [pow_succ]; nlinarith
      calc c₂ * (((h : ℝ) + 1) * L) ^ k₂ ≤ c₂ * ((c₁ + 2) * L ^ (k₁ + 1)) ^ k₂ :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k₂) hc₂
        _ = c₂ * (c₁ + 2) ^ k₂ * L ^ ((k₁ + 1) * k₂) := by rw [mul_pow, ← pow_mul]; ring
    have h1 := hK k₁ (by omega)
    have h2 := hK ((k₁ + 1) * k₂) (by omega)
    have hcast : ((2 ^ k : ℕ) : ℝ) ≤ 2 * x := by exact_mod_cast hk2
    have hc2' : 0 ≤ c₂ * (c₁ + 2) ^ k₂ := by positivity
    have e1 : c₂ * (c₁ + 2) ^ k₂ * L ^ ((k₁ + 1) * k₂)
        ≤ c₂ * (c₁ + 2) ^ k₂ * L ^ ((k₁ + 1) * k₂ + k₁) := mul_le_mul_of_nonneg_left h2 hc2'
    have e2 : (c₁ + 2) * L ^ k₁ ≤ (c₁ + 2) * L ^ ((k₁ + 1) * k₂ + k₁) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have e3 : 2 * (c₁ + 2 + c₂ * (c₁ + 2) ^ k₂) * L ^ ((k₁ + 1) * k₂ + k₁)
        = 2 * ((c₁ + 2) * L ^ ((k₁ + 1) * k₂ + k₁))
          + 2 * (c₂ * (c₁ + 2) ^ k₂ * L ^ ((k₁ + 1) * k₂ + k₁)) := by ring
    rw [e3]
    linarith

/-- **One trial `(l, h) = (2^k, h)` with `h ≤ l ≤ C' (1 + log((n+2)/ε))^{K'}` passes every level
check of every directed query of every instance with `n` vertices** (statement for the cost lane),
conditional on Proposition 3.1 for the fixed neighbourhood `U0 d`. The trial is chosen from
`(n, ε)` only, before the graph, the port numbering and the query; so it is a single trial at
which the checks pass for all directed queries of the instance simultaneously. -/
theorem trial_accepted_at {d : ℕ} (hd : 2 ≤ d) (hP : Prop31At d (U0 d)) :
    ∃ (C' : ℝ) (K' : ℕ),
    ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∃ (h k : ℕ), 1 ≤ h ∧ h ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) ≤ C' * Lpar n ε ^ K' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
    ∀ (P : PortNumbering G d) (s : HState V d), PortInj P → P.Good s →
      (∃ u, P.nbr s.x s.inc = some u) →
    ∀ (m : ℕ), OrderOK m (tauOf d n ε h) →
      (m = 4 ∨ tauOf d n ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) →
    ∀ b₀ : ℝ, 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ tauOf d n ε h →
    ∀ (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ),
      ExactFits P s h (2 ^ k) (tauOf d n ε h) (zetaPar (tauOf d n ε h) (Rpar d n (2 ^ k)))
        (n + 1) cp ν r →
      LevelChecksPass P s n ε h (2 ^ k) m b₀ cp ν r := by
  obtain ⟨c₁, c₂, k₁, k₂, hc₁, hc₂, hmain⟩ := small_trial_succeeds_at hd hP
  refine ⟨2 * (c₁ + 2 + c₂ * (c₁ + 2) ^ k₂), (k₁ + 1) * k₂ + k₁, ?_⟩
  intro n ε hε0 hε1
  obtain ⟨h, k, hh, hhk, hh1, hl, hbound⟩ :=
    exists_trial_orders (k₁ := k₁) hc₁ hc₂ (one_le_Lpar (n := n) hε0 hε1)
  refine ⟨h, k, hh, hhk, hbound, ?_⟩
  intro V _ _ G _ hn P s hinj hs hpred m hm hmin b₀ hb0 hb1 hb2 cp ν r hE
  subst hn
  exact hmain V G P s hinj hs hpred ε hε0 hε1 h (2 ^ k) m hh1 (by exact_mod_cast hl) hhk hm hmin
    b₀ hb0 hb1 hb2 cp ν r hE

/-- `trial_accepted_at` under `Prop31 d` (Proposition 3.1 for every neighbourhood of the box). -/
theorem trial_accepted {d : ℕ} (hd : 2 ≤ d) (hP : Prop31 d) :
    ∃ (C' : ℝ) (K' : ℕ),
    ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∃ (h k : ℕ), 1 ≤ h ∧ h ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) ≤ C' * Lpar n ε ^ K' ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
    ∀ (P : PortNumbering G d) (s : HState V d), PortInj P → P.Good s →
      (∃ u, P.nbr s.x s.inc = some u) →
    ∀ (m : ℕ), OrderOK m (tauOf d n ε h) →
      (m = 4 ∨ tauOf d n ε h < 4 * (2 / 3 : ℝ) ^ (m - 1)) →
    ∀ b₀ : ℝ, 0 ≤ b₀ → b₀ ≤ √(lamC d) → √(lamC d) - b₀ ≤ tauOf d n ε h →
    ∀ (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ),
      ExactFits P s h (2 ^ k) (tauOf d n ε h) (zetaPar (tauOf d n ε h) (Rpar d n (2 ^ k)))
        (n + 1) cp ν r →
      LevelChecksPass P s n ε h (2 ^ k) m b₀ cp ν r :=
  trial_accepted_at hd (prop31At_U0 hd hP)

end CriticalCounting.Walks.HardCore
