import CriticalCounting.Walks.HardCore.CompleteStep

/-!
# Walks/HardCore/CompleteQuery: every level check passes (one directed query)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.3,
"Why a small trial succeeds":

> Thus (3.12) applies to the fitted predictions with `b = O_Δ((H+1)J²τ)`.
> There are `O_Δ(J)` auxiliary functions, each with reference penalty at most `τ²` in (3.10).
> Comparison with these references gives `σ = O_Δ((H+1)J³τ)`. This proves (3.11) for
> sufficiently large polynomial `h`, since `J = O_Δ(1 + log(1/θ) + log(h+1))` and
> `τ = θ²/(h+1)`.
>
> **Two shortcuts.** ... The left side is at most `a_t + a_{t+1} + 4τ` by nonexpansion, so it
> also passes for the sufficient orders.

## Results (one directed query `(P, s)`, `|S| ≤ H`, references and exact fits at all levels)

* `query_errors`: `a_t = ‖Ŷ_t − p⁰_t‖_{µ_t} ≤ (H − t) · Kstep d · J² · τ` for all `t ≤ H`
  (`a_H = 0` since no history is live at depth `H`).
* `query_accept` (**every level check passes**): if `Kacc d · (H+1) · J⁵ · τ ≤ θ` then at every
  level `t < H`
  - for every `σ ≥ 0` not exceeding the exact minimum of (3.10), the acceptance test (3.11)
    `2(d+1)τ + 10(d+1)J²(σ + τ) ≤ θ` holds, and
  - if `ν_t = µ_t`, the exact-sample test `‖Ŷ_t − r_t‖_{ν_t} + τ ≤ θ` holds.
* `query_levelPass`: in particular, with an exact minimiser `c*` of (3.10) (of order `≤ l`), the
  level passes in the sense of `LevelPass` (`Accept.lean`), the hypothesis of the accuracy theorem
  `accept_accuracy`.

`Kacc d = 2(d+1) + 20(d+1)²(21 + Mr √d (1 + Kstep d))` is explicit.  With `τ = θ²/(h+1)` and
`(H+1)θ ≤ 1` (the paper's `θ = ε/(16Δ(n+2)²)`, `H = n+1`), the hypothesis reads
`Kacc d · J⁵ ≤ h + 1` — see `CompleteParams.lean`.

## Deviations

* The paper's `σ = O_Δ((H+1)J³τ)` is proved as `σ ≤ √((d+1)J)(20τ + Mr√d(a + τ))` with
  `a = H·Kstep·J²τ`; the final bound is stated with the cruder `J⁵` (the paper's argument gives
  `J⁵` as well: `J²·σ`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting

/-- The constant of the final acceptance bound. -/
def Kacc (d : ℕ) : ℝ := 2 * (d + 1) + 20 * (d + 1) ^ 2 * (21 + Mr * √(d : ℝ) * (1 + Kstep d))

lemma Kacc_nonneg (d : ℕ) : 0 ≤ Kacc d := by
  unfold Kacc; have := Mr_nonneg; have := Kstep_nonneg d; positivity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (s : HState V d)

/-- **The error recursion over all levels**: `a_t ≤ (H − t) · Kstep d · J² · τ`. -/
theorem query_errors (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    {m h l : ℕ} {τ ζ b₀ A Al R : ℝ} (hT : TrialParams d m h l τ ζ b₀ A Al R)
    (α : (t : ℕ) → Pat V d t → ℝ) (c0 : (t : ℕ) → AuxCoef V d t)
    (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ)
    (hR : ∀ t < H, RefAt P s m h l τ b₀ A t (α t) (α (t + 1)) (c0 t))
    (hF : ∀ t < H, FitAt P s h l τ ζ A t (ν t) (r t) (cp t) (cp (t + 1))) :
    ∀ t ≤ H, l2 (Hist.mu P s t) (fun w => linCyl P s (cp t) w - linCyl P s (α t) w)
      ≤ ((H - t : ℕ) : ℝ) * (Kstep d * (2 * m + 1) ^ 2 * τ) := by
  have key : ∀ k t, t + k = H →
      l2 (Hist.mu P s t) (fun w => linCyl P s (cp t) w - linCyl P s (α t) w)
        ≤ (k : ℝ) * (Kstep d * (2 * m + 1) ^ 2 * τ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [add_zero] at ht
      subst ht
      rw [l2_congr (g := fun _ => 0) fun w hw =>
        absurd (Hist.mu_eq_zero_of_card_le P s hs hH w) hw, l2_zero]
      simp
    | succ k ih =>
      intro t ht
      have h1 := level_step P s hd hs hT (hR t (by omega)) (hF t (by omega))
      have h2 := ih (t + 1) (by omega)
      push_cast
      linarith
  intro t ht
  exact key (H - t) t (by omega)

/-- **Every level check passes** (§3.3, "Why a small trial succeeds", with the exact-sample
shortcut). -/
theorem query_accept (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    {m h l : ℕ} {τ ζ b₀ A Al R : ℝ} (hT : TrialParams d m h l τ ζ b₀ A Al R)
    (α : (t : ℕ) → Pat V d t → ℝ) (c0 : (t : ℕ) → AuxCoef V d t)
    (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ)
    (hR : ∀ t < H, RefAt P s m h l τ b₀ A t (α t) (α (t + 1)) (c0 t))
    (hF : ∀ t < H, FitAt P s h l τ ζ A t (ν t) (r t) (cp t) (cp (t + 1)))
    {θ : ℝ} (hθ : Kacc d * (H + 1) * (2 * m + 1) ^ 5 * τ ≤ θ) :
    (∀ t < H, ∀ σ : ℝ, 0 ≤ σ →
      (∀ c' : AuxCoef V d t, (∀ i j, OrderLE l (c' i j)) →
        σ ^ 2 ≤ checkObj P s (2 * m + 1) l b₀ (linCyl P s (cp t)) (linCyl P s (cp (t + 1)))
          (ν t) c') →
      2 * (d + 1) * τ + 10 * (d + 1) * (2 * m + 1) ^ 2 * (σ + τ) ≤ θ) ∧
    (∀ t < H, (∀ w, ν t w = Hist.mu P s t w) →
      l2 (ν t) (fun w => linCyl P s (cp t) w - r t w) + τ ≤ θ) := by
  have hτ := hT.orderOK.tau_pos
  have herr := query_errors P s hd hs hH hT α c0 cp ν r hR hF
  set J : ℝ := 2 * m + 1 with hJdef
  have hJ1 : (1 : ℝ) ≤ J := by rw [hJdef]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set a : ℝ := (H : ℝ) * (Kstep d * J ^ 2 * τ) with ha
  have hK := Kstep_nonneg d
  have hMr := Mr_nonneg
  have ha0 : 0 ≤ a := by positivity
  have hbound : ∀ t ≤ H, l2 (Hist.mu P s t) (fun w => linCyl P s (cp t) w - linCyl P s (α t) w)
      ≤ a := by
    intro t ht
    refine (herr t ht).trans ?_
    have : ((H - t : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H t
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsd : (0 : ℝ) ≤ √(d : ℝ) := sqrt_nonneg _
  have hJ2 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJ1
  have hJ5 : J ^ 2 ≤ J ^ 5 := pow_le_pow_right₀ hJ1 (by norm_num)
  have hJ3 : J ≤ J ^ 2 := by nlinarith
  set X : ℝ := 21 + Mr * √(d : ℝ) * (1 + Kstep d) with hX
  have hX0 : 0 ≤ X := by positivity
  have hP1 : (1 : ℝ) ≤ (H + 1) * J ^ 5 := by
    have h1 : (1 : ℝ) ≤ H + 1 := by linarith
    have h2 : (1 : ℝ) ≤ J ^ 5 := one_le_pow₀ hJ1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (H + 1) * J ^ 5 := mul_le_mul h1 h2 zero_le_one (by linarith)
  have hτP : τ ≤ (H + 1) * J ^ 5 * τ := le_mul_of_one_le_left hτ.le hP1
  have hKacc : Kacc d * (H + 1) * J ^ 5 * τ
      = 2 * ((d : ℝ) + 1) * ((H + 1) * J ^ 5 * τ) + 20 * ((d : ℝ) + 1) ^ 2 * X * ((H + 1) * J ^ 5 * τ) := by
    unfold Kacc; rw [hX]; ring
  constructor
  · intro t ht σ hσ0 hσ
    have hsig := level_sigma_le P s hd hs hT (hR t ht) (hF t ht) (hbound t ht.le)
      (hbound (t + 1) ht) hσ0 hσ
    rw [← hJdef] at hsig
    set Q : ℝ := (H + 1) * J ^ 2 * τ with hQ
    have hHJ : (1 : ℝ) ≤ (H + 1) * J ^ 2 := by
      have h1 : (1 : ℝ) ≤ H + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (H + 1) * J ^ 2 := mul_le_mul h1 hJ2 zero_le_one (by linarith)
    have hτQ : τ ≤ Q := by rw [hQ]; exact le_mul_of_one_le_left hτ.le hHJ
    have haQ : a ≤ Kstep d * Q := by
      have h1 : (H : ℝ) * J ^ 2 * τ ≤ (H + 1) * J ^ 2 * τ := by
        apply mul_le_mul_of_nonneg_right _ hτ.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      calc a = Kstep d * (H * J ^ 2 * τ) := by rw [ha]; ring
        _ ≤ Kstep d * ((H + 1) * J ^ 2 * τ) := mul_le_mul_of_nonneg_left h1 hK
    have hinner : 20 * τ + Mr * √(d : ℝ) * (a + τ) ≤ X * Q := by
      have hp : 0 ≤ Mr * √(d : ℝ) := by positivity
      have h1 : Mr * √(d : ℝ) * (a + τ) ≤ Mr * √(d : ℝ) * ((1 + Kstep d) * Q) := by
        apply mul_le_mul_of_nonneg_left _ hp; linarith
      have e : X * Q = 21 * Q + Mr * √(d : ℝ) * ((1 + Kstep d) * Q) := by rw [hX]; ring
      rw [e]; linarith
    have hsq : √(((d : ℝ) + 1) * J) ≤ ((d : ℝ) + 1) * J := by
      have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * J := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((d : ℝ) + 1) * J := mul_le_mul (by linarith) hJ1 zero_le_one (by linarith)
      calc √(((d : ℝ) + 1) * J) ≤ √((((d : ℝ) + 1) * J) ^ 2) :=
            sqrt_le_sqrt (by nlinarith)
        _ = ((d : ℝ) + 1) * J := sqrt_sq (by positivity)
    have hσle : σ ≤ ((d : ℝ) + 1) * J * (X * Q) :=
      hsig.trans (mul_le_mul hsq hinner (by positivity) (by positivity))
    have hdJX : (1 : ℝ) ≤ ((d : ℝ) + 1) * J * X := by
      have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * J := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((d : ℝ) + 1) * J := mul_le_mul (by linarith) hJ1 zero_le_one (by linarith)
      have h2 : (1 : ℝ) ≤ X := by rw [hX]; have := mul_nonneg (mul_nonneg hMr hsd)
                                    (by linarith : (0:ℝ) ≤ 1 + Kstep d); linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((d : ℝ) + 1) * J * X := mul_le_mul h1 h2 zero_le_one (by linarith)
    have hτ' : τ ≤ ((d : ℝ) + 1) * J * (X * Q) := by
      calc τ ≤ 1 * Q := by linarith
        _ ≤ (((d : ℝ) + 1) * J * X) * Q := mul_le_mul_of_nonneg_right hdJX (by positivity)
        _ = ((d : ℝ) + 1) * J * (X * Q) := by ring
    have hsum : σ + τ ≤ 2 * (((d : ℝ) + 1) * J * (X * Q)) := by linarith
    have e : 10 * ((d : ℝ) + 1) * J ^ 2 * (2 * (((d : ℝ) + 1) * J * (X * Q)))
        = 20 * ((d : ℝ) + 1) ^ 2 * X * ((H + 1) * J ^ 5 * τ) := by rw [hQ]; ring
    have h1 : 10 * ((d : ℝ) + 1) * J ^ 2 * (σ + τ)
        ≤ 20 * ((d : ℝ) + 1) ^ 2 * X * ((H + 1) * J ^ 5 * τ) := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 2 * ((d : ℝ) + 1) * τ ≤ 2 * ((d : ℝ) + 1) * ((H + 1) * J ^ 5 * τ) :=
      mul_le_mul_of_nonneg_left hτP (by positivity)
    linarith
  · intro t ht hνμ
    have h := level_exact_le P s hd hs hT (hR t ht) (hF t ht) hνμ
    have h1 := hbound t ht.le
    have h2 := hbound (t + 1) ht
    have hMr2 : (1 : ℝ) ≤ Mr * √(d : ℝ) := by
      have h1 : (1 : ℝ) ≤ √(d : ℝ) := by
        rw [one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
      have h2 : (1 : ℝ) ≤ Mr := by
        unfold Mr; have := add_one_le_exp (2 : ℝ); linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Mr * √(d : ℝ) := mul_le_mul h2 h1 zero_le_one (by linarith)
    have hK2 : 2 * Kstep d ≤ 20 * ((d : ℝ) + 1) ^ 2 * X := by
      have hdd : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have hXK : Kstep d ≤ X := by
        rw [hX]
        have : Kstep d ≤ Mr * √(d : ℝ) * (1 + Kstep d) := by
          calc Kstep d ≤ 1 * (1 + Kstep d) := by linarith
            _ ≤ Mr * √(d : ℝ) * (1 + Kstep d) := mul_le_mul_of_nonneg_right hMr2 (by linarith)
        linarith
      calc 2 * Kstep d ≤ 20 * 1 * X := by linarith
        _ ≤ 20 * ((d : ℝ) + 1) ^ 2 * X := by
          apply mul_le_mul_of_nonneg_right _ hX0; linarith
    have hHJ5 : (H : ℝ) * J ^ 2 * τ ≤ (H + 1) * J ^ 5 * τ := by
      apply mul_le_mul_of_nonneg_right _ hτ.le
      exact mul_le_mul (by linarith) hJ5 (by positivity) (by linarith)
    have e1 : a + a + 4 * τ = 2 * Kstep d * (H * J ^ 2 * τ) + 4 * τ := by rw [ha]; ring
    have h3 : 2 * Kstep d * (H * J ^ 2 * τ) ≤ 20 * ((d : ℝ) + 1) ^ 2 * X * ((H + 1) * J ^ 5 * τ) :=
      mul_le_mul hK2 hHJ5 (by positivity) (by positivity)
    have h4 : 4 * τ ≤ 2 * ((d : ℝ) + 1) * ((H + 1) * J ^ 5 * τ) := by
      have : (4 : ℝ) ≤ 2 * ((d : ℝ) + 1) := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      calc 4 * τ ≤ 4 * ((H + 1) * J ^ 5 * τ) := mul_le_mul_of_nonneg_left hτP (by norm_num)
        _ ≤ 2 * ((d : ℝ) + 1) * ((H + 1) * J ^ 5 * τ) :=
          mul_le_mul_of_nonneg_right this (by positivity)
    linarith

/-- **The level passes** (`LevelPass.full`) for the exact minimiser of (3.10). -/
theorem query_levelPass (hd : 2 ≤ d) (hs : P.Good s) {H : ℕ} (hH : s.S.card ≤ H)
    {m h l : ℕ} {τ ζ b₀ A Al R : ℝ} (hT : TrialParams d m h l τ ζ b₀ A Al R)
    (α : (t : ℕ) → Pat V d t → ℝ) (c0 : (t : ℕ) → AuxCoef V d t)
    (cp : (t : ℕ) → Pat V d t → ℝ) (ν r : (t : ℕ) → Word d t → ℝ)
    (hR : ∀ t < H, RefAt P s m h l τ b₀ A t (α t) (α (t + 1)) (c0 t))
    (hF : ∀ t < H, FitAt P s h l τ ζ A t (ν t) (r t) (cp t) (cp (t + 1)))
    {θ : ℝ} (hθ : Kacc d * (H + 1) * (2 * m + 1) ^ 5 * τ ≤ θ)
    {t : ℕ} (ht : t < H) (cstar : AuxCoef V d t) (hcs : ∀ i j, OrderLE l (cstar i j))
    {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσs : checkObj P s (2 * m + 1) l b₀ (linCyl P s (cp t)) (linCyl P s (cp (t + 1))) (ν t)
      cstar ≤ σ ^ 2)
    (hσmin : ∀ c' : AuxCoef V d t, (∀ i j, OrderLE l (c' i j)) →
      σ ^ 2 ≤ checkObj P s (2 * m + 1) l b₀ (linCyl P s (cp t)) (linCyl P s (cp (t + 1))) (ν t)
        c') :
    LevelPass P s l m τ ζ b₀ θ t (linCyl P s (cp t)) (linCyl P s (cp (t + 1))) :=
  LevelPass.full (ν t) cstar σ (hF t ht).nu_nonneg (hF t ht).moments hcs hσ0 hσs
    ((query_accept P s hd hs hH hT α c0 cp ν r hR hF hθ).1 t ht σ hσ0 hσmin)

end CriticalCounting.Walks.HardCore
