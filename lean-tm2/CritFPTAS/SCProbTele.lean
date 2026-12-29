import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# SCPROB: TELESCOPE (one summation-by-parts lemma for (N16), (U2), (U4), (B22))

Design: `formalization/reports/SCPROB-design.md` §3.4.  Merge row: SPINCORE-SIMPLIFIED §3.2 M-12
("TELESCOPE: (N16), (U2), (U4) (and (B22) is the same summation by parts) … CONFIRMED [RIGOROUS];
needs only ρ, ℓ ≤ R").

## Source (quoted)

`reports/simplify/spincore/G6-levels-projection-stops-shortening.md`, S2: "Let A : ℕ → V be
constant on [R, ∞). For ρ, ℓ ≤ R: A(ρ) = A(ℓ) + Σ_{r<R}(𝟙[ρ≤r] − 𝟙[ℓ≤r])(A(r) − A(r+1)). Each
identity follows: (N16): split the gate by 𝟙[H≤r] + 𝟙[F≤r<H] = 𝟙[min(H,F) ≤ r]. (U2): split off
the low range r < N_g and use the reference A(S_i) when S_i < N_g. (U4): R_i as the default."
The check (`G6-….check.md` §2): "The lemma needs only ρ, ℓ ≤ R. Constancy beyond R is not needed."

Consumers: (N16) `proof/levels.md:244`; (U2) `proof/stops.md:24–32`; (U4) `proof/stops.md:51`;
(B22) `proof/placement.md:52–55`.

## Statements (frozen; all proved here)

* `telescope` — the G6 S2 identity (values in any additive commutative group, indicator form).
* `telescope_gate` — (N16): the gate split `𝟙[ℓ≤r] − 𝟙[H≤r] − 𝟙[F≤r<H]`, `ρ = min(R, H, F)`.
* `telescope_split` — (U2): low/high split at `N` with the reference `A°`.
* `telescope_first` — (B22): `K(g) = K(∞) + Σ_{h=1}^n Δ(h)[A(h−1) − A(h)]` with `A(h) = 𝟙[h < g]`.

Reused: `Finset.sum_range_succ` (Mathlib).  No earlier formal telescoping lemma has this indicator
form (negative search: `CritFPTAS` grep `telescop`, `E/RemoteRoundingError`
`orderedProduct_sub_le_sum` is a product bound, not this identity).
-/

namespace CritFPTAS.SCProb

open Finset

variable {V : Type*} [AddCommGroup V]

/-- The one-sided telescoping sum: `Σ_{r<R, ρ≤r} (A r − A (r+1)) = A ρ − A R` for `ρ ≤ R`. -/
theorem sum_ind_telescope (A : ℕ → V) {ρ R : ℕ} (h : ρ ≤ R) :
    ∑ r ∈ range R, (if ρ ≤ r then A r - A (r + 1) else 0) = A ρ - A R := by
  induction R with
  | zero => simp at h; subst h; simp
  | succ R ih =>
    rcases Nat.lt_or_ge R ρ with hR | hR
    · have hρ : ρ = R + 1 := by omega
      subst hρ
      rw [sub_self]
      exact sum_eq_zero fun r hr => by
        rw [if_neg (by simp at hr; omega)]
    · rw [sum_range_succ, ih hR, if_pos hR]; abel

/-- **TELESCOPE** (G6 S2): for `ρ, ℓ ≤ R`,
`A(ρ) = A(ℓ) + Σ_{r<R} (𝟙[ρ≤r] − 𝟙[ℓ≤r]) (A(r) − A(r+1))`. -/
theorem telescope (A : ℕ → V) {ρ ℓ R : ℕ} (hρ : ρ ≤ R) (hℓ : ℓ ≤ R) :
    A ρ = A ℓ + ∑ r ∈ range R,
      ((if ρ ≤ r then A r - A (r + 1) else 0) - (if ℓ ≤ r then A r - A (r + 1) else 0)) := by
  rw [sum_sub_distrib, sum_ind_telescope A hρ, sum_ind_telescope A hℓ]; abel

/-- **TELESCOPE, gate form** for (N16): with `D(r) = t(r) − t(r+1)`,
`A(r) = (𝟙[ℓ≤r] − 𝟙[H≤r]) D(r)`, `E(r) = −𝟙[F≤r<H] D(r)` and `ρ = min(R, H, F)`:
`p − t(ρ) = (p − t(ℓ)) + Σ_{r<R} (A(r) + E(r))` for `ℓ ≤ R`.
Source (`proof/levels.md:244`): "p − t_i(ρ_i) = B_i + Σ_{r<R_i}(A_i(r)+E_i(r))"; G6 S2: "(N16):
split the gate by 𝟙[H≤r] + 𝟙[F≤r<H] = 𝟙[min(H,F) ≤ r]". -/
theorem telescope_gate (t : ℕ → V) (p : V) {ℓ R H F : ℕ} (hℓ : ℓ ≤ R) :
    p - t (min R (min H F)) = (p - t ℓ) + ∑ r ∈ range R,
      (((if ℓ ≤ r then t r - t (r + 1) else 0) - (if H ≤ r then t r - t (r + 1) else 0)) -
        (if F ≤ r ∧ r < H then t r - t (r + 1) else 0)) := by
  have hρ : min R (min H F) ≤ R := min_le_left _ _
  have key := telescope t hρ hℓ
  have e : ∀ r ∈ range R,
      (((if ℓ ≤ r then t r - t (r + 1) else 0) - (if H ≤ r then t r - t (r + 1) else 0)) -
        (if F ≤ r ∧ r < H then t r - t (r + 1) else 0)) =
      -((if min R (min H F) ≤ r then t r - t (r + 1) else 0) -
        (if ℓ ≤ r then t r - t (r + 1) else 0)) := by
    intro r hr
    have hrR : r < R := mem_range.1 hr
    by_cases h1 : H ≤ r
    · have h3 : min R (min H F) ≤ r := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1)
      have h4 : ¬ (F ≤ r ∧ r < H) := fun h => absurd h.2 (by omega)
      rw [if_pos h1, if_neg h4, if_pos h3]; abel
    · by_cases h2 : F ≤ r
      · have h3 : min R (min H F) ≤ r :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) h2)
        have h4 : F ≤ r ∧ r < H := ⟨h2, by omega⟩
        rw [if_neg h1, if_pos h4, if_pos h3]; abel
      · have h3 : ¬ min R (min H F) ≤ r := by
          simp only [min_le_iff, not_or, not_le]; omega
        have h4 : ¬ (F ≤ r ∧ r < H) := fun h => h2 h.1
        rw [if_neg h1, if_neg h4, if_neg h3]; abel
  rw [sum_congr rfl e, sum_neg_distrib]
  rw [key]; abel

/-- **TELESCOPE, split form** for (U2): with `ρ ≤ S`, `ρ ≤ R`, `min N R ≤ ℓ ≤ R` (the first retained
level starting at `N`, or `R` if none), `A° = A(S)` if `S < N` else `A(ℓ)`,
`C^lo = 𝟙[ρ<N](A(ρ) − A°)` and `C^hi_r = 𝟙[ρ≥N](𝟙[ρ≤r] − 𝟙[ℓ≤r])(A(r) − A(r+1))`:
`A(ρ) = A° + C^lo + Σ_{N≤r<R} C^hi_r`.
Source (`proof/stops.md:24–32`, (U2)); G6 check: "I checked all four cases of (U2). The case
ρ ≥ N_g > S_i is empty, since ρ ≤ S_i." -/
theorem telescope_split (A : ℕ → V) {ρ S ℓ N R : ℕ} (hρS : ρ ≤ S) (hρR : ρ ≤ R)
    (hℓN : min N R ≤ ℓ) (hℓR : ℓ ≤ R) :
    A ρ = (if S < N then A S else A ℓ) +
      (if ρ < N then A ρ - (if S < N then A S else A ℓ) else 0) +
      ∑ r ∈ Ico N R, (if N ≤ ρ then
        (if ρ ≤ r then A r - A (r + 1) else 0) - (if ℓ ≤ r then A r - A (r + 1) else 0)
        else 0) := by
  by_cases hρN : ρ < N
  · rw [if_pos hρN]
    rw [sum_eq_zero fun r _ => if_neg (by omega)]
    abel
  · have hSN : ¬ S < N := by omega
    have hNℓ : N ≤ ℓ := by
      have : min N R = N := min_eq_left (by omega)
      omega
    rw [if_neg hρN, if_neg hSN]
    simp only [if_pos (show N ≤ ρ by omega), add_zero]
    -- the terms with `r < N` vanish
    have key := telescope A hρR hℓR
    rw [← sum_range_add_sum_Ico _ (show N ≤ R by omega)] at key
    rw [sum_eq_zero (s := range N) fun r hr => by
      have : r < N := mem_range.1 hr
      rw [if_neg (by omega), if_neg (by omega), sub_zero], zero_add] at key
    exact key

/-- **TELESCOPE, first-event form** for (B22): with `A(h) = 𝟙[h < g]` (no selected mark in the next
`h` positions; `g ≥ 1` the first mark) and `Δ(h) = K(h) − K∞`:
`Σ_{h=1}^{n} Δ(h)[A(h−1) − A(h)] = K(g) − K∞` if `g ≤ n`, and `0` otherwise.
Source (`proof/placement.md:52–55`): "K_Γ(g) = K_Γ(∞) + Σ_{h=1}^{n_i} Δ_Γ(h)[A_i(h−1) − A_i(h)]". -/
theorem telescope_first (K : ℕ → V) (Kinf : V) {g n : ℕ} (hg : 1 ≤ g) :
    ∑ h ∈ Icc 1 n, ((if h - 1 < g then K h - Kinf else 0) - (if h < g then K h - Kinf else 0)) =
      if g ≤ n then K g - Kinf else 0 := by
  have e : ∀ h ∈ Icc 1 n, ((if h - 1 < g then K h - Kinf else 0) -
      (if h < g then K h - Kinf else 0)) = if h = g then K h - Kinf else 0 := by
    intro h hh
    have h1 : 1 ≤ h := (mem_Icc.1 hh).1
    by_cases hhg : h = g
    · subst hhg; rw [if_pos (by omega), if_neg (by omega), if_pos rfl, sub_zero]
    · by_cases hlt : h < g
      · rw [if_pos (by omega), if_pos hlt, if_neg hhg, sub_self]
      · rw [if_neg (by omega), if_neg hlt, if_neg hhg, sub_self]
  rw [sum_congr rfl e, sum_ite_eq']
  by_cases hgn : g ≤ n
  · rw [if_pos (mem_Icc.2 ⟨hg, hgn⟩), if_pos hgn]
  · rw [if_neg (fun h => hgn (mem_Icc.1 h).2), if_neg hgn]

end CritFPTAS.SCProb
