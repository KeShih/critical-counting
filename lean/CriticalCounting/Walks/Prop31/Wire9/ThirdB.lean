import CriticalCounting.Walks.Prop31.Wire9.Third

/-!
# Walks Prop 3.1, lane L17 (Wire9): the explicit bound of the third term

Paper (§9.3, tex 830–853): "the initial term and the permanent term cost `⪯ 1` [...] The same
applies to the varying term. [...] For the fresh term [...] (eq:twohazards) [...] the two return
terms".

Blueprint B4.3.4, B4.3.6, Rep-8 (`I_0 = ‖Z_0‖²` is paid by (eq:M) through `M_t ≥ ‖Z_0‖`).

## Main statements
* `i0_le`: the initial term is at most `𝒮 M_t²` (Rep-8).
* `thirdRHS`: L14's explicit bound (`third_term_le`), on the concrete root family.
* **`third_wired`**: `𝒮(1_{oC} E_γ Σ_{s<σ} I_s) ≤ 𝒮 M_t² + c · thirdRHS`, for the concrete row
  functional `Icont` of `Third.lean`. Carried (lane L15 / assembly): `hJ`, `hJz` (I7(a)), `hJW`
  (I7(b)) in L14's form on the concrete functionals; pivot masses `hpivS`, `hpivA`, `hsb`
  (discharged from (W1)/(W2) in `Pivots.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry CriticalCounting.Walks.Prop31.Geom

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

/-- `‖Z_0‖ ≤ M_t`: the continuation node `0` is the word node `t`. -/
lemma cZ_zero_le_μC (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) (γ : Word d 0) :
    (ctxOf σ ρ c0 p j).cZ P χ t γ 0 ≤ (ctxOf σ ρ c0 p j).μC P χ t := by
  unfold Ctx.cZ Ctx.μC Mnode
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 3
  funext a
  simp [Ctx.cWf, cRes, erUp_zero]

/-- **Rep-8**: the initial term is paid by (eq:M). -/
theorem i0_le (H : ℕ) :
    ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
          (i0N P σ ρ c0 p) ≤
      sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) := by
  unfold sumS contSum
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Hist.mu_nonneg _ _ _ _)
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Tt_subset P Sst σ ρ c0.D j χ)
    fun t _ _ => sq_nonneg _)
  refine sum_le_sum fun t _ => ?_
  have hμ0 : 0 ≤ (ctxOf σ ρ c0 p j).μC P χ t := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  calc ∑ s ∈ range H, ∑ γ : Word d s, Hist.mu P (cstF P Sst σ c0.D j χ t) s γ *
        i0N P σ ρ c0 p j χ t s γ
      ≤ ∑ s ∈ range H, if s = 0 then (ctxOf σ ρ c0 p j).μC P χ t ^ 2 else 0 := by
        refine sum_le_sum fun s _ => ?_
        split_ifs with hs
        · subst hs
          rw [Fintype.sum_unique]
          have hmu : Hist.mu P (cstF P Sst σ c0.D j χ t) 0 default ≤ 1 := by
            unfold Hist.mu; split_ifs <;> simp
          have hi : i0N P σ ρ c0 p j χ t 0 default ≤ (ctxOf σ ρ c0 p j).μC P χ t ^ 2 := by
            simp only [i0N, if_true]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (cZ_zero_le_μC P σ ρ c0 p j χ t _) 2
          have h0 : 0 ≤ i0N P σ ρ c0 p j χ t 0 default := by simp only [i0N, if_true]; positivity
          calc _ ≤ 1 * i0N P σ ρ c0 p j χ t 0 default :=
                mul_le_mul_of_nonneg_right hmu h0
            _ ≤ _ := by rw [one_mul]; exact hi
        · exact le_of_eq (sum_eq_zero fun γ _ => by simp [i0N, hs])
    _ ≤ (ctxOf σ ρ c0 p j).μC P χ t ^ 2 := by
        rw [sum_ite_eq']; split_ifs <;> first | exact le_rfl | positivity

/-- **L14's explicit bound of the third term** (`third_term_le` without the initial term), on
the concrete root family. -/
def thirdRHS (x : V) (M nu S ε₀ c₀ L Eb : ℝ) (R₀ W H : ℕ) (T : Finset V) (nuJ sb : V → ℝ) : ℝ :=
  M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
      ∑ z ∈ c0.D, green (Geom.onSet G Sst) d x z +
    ε₀ * ∑ y, ∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ y z) +
  M * nu * S * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
      ∑ z, green (Geom.onSet G Sst) d x z * sb z +
    ε₀ * ∑ y, ∑ z, Kle (Geom.onSet G Sst) d R₀ y z * sb z) +
  (M * (3 * ((c₀ + 7) * L ^ 4 * W) * S + 12 * (Fintype.card V : ℝ) ^ 2 *
      Real.exp (-(c₀ * L ^ 4)) * ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * (Tt P Sst σ ρ c0.D j χ).card) +
    Eb * contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
      (fun _ _ _ _ _ => 1)) +
  2 * (M * S * ∑ z ∈ T, nuJ z * ((R₀ + 1) * (bubbleConst d * ell (Fintype.card V)) *
      green (Geom.onSet G Sst) d x z + ε₀ * ∑ y, Kle (Geom.onSet G Sst) d R₀ y z))

/-- **The third term of (eq:remaining), wired.** -/
theorem third_wired (hd2 : 2 ≤ d) (hinj : PortInj P) (hρ : ∀ j ω, 0 < c0.ρw j ω)
    (hst : c0.st.S ⊆ Sst) (q : Fin m → V) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hqD : ∀ j, q j ∈ c0.D) {c : ℝ} (hc : 0 ≤ c) (R₀ W H : ℕ) (hW : 1 ≤ W) (T : Finset V)
    {M ε₀ nu S L c₀ Eb : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε₀) (hnu : 0 ≤ nu) (hS : 0 ≤ S)
    (hL : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hc₀ : 0 ≤ c₀)
    (hpivS : ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ Tt P Sst σ ρ c0.D j χ,
      green (Geom.onSet G Sst) d (cstF P Sst σ c0.D j χ t).x y ≤ S)
    (hpivA : ∀ j χ y, ∑ t ∈ Tt P Sst σ ρ c0.D j χ,
      green (Geom.onSet G Sst) d (cstF P Sst σ c0.D j χ t).x y ≤ S)
    (sb : V → ℝ) (hsb : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * Aχ P σ j χ z ≤ sb z)
    (nuJ : V → ℝ) (hnuJ : ∀ z, 0 ≤ nuJ z)
    (hJ : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zN P Sst σ ρ c0 p j χ t s γ ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) * nu)
    (hJz : ∀ z ∈ T, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJ P Sst σ ρ c0 p j χ t s γ z ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) *
          nuJ z)
    (hJW : ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * retN P Sst σ ρ c0 W p j χ t s γ ≤
        M * ∑ ω ∈ Wd (Geom.onSet G Sst) c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ),
          ((d : ℝ) ^ (ω.length - 1))⁻¹ * Fret (Geom.onSet G Sst) d W
            (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) ω + Eb) :
    sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
        (ctxOf σ ρ c0 p j).EIc P (by omega) H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t
          else 0) ≤
      sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) +
        c * thirdRHS P Sst σ ρ c0 c0.st.x M nu S ε₀ c₀ L Eb R₀ W H T nuJ sb := by
  have h1 := third_nodes P Sst σ ρ c0 (by omega) hρ hst q hq hqD hc R₀ W T H
  refine h1.trans ?_
  have h2 := third_term_le (N := H) P hd2 (degree_le_of_portNumbering P) hinj
    (fun j χ => ρ.nonneg j χ) (fun p _ => Hist.mu_nonneg P c0.st p.1 p.2)
    (qfF P Sst σ c0.D) (hroot_Tt P Sst σ ρ c0.D) c0.st.x hM hε hnu hS hc hpivS hpivA
    (Aχ P σ) (fun j χ z => Aχ_nonneg P σ j χ z) sb hsb R₀ c0.D T nuJ hnuJ hW hL hc₀
    (i0N P σ ρ c0) (zN P Sst σ ρ c0) (retN P Sst σ ρ c0 W) (zJ P Sst σ ρ c0) hJ hJz hJW
  refine le_trans (le_of_eq ?_) (h2.trans ?_)
  · rfl
  · unfold thirdRHS
    exact add_le_add (i0_le P Sst σ ρ c0 H) le_rfl

end CriticalCounting.Walks.Prop31.Wire9
