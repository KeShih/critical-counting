import CriticalCounting.Walks.Prop31.Final.Defs

/-!
# Walks Prop 3.1, lane L18 (Final): the third term of (eq:remaining) with in-range joins only

Paper (§9.3, tex 830–853, and §7 "Where the bounds apply"): "We supply `I_s` in (eq:rbound) and
bound the last term of (eq:remaining). [...] Cut every auxiliary raw descent at `b > 2S`."

Blueprint B4.3.3–B4.3.6, I11. This is lane L17's `third_nodes` / `third_wired`
(`Wire9/Third.lean`, `Wire9/ThirdB.lean`) with the row functional `Jn` replaced by `JnC`
(`Final/Defs.lean`): the two join terms are multiplied by the cutoff indicator `cutOK`. Before the
stopping time `σ` of a continuation every list is below the cutoff (stop (d) of `cStop`), so
`Icont = JnC` there and lane L13's third term is still bounded by the node sums of `JnC`
(`third_nodesC`). Lane L14's `third_term_le` is generic in the join functionals, so the joins are
needed only at in-range nodes (`third_wiredC`).

## Main statements
* `cList_pre`, `cutOK_of_lt_cSig`: nodes before the stop pass the cutoff.
* **`third_nodesC`**, **`third_wiredC`** (same conclusion as L17's `third_wired`; hypotheses `hJ`,
  `hJz` for `zNc`, `zJc`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Predict CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

/-- The list of a continuation prefix only reads the letters before it. -/
lemma cList_pre (c : Ctx V d (Supp ρ)) {L : ℕ} (χ : Word d L) (t : ℕ) {H : ℕ} (γ : Word d H)
    {s : ℕ} (hs : s ≤ H) {s' : ℕ} (hs' : s' < s) :
    c.cList P χ t (pre γ s hs) s' = c.cList P χ t γ s' := by
  funext z
  unfold Ctx.cList
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp only [Ctx.cSite, Ctx.cDart]
  have e := drt_congr P (wDart P c.σ₀ χ t) (v := pre γ s hs) (v' := γ) (i + 1) (by omega)
    (by omega) (fun k h h' _ => rfl)
  rw [e]

/-- **Nodes before the stop pass the cutoff.** -/
lemma cutOK_of_lt_cSig (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) {H : ℕ}
    (γ : Word d H) {s : ℕ} (hs : s < (ctxOf σ ρ c0 p j).cSig P χ t γ) (hsH : s ≤ H) :
    cutOK P σ ρ c0 j χ t s (pre γ s hsH) := by
  classical
  intro s' hs'
  have hno : ¬ (ctxOf σ ρ c0 p j).cStop P χ t γ s' := by
    unfold Ctx.cSig at hs
    exact not_of_lt_hitTime (T := H) (by omega)
  simp only [Ctx.cStop, not_or, not_not] at hno
  rw [cList_pre P ρ (ctxOf σ ρ c0 c0.p j) χ t γ hsH hs']
  exact hno.2

/-- **Rep-5 + `E_le_nodes` with the cut-off row functional.** -/
theorem third_nodesC (hd : 0 < d) (hρ : ∀ j ω, 0 < c0.ρw j ω) (hst : c0.st.S ⊆ Sst)
    (q : Fin m → V) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hqD : ∀ j, q j ∈ c0.D)
    {c : ℝ} (hc : 0 ≤ c) (R₀ W : ℕ) (T : Finset V) (H : ℕ) :
    sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
        (ctxOf σ ρ c0 p j).EIc P hd H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t else 0) ≤
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
          (JnC P Sst σ ρ c0 c R₀ W T p) := by
  classical
  unfold sumS contSum
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Hist.mu_nonneg _ _ _ _)
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
  by_cases hχ : ρ.p j χ = 0
  · simp [hχ]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
  set c' := ctxOf σ ρ c0 p j
  set g : ℕ → ℝ := fun t => ∑ s ∈ range H, ∑ γ : Word d s,
    Hist.mu P (cstF P Sst σ c0.D j χ t) s γ * JnC P Sst σ ρ c0 c R₀ W T p j χ t s γ
  have hg : ∀ t, 0 ≤ g t := fun t => sum_nonneg fun s _ => sum_nonneg fun γ _ =>
    mul_nonneg (Hist.mu_nonneg _ _ _ _) (JnC_nonneg P Sst σ ρ c0 hρ hc R₀ W T p j χ t s γ)
  set f : ℕ → ℝ := fun t => if c'.oC P χ t then
    c'.EIc P hd H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t else 0
  have hzero : ∀ t ∈ range (ℓ j), t ∉ Tt P Sst σ ρ c0.D j χ → f t = 0 := by
    intro t _ ht
    simp only [f]
    rw [if_neg]
    intro ho
    exact ht (mem_Tt_of_oC P Sst σ ρ c0 hst q hq hqD p j χ hχ t ho).1
  rw [← sum_subset (Tt_subset P Sst σ ρ c0.D j χ) hzero]
  refine sum_le_sum fun t ht => ?_
  simp only [f]
  split_ifs with ho
  · obtain ⟨-, β, hβ, -⟩ := mem_Tt_of_oC P Sst σ ρ c0 hst q hq hqD p j χ hχ t ho
    unfold Ctx.EIc
    refine E_le_nodes P hd (cstF P Sst σ c0.D j χ t) (fun γ => c'.cSig P χ t γ)
      (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) (JnC P Sst σ ρ c0 c R₀ W T p j χ t)
      (fun γ => by unfold Ctx.cSig; exact hitTime_le _ _)
      (fun s γ' => JnC_nonneg P Sst σ ρ c0 hρ hc R₀ W T p j χ t s γ') ?_ ?_
    · intro γ s hs
      have hsH : s ≤ H := by
        have : c'.cSig P χ t γ ≤ H := by unfold Ctx.cSig; exact hitTime_le _ _
        omega
      simp only [Icont]
      rw [dif_pos hsH, JnC_eq_Jn P Sst σ ρ c0 R₀ W T p j χ t s _
        (cutOK_of_lt_cSig P σ ρ c0 p j χ t γ hs hsH)]
    · intro γ s hs
      exact live_of_lt_cSig P Sst σ ρ c0 hst p j χ t hβ γ hs _
  · exact hg t

/-- **The third term of (eq:remaining), wired with in-range joins only.** Same conclusion as
lane L17's `third_wired`; the joins `hJ`, `hJz` are required for the cut-off functionals. -/
theorem third_wiredC (hd2 : 2 ≤ d) (hinj : PortInj P) (hρ : ∀ j ω, 0 < c0.ρw j ω)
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
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zNc P Sst σ ρ c0 p j χ t s γ ≤
        M * (green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) + ε₀) * nu)
    (hJz : ∀ z ∈ T, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJc P Sst σ ρ c0 p j χ t s γ z ≤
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
  have h1 := third_nodesC P Sst σ ρ c0 (by omega) hρ hst q hq hqD hc R₀ W T H
  refine h1.trans ?_
  have h2 := third_term_le (N := H) P hd2 (degree_le_of_portNumbering P) hinj
    (fun j χ => ρ.nonneg j χ) (fun p _ => Hist.mu_nonneg P c0.st p.1 p.2)
    (qfF P Sst σ c0.D) (hroot_Tt P Sst σ ρ c0.D) c0.st.x hM hε hnu hS hc hpivS hpivA
    (Aχ P σ) (fun j χ z => Aχ_nonneg P σ j χ z) sb hsb R₀ c0.D T nuJ hnuJ hW hL hc₀
    (i0N P σ ρ c0) (zNc P Sst σ ρ c0) (retN P Sst σ ρ c0 W) (zJc P Sst σ ρ c0) hJ hJz hJW
  refine le_trans (le_of_eq ?_) (h2.trans ?_)
  · rfl
  · unfold thirdRHS
    exact add_le_add (i0_le P Sst σ ρ c0 H) le_rfl

end CriticalCounting.Walks.Prop31.Final
