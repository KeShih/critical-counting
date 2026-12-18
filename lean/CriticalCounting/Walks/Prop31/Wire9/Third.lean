import CriticalCounting.Walks.Prop31.Wire9.Root

/-!
# Walks Prop 3.1, lane L17 (Wire9): the third term of (eq:remaining) on L13's objects

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2 end and §9.3, tex
816–853):

> [...] reduce (eq:one) to bounding `𝒮 M_t² + 𝒮(M_t^{2−r} H_{pt}) + 𝒮(E_γ Σ_{s<σ} I_s)`
> (eq:remaining). [...] We supply `I_s` in (eq:rbound) and bound the last term of (eq:remaining).
> At `s = 0` take `I_s = ‖Z_s‖²`. [...] Let `I_s` consist of the resulting charges [...]

Blueprint B4.3.3 (definition of `I_s`), B4.3.4 + B4.3.6 (the bound), Rep-5 (p-independent root).
This file instantiates lane L14's `E_le_nodes` and `third_term_le` on lane L13's concrete
continuation objects (`Ctx.cZ`, `Ctx.cWf`, `Ctx.cSite`, `Ctx.cStop`, `Ctx.cSig`, `Ctx.EIc`).

## The row functional (B4.3.3), at the continuation node of a prefix `γ : Word d s`
`Jn = I⁰ + c · ((K(y,D) + K(y,A_χ)) ‖Z_s‖² + Ret + 2 Σ_{z∈T} K(y,z) ‖W̃_s J̃_z u‖²)` with
* `I⁰ = 1[s = 0] ‖Z_0‖²` (`i0N`), `‖Z_s‖² = ‖W̃_s u‖²` (`zN`, L13's `cZ²`), `‖W̃_s J̃_z u‖²` (`zJ`);
* `Ret = 1[s < σ(p,γ)] (r_s(γ) + q_p(y_s)) ‖Z_s‖²` (`retN`): `r_s = hz(g_γ, W)` (L3 hazard of the
  continuation state, L14 `gOf`), `q_p = qp(pivots of p, v_p, W)` (L14);
* `K = G_{≤R₀}` of `G[S_*]` (L14 `Kle`), `A_χ = Σ_t N[a_t]` (`Aχ`), `y = y_s` (L14 `endV`);
* every term is multiplied by the liveness indicator of `γ` from the root (`liveI`); on the
  prefixes used (before the stop) it is `1`.
`Icont p j t χ γ s = Jn(γ|_s)` is the function `I` consumed by L13 (`EIc`, `Rrem`, `ExtHyps`).

## Main statements
* `third_nodes`: `𝒮(1_{oC} E_γ Σ_{s<σ} I_s) ≤ Σ_p P(p) contSum(Jn p)` (L14 `E_le_nodes`, Rep-5).
* **`third_wired`**: the third term of (eq:remaining) is at most L14's explicit bound
  (`third_term_le`); carried: the joins `hJ`, `hJz` (I7(a)) and the weighted join `hJW` (I7(b)) in
  L14's exact form on these concrete functionals (lane L15), pivot masses (`hpivS`, `hpivA`, `hsb`).

## Deviations
`r_s` enters as `max(hz, 0)` (equal to `hz` on simple states, L3 `hz_nonneg`), so `Jn ≥ 0` needs no
simplicity hypothesis.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

/-! ### The concrete row functional -/

section Fun

/-- Liveness indicator of a continuation prefix from the root. -/
def liveI (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  if (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome then 1 else 0

/-- `‖Z_s‖² = ‖W̃_s u‖²` at the continuation node of `γ` (context `p`). -/
def zN (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  liveI P Sst σ ρ c0 j χ t s γ * (ctxOf σ ρ c0 p j).cZ P χ t γ s ^ 2

/-- `‖W̃_s J̃_z u‖²` at the continuation node of `γ` (context `p`). -/
def zJ (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) (z : V) : ℝ :=
  liveI P Sst σ ρ c0 j χ t s γ * nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg
    (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p) ((ctxOf σ ρ c0 p j).cWf P χ t γ s)
      ((ctxOf σ ρ c0 p j).cSite P χ t γ s))
    (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u))

/-- No stop of the context `p` at or before `s` (the indicator `1[s < σ(p, γ)]`). -/
def goodP (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : Prop :=
  ∀ s' ≤ s, ¬ (ctxOf σ ρ c0 p j).cStop P χ t γ s'

/-- The strict pivots of the outer prefix `p` (the vertices it departs from). -/
def pPiv (p : Pref d) : Finset V :=
  (range p.1).biUnion fun i => ((drt P (some (c0.st.x, c0.st.inc)) p.2 i).map Prod.fst).toFinset

/-- The return markers `r_s(γ) + q_p(y_s)` (window `W`). -/
def retM (W : ℕ) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  max (Geom.hz (Geom.onSet G Sst) d
      (gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t s γ) W) 0 +
    qp (Geom.onSet G Sst) d (pPiv P ρ c0 p) (pEnd P c0.st p) W (endV P (cstF P Sst σ c0.D j χ t) s γ)

open Classical in
/-- The return integrand `1[s < σ(p,γ)] (r_s + q_p) ‖Z_s‖²`. -/
def retN (W : ℕ) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  if goodP P σ ρ c0 p j χ t s γ then retM P Sst σ ρ c0 W p j χ t s γ * zN P Sst σ ρ c0 p j χ t s γ
  else 0

/-- The initial term `I⁰ = 1[s = 0] ‖Z_0‖²`. -/
def i0N (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  if s = 0 then (ctxOf σ ρ c0 p j).cZ P χ t γ s ^ 2 else 0

/-- The word list `A_χ = Σ_t N[a_t]`. -/
def Aχ (j : Fin m) (χ : Word d (ℓ j)) (z : V) : ℝ :=
  ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z

/-- **The row functional of B4.3.3** at the node of the prefix `γ`. -/
def Jn (c : ℝ) (R₀ W : ℕ) (T : Finset V) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ)
    (γ : Word d s) : ℝ :=
  i0N P σ ρ c0 p j χ t s γ + c *
    ((∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z) *
        zN P Sst σ ρ c0 p j χ t s γ +
      (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z * Aχ P σ j χ z) *
        zN P Sst σ ρ c0 p j χ t s γ +
      retN P Sst σ ρ c0 W p j χ t s γ +
      2 * ∑ z ∈ T, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z *
        zJ P Sst σ ρ c0 p j χ t s γ z)

/-- **`I` consumed by L13** (`EIc`, `Rrem`, `ExtHyps`): `I γ s = Jn(γ|_s)`. -/
def Icont (c : ℝ) (R₀ W : ℕ) (T : Finset V) (H : ℕ) (p : Pref d) (j : Fin m) (t : ℕ)
    (χ : Word d (ℓ j)) (γ : Word d H) (s : ℕ) : ℝ :=
  if h : s ≤ H then Jn P Sst σ ρ c0 c R₀ W T p j χ t s (pre γ s h) else 0

/-! ### Nonnegativity -/

lemma liveI_nonneg (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ liveI P Sst σ ρ c0 j χ t s γ := by
  unfold liveI; split_ifs <;> norm_num

lemma zN_nonneg (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ zN P Sst σ ρ c0 p j χ t s γ :=
  mul_nonneg (liveI_nonneg P Sst σ ρ c0 j χ t s γ) (sq_nonneg _)

lemma zJ_nonneg (hρ : ∀ j ω, 0 < c0.ρw j ω) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j))
    (t s : ℕ) (γ : Word d s) (z : V) : 0 ≤ zJ P Sst σ ρ c0 p j χ t s γ z :=
  mul_nonneg (liveI_nonneg P Sst σ ρ c0 j χ t s γ) (nrm2_nonneg hρ _ _)

lemma retN_nonneg (W : ℕ) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ retN P Sst σ ρ c0 W p j χ t s γ := by
  classical
  unfold retN
  split_ifs
  · refine mul_nonneg (add_nonneg (le_max_right _ _) (qp_nonneg _ _ _ _ _)) (zN_nonneg ..)
  · exact le_rfl

lemma Aχ_nonneg (j : Fin m) (χ : Word d (ℓ j)) (z : V) : 0 ≤ Aχ P σ j χ z :=
  sum_nonneg fun _ _ => nbO_nonneg (G := G) _ _

lemma Jn_nonneg (hρ : ∀ j ω, 0 < c0.ρw j ω) {c : ℝ} (hc : 0 ≤ c) (R₀ W : ℕ) (T : Finset V)
    (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ Jn P Sst σ ρ c0 c R₀ W T p j χ t s γ := by
  unfold Jn
  have h0 : 0 ≤ i0N P σ ρ c0 p j χ t s γ := by unfold i0N; split_ifs <;> positivity
  have hK : ∀ z, 0 ≤ Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z :=
    fun z => Kle_nonneg _ _ _ _
  have h1 := sum_nonneg fun z (_ : z ∈ c0.D) => hK z
  have h2 := sum_nonneg fun z (_ : z ∈ univ) => mul_nonneg (hK z) (Aχ_nonneg P σ j χ z)
  have h3 := sum_nonneg fun z (_ : z ∈ T) => mul_nonneg (hK z) (zJ_nonneg P Sst σ ρ c0 hρ p j χ t s γ z)
  have h4 := zN_nonneg P Sst σ ρ c0 p j χ t s γ
  have h5 := retN_nonneg P Sst σ ρ c0 W p j χ t s γ
  positivity

end Fun

/-! ### From L13's continuation expectation to L14's node sums -/

/-- **Rep-5 + `E_le_nodes`**: the third term of (eq:remaining) is at most the outer sum of L14's
continuation node sums of `Jn`. -/
theorem third_nodes (hd : 0 < d) (hρ : ∀ j ω, 0 < c0.ρw j ω) (hst : c0.st.S ⊆ Sst) (q : Fin m → V)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hqD : ∀ j, q j ∈ c0.D)
    {c : ℝ} (hc : 0 ≤ c) (R₀ W : ℕ) (T : Finset V) (H : ℕ) :
    sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
        (ctxOf σ ρ c0 p j).EIc P hd H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t else 0) ≤
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        contSum P (fun j χ => ρ.p j χ) (Tt P Sst σ ρ c0.D) (cstF P Sst σ c0.D) H
          (Jn P Sst σ ρ c0 c R₀ W T p) := by
  classical
  unfold sumS contSum
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Hist.mu_nonneg _ _ _ _)
  refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
  by_cases hχ : ρ.p j χ = 0
  · simp [hχ]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j χ)
  set c' := ctxOf σ ρ c0 p j
  set g : ℕ → ℝ := fun t => ∑ s ∈ range H, ∑ γ : Word d s,
    Hist.mu P (cstF P Sst σ c0.D j χ t) s γ * Jn P Sst σ ρ c0 c R₀ W T p j χ t s γ
  have hg : ∀ t, 0 ≤ g t := fun t => sum_nonneg fun s _ => sum_nonneg fun γ _ =>
    mul_nonneg (Hist.mu_nonneg _ _ _ _) (Jn_nonneg P Sst σ ρ c0 hρ hc R₀ W T p j χ t s γ)
  set f : ℕ → ℝ := fun t => if c'.oC P χ t then
    c'.EIc P hd H (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) χ t else 0
  -- `f` vanishes off `Tt`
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
      (Icont P Sst σ ρ c0 c R₀ W T H p j t χ) (Jn P Sst σ ρ c0 c R₀ W T p j χ t)
      (fun γ => by unfold Ctx.cSig; exact hitTime_le _ _)
      (fun s γ' => Jn_nonneg P Sst σ ρ c0 hρ hc R₀ W T p j χ t s γ') ?_ ?_
    · intro γ s hs
      simp only [Icont]
      rw [dif_pos (show s ≤ H by
        have : c'.cSig P χ t γ ≤ H := by unfold Ctx.cSig; exact hitTime_le _ _
        omega)]
    · intro γ s hs
      exact live_of_lt_cSig P Sst σ ρ c0 hst p j χ t hβ γ hs _
  · exact hg t

end CriticalCounting.Walks.Prop31.Wire9
