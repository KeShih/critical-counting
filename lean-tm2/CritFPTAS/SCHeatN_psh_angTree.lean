import CritFPTAS.SCHeatDefs
import CritFPTAS.snangFinal

/-!
# SC-HEAT node `psh_angTree` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §3.4, §4, §6. This file
proves the frozen statement `CritFPTAS.SCHeat.psh_angTree` of `SCHeatNodes.lean` (restated verbatim
below under `CritFPTAS.SCHeat.N`), with no `may_assume` hypotheses. It does **not** import
`SCHeatNodes`.

Proof: the angle tree gives a hard-core row frame (`SCAng.IsHCRows`) with child occupancies
`tanh²(y) ≤ β = λ_c/(1+λ_c)` and no discount; along every route to `S` the row weight
`d⁻¹ · rowW` equals the absolute angular derivative `angDer y` (by `SCRP.tanh_sq_angA`), so the
claim is `SCAng.psh_hc` at `p̄ = β`.

Reused: `SCAng.psh_hc` (`snangFinal`), `SCAng.IsHCRows`, `SCAng.rowW`, `SCAng.infW`, `SCAng.angW`,
`SCAng.angF_le_A0`, `CriticalCounting.angF_nonneg`, `SCRP.tanh_sq_angA`, `SCRP.angA_eq_angF`,
`CritFPTAS.parentOcc`, `CritFPTAS.lamc_pos`; Mathlib `List.prefix_concat_iff`,
`Real.cosh_le_cosh`, `Real.cosh_arsinh`, `Real.sqrt_sq_eq_abs`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP

/-- Route products agree when the edge weights agree along the route. -/
lemma pathW_congr_route {α : Type*} : ∀ (w w' : List α → α → ℝ) (γ : List α),
    (∀ t (ht : t < γ.length), w (γ.take t) γ[t] = w' (γ.take t) γ[t]) → pathW w γ = pathW w' γ := by
  intro w w' γ
  induction γ generalizing w w' with
  | nil => intro _; simp
  | cons i γ ih =>
    intro h
    rw [pathW_cons, pathW_cons]
    have h0 : w [] i = w' [] i := h 0 (by simp)
    rw [h0, ih (shift w i) (shift w' i) (fun t ht => by
      have := h (t + 1) (by simp; omega)
      simpa [shift, List.take_succ_cons] using this)]

private lemma one_sub_tanh_sq'' (x : ℝ) : 1 - Real.tanh x ^ 2 = ((Real.cosh x)⁻¹) ^ 2 := by
  have hc := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow, Real.sinh_sq]
  field_simp
  ring

/-- Live-range angles have occupancy at most `β = λ_c/(1+λ_c)`. -/
lemma tanh_sq_le_beta {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ am_A0 d) :
    Real.tanh y ^ 2 ≤ lamc d / (1 + lamc d) := by
  have hlc := lamc_pos hd
  have hcA : Real.cosh (am_A0 d) ^ 2 = 1 + lamc d := by
    unfold am_A0
    rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), Real.sq_sqrt hlc.le]
  have hc : Real.cosh y ≤ Real.cosh (am_A0 d) := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1)
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have h2 : ((Real.cosh (am_A0 d))⁻¹) ^ 2 ≤ ((Real.cosh y)⁻¹) ^ 2 := by
    rw [inv_pow, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hcy.le hc 2)
  have h3 : Real.tanh y ^ 2 = 1 - ((Real.cosh y)⁻¹) ^ 2 := by rw [← one_sub_tanh_sq'' y]; ring
  rw [h3]
  have h4 : ((Real.cosh (am_A0 d))⁻¹) ^ 2 = 1 / (1 + lamc d) := by rw [inv_pow, hcA, one_div]
  have h5 : lamc d / (1 + lamc d) = 1 - 1 / (1 + lamc d) := by field_simp; ring
  rw [h5]
  linarith

/-- `parentOcc = parOcc` when no child is surely occupied. -/
lemma parentOcc_eq_parOcc {d : ℕ} (lam : ℝ) (p : Fin d → ℝ) (hp : ∀ i, p i < 1) :
    parentOcc lam p = parOcc lam p := by
  have hP : 0 < ∏ i, (1 - p i) := prod_pos fun i _ => by linarith [hp i]
  unfold parentOcc parOcc
  rw [prod_inv_distrib]
  field_simp

/-- **PSH on angle trees** (node `psh_angTree`; verbatim restatement of the frozen statement). -/
theorem psh_angTree {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))), PrefixFree S →
        (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
          ∑ σ ∈ S, pathW (angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
  have hlc := lamc_pos hd
  set β : ℝ := lamc d / (1 + lamc d) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
  obtain ⟨s, hs, hpsh⟩ := psh_hc hd hβ0 hβ1
  refine ⟨2 + 2 * s, by linarith, fun b hb hbρ R act y S hS hSR hact hy hleaf hSv => ?_⟩
  set lam' : List (Fin d) → ℝ := fun γ => max 0 (min (act γ) (lamc d)) with hlam'
  set occ' : List (Fin d) → ℝ := fun γ => min (Real.tanh (y γ) ^ 2) β with hocc'
  have hrows : IsHCRows d β lam' (fun _ => 0) occ' :=
    { lam_nonneg := fun _ => le_max_left _ _
      lam_le := fun _ => max_le hlc.le (min_le_right _ _)
      t_nonneg := fun _ => le_rfl
      child_nonneg := fun _ _ => le_min (sq_nonneg _) hβ0
      child_le := fun _ _ => min_le_right _ _ }
  refine le_trans (le_of_eq (sum_congr rfl fun σ hσ => ?_))
    (hpsh b hb hbρ lam' (fun _ => 0) occ' hrows S hS)
  refine pathW_congr_route _ _ σ fun t ht => ?_
  have hvlen : (σ.take t).length = t := by rw [List.length_take]; omega
  have hvR : (σ.take t).length < R := by have := hSR σ hσ; omega
  have hvpre : σ.take t <+: σ := List.take_prefix t σ
  have hvu : ∀ σ' ∈ S, ¬ σ' <+: σ.take t := fun σ' hσ' hp => by
    have h1 : σ' = σ := hS σ' hσ' σ hσ (hp.trans hvpre)
    have := hp.length_le
    rw [h1] at this
    omega
  -- the children of a route vertex are in the live range
  have hchild : ∀ j : Fin d, 0 ≤ y (σ.take t ++ [j]) ∧ y (σ.take t ++ [j]) ≤ am_A0 d := fun j => by
    by_cases hst : ∃ σ' ∈ S, σ' <+: σ.take t ++ [j]
    · obtain ⟨σ', hσ', hp⟩ := hst
      rcases List.prefix_concat_iff.1 hp with h | h
      · rw [← h]; exact hSv σ' hσ'
      · exact absurd h (hvu σ' hσ')
    · have hu : ∀ σ' ∈ S, ¬ σ' <+: σ.take t ++ [j] := fun σ' h1 h2 => hst ⟨σ', h1, h2⟩
      have hlen : (σ.take t ++ [j]).length ≤ R := by simp; omega
      rcases lt_or_eq_of_le hlen with hlt | heq
      · obtain ⟨ha0, ha1⟩ := hact _ hlt hu
        rw [hy _ hlt hu, angA_eq_angF]
        exact ⟨CriticalCounting.angF_nonneg _ _, angF_le_A0 ha0 ha1 _⟩
      · exact hleaf _ heq hu
  have hocc : ∀ j : Fin d, occ' (σ.take t ++ [j]) = Real.tanh (y (σ.take t ++ [j])) ^ 2 :=
    fun j => min_eq_left (tanh_sq_le_beta hd (hchild j).1 (hchild j).2)
  obtain ⟨ha0, ha1⟩ := hact (σ.take t) hvR hvu
  have hlamv : lam' (σ.take t) = act (σ.take t) := by
    simp only [hlam']; rw [min_eq_left ha1, max_eq_right ha0]
  have hpo : parentOcc (act (σ.take t)) (fun j => Real.tanh (y (σ.take t ++ [j])) ^ 2) =
      Real.tanh (y (σ.take t)) ^ 2 := by
    rw [parentOcc_eq_parOcc _ _ (fun j => lt_of_le_of_lt
      (tanh_sq_le_beta hd (hchild j).1 (hchild j).2) hβ1), hy (σ.take t) hvR hvu,
      tanh_sq_angA ha0]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  show angDer y (σ.take t) σ[t] = (d : ℝ)⁻¹ * rowW d lam' (fun _ => 0) occ' (σ.take t) σ[t]
  unfold rowW infW angW angDer
  simp only [mul_zero, Real.exp_zero, one_mul, neg_zero, mul_one]
  rw [hlamv, show (fun j => occ' (σ.take t ++ [j])) =
      fun j => Real.tanh (y (σ.take t ++ [j])) ^ 2 from funext hocc, hocc σ[t], hpo, ← mul_pow,
    Real.sqrt_sq_eq_abs]
  field_simp

end CritFPTAS.SCHeat.N
