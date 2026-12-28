import CritFPTAS.SCObsDefsPlan
import CritFPTAS.snangFinal
import CritFPTAS.WalksCycleB
import Mathlib.Analysis.MeanInequalities

/-!
# SC-OBS (obligation `scobs`): node `o4_core` (node file)

Frozen statement: `CritFPTAS.SCObs.o4_core : O4CoreStmt` (`lean/CritFPTAS/SCObsSubNodes.lean:84`;
proposition `O4CoreStmt`, `lean/CritFPTAS/SCObsDefsPlan.lean:296`); report
`formalization/reports/SCOBS-design.md` §11.3 (node table, hint) and §12.o4_core.
May assume: `o4_khas`, `o4_inj`, entering as the explicit hypotheses `H_o4_khas : O4KhasStmt`,
`H_o4_inj : O4InjStmt` (propositions of the sorry-free `SCObsDefsPlan.lean`).

**Source** (observations.md §2): "Cap the parent activity at `λ_ce^{-t1_D}` in each factor, always
using the same child inputs even in computing the capped parent. By (C5), for some `a>2` the
`a`-powers of the capped factors, divided by `d`, form a substochastic transition from every
noninitial row. In particular the total outgoing mass there is at most `e^{-c min(t,1)}` when the
parent is in `D` … The product of the actual factors is at most the capped product times
`exp((h_0/2)Σ_γ w)` … The maximum of the capped products has a bounded moment of any order less
than `a` … Hölder gives a bounded moment of the maximum actual product at some order `a'>2` for
small enough `h_0`."

**Proof.**
* *Frame.* On the ordered-deletion tree from `(T, u)` at the tilted activities
  `b = actObs lam D t h` take the row frame `SCAng.IsHCRows d p̄ lamF tF occ` with
  `occ = opOcc`, `lamF γ = lam(v_γ)`, `tF γ = t·1_D(v_γ)` (`0` at a missing slot) and
  `p̄ = Λ/(1+Λ)`, `Λ = λ_c e^{K₀}`, `K₀ = max C₀ 0 + 1`: `w_v ≤ G(v,v) w_v ≤ C₀` (`G(v,v) ≥ 1`),
  so `b_v ≤ λ_c e^{h₀ w_v} ≤ Λ` for `h₀ ≤ 1`, and every occupancy is `≤ Λ/(1+Λ)`
  (`SCGen.vacf_bounds`).
* *Actual vs capped* (observations.md:76). At a live node `opOcc γ = parentOcc(b_v, children)`
  (`SCGen.opZ_recur`), and `parentOcc(x e^{h}) ≤ e^{|h|} parentOcc(x)`; hence
  `opW γ i ≤ exp((h₀/2) w(v_γ) − scH·tF γ) · rowW γ i`, and along a word
  `pathW opW σ ≤ exp((h₀/2) Σ_{m<|σ|} w(v_{σ↾m}) − scH·t·#D-parents) · pathW rowW σ`.
* *Young* (in place of Hölder; same exponents): `X^a e^{aY} ≤ X^{ar} + e^{r'aY}` with
  `a = 2 + s/2`, `r = (2+s)/a`, `r' = (2+s)/(s/2)` (`1/r + 1/r' = 1`), `ar = 2+s < 2+2s`.
* *(1)* `SCAng.angPower_hc_max` at order `2+s < 2+2s` bounds the capped maximal moment;
  `o4_khas` (hypothesis from `o4_inj` with `F = w ∘ last` at every node, `opState` of a
  concatenation) bounds `E exp(r'a(h₀/2) Σ w) ≤ 2e` once `e r' a h₀ K₀ ≤ 1`.
* *(2)* `c = a·scH d`: the factor `e^{c t #D-parents}` is exactly cancelled by the capped
  inflation; `SCAng.angPower_hc_stopped` bounds the stopped capped moment by `1`; a prefix-free sum
  of a prefix-monotone function is at most its full-walk mean (`o4_core_pf_le`), so the same
  Khas'minskii bound applies.
* Constants (from `d, C₀` only): `h₀ = 1/(1 + e r' a K₀) ≤ 1`, `Cm = max(maxMomentC 1 (2+2s)
  (2+s), 1) + 2e`.

Main theorem `CritFPTAS.SCObs.N.o4_core` (§11.2 convention); `N.o4_core_proof` is the same
theorem under the name requested by the prover task. Both have the type
`O4KhasStmt → O4InjStmt → O4CoreStmt`.

Reuse (exact names): `SCAng.angPower_hc_max`, `SCAng.angPower_hc_stopped` (root `snangFinal`),
`SCAng.IsHCRows`, `SCAng.rowW`, `SCAng.rowW_nonneg` (`SCAngHC`), `SCAng.infW`, `SCAng.angW`,
`SCAng.scH`, `SCAng.scH_pos`, `SCAng.parentOcc_nonneg`, `SCAng.prod_inv_ge_one` (`SCAngC5T`),
`SCAng.pathW`, `SCAng.maxW`, `SCAng.pathW_append_single`, `SCAng.pathW_nonneg`,
`SCAng.pathW_le_maxW`, `SCAng.maxW_le`, `SCAng.maxW_nonneg`, `SCAng.maxMomentC`, `SCAng.sum_split`,
`SCAng.sub`, `SCAng.sub_prefixFree`, `SCAng.sub_length`, `SCAng.eq_singleton_nil`,
`SCAng.sum_ofFn_succ` (`SCAngTree`), `parentOcc` (`PoweredContraction`), `SCGen.opZ_recur`,
`SCGen.opState_len_le`, `SCGen.vacf_bounds`, `SCGen.one_le_Zf` (sngen `SCGenOrdPath`),
`Walks.greenFn_eq_pl`, `Walks.sum_pfrom'`, `Walks.mem_pl`, `Walks.wd_nonneg`,
`Walks.greenFn_nonneg`; Mathlib `Real.young_inequality_of_nonneg`, `Real.holderConjugate_iff`,
`Real.rpow_mul`, `Real.mul_rpow`, `Real.exp_mul`, `Real.exp_half`, `Real.sqrt_mul`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

/-! ### Generic word lemmas -/

section generic

variable {α : Type*}

/-- Prefix sums along a word, one letter appended. -/
theorem o4_core_acc_append (g : List α → ℝ) (σ : List α) (j : α) :
    ∑ m ∈ range (σ ++ [j]).length, g ((σ ++ [j]).take m) =
      ∑ m ∈ range σ.length, g (σ.take m) + g σ := by
  rw [List.length_append, List.length_singleton, sum_range_succ, List.take_left]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  rw [List.take_append_of_le_length (by simp at hm; omega)]

/-- Prefix sums of a nonnegative function are monotone along prefixes. -/
theorem o4_core_acc_mono {g : List α → ℝ} (hg : ∀ γ, 0 ≤ g γ) {σ τ : List α} (h : σ <+: τ) :
    ∑ m ∈ range σ.length, g (σ.take m) ≤ ∑ m ∈ range τ.length, g (τ.take m) := by
  obtain ⟨δ, rfl⟩ := h
  calc ∑ m ∈ range σ.length, g (σ.take m)
      = ∑ m ∈ range σ.length, g ((σ ++ δ).take m) := by
        refine sum_congr rfl fun m hm => ?_
        rw [List.take_append_of_le_length (by simp at hm; omega)]
    _ ≤ ∑ m ∈ range (σ ++ δ).length, g ((σ ++ δ).take m) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by simp)) fun _ _ _ => hg _

/-- Edgewise domination `ν ≤ e^{ψ} μ` gives `pathW ν σ ≤ exp(Σ_{m<|σ|} ψ(σ↾m)) pathW μ σ`. -/
theorem o4_core_pathW_le {ν μ : List α → α → ℝ} {ψ : List α → ℝ} (hν : ∀ γ i, 0 ≤ ν γ i)
    (h : ∀ γ i, ν γ i ≤ Real.exp (ψ γ) * μ γ i) (σ : List α) :
    SCAng.pathW ν σ ≤ Real.exp (∑ m ∈ range σ.length, ψ (σ.take m)) * SCAng.pathW μ σ := by
  induction σ using List.reverseRecOn with
  | nil => simp
  | append_singleton σ j ih =>
    rw [SCAng.pathW_append_single, SCAng.pathW_append_single, o4_core_acc_append, Real.exp_add]
    have h0 : 0 ≤ SCAng.pathW ν σ := SCAng.pathW_nonneg hν σ
    calc SCAng.pathW ν σ * ν σ j
        ≤ (Real.exp (∑ m ∈ range σ.length, ψ (σ.take m)) * SCAng.pathW μ σ) *
            (Real.exp (ψ σ) * μ σ j) :=
          mul_le_mul ih (h σ j) (hν σ j) (le_trans h0 ih)
      _ = _ := by ring

/-- The running maximum under edgewise domination `ν ≤ e^{ψ} μ`, `ψ ≥ 0`. -/
theorem o4_core_maxW_le {ν μ : List α → α → ℝ} {ψ : List α → ℝ} (hν : ∀ γ i, 0 ≤ ν γ i)
    (hμ : ∀ γ i, 0 ≤ μ γ i) (hψ : ∀ γ, 0 ≤ ψ γ)
    (h : ∀ γ i, ν γ i ≤ Real.exp (ψ γ) * μ γ i) (γ : List α) :
    SCAng.maxW ν γ ≤ Real.exp (∑ m ∈ range γ.length, ψ (γ.take m)) * SCAng.maxW μ γ := by
  refine SCAng.maxW_le hν fun τ hτ => ?_
  calc SCAng.pathW ν τ ≤ Real.exp (∑ m ∈ range τ.length, ψ (τ.take m)) * SCAng.pathW μ τ :=
        o4_core_pathW_le hν h τ
    _ ≤ Real.exp (∑ m ∈ range γ.length, ψ (γ.take m)) * SCAng.maxW μ γ :=
        mul_le_mul (Real.exp_le_exp.2 (o4_core_acc_mono hψ hτ)) (SCAng.pathW_le_maxW hμ hτ)
          (SCAng.pathW_nonneg hμ τ) (Real.exp_pos _).le

end generic

/-- **Stopped sums are at most full-walk means.** For a nonnegative function `Φ` that is monotone
along prefixes and a finite prefix-free set `S` of words of length `≤ L`,
`Σ_{σ∈S} d^{-|σ|} Φ(σ) ≤ Σ_{|f|=L} d^{-L} Φ(f)`. -/
theorem o4_core_pf_le {d : ℕ} (hd : 1 ≤ d) : ∀ (L : ℕ) (Φ : List (Fin d) → ℝ), (∀ σ, 0 ≤ Φ σ) →
    (∀ σ τ, σ <+: τ → Φ σ ≤ Φ τ) → ∀ S : Finset (List (Fin d)), SCAng.PrefixFree S →
    (∀ σ ∈ S, σ.length ≤ L) →
    ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * Φ σ ≤
      ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * Φ (List.ofFn f) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hmass : ∀ L : ℕ, ∑ _f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L = 1 := by
    intro L
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hdpos.ne')]
  have hnil : ∀ (L : ℕ) (Φ : List (Fin d) → ℝ), (∀ σ τ, σ <+: τ → Φ σ ≤ Φ τ) →
      Φ [] ≤ ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * Φ (List.ofFn f) := by
    intro L Φ hm
    calc Φ [] = ∑ _f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * Φ [] := by
          rw [← sum_mul, hmass, one_mul]
      _ ≤ _ := sum_le_sum fun f _ =>
          mul_le_mul_of_nonneg_left (hm _ _ List.nil_prefix) (by positivity)
  intro L
  induction L with
  | zero =>
    intro Φ hΦ0 hm S hS hlen
    by_cases h0 : ([] : List (Fin d)) ∈ S
    · rw [SCAng.eq_singleton_nil hS h0, sum_singleton]
      simp
    · have : S = ∅ := eq_empty_of_forall_notMem fun σ hσ => h0 (by
        have h' : σ = [] := List.eq_nil_of_length_eq_zero (by have := hlen σ hσ; omega)
        rw [h'] at hσ; exact hσ)
      rw [this, sum_empty]
      exact sum_nonneg fun f _ => mul_nonneg (by positivity) (hΦ0 _)
  | succ L ih =>
    intro Φ hΦ0 hm S hS hlen
    by_cases h0 : ([] : List (Fin d)) ∈ S
    · rw [SCAng.eq_singleton_nil hS h0, sum_singleton]
      simpa using hnil (L + 1) Φ hm
    rw [SCAng.sum_split h0, SCAng.sum_ofFn_succ L (fun l => ((d : ℝ)⁻¹) ^ (L + 1) * Φ l)]
    refine sum_le_sum fun i _ => ?_
    have := ih (fun τ => Φ (i :: τ)) (fun τ => hΦ0 _)
      (fun σ τ h => hm _ _ (List.cons_prefix_cons.2 ⟨rfl, h⟩)) (SCAng.sub S i)
      (SCAng.sub_prefixFree hS i) (SCAng.sub_length hlen i)
    calc ∑ τ ∈ SCAng.sub S i, ((d : ℝ)⁻¹) ^ (i :: τ).length * Φ (i :: τ)
        = (d : ℝ)⁻¹ * ∑ τ ∈ SCAng.sub S i, ((d : ℝ)⁻¹) ^ τ.length * Φ (i :: τ) := by
          rw [mul_sum]; refine sum_congr rfl fun τ _ => ?_
          rw [List.length_cons, pow_succ]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ g : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L * Φ (i :: List.ofFn g) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ∑ g : Fin L → Fin d, ((d : ℝ)⁻¹) ^ (L + 1) * Φ (i :: List.ofFn g) := by
          rw [mul_sum]; refine sum_congr rfl fun g _ => ?_
          rw [pow_succ]; ring

/-! ### Scalar inequalities -/

/-- Young's inequality in the form used twice: `X^a e^{aY} ≤ X^{ar} + e^{r'aY}`. -/
theorem o4_core_young {X Y a r r' : ℝ} (hX : 0 ≤ X) (hrr' : r.HolderConjugate r') :
    X ^ a * Real.exp (a * Y) ≤ X ^ (a * r) + Real.exp (r' * (a * Y)) := by
  have hXa : 0 ≤ X ^ a := Real.rpow_nonneg hX a
  have hy := Real.young_inequality_of_nonneg hXa (Real.exp_pos (a * Y)).le hrr'
  rw [← Real.rpow_mul hX, ← Real.exp_mul, mul_comm (a * Y) r'] at hy
  have e1 : X ^ (a * r) / r ≤ X ^ (a * r) := div_le_self (Real.rpow_nonneg hX _) hrr'.lt.le
  have e2 : Real.exp (r' * (a * Y)) / r' ≤ Real.exp (r' * (a * Y)) :=
    div_le_self (Real.exp_pos _).le hrr'.symm.lt.le
  linarith

/-- `Y ≤ e^{e} X` gives `Y^a ≤ X^{ar} + e^{r'ae}`. -/
theorem o4_core_split {X Y a r r' e : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (hrr' : r.HolderConjugate r') (hle : Y ≤ Real.exp e * X) :
    Y ^ a ≤ X ^ (a * r) + Real.exp (r' * (a * e)) := by
  calc Y ^ a ≤ (Real.exp e * X) ^ a := Real.rpow_le_rpow hY hle ha
    _ = X ^ a * Real.exp (a * e) := by
        rw [Real.mul_rpow (Real.exp_pos _).le hX, ← Real.exp_mul, mul_comm e a, mul_comm]
    _ ≤ _ := o4_core_young hX hrr'

/-- The maximal term: under `ν ≤ e^{κg} μ`, `maxW ν^a ≤ maxW μ^p + exp(sK Σ g)`. -/
theorem o4_core_max_term {α : Type*} {ν μ : List α → α → ℝ} {g : List α → ℝ}
    {κ a r r' p sK : ℝ} (hν0 : ∀ γ i, 0 ≤ ν γ i) (hμ0 : ∀ γ i, 0 ≤ μ γ i)
    (hg0 : ∀ γ, 0 ≤ g γ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hrr' : r.HolderConjugate r')
    (hp : a * r = p) (hsK : r' * (a * κ) = sK)
    (hedge : ∀ γ i, ν γ i ≤ Real.exp (κ * g γ) * μ γ i) (γ : List α) :
    SCAng.maxW ν γ ^ a ≤
      SCAng.maxW μ γ ^ p + Real.exp (sK * ∑ m ∈ range γ.length, g (γ.take m)) := by
  have h1 := o4_core_maxW_le hν0 hμ0 (fun γ => mul_nonneg hκ (hg0 γ)) hedge γ
  simp only [← mul_sum] at h1
  have h2 := o4_core_split (SCAng.maxW_nonneg μ γ) (SCAng.maxW_nonneg ν γ) ha hrr' h1
  rw [hp] at h2
  calc _ ≤ _ := h2
    _ = _ := by rw [← hsK]; ring_nf

/-- The stopped term: under `ν ≤ e^{κg − ζτ} μ`, with `Σ_{m<|σ|} τ(σ↾m) = t n`,
`pathW ν σ^a e^{aζtn} ≤ pathW μ σ^p + exp(sK Σ g)`. -/
theorem o4_core_path_term {α : Type*} {ν μ : List α → α → ℝ} {g τF : List α → ℝ}
    {κ ζ a r r' p sK t n : ℝ} (hν0 : ∀ γ i, 0 ≤ ν γ i) (hμ0 : ∀ γ i, 0 ≤ μ γ i) (ha : 0 ≤ a)
    (hrr' : r.HolderConjugate r') (hp : a * r = p) (hsK : r' * (a * κ) = sK)
    (hedge : ∀ γ i, ν γ i ≤ Real.exp (κ * g γ - ζ * τF γ) * μ γ i) (σ : List α)
    (hsum : ∑ m ∈ range σ.length, τF (σ.take m) = t * n) :
    SCAng.pathW ν σ ^ a * Real.exp (a * ζ * t * n) ≤
      SCAng.pathW μ σ ^ p + Real.exp (sK * ∑ m ∈ range σ.length, g (σ.take m)) := by
  have h1 := o4_core_pathW_le hν0 hedge σ
  simp only [sum_sub_distrib, ← mul_sum, hsum] at h1
  have hP0 := SCAng.pathW_nonneg hν0 σ
  have hle : SCAng.pathW ν σ * Real.exp (ζ * (t * n)) ≤
      Real.exp (κ * ∑ m ∈ range σ.length, g (σ.take m)) * SCAng.pathW μ σ := by
    calc SCAng.pathW ν σ * Real.exp (ζ * (t * n))
        ≤ Real.exp (κ * ∑ m ∈ range σ.length, g (σ.take m) - ζ * (t * n)) * SCAng.pathW μ σ *
            Real.exp (ζ * (t * n)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := by rw [mul_right_comm, ← Real.exp_add, sub_add_cancel]
  have h2 := o4_core_split (SCAng.pathW_nonneg hμ0 σ) (mul_nonneg hP0 (Real.exp_pos _).le) ha
    hrr' hle
  rw [Real.mul_rpow hP0 (Real.exp_pos _).le, ← Real.exp_mul, hp] at h2
  calc SCAng.pathW ν σ ^ a * Real.exp (a * ζ * t * n)
      = SCAng.pathW ν σ ^ a * Real.exp (ζ * (t * n) * a) := by ring_nf
    _ ≤ _ := h2
    _ = _ := by rw [← hsK]; ring_nf

/-- Raising the activity by `e^{h}` raises the parent occupancy by at most `e^{|h|}`. -/
theorem o4_core_parentOcc_exp_le {d : ℕ} {x hv : ℝ} (hx : 0 ≤ x) {p : Fin d → ℝ}
    (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k < 1) :
    parentOcc (x * Real.exp hv) p ≤ Real.exp |hv| * parentOcc x p := by
  have hU1 : 1 ≤ ∏ k, (1 - p k)⁻¹ := SCAng.prod_inv_ge_one h0 h1
  set U := ∏ k, (1 - p k)⁻¹ with hU
  have he : Real.exp hv ≤ Real.exp |hv| := Real.exp_le_exp.2 (le_abs_self hv)
  have he1 : 1 ≤ Real.exp |hv| := Real.one_le_exp (abs_nonneg hv)
  have hep : 0 < Real.exp hv := Real.exp_pos hv
  unfold parentOcc
  rw [← hU, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have k1 : Real.exp hv * (x * U) ≤ Real.exp |hv| * (x * U) :=
    mul_le_mul_of_nonneg_right he (mul_nonneg hx (by linarith))
  have k2 : 1 * (x * x * Real.exp hv) ≤ Real.exp |hv| * (x * x * Real.exp hv) :=
    mul_le_mul_of_nonneg_right he1 (mul_nonneg (mul_nonneg hx hx) hep.le)
  nlinarith

/-- **Actual vs capped, one row** (observations.md:76): the actual angular factor at parent
activity `λ e^{h − τ}` is at most `e^{B/2 − scH·τ}` times the inflated capped factor
`infW d λ τ`, when `|h| ≤ B`. -/
theorem o4_core_row_le {d : ℕ} {lam τ hv B : ℝ} (hl : 0 ≤ lam) (hB : |hv| ≤ B)
    {p : Fin d → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k < 1) (i : Fin d) :
    (d : ℝ) * Real.sqrt (parentOcc (lam * Real.exp (hv - τ)) p * p i) ≤
      Real.exp (B / 2 - SCAng.scH d * τ) * SCAng.infW d lam τ p i := by
  have hx : 0 ≤ lam * Real.exp (-τ) := mul_nonneg hl (Real.exp_pos _).le
  have e1 : lam * Real.exp (hv - τ) = (lam * Real.exp (-τ)) * Real.exp hv := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hP0 : 0 ≤ parentOcc (lam * Real.exp (-τ)) p := SCAng.parentOcc_nonneg hx h1
  have hpo' : parentOcc (lam * Real.exp (hv - τ)) p ≤
      Real.exp B * parentOcc (lam * Real.exp (-τ)) p := by
    rw [e1]
    exact (o4_core_parentOcc_exp_le hx h0 h1).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hB) hP0)
  unfold SCAng.infW SCAng.angW
  have hsq : Real.sqrt (parentOcc (lam * Real.exp (hv - τ)) p * p i) ≤
      Real.exp (B / 2) * Real.sqrt (parentOcc (lam * Real.exp (-τ)) p * p i) := by
    rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpo' (h0 i))
  have hexp : Real.exp (B / 2 - SCAng.scH d * τ) * Real.exp (SCAng.scH d * τ) =
      Real.exp (B / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (d : ℝ) * Real.sqrt (parentOcc (lam * Real.exp (hv - τ)) p * p i)
      ≤ (d : ℝ) * (Real.exp (B / 2) * Real.sqrt (parentOcc (lam * Real.exp (-τ)) p * p i)) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg d)
    _ = Real.exp (B / 2 - SCAng.scH d * τ) * (Real.exp (SCAng.scH d * τ) *
          ((d : ℝ) * Real.sqrt (parentOcc (lam * Real.exp (-τ)) p * p i))) := by
        rw [← hexp]; ring

/-! ### The ordered-deletion tree -/

section tree

variable {V : Type*} [DecidableEq V]

/-- `opState` of a concatenation. -/
theorem o4_core_opState_append (ord : Finset V → V → List V) {d : ℕ} (γ δ : List (Fin d)) :
    ∀ p : Finset V × V, SCGen.opState ord p (γ ++ δ) =
      (SCGen.opState ord p γ).bind (fun q => SCGen.opState ord q δ) := by
  induction γ with
  | nil => intro p; simp [SCGen.opState]
  | cons k γ ih =>
    intro p
    simp only [List.cons_append, SCGen.opState]
    cases (SCGen.kids (p.1.erase p.2) (ord p.1 p.2))[(k : ℕ)]? with
    | none => simp
    | some p' => simp [ih p']

/-- The last vertex of the descent path is the vertex of the node. -/
theorem o4_core_opPath_last (ord : Finset V → V → List V) (T : Finset V) (u : V) {d : ℕ}
    (γ : List (Fin d)) (x : V) :
    (opPath ord T u γ).getLastD x = ((SCGen.opState ord (T, u) γ).map Prod.snd).getD u := by
  unfold opPath
  rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat,
    List.take_length]

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Vacancies of the ordered-deletion tree are positive. -/
theorem o4_core_opZ_pos {d : ℕ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    (ord : Finset V → V → List V) (T : Finset V) (u : V) (γ : List (Fin d)) :
    0 < SCGen.opZ H b ord T u γ := by
  unfold SCGen.opZ
  cases SCGen.opState ord (T, u) γ with
  | none => exact one_pos
  | some q =>
    show 0 < SCGen.vacf H b q.1 q.2
    unfold SCGen.vacf
    exact div_pos (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb _))
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := H) hb _))

/-- Occupancies of the ordered-deletion tree lie in `[0, Λ/(1+Λ)]` when `0 ≤ b ≤ Λ`. -/
theorem o4_core_opOcc_bounds {d : ℕ} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {Λ : ℝ}
    (hbΛ : ∀ v, b v ≤ Λ) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (γ : List (Fin d)) :
    0 ≤ opOcc H b ord T u γ ∧ opOcc H b ord T u γ ≤ Λ / (1 + Λ) := by
  have hΛ : 0 ≤ Λ := (hb u).trans (hbΛ u)
  have hne : (1 + Λ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + Λ).ne'
  have e : Λ / (1 + Λ) = 1 - 1 / (1 + Λ) := by
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, div_self hne]
  unfold opOcc SCGen.opZ
  cases SCGen.opState ord (T, u) γ with
  | none =>
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) ≤ 1 - 1
      norm_num
    · show (1 : ℝ) - 1 ≤ Λ / (1 + Λ)
      rw [sub_self]; exact div_nonneg hΛ (by linarith)
  | some q =>
    obtain ⟨h1, h2⟩ := SCGen.vacf_bounds (G := H) hb hbΛ q.1 q.2
    refine ⟨?_, ?_⟩
    · show 0 ≤ 1 - SCGen.vacf H b q.1 q.2
      linarith
    · show 1 - SCGen.vacf H b q.1 q.2 ≤ Λ / (1 + Λ)
      rw [e]; linarith

/-- **The hard-core recursion on the ordered-deletion tree** (`SCGen.opZ_recur`): at a live node
`opOcc γ = parentOcc(b_v, children)`. -/
theorem o4_core_opOcc_eq [Fintype V] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord)
    {T : Finset V} {u : V} (hu : u ∈ T) (hroot : (ord T u).length ≤ d) (γ : List (Fin d))
    {q : Finset V × V} (hq : SCGen.opState ord (T, u) γ = some q) :
    opOcc H b ord T u γ = parentOcc (b q.2) (fun k => opOcc H b ord T u (γ ++ [k])) := by
  have hrec := SCGen.opZ_recur b hb hord T hu γ
    (fun p hp => SCGen.opState_len_le hord hdeg T u hroot γ p hp)
  have hact : SCGen.opAct b ord T u γ = b q.2 := by unfold SCGen.opAct; rw [hq]
  rw [hact] at hrec
  have hZ : ∀ γ' : List (Fin d), 0 < SCGen.opZ H b ord T u γ' := fun γ' =>
    o4_core_opZ_pos H hb ord T u γ'
  have hP : 0 < ∏ k : Fin d, SCGen.opZ H b ord T u (γ ++ [k]) := prod_pos fun k _ => hZ _
  have hbq : 0 ≤ b q.2 := hb q.2
  have hz : SCGen.opZ H b ord T u γ =
      (1 + b q.2 * ∏ k : Fin d, SCGen.opZ H b ord T u (γ ++ [k]))⁻¹ := by
    rw [← hrec, one_div, inv_inv]
  have h1 : 0 < 1 + b q.2 * ∏ k : Fin d, SCGen.opZ H b ord T u (γ ++ [k]) := by
    have := mul_nonneg hbq hP.le; linarith
  have hP' := hP.ne'
  have h1' := h1.ne'
  have h2 : (∏ k : Fin d, SCGen.opZ H b ord T u (γ ++ [k]))⁻¹ + b q.2 ≠ 0 :=
    (by have := inv_pos.2 hP; linarith : (0 : ℝ) < _).ne'
  unfold opOcc parentOcc
  simp only [sub_sub_cancel]
  rw [prod_inv_distrib, hz]
  field_simp
  ring

open Classical in
/-- The frame discount `t·1_D(v_γ)` (`0` at a missing slot). -/
def o4_core_tF (D : Finset V) (ord : Finset V → V → List V) (T : Finset V) (u : V) (t : ℝ)
    {d : ℕ} (γ : List (Fin d)) : ℝ :=
  if ∃ p, SCGen.opState ord (T, u) γ = some p ∧ p.2 ∈ D then t else 0

/-- The accumulated discount along a word is `t` times the number of `D`-parents. -/
theorem o4_core_tF_sum (D : Finset V) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (t : ℝ) {d : ℕ} (σ : List (Fin d)) :
    ∑ m ∈ range σ.length, o4_core_tF D ord T u t (σ.take m) = t * (opDPar D ord T u σ : ℝ) := by
  unfold o4_core_tF opDPar
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem o4_core_tF_live (D : Finset V) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    (t : ℝ) {d : ℕ} {γ : List (Fin d)} {q : Finset V × V}
    (hq : SCGen.opState ord (T, u) γ = some q) :
    o4_core_tF D ord T u t γ = if q.2 ∈ D then t else 0 := by
  unfold o4_core_tF
  rw [hq]
  simp

theorem o4_core_tF_nonneg (D : Finset V) (ord : Finset V → V → List V) (T : Finset V) (u : V)
    {t : ℝ} (ht : 0 ≤ t) {d : ℕ} (γ : List (Fin d)) : 0 ≤ o4_core_tF D ord T u t γ := by
  unfold o4_core_tF; split_ifs <;> linarith

/-- **Actual vs capped on the ordered-deletion tree** (observations.md:76):
`opW γ i ≤ exp((h₀/2) w(v_γ) − scH·tF γ) · rowW γ i` for the frame
`(lamF, tF, occ) = (opVal lam, o4_core_tF, opOcc)`. -/
theorem o4_core_edge [Fintype V] {d : ℕ} (hdeg : ∀ v, H.degree v ≤ d + 1) {lam : V → ℝ}
    (hlam : ∀ v, 0 ≤ lam v) (D : Finset V) {w : V → ℝ} {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder H ord) {T : Finset V} (t : ℝ) {h : V → ℝ} {h₀ : ℝ}
    (hbox : inBox h₀ w h) {u : V} (hu : u ∈ T) (hroot : (ord T u).length ≤ d) {Λ : ℝ}
    (hbΛ : ∀ v, actObs lam D t h v ≤ Λ) (γ : List (Fin d)) (i : Fin d) :
    opW H (actObs lam D t h) ord T u γ i ≤
      Real.exp (h₀ / 2 * opVal w ord T u γ - SCAng.scH d * o4_core_tF D ord T u t γ) *
        SCAng.rowW d (opVal lam ord T u) (o4_core_tF D ord T u t)
          (opOcc H (actObs lam D t h) ord T u) γ i := by
  have hb : ∀ v, 0 ≤ actObs lam D t h v := fun v => mul_nonneg (hlam v) (Real.exp_pos _).le
  have hc0 : ∀ k : Fin d, 0 ≤ opOcc H (actObs lam D t h) ord T u (γ ++ [k]) := fun k =>
    (o4_core_opOcc_bounds H hb hbΛ ord T u _).1
  have hc1 : ∀ k : Fin d, opOcc H (actObs lam D t h) ord T u (γ ++ [k]) < 1 := fun k => by
    have := o4_core_opZ_pos H hb ord T u (γ ++ [k]); unfold opOcc; linarith
  cases hst : SCGen.opState ord (T, u) γ with
  | none =>
    have h0 : opOcc H (actObs lam D t h) ord T u γ = 0 := by
      unfold opOcc SCGen.opZ; rw [hst]; ring
    unfold opW
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (SCAng.rowW_nonneg _ _ _ _ _ _)
  | some q =>
    have hocc := o4_core_opOcc_eq H hdeg hb hord hu hroot γ hst
    have htF := o4_core_tF_live D ord T u t hst
    have hlamF : opVal lam ord T u γ = lam q.2 := by unfold opVal; rw [hst]
    have hwF : opVal w ord T u γ = w q.2 := by unfold opVal; rw [hst]
    have hbq : actObs lam D t h q.2 = lam q.2 * Real.exp (h q.2 - if q.2 ∈ D then t else 0) := rfl
    unfold opW SCAng.rowW
    rw [hocc, hwF, hlamF, htF, hbq]
    have key := o4_core_row_le (d := d) (lam := lam q.2) (τ := if q.2 ∈ D then t else 0)
      (hlam _) (hbox q.2) hc0 hc1 i
    have e : h₀ / 2 * w q.2 = h₀ * w q.2 / 2 := by ring
    rw [e]
    exact key

end tree

/-! ### Khas'minskii along the ordered-deletion tree -/

/-- `o4_khas` along the ordered-deletion tree, with the charge `g = opVal w` (`0` at missing
slots); its restart hypothesis comes from `o4_inj` with `F = w ∘ last` at every node, and the
Green bound `Σ_y G(x,y) w_y ≤ K`. -/
theorem o4_core_khas (H_o4_khas : O4KhasStmt) (H_o4_inj : O4InjStmt) {V : Type} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 1 ≤ d) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) {K : ℝ} (hK : 0 ≤ K) (hG : ∀ x, ∑ y, greenFn H d x y * w y ≤ K)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder H ord) (T : Finset V) (u : V)
    {s : ℝ} (hs : 0 ≤ s) (hsK : 2 * Real.exp 1 * s * K ≤ 1) (L : ℕ) :
    ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
        Real.exp (s * ∑ m ∈ range L, opVal w ord T u ((List.ofFn f).take m)) ≤
      2 * Real.exp 1 := by
  have hg0 : ∀ γ : List (Fin d), 0 ≤ opVal w ord T u γ := fun γ => by
    unfold opVal; split
    · exact hw _
    · exact le_rfl
  refine H_o4_khas d hd (opVal w ord T u) K s hg0 hs hsK (fun γ L' => ?_) L
  cases hst : SCGen.opState ord (T, u) γ with
  | none =>
    have hz : ∀ n (f : Fin n → Fin d), opVal w ord T u (γ ++ List.ofFn f) = 0 := by
      intro n f; unfold opVal; rw [o4_core_opState_append, hst]; rfl
    simp only [hz, mul_zero, sum_const_zero]
    exact hK
  | some q =>
    have hinj := H_o4_inj H d ord hord q.1 q.2 (fun l => w (l.getLastD q.2)) (fun l => hw _) L'
    refine le_trans (le_of_eq ?_) (hinj.trans ?_)
    · refine sum_congr rfl fun n _ => sum_congr rfl fun f _ => ?_
      have e1 : opVal w ord T u (γ ++ List.ofFn f) = opVal w ord q.1 q.2 (List.ofFn f) := by
        unfold opVal; rw [o4_core_opState_append, hst, Option.bind_some]
      rw [e1]
      unfold opVal
      cases hq : SCGen.opState ord (q.1, q.2) (List.ofFn f) with
      | none => simp
      | some p =>
        simp only [Option.isSome_some, ↓reduceIte]
        rw [o4_core_opPath_last, hq]
        rfl
    · rw [sum_pfrom' q.2 q.2 (fun y l => wd d l * w y)]
      refine le_trans (le_of_eq ?_) (hG q.2)
      refine sum_congr rfl fun y _ => ?_
      rw [greenFn_eq_pl, sum_mul]

/-! ### The node theorem -/

/-- **O4-CORE** (observations.md §2; report §11.3): from `o4_khas` and `o4_inj`. -/
theorem o4_core (H_o4_khas : O4KhasStmt) (H_o4_inj : O4InjStmt) : O4CoreStmt := by
  intro d hd C₀
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  -- the Green-bound constant and the occupancy cap (from `d, C₀` only)
  obtain ⟨K₀, hK₀⟩ : ∃ K : ℝ, K = max C₀ 0 + 1 := ⟨_, rfl⟩
  have hK₀pos : 0 < K₀ := by rw [hK₀]; have := le_max_right C₀ 0; linarith
  have hC₀K : C₀ ≤ K₀ := by rw [hK₀]; have := le_max_left C₀ 0; linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = lamc d * Real.exp K₀ := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
  have hp0 : 0 ≤ Λ / (1 + Λ) := div_nonneg hΛ0 (by linarith)
  have hp1 : Λ / (1 + Λ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  -- (C5) on the row frame with cap `p̄ = Λ/(1+Λ)`
  obtain ⟨s₁, hs₁, hstop⟩ := SCAng.angPower_hc_stopped hd hp0 hp1
  obtain ⟨s₂, hs₂, hmax⟩ := SCAng.angPower_hc_max hd hp0 hp1
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = min s₁ s₂ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; exact lt_min hs₁ hs₂
  have hss₁ : s ≤ s₁ := by rw [hs_def]; exact min_le_left _ _
  have hss₂ : s ≤ s₂ := by rw [hs_def]; exact min_le_right _ _
  -- exponents: `a = 2 + s/2`, `r = (2+s)/a`, `r' = (2+s)/(s/2)`
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 2 + s / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = (2 + s) / a := ⟨_, rfl⟩
  obtain ⟨r', hr'_def⟩ : ∃ r' : ℝ, r' = (2 + s) / (s / 2) := ⟨_, rfl⟩
  have ha2 : 2 < a := by rw [ha_def]; linarith
  have ha0 : 0 < a := by linarith
  have har : a * r = 2 + s := by rw [hr_def, mul_div_cancel₀ _ ha0.ne']
  have hr'0 : 0 < r' := by rw [hr'_def]; exact div_pos (by linarith) (by linarith)
  have hrr' : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]
    have h2s : (2 + s) ≠ 0 := (by linarith : (0 : ℝ) < 2 + s).ne'
    constructor
    · rw [hr_def, one_lt_div ha0, ha_def]; linarith
    · rw [hr_def, hr'_def, inv_div, inv_div, ← add_div, ha_def, div_eq_one_iff_eq h2s]
      ring
  -- the box size and the Khas'minskii rate
  have hX : 0 < Real.exp 1 * r' * a * K₀ :=
    mul_pos (mul_pos (mul_pos (Real.exp_pos 1) hr'0) ha0) hK₀pos
  obtain ⟨h₀, hh₀_def⟩ : ∃ h₀ : ℝ, h₀ = 1 / (1 + Real.exp 1 * r' * a * K₀) := ⟨_, rfl⟩
  have hh₀0 : 0 < h₀ := by rw [hh₀_def]; exact div_pos one_pos (by linarith)
  have hh₀1 : h₀ ≤ 1 := by rw [hh₀_def, div_le_one (by linarith)]; linarith
  obtain ⟨sK, hsK_def⟩ : ∃ sK : ℝ, sK = r' * (a * (h₀ / 2)) := ⟨_, rfl⟩
  have hsK0 : 0 ≤ sK := by
    rw [hsK_def]; exact mul_nonneg hr'0.le (mul_nonneg ha0.le (by linarith))
  have hsKK : 2 * Real.exp 1 * sK * K₀ ≤ 1 := by
    have e : 2 * Real.exp 1 * sK * K₀ = (Real.exp 1 * r' * a * K₀) * h₀ := by rw [hsK_def]; ring
    rw [e, hh₀_def, mul_one_div, div_le_one (by linarith)]; linarith
  refine ⟨h₀, a, a * SCAng.scH d, max (SCAng.maxMomentC 1 (2 + 2 * s) (2 + s)) 1 + 2 * Real.exp 1,
    hh₀0, ha2, mul_pos ha0 (SCAng.scH_pos hd),
    add_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity), ?_⟩
  intro V _ _ H _ hdeg lam hlam D w hw hG ord hord T t h ht hbox u hu hroot
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam v).1
  have hb0 : ∀ v, 0 ≤ actObs lam D t h v := fun v => mul_nonneg (hlam0 v) (Real.exp_pos _).le
  -- `w_v ≤ G(v,v) w_v ≤ C₀`
  have hwC : ∀ v, w v ≤ C₀ := fun v => by
    have h1 : 1 ≤ greenFn H d v v := by
      rw [greenFn_eq_pl]
      have hmem : [v] ∈ pl H v v :=
        mem_pl.2 ⟨rfl, rfl, List.nodup_singleton v, List.isChain_singleton v⟩
      have := single_le_sum (f := fun l => wd d l) (fun l _ => wd_nonneg d l) hmem
      simpa [wd] using this
    calc w v ≤ greenFn H d v v * w v := le_mul_of_one_le_left (hw v) h1
      _ ≤ ∑ y, greenFn H d v y * w y :=
          single_le_sum (f := fun y => greenFn H d v y * w y)
            (fun y _ => mul_nonneg (greenFn_nonneg H d v y) (hw y)) (mem_univ v)
      _ ≤ C₀ := hG v
  -- the tilted activities are capped by `Λ`
  have hbΛ : ∀ v, actObs lam D t h v ≤ Λ := fun v => by
    have h1 : h v ≤ h₀ * w v := le_trans (le_abs_self _) (hbox v)
    have h2 : h₀ * w v ≤ K₀ :=
      calc h₀ * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hh₀1 (hw v)
        _ ≤ K₀ := by linarith [hwC v]
    have h3 : 0 ≤ (if v ∈ D then t else 0) := by split_ifs <;> linarith
    unfold actObs
    rw [hΛ]
    exact mul_le_mul (hlam v).2 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
      (lamc_pos hd).le
  -- the row frame
  have hframe : SCAng.IsHCRows d (Λ / (1 + Λ)) (opVal lam ord T u) (o4_core_tF D ord T u t)
      (opOcc H (actObs lam D t h) ord T u) :=
    { lam_nonneg := fun γ => by
        unfold opVal; split
        · exact hlam0 _
        · exact le_rfl
      lam_le := fun γ => by
        unfold opVal; split
        · exact (hlam _).2
        · exact (lamc_pos hd).le
      t_nonneg := fun γ => o4_core_tF_nonneg D ord T u ht γ
      child_nonneg := fun γ i => (o4_core_opOcc_bounds H hb0 hbΛ ord T u _).1
      child_le := fun γ i => (o4_core_opOcc_bounds H hb0 hbΛ ord T u _).2 }
  have hedge := o4_core_edge H hdeg hlam0 D hord t hbox hu hroot hbΛ
  have hν0 : ∀ γ i, 0 ≤ opW H (actObs lam D t h) ord T u γ i := fun γ i => by
    unfold opW; positivity
  have hμ0 : ∀ γ i, 0 ≤ SCAng.rowW d (opVal lam ord T u) (o4_core_tF D ord T u t)
      (opOcc H (actObs lam D t h) ord T u) γ i := fun γ i => SCAng.rowW_nonneg _ _ _ _ _ _
  have hg0 : ∀ γ : List (Fin d), 0 ≤ opVal w ord T u γ := fun γ => by
    unfold opVal; split
    · exact hw _
    · exact le_rfl
  have hkhas := o4_core_khas H_o4_khas H_o4_inj H hd1 hw hK₀pos.le
    (fun x => (hG x).trans hC₀K) hord T u hsK0 hsKK
  have hsK' : r' * (a * (h₀ / 2)) = sK := hsK_def.symm
  refine ⟨fun L => ?_, fun S hS => ?_⟩
  · -- (1) the maximal moment
    have hedge1 : ∀ γ i, opW H (actObs lam D t h) ord T u γ i ≤
        Real.exp (h₀ / 2 * opVal w ord T u γ) *
          SCAng.rowW d (opVal lam ord T u) (o4_core_tF D ord T u t)
            (opOcc H (actObs lam D t h) ord T u) γ i := fun γ i =>
      (hedge γ i).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by
        have := mul_nonneg (SCAng.scH_pos hd).le (hframe.t_nonneg γ); linarith)) (hμ0 γ i))
    have hM := hmax (2 + 2 * s) (by linarith) (by linarith) (2 + s) (by linarith) (by linarith)
      (opVal lam ord T u) (o4_core_tF D ord T u t) (opOcc H (actObs lam D t h) ord T u) hframe L
    have hK := hkhas L
    calc ∑ f : Fin L → Fin d, ((d : ℝ)⁻¹) ^ L *
          SCAng.maxW (opW H (actObs lam D t h) ord T u) (List.ofFn f) ^ a
        ≤ ∑ f : Fin L → Fin d, (((d : ℝ)⁻¹) ^ L *
            SCAng.maxW (SCAng.rowW d (opVal lam ord T u) (o4_core_tF D ord T u t)
              (opOcc H (actObs lam D t h) ord T u)) (List.ofFn f) ^ (2 + s) +
            ((d : ℝ)⁻¹) ^ L * Real.exp (sK * ∑ m ∈ range L, opVal w ord T u
              ((List.ofFn f).take m))) := by
          refine sum_le_sum fun f _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := o4_core_max_term hν0 hμ0 hg0 (by linarith : (0 : ℝ) ≤ h₀ / 2) ha0.le hrr' har
            hsK' hedge1 (List.ofFn f)
          simpa only [List.length_ofFn] using this
      _ = _ := sum_add_distrib
      _ ≤ SCAng.maxMomentC 1 (2 + 2 * s) (2 + s) + 2 * Real.exp 1 := add_le_add hM hK
      _ ≤ _ := by linarith [le_max_left (SCAng.maxMomentC 1 (2 + 2 * s) (2 + s)) 1]
  · -- (2) the stopped moment with the `D`-visit loss
    have hP := hstop (2 + s) (by linarith) (by linarith) (opVal lam ord T u)
      (o4_core_tF D ord T u t) (opOcc H (actObs lam D t h) ord T u) hframe S hS
    have hE : ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
        Real.exp (sK * ∑ m ∈ range σ.length, opVal w ord T u (σ.take m)) ≤ 2 * Real.exp 1 := by
      refine le_trans (o4_core_pf_le hd1 (S.sup List.length)
        (fun σ => Real.exp (sK * ∑ m ∈ range σ.length, opVal w ord T u (σ.take m)))
        (fun σ => (Real.exp_pos _).le)
        (fun σ τ hστ => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (o4_core_acc_mono hg0 hστ)
          hsK0)) S hS (fun σ hσ => le_sup (f := List.length) hσ)) ?_
      simpa only [List.length_ofFn] using hkhas (S.sup List.length)
    calc ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length *
          SCAng.pathW (opW H (actObs lam D t h) ord T u) σ ^ a *
          Real.exp (a * SCAng.scH d * t * (opDPar D ord T u σ : ℝ))
        ≤ ∑ σ ∈ S, (((d : ℝ)⁻¹) ^ σ.length *
            SCAng.pathW (SCAng.rowW d (opVal lam ord T u) (o4_core_tF D ord T u t)
              (opOcc H (actObs lam D t h) ord T u)) σ ^ (2 + s) +
            ((d : ℝ)⁻¹) ^ σ.length *
              Real.exp (sK * ∑ m ∈ range σ.length, opVal w ord T u (σ.take m))) := by
          refine sum_le_sum fun σ _ => ?_
          rw [mul_assoc, ← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact o4_core_path_term hν0 hμ0 ha0.le hrr' har hsK' hedge σ
            (o4_core_tF_sum D ord T u t σ)
      _ = _ := sum_add_distrib
      _ ≤ 1 + 2 * Real.exp 1 := add_le_add hP hE
      _ ≤ _ := by linarith [le_max_right (SCAng.maxMomentC 1 (2 + 2 * s) (2 + s)) 1]

/-- The node theorem under the name requested by the prover task (same type as `N.o4_core`). -/
theorem o4_core_proof (H_o4_khas : O4KhasStmt) (H_o4_inj : O4InjStmt) : O4CoreStmt :=
  o4_core H_o4_khas H_o4_inj

end CritFPTAS.SCObs.N
