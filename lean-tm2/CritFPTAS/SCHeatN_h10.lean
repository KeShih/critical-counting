import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `h10` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan) and §12.h10
(this proof). This file proves the frozen statement `CritFPTAS.SCHeat.h10` of `SCHeatNodes.lean`
(restated verbatim below as `CritFPTAS.SCHeat.N.h10`, and aliased as
`CritFPTAS.SCHeat.h10_proof`) from two of its three `may_assume` entries, `h1_root` and `h1_nbr`,
taken as the explicit hypotheses `H_h1_root`, `H_h1_nbr` (verbatim the frozen statements, at
`α : Type`). The third entry, `cfg_split`, is not needed. It does **not** import `SCHeatNodes`.

heat.md (H10): "Let `M_i` be the conditional expectation of a bounded linear root and neighbor
observable `Y_i` given the exterior of a tree interior of depth at most `s` about `z_i`. For
`ν∝e^gμ`, with `Δg=0` at forced spins, (H1) implies
`|E_ν(Y_i−M_i)|²≤C(1+s)Σ_{u interior}d^{−depth_i(u)}E_ν|Δ_ug|²`."

## Proof

1. **(H1) at `b = 2` for `linObs a0 w`** (`h10_H1`, a verbatim copy of the proof of
   `SCHeat.heat_H1` with `h1_root`, `h1_nbr` replaced by the hypotheses; then `h10_l2`, the
   conversion of `SCHeatConsumers.batches_J5_of_H1`): `Y − E_μY = Σ_z c_z(I∖z) D_z` with
   `Σ_{|z|=k} d^k c_z² ≤ C` at every configuration and level.
2. **Pairing** (`h10_pair`): a sum over configurations is a sum over the configurations `J ∌ u`
   of the pair `J`, `J ∪ {u}` (the second only when feasible).
3. **Log-odds bound** (`h10_logodds`, `h10_flip_sum`): on a feasible pair the residual `D_u`
   takes the values `−q`, `1−q` (`q = λ_u/(1+λ_u)`), so the pair contributes
   `P c q (e^{g(J∪u)} − e^{g(J)})`, which is at most `P|c||Δ_ug|(e^{g(J)} + λ_u e^{g(J∪u)})`, the
   pair's contribution to `E_ν[|c||Δ_ug|]` (unnormalized). On an infeasible pair (`u` blocked)
   `D_u = 0`. Hence `|E_ν(Y − E_μY)| ≤ Σ_u E_ν[|c_u||Δ_ug|]` (constant `1`, not the sharp `1/4`).
4. **Cauchy–Schwarz** (`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`) on the product index
   `Cfg S × S` with the weights `e^g·wt·d^{±|u|}`; the `d^{|u|}c_u²` side is at most
   `(s+1)C` at every configuration (levels `0, …, s`).

Reused (exact names): `CritFPTAS.SCHeat.hcE_linObs`, `CritFPTAS.SCHeat.rpow_wsum_le`
(`SCHeatDefs`); `CritFPTAS.SCAn.Poisson.hcWt_pos`, `CritFPTAS.SCAn.Poisson.mem_indepSets_iff`;
Mathlib `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Finset.sum_nbij'`, `Finset.sum_coe_sort`,
`Finset.sum_fiberwise_of_maps_to`, `Finset.sum_product`, `Real.add_one_le_exp`. Proof patterns:
`SCHeat.heat_H1` (copied), `SCHeatConsumers.batches_J5_of_H1` (copied conversion),
`SCAn.Poisson.hc_cls_sum` / `hc_flip` (pair structure, blocked flips).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### (H1) for the bounded linear observables (copy of the proof of `SCHeat.heat_H1`) -/

/-- (H1) for `linObs a0 w`, from the frozen `h1_root` and `h1_nbr` (verbatim copy of the proof of
`SCHeat.heat_H1`, which may not be imported by a node file). -/
theorem h10_H1
    (H_h1_root : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_h1_nbr : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
        ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, linObs a0 w I.1 - hcE S lam (linObs a0 w) =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) := by
  obtain ⟨ρ₁, hρ₁, H1⟩ := H_h1_root hd hlo
  obtain ⟨ρ₂, hρ₂, H2⟩ := H_h1_nbr hd hlo
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun b hb hbρ => ?_⟩
  obtain ⟨C₁, hC₁, H1b⟩ := H1 b hb (hbρ.trans (min_le_left _ _))
  obtain ⟨C₂, hC₂, H2b⟩ := H2 b hb (hbρ.trans (min_le_right _ _))
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun α _ _ S lam hT a0 w hw => ?_⟩
  obtain ⟨c0, hc0id, hc0b⟩ := H1b α S lam hT
  choose c hcid hcb using H2b α S lam hT
  refine ⟨fun z J => a0 * c0 z J + ∑ i, w i * c i z J, fun I => ?_, fun I k => ?_⟩
  · -- the identity, by linearity
    rw [hcE_linObs]
    unfold linObs
    have e : a0 * ind [] I.1 + ∑ i, w i * ind [i] I.1 - (a0 * marg S lam [] + ∑ i, w i * marg S lam [i])
        = a0 * (ind [] I.1 - marg S lam []) + ∑ i, w i * (ind [i] I.1 - marg S lam [i]) := by
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e, hc0id I]
    simp only [fun i => hcid i I]
    rw [mul_sum]
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := S), ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [add_mul, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  · -- the level bound, by convexity
    have hb1 : (1 : ℝ) ≤ b := by linarith
    set u : Option α → ℝ := fun x => Option.elim x |a0| (fun i => |w i|) with hu
    have hu0 : ∀ x, 0 ≤ u x := fun x => by
      cases x with
      | none => exact abs_nonneg _
      | some i => exact abs_nonneg _
    have hu1 : ∑ x, u x ≤ 1 := by rw [Fintype.sum_option]; simpa [hu] using hw
    set tt : List α → Option α → ℝ := fun z x =>
      Option.elim x (|(d : ℝ) ^ k * c0 z (I.1.erase z)|)
        (fun i => |(d : ℝ) ^ k * c i z (I.1.erase z)|) with htt
    have htt0 : ∀ z x, 0 ≤ tt z x := fun z x => by
      cases x with
      | none => exact abs_nonneg _
      | some i => exact abs_nonneg _
    have hpt : ∀ z, |(d : ℝ) ^ k * (a0 * c0 z (I.1.erase z) + ∑ i, w i * c i z (I.1.erase z))|
        ≤ ∑ x, u x * tt z x := fun z => by
      rw [Fintype.sum_option]
      simp only [hu, htt, Option.elim]
      rw [mul_add, mul_sum]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
        (le_of_eq (sum_congr rfl fun i _ => ?_))))
      · rw [show (d : ℝ) ^ k * (a0 * c0 z (I.1.erase z)) = a0 * ((d : ℝ) ^ k * c0 z (I.1.erase z))
          by ring, abs_mul]
      · rw [show (d : ℝ) ^ k * (w i * c i z (I.1.erase z)) = w i * ((d : ℝ) ^ k * c i z (I.1.erase z))
          by ring, abs_mul]
    have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := by positivity
    calc ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k *
          |(d : ℝ) ^ k * (a0 * c0 z (I.1.erase z) + ∑ i, w i * c i z (I.1.erase z))| ^ b
        ≤ ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * ∑ x, u x * tt z x ^ b :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (abs_nonneg _) (hpt z) (by linarith)).trans
              (rpow_wsum_le univ hb1 u (tt z) hu0 (htt0 z) hu1)) hdk
      _ = ∑ x, u x * ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * tt z x ^ b := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
      _ ≤ ∑ x, u x * max C₁ C₂ := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hu0 x)
          cases x with
          | none => exact (hc0b I k).trans (le_max_left _ _)
          | some i => exact (hcb i I k).trans (le_max_right _ _)
      _ = (∑ x, u x) * max C₁ C₂ := by rw [sum_mul]
      _ ≤ 1 * max C₁ C₂ := mul_le_mul_of_nonneg_right hu1 (le_max_of_le_left hC₁)
      _ = max C₁ C₂ := one_mul _

/-- (H1) at `b = 2` in the loss-free weighted `ℓ²` form `Σ_{|z|=k} d^k c_z² ≤ C` (the conversion of
`SCHeatConsumers.batches_J5_of_H1`). -/
theorem h10_l2
    (H_h1_root : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_h1_nbr : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (a0 : ℝ) (w : α → ℝ),
        |a0| + ∑ i, |w i| ≤ 1 → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, linObs a0 w I.1 - hcE S lam (linObs a0 w) =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k, (d : ℝ) ^ k * c z (I.1.erase z) ^ 2 ≤ C) := by
  obtain ⟨ρ, hρ, H⟩ := h10_H1 H_h1_root H_h1_nbr hd hlo
  obtain ⟨C, hC, H2⟩ := H 2 le_rfl hρ.le
  refine ⟨C, hC, fun α _ _ S lam hT a0 w hw => ?_⟩
  obtain ⟨c, hid, hb⟩ := H2 α S lam hT a0 w hw
  refine ⟨c, hid, fun I k => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have e : ∀ z, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ (2 : ℝ) =
      (d : ℝ) ^ k * c z (I.1.erase z) ^ 2 := fun z => by
    rw [Real.rpow_two, sq_abs, mul_pow, ← mul_assoc, ← pow_mul, inv_pow]
    field_simp
    ring
  have := hb I k
  simp only [e] at this
  exact this

/-! ### The log-odds bound and the pairing of configurations -/

/-- The log-odds bound (constant `1`): `q|e^{a'} − e^a| ≤ |a' − a|(e^a + λe^{a'})`,
`q = λ/(1+λ)`. Equivalently, the occupation probability of a site given the rest moves by at most
`|Δg|` under the tilt. -/
lemma h10_logodds {lam a a' : ℝ} (hl : 0 ≤ lam) :
    lam / (1 + lam) * |Real.exp a' - Real.exp a| ≤
      |a' - a| * (Real.exp a + lam * Real.exp a') := by
  have h1l : (0 : ℝ) < 1 + lam := by linarith
  have hq0 : 0 ≤ lam / (1 + lam) := div_nonneg hl h1l.le
  have hq1 : lam / (1 + lam) ≤ 1 := (div_le_one h1l).2 (by linarith)
  have hql : lam / (1 + lam) ≤ lam := div_le_self hl (by linarith)
  have hea := Real.exp_pos a
  have hea' := Real.exp_pos a'
  rcases le_total a a' with h | h
  · have h1 : Real.exp a' - Real.exp a ≤ (a' - a) * Real.exp a' := by
      have h0 := Real.add_one_le_exp (a - a')
      have e : Real.exp a = Real.exp (a - a') * Real.exp a' := by
        rw [← Real.exp_add]; ring_nf
      have := mul_le_mul_of_nonneg_right h0 hea'.le
      nlinarith
    have h2 : 0 ≤ Real.exp a' - Real.exp a := sub_nonneg.2 (Real.exp_le_exp.2 h)
    have h3 : 0 ≤ a' - a := sub_nonneg.2 h
    rw [abs_of_nonneg h2, abs_of_nonneg h3]
    calc lam / (1 + lam) * (Real.exp a' - Real.exp a)
        ≤ lam / (1 + lam) * ((a' - a) * Real.exp a') := mul_le_mul_of_nonneg_left h1 hq0
      _ ≤ lam * ((a' - a) * Real.exp a') :=
          mul_le_mul_of_nonneg_right hql (mul_nonneg h3 hea'.le)
      _ ≤ (a' - a) * (Real.exp a + lam * Real.exp a') := by
          nlinarith [mul_nonneg h3 hea.le]
  · have h1 : Real.exp a - Real.exp a' ≤ (a - a') * Real.exp a := by
      have h0 := Real.add_one_le_exp (a' - a)
      have e : Real.exp a' = Real.exp (a' - a) * Real.exp a := by
        rw [← Real.exp_add]; ring_nf
      have := mul_le_mul_of_nonneg_right h0 hea.le
      nlinarith
    have h2 : 0 ≤ Real.exp a - Real.exp a' := sub_nonneg.2 (Real.exp_le_exp.2 h)
    have h3 : 0 ≤ a - a' := sub_nonneg.2 h
    rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg h3]
    calc lam / (1 + lam) * (Real.exp a - Real.exp a')
        ≤ lam / (1 + lam) * ((a - a') * Real.exp a) := mul_le_mul_of_nonneg_left h1 hq0
      _ ≤ 1 * ((a - a') * Real.exp a) :=
          mul_le_mul_of_nonneg_right hq1 (mul_nonneg h3 hea.le)
      _ ≤ (a - a') * (Real.exp a + lam * Real.exp a') := by
          nlinarith [mul_nonneg h3 (mul_nonneg hl hea'.le)]

/-- Removing a site keeps a configuration independent. -/
lemma h10_erase_mem {S I : Finset (List α)} (h : I ∈ indepSets (treeG α) S) (z : List α) :
    I.erase z ∈ indepSets (treeG α) S := by
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 h
  exact (mem_indepSets_iff (treeG α)).2 ⟨(Finset.erase_subset _ _).trans hIS, fun a ha b hb =>
    hII a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

/-- **Pairing at a site `z`**: a sum over configurations is the sum over the configurations
`J ∌ z` of the pair `J`, `J ∪ {z}` (the second term only when `J ∪ {z}` is feasible). -/
lemma h10_pair (S : Finset (List α)) (z : List α) (F : Finset (List α) → ℝ) :
    ∑ I : Cfg S, F I.1 = ∑ I : Cfg S, (if z ∈ I.1 then 0 else
      F I.1 + if insert z I.1 ∈ indepSets (treeG α) S then F (insert z I.1) else 0) := by
  set A := indepSets (treeG α) S with hA
  have e1 : ∑ I : Cfg S, F I.1 = ∑ I ∈ A, F I := Finset.sum_coe_sort A F
  have e2 : ∑ I : Cfg S, (if z ∈ I.1 then 0 else
      F I.1 + if insert z I.1 ∈ A then F (insert z I.1) else 0) =
      ∑ I ∈ A, (if z ∈ I then 0 else F I + if insert z I ∈ A then F (insert z I) else 0) :=
    Finset.sum_coe_sort A
      (fun I => if z ∈ I then 0 else F I + if insert z I ∈ A then F (insert z I) else 0)
  rw [e1, e2, ← Finset.sum_filter_add_sum_filter_not A (fun I => z ∈ I)]
  have e3 : ∑ I ∈ A, (if z ∈ I then 0 else F I + if insert z I ∈ A then F (insert z I) else 0) =
      ∑ I ∈ A.filter (fun I => ¬ z ∈ I), (F I + if insert z I ∈ A then F (insert z I) else 0) := by
    rw [Finset.sum_filter]
    exact sum_congr rfl fun I _ => by by_cases h : z ∈ I <;> simp [h]
  rw [e3, sum_add_distrib, add_comm]
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun J => insert z J) (fun I => I.erase z) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [mem_filter] at hJ ⊢
    exact ⟨hJ.2, mem_insert_self _ _⟩
  · intro I hI
    simp only [mem_filter] at hI ⊢
    refine ⟨⟨h10_erase_mem hI.1 z, notMem_erase z I⟩, ?_⟩
    rw [insert_erase hI.2]; exact hI.1
  · intro J hJ
    simp only [mem_filter] at hJ
    exact erase_insert hJ.1.2
  · intro I hI
    simp only [mem_filter] at hI
    exact insert_erase hI.2
  · intro J _
    rfl

/-- **The flip estimate at one site** (heat (H10), conditioning at `z`): with the unnormalized tilt
`e^g·wt`, `|Σ_I e^g wt c(I∖z) D_z| ≤ Σ_I e^g wt |c(I∖z)| |Δ_z g|`; `flipD = 0` where `z` is blocked
and there `D_z = 0` as well. -/
lemma h10_flip_sum (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (g : Finset (List α) → ℝ) (z : List α) (hz : z ∈ S) (c : Finset (List α) → ℝ) :
    |∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (c (I.1.erase z) * hD lam z I.1)| ≤
      ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
        (|c (I.1.erase z)| * |flipD S g z I.1|) := by
  set A := indepSets (treeG α) S with hA
  set F : Finset (List α) → ℝ := fun J =>
    Real.exp (g J) * (∏ v ∈ J, lam v) * (c (J.erase z) * hD lam z J) with hF
  set G : Finset (List α) → ℝ := fun J =>
    Real.exp (g J) * (∏ v ∈ J, lam v) * (|c (J.erase z)| * |flipD S g z J|) with hG
  have eF : ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (c (I.1.erase z) * hD lam z I.1) =
      ∑ I : Cfg S, F I.1 := rfl
  have eG : ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
      (|c (I.1.erase z)| * |flipD S g z I.1|) = ∑ I : Cfg S, G I.1 := rfl
  rw [eF, eG, h10_pair S z F, h10_pair S z G]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
  obtain ⟨hJS, hJI⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  have hP : 0 ≤ ∏ v ∈ I.1, lam v := prod_nonneg fun v hv => (hlam v (hJS hv)).le
  have hG0 : 0 ≤ G I.1 := mul_nonneg (mul_nonneg (Real.exp_pos _).le hP)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hzJ : z ∈ I.1
  · simp [hzJ]
  rw [if_neg hzJ, if_neg hzJ]
  have hlz : 0 < lam z := hlam z hz
  have h1l : (1 + lam z) ≠ 0 := by linarith
  by_cases hfeas : insert z I.1 ∈ A
  · rw [if_pos hfeas, if_pos hfeas]
    obtain ⟨-, hII'⟩ := (mem_indepSets_iff (treeG α)).1 hfeas
    have hnb : ∀ x ∈ I.1, ¬ (treeG α).Adj z x := fun x hx =>
      hII' z (mem_insert_self _ _) x (mem_insert_of_mem hx)
    have hnb' : ∀ x ∈ insert z I.1, ¬ (treeG α).Adj z x := fun x hx =>
      hII' z (mem_insert_self _ _) x hx
    have hD0 : hD lam z I.1 = -(lam z / (1 + lam z)) := by
      unfold hD hcD; rw [if_neg hzJ, if_pos hnb]; ring
    have hD1 : hD lam z (insert z I.1) = 1 - lam z / (1 + lam z) := by
      unfold hD hcD; rw [if_pos (mem_insert_self _ _), if_pos hnb']; ring
    have hpr : ∏ v ∈ insert z I.1, lam v = lam z * ∏ v ∈ I.1, lam v := prod_insert hzJ
    have he0 : I.1.erase z = I.1 := erase_eq_of_notMem hzJ
    have he1 : (insert z I.1).erase z = I.1 := erase_insert hzJ
    have hf0 : flipD S g z I.1 = g (insert z I.1) - g I.1 := by
      unfold flipD; rw [he0, if_pos hfeas]
    have hf1 : flipD S g z (insert z I.1) = g (insert z I.1) - g I.1 := by
      unfold flipD; rw [he1, if_pos hfeas]
    have hFe : F I.1 + F (insert z I.1) = ((∏ v ∈ I.1, lam v) * c I.1) *
        (lam z / (1 + lam z) * (Real.exp (g (insert z I.1)) - Real.exp (g I.1))) := by
      simp only [hF]
      rw [hD0, hD1, hpr, he0, he1]
      field_simp
      ring
    have hGe : G I.1 + G (insert z I.1) = ((∏ v ∈ I.1, lam v) * |c I.1|) *
        (|g (insert z I.1) - g I.1| * (Real.exp (g I.1) + lam z * Real.exp (g (insert z I.1)))) := by
      simp only [hG]
      rw [hf0, hf1, hpr, he0, he1]
      ring
    rw [hFe, hGe, abs_mul, abs_mul, abs_mul, abs_of_nonneg hP,
      abs_of_nonneg (div_nonneg hlz.le (by linarith : (0 : ℝ) ≤ 1 + lam z))]
    exact mul_le_mul_of_nonneg_left (h10_logodds hlz.le) (mul_nonneg hP (abs_nonneg _))
  · rw [if_neg hfeas, if_neg hfeas, add_zero, add_zero]
    have hnb : ¬ ∀ x ∈ I.1, ¬ (treeG α).Adj z x := by
      intro hn
      apply hfeas
      refine (mem_indepSets_iff (treeG α)).2 ⟨insert_subset hz hJS, ?_⟩
      intro x hx y hy hxy
      rcases mem_insert.1 hx with rfl | hx'
      · rcases mem_insert.1 hy with rfl | hy'
        · exact (treeG α).irrefl hxy
        · exact hn y hy' hxy
      · rcases mem_insert.1 hy with rfl | hy'
        · exact hn x hx' hxy.symm
        · exact hJI x hx' y hy' hxy
    have hD0 : hD lam z I.1 = 0 := by
      unfold hD hcD; rw [if_neg hzJ, if_neg hnb]; ring
    have hF0 : F I.1 = 0 := by simp only [hF]; rw [hD0]; ring
    rw [hF0, abs_zero]
    exact hG0

/-! ### The node -/

/-- **(H10)** (node `h10`; verbatim restatement of the frozen statement), from the frozen
statements `h1_root`, `h1_nbr` (hypotheses `H_h1_root`, `H_h1_nbr`). heat.md (H10): "Let `M_i` be
the conditional expectation of a bounded linear root and neighbor observable `Y_i` given the
exterior of a tree interior of depth at most `s` about `z_i`. For `ν∝e^gμ`, with `Δg=0` at forced
spins, (H1) implies `|E_ν(Y_i−M_i)|²≤C(1+s)Σ_{u interior}d^{−depth_i(u)}E_ν|Δ_ug|²`." Tree form: the
exterior is fixed (encoded in `S`), so `M_i` is the Gibbs mean; the graph form follows by averaging
over the exterior (Jensen), a consumer step (design log §3.6). -/
theorem h10
    (H_h1_root : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_h1_nbr : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ s : ℕ, (∀ z ∈ S, z.length ≤ s) →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ g : Finset (List α) → ℝ,
          (tiltE S lam g (linObs a0 w) - hcE S lam (linObs a0 w)) ^ 2 ≤
            C * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
              tiltE S lam g (fun J => flipD S g u J ^ 2) := by
  obtain ⟨C, hC, HL⟩ := h10_l2 H_h1_root H_h1_nbr hd hlo
  refine ⟨C, hC, fun α _ _ S lam hT s hs a0 w hw g => ?_⟩
  obtain ⟨c, hid, hlev⟩ := HL α S lam hT a0 w hw
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => lt_of_lt_of_le hlo (hT.lam_lo v hv)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- the unnormalized tilted weights and their total mass
  have hE0 : ∀ I : Cfg S, 0 < Real.exp (g I.1) * wt S lam I := fun I =>
    mul_pos (Real.exp_pos _) (hcWt_pos (treeG α) hlam I)
  have hemp : (∅ : Finset (List α)) ∈ indepSets (treeG α) S :=
    (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
  have hZ : 0 < ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I :=
    Finset.sum_pos (fun I _ => hE0 I) ⟨⟨∅, hemp⟩, mem_univ _⟩
  set Zn := ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I with hZn
  set m := hcE S lam (linObs a0 w) with hm
  -- the tilted mean difference
  have hX : tiltE S lam g (linObs a0 w) - m =
      (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (linObs a0 w I.1 - m)) / Zn := by
    have e : tiltE S lam g (linObs a0 w) =
        (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * linObs a0 w I.1) / Zn := rfl
    rw [e, eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [hZn]; ring
  -- expansion into flip terms
  have hexp : ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (linObs a0 w I.1 - m) =
      ∑ z ∈ S, ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
        (c z (I.1.erase z) * hD lam z I.1) := by
    simp only [hid, mul_sum]
    exact sum_comm
  -- the product index set for Cauchy–Schwarz
  set T : Finset (Cfg S × List α) := (univ : Finset (Cfg S)) ×ˢ S with hT'
  set r : Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * wt S lam p.1 *
    (|c p.2 (p.1.1.erase p.2)| * |flipD S g p.2 p.1.1|) with hr
  set f : Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * wt S lam p.1 *
    ((d : ℝ) ^ p.2.length * c p.2 (p.1.1.erase p.2) ^ 2) with hf
  set q : Cfg S × List α → ℝ := fun p => Real.exp (g p.1.1) * wt S lam p.1 *
    (((d : ℝ)⁻¹) ^ p.2.length * flipD S g p.2 p.1.1 ^ 2) with hq
  have hbd : |∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (linObs a0 w I.1 - m)| ≤
      ∑ p ∈ T, r p := by
    rw [hexp, hT', sum_product]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ S, |∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
            (c z (I.1.erase z) * hD lam z I.1)|
        ≤ ∑ z ∈ S, ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
            (|c z (I.1.erase z)| * |flipD S g z I.1|) :=
          sum_le_sum fun z hz => h10_flip_sum S lam hlam g z hz (c z)
      _ = ∑ I : Cfg S, ∑ z ∈ S, r (I, z) := sum_comm
  have hr0 : 0 ≤ ∑ p ∈ T, r p := sum_nonneg fun p _ =>
    mul_nonneg (hE0 p.1).le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hf0 : ∀ p ∈ T, 0 ≤ f p := fun p _ =>
    mul_nonneg (hE0 p.1).le (mul_nonneg (by positivity) (sq_nonneg _))
  have hq0 : ∀ p ∈ T, 0 ≤ q p := fun p _ =>
    mul_nonneg (hE0 p.1).le (mul_nonneg (by positivity) (sq_nonneg _))
  have hdd : ∀ k : ℕ, (d : ℝ) ^ k * ((d : ℝ)⁻¹) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hd0.ne', one_pow]
  have hCS : (∑ p ∈ T, r p) ^ 2 ≤ (∑ p ∈ T, f p) * ∑ p ∈ T, q p :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul T hf0 hq0 fun p _ => le_of_eq (by
      simp only [hr, hf, hq]
      have h := hdd p.2.length
      calc (Real.exp (g p.1.1) * wt S lam p.1 *
            (|c p.2 (p.1.1.erase p.2)| * |flipD S g p.2 p.1.1|)) ^ 2
          = (Real.exp (g p.1.1) * wt S lam p.1) ^ 2 * c p.2 (p.1.1.erase p.2) ^ 2 *
              flipD S g p.2 p.1.1 ^ 2 * 1 := by
            rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
        _ = _ := by rw [← h]; ring)
  -- the coefficient side: at most `(s+1)C` at every configuration
  have hlevel : ∀ I : Cfg S, ∑ z ∈ S, (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2 ≤
      ((s : ℝ) + 1) * C := by
    intro I
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range (s + 1)) (g := List.length)
      (fun z hz => mem_range.2 (Nat.lt_succ_of_le (hs z hz)))]
    calc ∑ k ∈ range (s + 1), ∑ z ∈ S with z.length = k,
          (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2
        = ∑ k ∈ range (s + 1), ∑ z ∈ level S k, (d : ℝ) ^ k * c z (I.1.erase z) ^ 2 :=
          sum_congr rfl fun k _ => sum_congr rfl fun z hz => by rw [(mem_filter.1 hz).2]
      _ ≤ ∑ k ∈ range (s + 1), C := sum_le_sum fun k _ => hlev I k
      _ = ((s : ℝ) + 1) * C := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hsumf : ∑ p ∈ T, f p ≤ Zn * (((s : ℝ) + 1) * C) := by
    rw [hT', sum_product]
    calc ∑ I : Cfg S, ∑ z ∈ S, f (I, z)
        = ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I *
            ∑ z ∈ S, (d : ℝ) ^ z.length * c z (I.1.erase z) ^ 2 :=
          sum_congr rfl fun I _ => by rw [mul_sum]
      _ ≤ ∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (((s : ℝ) + 1) * C) :=
          sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hlevel I) (hE0 I).le
      _ = Zn * (((s : ℝ) + 1) * C) := (sum_mul _ _ _).symm
  -- the flip side: the tilted expectations
  have hsumq : ∑ p ∈ T, q p = Zn * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
      tiltE S lam g (fun J => flipD S g u J ^ 2) := by
    rw [hT', sum_product, sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    have e : tiltE S lam g (fun J => flipD S g u J ^ 2) =
        (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * flipD S g u I.1 ^ 2) / Zn := rfl
    rw [e, mul_left_comm, mul_div_cancel₀ _ hZ.ne', mul_sum]
    exact sum_congr rfl fun I _ => by simp only [hq]; ring
  have hq0' : 0 ≤ ∑ p ∈ T, q p := sum_nonneg hq0
  -- assembly
  rw [hX, div_pow]
  have h1 : (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (linObs a0 w I.1 - m)) ^ 2 ≤
      (∑ p ∈ T, r p) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hZ2 : 0 < Zn ^ 2 := by positivity
  calc (∑ I : Cfg S, Real.exp (g I.1) * wt S lam I * (linObs a0 w I.1 - m)) ^ 2 / Zn ^ 2
      ≤ (∑ p ∈ T, r p) ^ 2 / Zn ^ 2 := div_le_div_of_nonneg_right h1 hZ2.le
    _ ≤ ((∑ p ∈ T, f p) * ∑ p ∈ T, q p) / Zn ^ 2 := div_le_div_of_nonneg_right hCS hZ2.le
    _ ≤ (Zn * (((s : ℝ) + 1) * C) * ∑ p ∈ T, q p) / Zn ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsumf hq0') hZ2.le
    _ = C * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
          tiltE S lam g (fun J => flipD S g u J ^ 2) := by
        rw [hsumq]
        field_simp
        ring

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **(H10)** (node `h10`; alias of `CritFPTAS.SCHeat.N.h10` under the name requested by the prover
task): the implication from the frozen `h1_root` and `h1_nbr` to the frozen `h10`. -/
theorem h10_proof
    (H_h1_root : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    (H_h1_nbr : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ s : ℕ, (∀ z ∈ S, z.length ≤ s) →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ g : Finset (List α) → ℝ,
          (tiltE S lam g (linObs a0 w) - hcE S lam (linObs a0 w)) ^ 2 ≤
            C * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
              tiltE S lam g (fun J => flipD S g u J ^ 2) :=
  N.h10 H_h1_root H_h1_nbr hd hlo

end CritFPTAS.SCHeat
