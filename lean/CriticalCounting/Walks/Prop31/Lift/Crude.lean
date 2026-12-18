import CriticalCounting.Walks.Prop31.Lift.Sign
import CriticalCounting.Walks.Prop31.Lift.Mask

/-!
# Walks Prop 3.1, lane L6: the crude bound after (eq:blocks) (blueprint B2 S6.5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 480 and 615):

> [after (eq:blocks)] crude bounds give `‖f̃‖ ≤ e^{O(L²)} ‖f‖_∞` [...] On paths discarded altogether
> the crude bound after (eq:blocks) suffices.

Blueprint B2 S6.5 (ROUTINE): `‖f̃^±‖ ≤ N_s² 2^s ‖f‖_∞`, `N_s ≤ (m+1)^s`, hence `≤ e^{CL²}‖f‖_∞`.

## What is proved (a slightly better constant, same use)

* `liftP_crude`: for `0 < α ≤ 1` and `|f| ≤ M` on `𝒜_s`,
  `‖f̃⁺ u‖² ≤ 8^s M² N ‖u‖²` with `N = Σ_{e ∈ 𝒜_s} π(e)` (`Ntot`);
* `liftM_crude`: the same for the minus sign (adjoint, via `Sign.lean`);
* `Ntot_le`: `N ≤ (m+1)^s` when every word law has total mass `≤ 1` (`m` = number of word types);
* `lift_crude`: both signs, `‖f̃^σ u‖² ≤ (8(m+1))^s M² ‖u‖²`.
With `m ≤ 2(n+2)`, `s ≤ L`, `L ≥ log(n+2)` this is `e^{O(L²)}`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg FC ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- The total weight of `𝒜_s`. -/
def Ntot (ρ : ∀ j, Ω j → ℝ) (s : ℕ) : ℝ := ∑ e ∈ As s, wt ρ e

lemma card_subs (a : Asg Ω) : (subs a).card = 2 ^ sz a := by
  rw [card_eq_sum_ones, sum_subs, ← card_eq_sum_ones, card_powerset, sz]

lemma ivl_subset_subs (b a : Asg Ω) : ivl b a ⊆ subs a := fun c hc => by
  rw [mem_ivl] at hc; exact mem_subs.mpr hc.2

lemma norm_mdiff_le {f : Asg Ω → ℂ} {M : ℝ} {a b : Asg Ω} (hf : ∀ c, Sub c a → ‖f c‖ ≤ M) :
    ‖mdiff f b a‖ ≤ 2 ^ sz a * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hf a (sub_refl a))
  calc ‖mdiff f b a‖ ≤ ∑ c ∈ ivl b a, ‖(-1 : ℂ) ^ (sz a + sz c) * f c‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ subs a, M := by
        refine le_trans (sum_le_sum fun c hc => ?_) (sum_le_sum_of_subset_of_nonneg
          (ivl_subset_subs b a) fun _ _ _ => hM)
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        exact hf c (mem_ivl.mp hc).2
    _ = 2 ^ sz a * M := by rw [sum_const, card_subs, nsmul_eq_mul]; push_cast; ring

lemma cK_antitone {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {k l : ℕ} (h : k ≤ l) :
    cK α l ≤ cK α k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ (ih (by omega))
    have h1 := cK_sq_succ α (k + j)
    have hpos := cK_pos hα (k + j + 1)
    have hpos' := cK_pos hα (k + j)
    rw [← add_assoc]
    refine (sq_le_sq₀ hpos.le hpos'.le).mp ?_
    rw [h1]
    have : α ^ 2 ≤ 1 := by nlinarith
    have hk : (1 : ℝ) ≤ (k + j : ℕ) + 1 := by have := (Nat.cast_nonneg (α := ℝ) (k + j)); linarith
    calc cK α (k + j) ^ 2 * α ^ 2 / (((k + j : ℕ) : ℝ) + 1)
        ≤ cK α (k + j) ^ 2 * 1 / 1 := by
          gcongr
      _ = cK α (k + j) ^ 2 := by ring

/-- **S6.5, plus sign**: `‖f̃⁺ u‖² ≤ 8^s M² N ‖u‖²` on `ℋ_s` for `0 < α ≤ 1`, `|f| ≤ M` on `𝒜_s`. -/
theorem liftP_crude {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (s : ℕ) (f : Asg Ω → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a, sz a ≤ s → ‖f a‖ ≤ M) (u : Asg Ω → ℂ) :
    nrm2 ρ s (liftP α f u) ≤ 8 ^ s * M ^ 2 * Ntot ρ s * nrm2 ρ s u := by
  have hpt : ∀ a ∈ As s, ‖liftP α f u a‖ ^ 2 ≤ 8 ^ s * M ^ 2 * ∑ b ∈ subs a, ‖u b‖ ^ 2 := by
    intro a ha
    have has := mem_As.mp ha
    have h1 : ‖liftP α f u a‖ ≤ 2 ^ s * M * ∑ b ∈ subs a, ‖u b‖ := by
      rw [liftP_apply, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      have hb := mem_subs.mp hb
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (cK_pos hα _).le (cK_pos hα _).le)]
      have hc : cK α (sz a) / cK α (sz b) ≤ 1 :=
        (div_le_one (cK_pos hα _)).mpr (cK_antitone hα hα1 (sz_le_of_sub hb))
      have hd : ‖mdiff f b a‖ ≤ 2 ^ s * M := (norm_mdiff_le (fun c hc =>
        hf c ((sz_le_of_sub hc).trans has))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) has) hM)
      calc cK α (sz a) / cK α (sz b) * ‖mdiff f b a‖ * ‖u b‖ ≤ 1 * (2 ^ s * M) * ‖u b‖ := by
            gcongr
        _ = 2 ^ s * M * ‖u b‖ := by ring
    have h2 : (∑ b ∈ subs a, ‖u b‖) ^ 2 ≤ 2 ^ s * ∑ b ∈ subs a, ‖u b‖ ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul_of_nonneg_right ?_
        (sum_nonneg fun _ _ => sq_nonneg _))
      rw [card_subs]; push_cast; exact pow_le_pow_right₀ (by norm_num) has
    calc ‖liftP α f u a‖ ^ 2 ≤ (2 ^ s * M * ∑ b ∈ subs a, ‖u b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 ^ s * M ^ 2 * (∑ b ∈ subs a, ‖u b‖) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, show (4 : ℝ) ^ s = 2 ^ (s * 2) by
            rw [pow_mul']; norm_num]
      _ ≤ 4 ^ s * M ^ 2 * (2 ^ s * ∑ b ∈ subs a, ‖u b‖ ^ 2) := by gcongr
      _ = 8 ^ s * M ^ 2 * ∑ b ∈ subs a, ‖u b‖ ^ 2 := by
          rw [show (8 : ℝ) ^ s = 4 ^ s * 2 ^ s by rw [← mul_pow]; norm_num]; ring
  have hup : ∀ b ∈ As s, ∑ a ∈ (sups b).filter (fun a => sz a ≤ s), wt ρ a
      ≤ wt ρ b * Ntot ρ s := by
    intro b _
    rw [sum_filter, sum_sups_shift, Ntot, mul_sum]
    rw [← sum_filter_add_sum_filter_not (univ.filter fun e => Disj b e) (fun e => sz e ≤ s)]
    have h0 : ∑ e ∈ (univ.filter fun e => Disj b e).filter (fun e => ¬ sz e ≤ s),
        (if sz (union b e) ≤ s then wt ρ (union b e) else 0) = 0 := sum_eq_zero fun e he => by
      simp only [mem_filter, mem_univ, true_and] at he
      have h2 := he.2
      rw [if_neg]; rw [sz_union he.1]; omega
    rw [h0, add_zero]
    calc ∑ e ∈ (univ.filter fun e => Disj b e).filter (fun e => sz e ≤ s),
          (if sz (union b e) ≤ s then wt ρ (union b e) else 0)
        ≤ ∑ e ∈ (univ.filter fun e => Disj b e).filter (fun e => sz e ≤ s),
          wt ρ b * wt ρ e := sum_le_sum fun e he => by
            simp only [mem_filter, mem_univ, true_and] at he
            split_ifs
            · rw [wt_union ρ he.1]
            · exact mul_nonneg (wt_pos hρ b).le (wt_pos hρ e).le
      _ ≤ ∑ e ∈ As s, wt ρ b * wt ρ e :=
          sum_le_sum_of_subset_of_nonneg (fun e he => by
            simp only [mem_filter, mem_univ, true_and] at he; exact mem_As.mpr he.2)
            fun e _ _ => mul_nonneg (wt_pos hρ b).le (wt_pos hρ e).le
  calc nrm2 ρ s (liftP α f u) = ∑ a ∈ As s, wt ρ a * ‖liftP α f u a‖ ^ 2 := rfl
    _ ≤ ∑ a ∈ As s, wt ρ a * (8 ^ s * M ^ 2 * ∑ b ∈ subs a, ‖u b‖ ^ 2) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (wt_pos hρ a).le
    _ = 8 ^ s * M ^ 2 * ∑ a ∈ As s, ∑ b ∈ subs a, ‖u b‖ ^ 2 * wt ρ a := by
        simp only [mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = 8 ^ s * M ^ 2 * ∑ b ∈ As s, ‖u b‖ ^ 2 *
          ∑ a ∈ (sups b).filter (fun a => sz a ≤ s), wt ρ a := by
        rw [← sum_As_sups s (fun b a => ‖u b‖ ^ 2 * wt ρ a)]
        simp only [mul_sum]
    _ ≤ 8 ^ s * M ^ 2 * ∑ b ∈ As s, ‖u b‖ ^ 2 * (wt ρ b * Ntot ρ s) := by
        gcongr with b hb; exact hup b hb
    _ = 8 ^ s * M ^ 2 * Ntot ρ s * nrm2 ρ s u := by
        rw [nrm2, mul_sum, mul_sum]; exact sum_congr rfl fun b _ => by ring

lemma Ntot_nonneg {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) : 0 ≤ Ntot ρ s :=
  sum_nonneg fun e _ => (wt_pos hρ e).le

/-- **S6.5, minus sign** (the adjoint of the plus lift of `f̄`). -/
theorem liftM_crude {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (s : ℕ) (f : Asg Ω → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a, sz a ≤ s → ‖f a‖ ≤ M) (u : Asg Ω → ℂ) :
    nrm2 ρ s (liftM ρ α s f u) ≤ 8 ^ s * M ^ 2 * Ntot ρ s * nrm2 ρ s u := by
  set A := liftCLM (phiCLE hρ s hα) (fun a : AsgS Ω s => conj (f a.1))
  have hN : 0 ≤ 8 ^ s * M ^ 2 * Ntot ρ s :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Ntot_nonneg hρ s)
  have hA : ‖A‖ ≤ √(8 ^ s * M ^ 2 * Ntot ρ s) :=
    opNorm_le_of_nrm2 hρ (F := liftP α (fun c => conj (f c)))
      (fun u => liftCLM_phiCLE hρ s hα _ u) (Real.sqrt_nonneg _) (fun u => by
        rw [Real.sq_sqrt hN]
        exact liftP_crude hρ hα hα1 s _ hM (fun a ha => by rw [Complex.norm_conj]; exact hf a ha) u)
  have hA' : ‖ContinuousLinearMap.adjoint A‖ ≤ √(8 ^ s * M ^ 2 * Ntot ρ s) := by
    rw [LinearIsometryEquiv.norm_map]; exact hA
  have h := nrm2_le_of_opNorm hρ (T := ContinuousLinearMap.adjoint A) (F := liftM ρ α s f)
    (fun u => (toE_liftM hρ s hα f u).symm) hA' u
  rwa [Real.sq_sqrt hN] at h

/-- `N = Σ_{e ∈ 𝒜_s} π(e) ≤ (m + 1)^s` when every word law has mass `≤ 1`. -/
theorem Ntot_le {ρ : ∀ j, Ω j → ℝ} (hρ0 : ∀ j ω, 0 ≤ ρ j ω) (hρ1 : ∀ j, ∑ ω, ρ j ω ≤ 1)
    (s : ℕ) : Ntot ρ s ≤ ((Fintype.card ι : ℝ) + 1) ^ s := by
  set m : ℝ := (Fintype.card ι : ℝ)
  have hcov : ∑ j, ∑ ω, ρ j ω * (if () ∈ ({()} : Finset Unit) then (1 : ℝ) else 0) ≤ m := by
    simp only [mem_singleton, if_true, mul_one]
    calc ∑ j, ∑ ω, ρ j ω ≤ ∑ _j : ι, (1 : ℝ) := sum_le_sum fun j _ => hρ1 j
      _ = m := by simp [m]
  have hk : ∀ k, ∑ e ∈ univ.filter (fun e : Asg Ω => sz e = k), wt ρ e ≤ m ^ k := by
    intro k
    have h := sum_cover_le ρ hρ0 (fun _ _ => ({()} : Finset Unit)) () hcov k
    have e1 : ∀ e : Asg Ω, cover (fun _ _ => ({()} : Finset Unit)) () e = 1 := fun e => by
      simp [cover]
    simp only [e1, mul_one] at h
    refine h.trans (div_le_self (by positivity) ?_)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  rw [Ntot, ← sum_fiberwise_of_maps_to (g := sz) (t := range (s + 1)) (fun e he => by
    rw [mem_range]; have := mem_As.mp he; omega)]
  calc ∑ k ∈ range (s + 1), ∑ e ∈ (As s).filter (fun e => sz e = k), wt ρ e
      ≤ ∑ k ∈ range (s + 1), m ^ k := sum_le_sum fun k hk' => by
        refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (hk k)
        ext e; simp only [mem_filter, mem_As, mem_univ, true_and, mem_range] at hk' ⊢
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
    _ ≤ (m + 1) ^ s := by
        rw [add_pow]
        refine sum_le_sum fun k hk' => ?_
        rw [one_pow, mul_one]
        have : (1 : ℝ) ≤ (s.choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by rw [mem_range] at hk'; omega)
        have hm : 0 ≤ m ^ k := by positivity
        nlinarith

/-- **S6.5** for both signs: `‖f̃^σ u‖² ≤ (8(m+1))^s M² ‖u‖²` on `ℋ_s`, for `0 < α ≤ 1`, word laws of
mass `≤ 1` and `|f| ≤ M` on `𝒜_s` (`m` = number of word types). -/
theorem lift_crude {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (hρ1 : ∀ j, ∑ ω, ρ j ω ≤ 1)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (s : ℕ) (σ : Sgn) (f : Asg Ω → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ a, sz a ≤ s → ‖f a‖ ≤ M) (u : Asg Ω → ℂ) :
    nrm2 ρ s (lift ρ α s σ f u)
      ≤ (8 * ((Fintype.card ι : ℝ) + 1)) ^ s * M ^ 2 * nrm2 ρ s u := by
  have h : nrm2 ρ s (lift ρ α s σ f u) ≤ 8 ^ s * M ^ 2 * Ntot ρ s * nrm2 ρ s u := by
    cases σ with
    | plus => exact liftP_crude hρ hα hα1 s f hM hf u
    | minus => exact liftM_crude hρ hα hα1 s f hM hf u
  refine h.trans ?_
  have hN := Ntot_le (fun j ω => (hρ j ω).le) hρ1 s
  have hu := nrm2_nonneg hρ s u
  rw [mul_pow]
  have : 8 ^ s * M ^ 2 * Ntot ρ s ≤ 8 ^ s * ((Fintype.card ι : ℝ) + 1) ^ s * M ^ 2 := by
    have h8 : (0 : ℝ) ≤ 8 ^ s * M ^ 2 := by positivity
    nlinarith
  exact mul_le_mul_of_nonneg_right this hu

end CriticalCounting.Walks.Prop31.Lift
