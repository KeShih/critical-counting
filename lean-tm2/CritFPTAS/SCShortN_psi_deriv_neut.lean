import CritFPTAS.SCShortDefs

/-!
# Proof of `psi_deriv_neut` (`SCShortN_psi_deriv_neut`, sorry-free)

Source: `proof/shortening.md:47–50`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset Metric Filter Topology
open CritFPTAS.SC.Proj

private def psiDen (n : ℕ) (q : Fin (n + 1) → ℂ) : ℂ :=
  1 + ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)

private def psiCoeff (n : ℕ) (j : Fin (n + 1)) (u v : Fin (n + 1) → ℂ) : ℂ :=
  (((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i)) / (psiDen n u * psiDen n v)

private lemma one_sub_pN_eq_qd (n : ℕ) : 1 - pN n = qd (n + 1) := by
  unfold pN qd
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma psiDen_neut (n : ℕ) (hd : 2 ≤ n + 1) :
    psiDen n (fun _ => ((pN n : ℝ) : ℂ)) =
      ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
  unfold psiDen
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  simp only [h1, prod_const, card_univ, Fintype.card_fin]
  have hmul : lamc (n + 1) * qd (n + 1) ^ (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) :=
    lamc_mul_qd_pow hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hreal : 1 + lamc (n + 1) * qd (n + 1) ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) := by
    rw [hmul]; field_simp; ring
  exact_mod_cast hreal

private lemma psiDen_neut_ne_zero (n : ℕ) (hd : 2 ≤ n + 1) :
    psiDen n (fun _ => ((pN n : ℝ) : ℂ)) ≠ 0 := by
  rw [psiDen_neut n hd]
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) := by
    exact div_pos (by linarith) (by linarith)
  exact_mod_cast hpos.ne'

private lemma psiK_neut (n : ℕ) (hd : 2 ≤ n + 1) :
    psiK (n := n) (𝕜 := ℂ) (fun _ => ((pN n : ℝ) : ℂ)) = ((pN n : ℝ) : ℂ) := by
  unfold psiK
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  simp only [h1, prod_const, card_univ, Fintype.card_fin]
  have hmul := lamc_mul_qd_pow hd
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hreal : lamc (n + 1) * qd (n + 1) ^ (n + 1) /
      (1 + lamc (n + 1) * qd (n + 1) ^ (n + 1)) = pN n := by
    unfold pN; rw [hmul]; field_simp; ring
  have hcast := congrArg Complex.ofReal hreal
  push_cast at hcast
  exact hcast

private lemma psiCoeff_neut (n : ℕ) (hd : 2 ≤ n + 1) (j : Fin (n + 1)) :
    psiCoeff n j (fun _ => ((pN n : ℝ) : ℂ)) (fun _ => ((pN n : ℝ) : ℂ)) =
      ((1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  unfold psiCoeff
  rw [psiDen_neut n hd]
  have h1 : (1 : ℂ) - ((pN n : ℝ) : ℂ) = ((qd (n + 1) : ℝ) : ℂ) := by
    rw [← one_sub_pN_eq_qd n]; push_cast; rfl
  have hcard : (univ.erase j).card = n := by
    simp [card_erase_of_mem (mem_univ j)]
  simp only [h1, prod_const, hcard]
  have hmul := lamc_mul_qd_pow hd
  have hqpos : 0 < qd (n + 1) := qd_pos hd
  have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hsub : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hnum : lamc (n + 1) * qd (n + 1) ^ n =
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    have hpow : lamc (n + 1) * qd (n + 1) ^ n * qd (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
      rw [mul_assoc, ← pow_succ, hmul]
    have hqne : qd (n + 1) ≠ 0 := hqpos.ne'
    have hqdef : qd (n + 1) = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := rfl
    have hstep : lamc (n + 1) * qd (n + 1) ^ n = (1 / (((n + 1 : ℕ) : ℝ) - 1)) / qd (n + 1) :=
      eq_div_of_mul_eq hqne hpow
    rw [hstep, hqdef]
    field_simp
  have hreal : (lamc (n + 1) * qd (n + 1) ^ n) /
      ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)) *
        (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1))) = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [hnum]; field_simp
  exact_mod_cast hreal

private lemma psiK_sub_single {n : ℕ} {u v : Fin (n + 1) → ℂ} {j : Fin (n + 1)}
    (hagree : ∀ i, i ≠ j → u i = v i)
    (hu : psiDen n u ≠ 0) (hv : psiDen n v ≠ 0) :
    psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v = psiCoeff n j u v * (v j - u j) := by
  set A : ℂ := ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - u i)
  have hprod_u : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i) = A * (1 - u j) := by
    rw [← mul_prod_erase univ (fun i => 1 - u i) (mem_univ j)]
    dsimp [A]; ring
  have herase_eq : ∏ i ∈ univ.erase j, (1 - v i) = ∏ i ∈ univ.erase j, (1 - u i) :=
    prod_congr rfl fun i hi => by rw [hagree i (ne_of_mem_erase hi)]
  have hprod_v : ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - v i) = A * (1 - v j) := by
    rw [← mul_prod_erase univ (fun i => 1 - v i) (mem_univ j), herase_eq]
    dsimp [A]; ring
  unfold psiK psiCoeff
  change (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - u i)) / psiDen n u -
      (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - v i)) / psiDen n v =
    A / (psiDen n u * psiDen n v) * (v j - u j)
  have hdu : psiDen n u = 1 + A * (1 - u j) := by unfold psiDen; rw [hprod_u]
  have hdv : psiDen n v = 1 + A * (1 - v j) := by unfold psiDen; rw [hprod_v]
  rw [hprod_u, hprod_v]
  field_simp [hu, hv]
  rw [hdu, hdv]
  ring

private lemma psiK_step_lip (n : ℕ) (hd : 2 ≤ n + 1) {C : ℝ}
    (hC : 1 / ((n + 1 : ℕ) : ℝ) < C) :
    ∃ δ : ℝ, 0 < δ ∧
      DifferentiableOn ℂ (psiK (n := n) (𝕜 := ℂ)) (ball (fun _ => ((pN n : ℝ) : ℂ)) δ) ∧
      ∀ u ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ, ∀ v ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
        ‖psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v‖ ≤
          C * ∑ i : Fin (n + 1), ‖u i - v i‖ := by
  let c₀ : Fin (n + 1) → ℂ := fun _ => ((pN n : ℝ) : ℂ)
  have hden_cont : Continuous (psiDen n) := by
    unfold psiDen
    refine continuous_const.add (continuous_const.mul ?_)
    exact continuous_finsetProd univ fun i _ => continuous_const.sub (continuous_apply i)
  have hden_ne : psiDen n c₀ ≠ 0 := psiDen_neut_ne_zero n hd
  have hev_den : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
      psiDen n p.1 ≠ 0 :=
    (hden_cont.comp continuous_fst).continuousAt.eventually_ne hden_ne
  have hev_coeff : ∀ j : Fin (n + 1),
      ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
        ‖psiCoeff n j p.1 p.2‖ < C := by
    intro j
    have hnum_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        ((lamc (n + 1) : ℝ) : ℂ) * ∏ i ∈ univ.erase j, (1 - p.1 i)) (c₀, c₀) :=
      (continuous_const.mul <| continuous_finsetProd _ fun i _ =>
        continuous_const.sub ((continuous_apply i).comp continuous_fst)).continuousAt
    have hden2_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        psiDen n p.1 * psiDen n p.2) (c₀, c₀) :=
      ((hden_cont.comp continuous_fst).mul (hden_cont.comp continuous_snd)).continuousAt
    have hcoeff_c : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        psiCoeff n j p.1 p.2) (c₀, c₀) :=
      hnum_cont.div hden2_cont (mul_ne_zero hden_ne hden_ne)
    have hcoeff_cont : ContinuousAt (fun p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) =>
        ‖psiCoeff n j p.1 p.2‖) (c₀, c₀) :=
      hcoeff_c.norm
    have hval : ‖psiCoeff n j c₀ c₀‖ = 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [psiCoeff_neut n hd j, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hcoeff_cont.eventually (Iio_mem_nhds (by dsimp only; rwa [hval]))
  have hev_all : ∀ᶠ p : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) in 𝓝 (c₀, c₀),
      psiDen n p.1 ≠ 0 ∧ ∀ j : Fin (n + 1), ‖psiCoeff n j p.1 p.2‖ < C :=
    hev_den.and (eventually_all.mpr hev_coeff)
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ, hball⟩ := hev_all
  have hden_ball : ∀ u ∈ ball c₀ δ, psiDen n u ≠ 0 := fun u hu =>
    (hball (y := (u, u)) (by rw [Prod.dist_eq, max_self]; exact hu)).1
  have hcoeff_ball : ∀ u ∈ ball c₀ δ, ∀ v ∈ ball c₀ δ, ∀ j : Fin (n + 1),
      ‖psiCoeff n j u v‖ ≤ C := fun u hu v hv j =>
    (hball (y := (u, v)) (by rw [Prod.dist_eq]; exact max_lt hu hv)).2 j |>.le
  refine ⟨δ, hδ, ?_, ?_⟩
  · have hprod_diff : Differentiable ℂ (fun q : Fin (n + 1) → ℂ => ∏ i : Fin (n + 1), (1 - q i)) :=
      fun q => (HasFDerivAt.finsetProd fun i _ =>
        (((differentiable_const (1 : ℂ)).fun_sub (differentiable_apply i)) q).hasFDerivAt).differentiableAt
    have hnum_diff : Differentiable ℂ (fun q : Fin (n + 1) → ℂ =>
        ((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)) :=
      (differentiable_const _).fun_mul hprod_diff
    have hden_diff : Differentiable ℂ (psiDen n) :=
      (differentiable_const (1 : ℂ)).fun_add hnum_diff
    have hpsi_eq : (psiK (n := n) (𝕜 := ℂ)) = fun q =>
        (((lamc (n + 1) : ℝ) : ℂ) * ∏ i, (1 - q i)) * (psiDen n q)⁻¹ := by
      funext q; simp [psiK, psiDen, div_eq_mul_inv]
    rw [hpsi_eq]
    exact hnum_diff.differentiableOn.fun_mul (hden_diff.differentiableOn.fun_inv hden_ball)
  · intro u hu v hv
    let hyb : ℕ → Fin (n + 1) → ℂ := fun k i => if (i : ℕ) < k then v i else u i
    have hhyb_mem : ∀ k, hyb k ∈ ball c₀ δ := by
      intro k
      rw [mem_ball, dist_pi_lt_iff hδ]
      intro i
      dsimp [hyb]
      split_ifs
      · exact lt_of_le_of_lt (dist_le_pi_dist v c₀ i) hv
      · exact lt_of_le_of_lt (dist_le_pi_dist u c₀ i) hu
    have hhyb0 : hyb 0 = u := by funext i; simp [hyb]
    have hhybN : hyb (n + 1) = v := by funext i; simp [hyb, i.isLt]
    have htele : psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v =
        ∑ i : Fin (n + 1), (psiK (n := n) (𝕜 := ℂ) (hyb i.1) -
          psiK (n := n) (𝕜 := ℂ) (hyb (i.1 + 1))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => psiK (n := n) (𝕜 := ℂ) (hyb k) -
        psiK (n := n) (𝕜 := ℂ) (hyb (k + 1))) (n + 1)]
      rw [sum_range_sub' (fun k => psiK (n := n) (𝕜 := ℂ) (hyb k)) (n + 1), hhyb0, hhybN]
    rw [htele, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have hagree : ∀ i : Fin (n + 1), i ≠ j → hyb j.1 i = hyb (j.1 + 1) i := by
      intro i hij
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have hiff : (i : ℕ) < j.1 ↔ (i : ℕ) < j.1 + 1 := by omega
      simp [hyb, hiff]
    have hj0 : hyb j.1 j = u j := by simp [hyb]
    have hj1 : hyb (j.1 + 1) j = v j := by simp [hyb]
    rw [psiK_sub_single hagree (hden_ball _ (hhyb_mem j.1)) (hden_ball _ (hhyb_mem (j.1 + 1)))]
    rw [hj0, hj1, norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      (hcoeff_ball _ (hhyb_mem j.1) _ (hhyb_mem (j.1 + 1)) j) (norm_nonneg _)

private def shellSplit {n h : ℕ} : ShellIx n (h + 1) ≃ Fin (n + 1) × ShellIx n h where
  toFun t := match ht : t.1 with
    | [] => absurd (by simpa [ht] using t.2) (Nat.zero_ne_add_one h)
    | i :: l => (i, ⟨l, by have := t.2; simp [ht] at this; exact this⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv t := by
    rcases t with ⟨_ | ⟨i, l⟩, hl⟩
    · simp at hl
    · rfl
  right_inv p := by rcases p with ⟨i, ⟨l, hl⟩⟩; rfl

private lemma extV_cons {n h : ℕ} (x : ShellIx n (h + 1) → ℂ) (i : Fin (n + 1)) :
    (fun δ => extV x (i :: δ)) = extV (fun s : ShellIx n h => x (shellSplit.symm (i, s))) := by
  funext δ
  unfold extV
  by_cases hδ : δ.length = h
  · simp only [List.length_cons, hδ, ↓reduceDIte]
    rfl
  · simp [hδ]

private lemma fullV_ind_lip {n : ℕ} (hd : 2 ≤ n + 1) {C δ : ℝ}
    (hC : 0 < C) (hK : 1 ≤ ((n + 1 : ℕ) : ℝ) * C) (hδ : 0 < δ)
    (hpsi_diff : DifferentiableOn ℂ (psiK (n := n) (𝕜 := ℂ)) (ball (fun _ => ((pN n : ℝ) : ℂ)) δ))
    (hpsi_lip : ∀ u ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
      ∀ v ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ,
      ‖psiK (n := n) (𝕜 := ℂ) u - psiK (n := n) (𝕜 := ℂ) v‖ ≤
        C * ∑ i : Fin (n + 1), ‖u i - v i‖) :
    ∀ h : ℕ, ∀ r : ℝ, 0 < r → (((n + 1 : ℕ) : ℝ) * C) ^ h * r ≤ δ →
      fullV (𝕜 := ℂ) h (extV (neut n h)) = ((pN n : ℝ) : ℂ) ∧
      DifferentiableOn ℂ (fun x : ShellIx n h → ℂ => fullV (𝕜 := ℂ) h (extV x))
        (ball (neut n h) r) ∧
      (∀ x ∈ ball (neut n h) r, ∀ y ∈ ball (neut n h) r,
        ‖fullV (𝕜 := ℂ) h (extV x) - fullV (𝕜 := ℂ) h (extV y)‖ ≤
          C ^ h * ∑ s : ShellIx n h, ‖x s - y s‖) := by
  intro h
  induction h with
  | zero =>
    intro r _ _
    have h0 : ∀ x : ShellIx n 0 → ℂ, fullV (𝕜 := ℂ) 0 (extV x) = x ⟨[], rfl⟩ := by
      intro x; simp [fullV, extV]
    refine ⟨by simp [h0, neut], ?_, ?_⟩
    · simp_rw [h0]
      exact (differentiable_apply (⟨[], rfl⟩ : ShellIx n 0)).differentiableOn
    · intro x _ y _
      let s0 : ShellIx n 0 := ⟨[], rfl⟩
      have huniv : (univ : Finset (ShellIx n 0)) = {s0} := by
        ext s
        simp only [mem_univ, mem_singleton, true_iff]
        exact Subtype.ext (List.eq_nil_of_length_eq_zero s.2)
      rw [h0, h0, huniv, sum_singleton, pow_zero, one_mul]
  | succ h ih =>
    intro r hr hKr
    have hKr' : (((n + 1 : ℕ) : ℝ) * C) ^ h * r ≤ δ := by
      have hpow : (((n + 1 : ℕ) : ℝ) * C) ^ h ≤ (((n + 1 : ℕ) : ℝ) * C) ^ (h + 1) :=
        pow_le_pow_right₀ hK (Nat.le_succ h)
      nlinarith
    obtain ⟨hneut_h, hdiff_h, hlip_h⟩ := ih r hr hKr'
    let restr : Fin (n + 1) → (ShellIx n (h + 1) → ℂ) → (ShellIx n h → ℂ) :=
      fun i x s => x (shellSplit.symm (i, s))
    let G : (ShellIx n (h + 1) → ℂ) → Fin (n + 1) → ℂ :=
      fun x i => fullV (𝕜 := ℂ) h (extV (restr i x))
    have hcomp : ∀ x : ShellIx n (h + 1) → ℂ,
        fullV (𝕜 := ℂ) (h + 1) (extV x) = psiK (n := n) (𝕜 := ℂ) (G x) := by
      intro x
      simp only [fullV, G, restr]
      congr 1; funext i
      rw [extV_cons x i]
    have hrestr_mem : ∀ i, ∀ x ∈ ball (neut n (h + 1)) r, restr i x ∈ ball (neut n h) r := by
      intro i x hx
      rw [mem_ball, dist_pi_lt_iff hr]
      intro s
      exact lt_of_le_of_lt (dist_le_pi_dist x (neut n (h + 1)) (shellSplit.symm (i, s))) hx
    have hG_mem : ∀ x ∈ ball (neut n (h + 1)) r, G x ∈ ball (fun _ => ((pN n : ℝ) : ℂ)) δ := by
      intro x hx
      rw [mem_ball, dist_pi_lt_iff hδ]
      intro i
      rw [dist_eq_norm, ← hneut_h]
      have h1 := hlip_h (restr i x) (hrestr_mem i x hx) (neut n h) (mem_ball_self hr)
      have hne : (univ : Finset (ShellIx n h)).Nonempty :=
        ⟨⟨List.replicate h ⟨0, Nat.succ_pos n⟩, List.length_replicate⟩, mem_univ _⟩
      have hlt : ∑ s : ShellIx n h, ‖restr i x s - neut n h s‖ < ∑ _s : ShellIx n h, r :=
        sum_lt_sum_of_nonempty hne fun s _ => by
          rw [← dist_eq_norm]
          exact lt_of_le_of_lt (dist_le_pi_dist _ _ s) (hrestr_mem i x hx)
      have hcard : ∑ _s : ShellIx n h, r = ((n + 1 : ℕ) : ℝ) ^ h * r := by
        simp [ShellIx]
      have hCh_pos : 0 < C ^ h := pow_pos hC h
      calc ‖G x i - fullV (𝕜 := ℂ) h (extV (neut n h))‖
          ≤ C ^ h * ∑ s : ShellIx n h, ‖restr i x s - neut n h s‖ := h1
        _ < C ^ h * (((n + 1 : ℕ) : ℝ) ^ h * r) := by
            rw [← hcard]; exact mul_lt_mul_of_pos_left hlt hCh_pos
        _ = (((n + 1 : ℕ) : ℝ) * C) ^ h * r := by rw [mul_pow]; ring
        _ ≤ δ := hKr'
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomp]
      have hGn : G (neut n (h + 1)) = fun _ => ((pN n : ℝ) : ℂ) := by
        funext i; exact hneut_h
      rw [hGn, psiK_neut n hd]
    · simp_rw [hcomp]
      have hG_diff : DifferentiableOn ℂ G (ball (neut n (h + 1)) r) := by
        rw [differentiableOn_pi]
        intro i
        have hri : Differentiable ℂ (restr i) :=
          differentiable_pi.mpr fun s => differentiable_apply (shellSplit.symm (i, s))
        exact hdiff_h.comp hri.differentiableOn (fun x hx => hrestr_mem i x hx)
      exact hpsi_diff.comp hG_diff hG_mem
    · intro x hx y hy
      rw [hcomp x, hcomp y]
      have hstep := hpsi_lip (G x) (hG_mem x hx) (G y) (hG_mem y hy)
      have hsum_eq : ∑ i : Fin (n + 1), ∑ s : ShellIx n h, ‖restr i x s - restr i y s‖ =
          ∑ t : ShellIx n (h + 1), ‖x t - y t‖ := by
        rw [← Fintype.sum_prod_type']
        exact Equiv.sum_comp shellSplit.symm (fun t : ShellIx n (h + 1) => ‖x t - y t‖)
      calc ‖psiK (n := n) (𝕜 := ℂ) (G x) - psiK (n := n) (𝕜 := ℂ) (G y)‖
          ≤ C * ∑ i : Fin (n + 1), ‖G x i - G y i‖ := hstep
        _ ≤ C * ∑ i : Fin (n + 1), (C ^ h * ∑ s : ShellIx n h, ‖restr i x s - restr i y s‖) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum fun i _ => hlip_h _ (hrestr_mem i x hx) _ (hrestr_mem i y hy)) hC.le
        _ = C ^ (h + 1) * ∑ t : ShellIx n (h + 1), ‖x t - y t‖ := by
            rw [← mul_sum, ← mul_assoc, ← pow_succ', hsum_eq]

/-- Proof of node `psi_deriv_neut` (`proof/shortening.md:47`). -/
theorem psi_deriv_neut_proof (n : ℕ) : PsiDerivNeutStmt n := by
  intro hd _hK1 σ hσ
  let C : ℝ := dpow n (1 - σ / 8)
  have hd_gt : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hC_pos : 0 < C := by dsimp [C, dpow]; positivity
  have hC_gt : 1 / ((n + 1 : ℕ) : ℝ) < C := by
    dsimp [C, dpow]
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt hd_gt (by linarith)
  have hK_ge : 1 ≤ ((n + 1 : ℕ) : ℝ) * C := by
    have h1 : ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ((n + 1 : ℕ) : ℝ) * C :=
      mul_lt_mul_of_pos_left hC_gt hd_pos
    rw [mul_one_div_cancel hd_pos.ne'] at h1
    exact h1.le
  obtain ⟨δ, hδ, hpsi_diff, hpsi_lip⟩ := psiK_step_lip n hd hC_gt
  refine ⟨1, le_rfl, fun L _ r₀ hr₀ => ?_⟩
  let K : ℝ := ((n + 1 : ℕ) : ℝ) * C
  have hKL_pos : 0 < K ^ L := pow_pos (by positivity) L
  let r₁ : ℝ := min r₀ (δ / K ^ L)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (div_pos hδ hKL_pos)
  have hKr₁ : K ^ L * r₁ ≤ δ := by
    calc K ^ L * r₁ ≤ K ^ L * (δ / K ^ L) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hKL_pos.le
      _ = δ := mul_div_cancel₀ δ hKL_pos.ne'
  obtain ⟨_, hdiff, hlip⟩ := fullV_ind_lip hd hC_pos hK_ge hδ hpsi_diff hpsi_lip L r₁ hr₁_pos hKr₁
  have hCL : C ^ L = dpow n ((1 - σ / 8) * (L : ℝ)) := by
    dsimp [C, dpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    congr 1; ring
  rw [hCL] at hlip
  exact ⟨r₁, hr₁_pos, min_le_left _ _, hdiff, hlip⟩

end CritFPTAS.SCShort
