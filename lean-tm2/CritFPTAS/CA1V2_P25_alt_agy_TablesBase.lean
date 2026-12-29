import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P25_Budget
import CritFPTAS.ConcreteCA1L_W4
import CritFPTAS.ConcreteCA1L_W8

/-!
# CA-1 v2, P25 (altAgy). Helper bounds for local table replay

Elementary spin, W4/W8, stage-factor, move degree accounting, initial table,
and `Used`-site counting bounds supporting `CA1V2_P25_alt_agy_Tables.lean`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy

open Finset AH AH.N.RD8S ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Cut P3.Barrier
open ConcreteCA1.L SCAn.Poisson SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P25 (UnitSpins)

open private P5.marks P5.marks_card P5.mark_need P5.axes P5.total from CritFPTAS.CA1V2_P5

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

namespace Tables
open Classical

/-! ## 1. Elementary spin, W4, W8 and stage-factor bounds -/

def Bounded {d : ℕ} (u : Table d) (b : ℝ) : Prop :=
  ∀ σ, UnitSpins σ → |u σ| ≤ b

private theorem unit_formal {d : ℕ} (s n : ℕ) (I : Finset Site) :
    UnitSpins (formal d s n I) := by
  constructor
  · intro i; simp only [formal]; split_ifs <;> simp
  · intro i j; simp only [formal]; split_ifs <;> simp

private theorem y_le {d : ℕ} (hd : 2 ≤ d) {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 1)
    (hv : 0 ≤ v ∧ v ≤ 1) : |yInc d u v| ≤ 1 := by
  obtain ⟨hp, hq⟩ := pW_mem (d := d) (by omega)
  change |pW d * (1 - u) - v| ≤ 1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem mean_le {d : ℕ} (hd : 2 ≤ d) {u : Table d} {b : ℝ}
    (hu : Bounded u b) (w : WWord d) : |D3.mean w u| ≤ b := by
  let I : Config w := ⟨∅, by rw [mem_indepSets_iff]; exact ⟨empty_subset _, by simp [IsIndep]⟩⟩
  let q := Cat.catWt d (width w) (pins w)
  have hq (c : Config w) : 0 < q c :=
    hcWt_pos (Cat.catGraph d _) (fun v _ => Cat.catLam_pos hd v) c
  have hz : 0 < ∑ c, q c := sum_pos (fun c _ => hq c) ⟨I, mem_univ _⟩
  change |(∑ c, q c * restriction w u c) / ∑ c, q c| ≤ b
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun c _ => ?_)
  rw [abs_mul, abs_of_pos (hq c), mul_comm b]
  exact mul_le_mul_of_nonneg_left (hu _ (unit_formal ..)) (hq c).le

private theorem zeroMean_centered {d : ℕ} (hd : 2 ≤ d) (w : WWord d) (u : Table d) :
    Cat.MeanZero d (width w) (pins w) (fun I => restriction w u I - D3.mean w u) := by
  let I₀ : Config w := ⟨∅, by rw [mem_indepSets_iff]; exact ⟨empty_subset _, by simp [IsIndep]⟩⟩
  let q := Cat.catWt d (width w) (pins w)
  have hq (c : Config w) : 0 < q c :=
    hcWt_pos (Cat.catGraph d _) (fun v _ => Cat.catLam_pos hd v) c
  have hz : 0 < ∑ c, q c := sum_pos (fun c _ => hq c) ⟨I₀, mem_univ _⟩
  unfold Cat.MeanZero D3.mean
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [mul_div_cancel₀ _ hz.ne', sub_self]

private theorem projected_le {d : ℕ} (hd : 2 ≤ d) {u : Table d} {b : ℝ}
    (hu : Bounded u b) (w : WWord d) (y : Site) :
    Bounded (projected w u y) (4 * w4C d * b) := by
  have hm := mean_le hd hu w
  have hb := (abs_nonneg _).trans hm
  have hc := (w4C_spec hd).1
  have hr : ‖fun I : Config w => restriction w u I - D3.mean w u‖ ≤ 2 * b := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun c => ?_
    rw [Real.norm_eq_abs, two_mul]
    exact (abs_sub ..).trans (add_le_add (hu _ (unit_formal ..)) hm)
  have hv : ‖solve w u y‖ ≤ w4C d * (2 * b) :=
    (((w4C_spec hd).2 _ _ _ (zeroMean_centered hd w u)).2 y).trans
      (mul_le_mul_of_nonneg_left hr hc)
  intro σ _
  unfold projected
  dsimp only
  split
  · rw [abs_zero]; positivity
  · refine (abs_sub ..).trans ?_
    exact (add_le_add ((abs_gExt_le (solve w u y) _).trans hv)
      ((abs_gExt_le (solve w u y) _).trans hv)).trans (le_of_eq (by ring))

theorem halfW4 {d : ℕ} (hd : 2 ≤ d) : 1 / 2 ≤ w4C d := by
  let x : ℕ × ℕ := (0, 0)
  let D := (Cat.catSites d 1).erase x
  have hx : x ∈ Cat.catSites d 1 := by simp [x, Cat.catSites]; omega
  have he : Cat.catFree d 1 D = {x} := by
    ext i; by_cases hi : i = x <;> simp [hi, Cat.catFree, D, hx]
  let A : Cat.CatΩ d 1 D := ⟨∅, by rw [mem_indepSets_iff]; exact ⟨empty_subset _, by simp [IsIndep]⟩⟩
  let B : Cat.CatΩ d 1 D := ⟨{x}, by
    rw [mem_indepSets_iff]
    refine ⟨he.ge, fun a ha b hb => ?_⟩
    rw [mem_singleton.mp ha, mem_singleton.mp hb]
    exact (Cat.catGraph d 1).irrefl⟩
  have hAB : A ≠ B := fun e => by
    have heq : (∅ : Finset (ℕ × ℕ)) = {x} := congrArg Subtype.val e
    exact Finset.notMem_empty x (heq.symm ▸ Finset.mem_singleton_self x)
  let μ := Cat.catWt d 1 D
  have hp : ∀ I, 0 < μ I := fun I =>
    hcWt_pos (Cat.catGraph d 1) (fun v _ => Cat.catLam_pos hd v) I
  let W : Cat.CatΩ d 1 D → ℝ := fun I => if I = A then μ B else if I = B then -μ A else 0
  have hz : Cat.MeanZero d 1 D W := by
    unfold Cat.MeanZero
    rw [Fintype.sum_eq_add A B hAB]
    · simp [W, hAB.symm, μ, mul_comm]
    · intro I hI; simp [W, hI.1, hI.2]
  have hn : 0 < ‖W‖ := norm_pos_iff.mpr fun h => by
    have ht := congrFun h A; simp [W, (hp B).ne'] at ht
  obtain ⟨hdc, hb⟩ := (w4C_spec hd).2 1 D W hz
  rw [he, sum_singleton] at hdc
  let u := Cat.w4dec d 1 D (w4L d) W x
  let v := Cat.catP d 1 D x u
  have hv : ‖v‖ ≤ ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun I => ?_
    dsimp only [v, Cat.catP]
    rw [condExp_apply, Real.norm_eq_abs, abs_mul, abs_inv]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    let S := cls (hcAgree (Cat.catGraph d 1) (Cat.catFree d 1 D)) x I
    have hp' : 0 < ∑ J ∈ S, μ J := sum_pos (fun J _ => hp J) ⟨I, mem_cls.mpr rfl⟩
    rw [abs_of_pos hp', inv_mul_le_iff₀ hp', sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J _ => ?_)
    rw [abs_mul, abs_of_pos (hp J)]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm u J) (hp J).le
  have ht : ‖W‖ ≤ 2 * (w4C d * ‖W‖) := calc
    _ = ‖u - v‖ := congrArg _ hdc
    _ ≤ ‖u‖ + ‖v‖ := norm_sub_le ..
    _ ≤ _ := by rw [two_mul]; exact add_le_add (hb x) (hv.trans (hb x))
  apply le_of_mul_le_mul_right _ hn
  linarith

private theorem lamc_le_four {d : ℕ} (hd : 2 ≤ d) : lamc d ≤ 4 := by
  by_cases hd2 : d = 2
  · subst hd2; unfold lamc; norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
    have hm0 : (0 : ℝ) < m := by linarith
    have h1 : (1 + (m : ℝ)⁻¹) ^ m ≤ Real.exp 1 := by
      calc (1 + (m : ℝ)⁻¹) ^ m ≤ (Real.exp (m : ℝ)⁻¹) ^ m := by
            gcongr; linarith [Real.add_one_le_exp ((m : ℝ)⁻¹)]
        _ = Real.exp ((m : ℝ) * (m : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_inv_cancel₀ hm0.ne']
    have hexp : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : (1 + (m : ℝ)⁻¹) ≤ 3 / 2 := by
      have : (m : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
      linarith
    have h3 : (m : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, one_div_le_one_div hm0 (by norm_num)]; linarith
    have hlam : lamc (m + 1) = (1 + (m : ℝ)⁻¹) ^ m * (1 + (m : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
      unfold lamc
      push_cast
      have hsub : ((m : ℝ) + 1) - 1 = (m : ℝ) := by ring
      rw [hsub, pow_succ, pow_succ]
      have hdiv : ((m : ℝ) + 1) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by field_simp
      rw [← hdiv, div_pow]
      field_simp
      rw [pow_succ]; ring
    rw [hlam]
    have hp1 : 0 ≤ (1 + (m : ℝ)⁻¹) ^ m := by positivity
    have hp2 : 0 ≤ 1 + (m : ℝ)⁻¹ := by positivity
    have hp3 : 0 ≤ (m : ℝ)⁻¹ := by positivity
    nlinarith [mul_le_mul (h1.trans hexp) h2 hp2 (by norm_num : (0 : ℝ) ≤ 3)]

private theorem avg_expand {ι : Type} [DecidableEq ι] (S : Finset ι) (Y : ι → ℝ) (q : ℝ) :
    (∫ u in (0 : ℝ)..1, ∏ k ∈ S, (u * Y k + q)) =
    ∑ A ∈ S.powerset, 1 / ((A.card : ℝ) + 1) * (∏ k ∈ A, Y k) * q ^ (S.card - A.card) := by
  let f (A : Finset ι) (u : ℝ) := u ^ A.card * (∏ k ∈ A, Y k) * q ^ (S \ A).card
  have he : (fun u : ℝ => ∏ k ∈ S, (u * Y k + q)) =
      (fun u : ℝ => ∑ A ∈ S.powerset, f A u) := by
    funext u
    rw [prod_add (fun k => u * Y k) (fun _ => q)]
    simp only [prod_mul_distrib, prod_const, f]
  rw [he, intervalIntegral.integral_finsetSum (f := f) (fun A _ =>
    (by unfold f; fun_prop : Continuous (f A)).intervalIntegrable _ _)]
  refine sum_congr rfl fun A hA => ?_
  dsimp only [f]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    integral_pow, card_sdiff_of_subset (mem_powerset.mp hA)]
  simp

private theorem success_formula {d : ℕ} (σ : Spins d) (q y : ℕ) (j : Fin (d - 1)) :
    successTail σ q y j =
      (∫ u in (0 : ℝ)..1, ∏ k ∈ univ.erase j, (u * σ.side ⟨q, k⟩ + qd d)) *
        (thetaW d * (rhoW d - 1) * (pd d - σ.a y) - qd d * lamc d * (1 - σ.a y)) := by
  rw [avg_expand _ (fun k => σ.side ⟨q, k⟩), sum_mul]
  unfold successTail
  refine sum_bij' (fun B _ => B.erase j) (fun A _ => insert j A) ?_ ?_ ?_ ?_ ?_
  · intro B _; exact mem_powerset.mpr (erase_subset_erase _ (subset_univ _))
  · intro A _; simp
  · exact fun B hB => insert_erase (mem_filter.mp hB).2
  · intro A hA; exact erase_insert (fun h => notMem_erase _ _ ((mem_powerset.mp hA) h))
  · intro B hB
    have hj := (mem_filter.mp hB).2
    have hn : 0 < B.card := card_pos.mpr ⟨j, hj⟩
    have he : ((univ : Finset (Fin (d - 1))).erase j).card - (B.erase j).card = d - 1 - B.card := by
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    rw [he, show ((B.erase j).card : ℝ) + 1 = B.card by
      exact_mod_cast (show (B.erase j).card + 1 = B.card by rw [card_erase_of_mem hj]; omega)]
    unfold successCoeff
    ring

private theorem affine_side_norm {d : ℕ} (hd : 1 ≤ d) {u a z : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    |u * yInc d a z + qd d| ≤ 1 := by
  have hp : pd d + qd d = 1 := pd_add_qd hd
  have hp0 : 0 ≤ pd d := by unfold pd; positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hy : yInc d a z ≤ pd d := by
    unfold yInc pd
    have hx : 0 ≤ 1 / (d : ℝ) * (1 - a) := mul_nonneg (by positivity) (sub_nonneg.mpr ha.2)
    have hle : 1 / (d : ℝ) * (1 - a) ≤ 1 / (d : ℝ) :=
      mul_le_of_le_one_right (by positivity) (sub_le_self _ ha.1)
    linarith [hz.1]
  have hn : -1 ≤ yInc d a z := by
    unfold yInc
    have hx : 0 ≤ 1 / (d : ℝ) * (1 - a) := mul_nonneg (by positivity) (sub_nonneg.mpr ha.2)
    linarith [hz.1, hz.2]
  have hq : 0 ≤ qd d := by unfold qd; positivity
  by_cases h : 0 ≤ yInc d a z
  · have hup : u * yInc d a z ≤ pd d :=
      (mul_le_mul_of_nonneg_left hy hu.1).trans (mul_le_of_le_one_left hp0 hu.2)
    rw [abs_of_nonneg (add_nonneg (mul_nonneg hu.1 h) hq)]
    linarith
  · have huy : -1 ≤ u * yInc d a z := by
      have hh : -u ≤ u * yInc d a z := by simpa using mul_le_mul_of_nonneg_left hn hu.1
      linarith [hu.2]
    have hhi : u * yInc d a z + qd d ≤ qd d := by
      have hh := mul_nonpos_of_nonneg_of_nonpos hu.1 (le_of_not_ge h)
      linarith
    rw [abs_le]; constructor <;> linarith

private theorem run_sharp {d : ℕ} (hd : 2 ≤ d) (r : D3.Run d) : Bounded r.multiplier 9 := by
  have hθ := (thetaW_pos hd).le
  have hθ1 : thetaW d ≤ 1 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact (thetaW_lt hd).le.trans ((div_le_one (by linarith)).mpr (by linarith))
  have hρ := one_lt_rhoW hd
  have hρ5 : rhoW d ≤ 5 := by linarith [rhoW_le_one_add_lamc hd, lamc_le_four hd]
  have hθρ5 : thetaW d * rhoW d ≤ 5 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hd1pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have h5 : 1 / ((d : ℝ) - 1) * 5 ≤ 5 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hd1pos]; linarith
    exact (mul_le_mul (thetaW_lt hd).le hρ5 (by linarith) (by positivity)).trans h5
  have hq := (qd_pos hd).le
  have hq1 := (qd_lt_one hd).le
  have hl := (lamc_pos hd).le
  have hl4 := lamc_le_four hd
  intro σ hσ
  have hf : |(-1 : ℝ) ^ r.len * (1 - σ.a r.start) * runRatio d (r.pattern σ)| ≤ 1 := by
    obtain ⟨h0, h1⟩ := runRatio_le hd (r.pattern σ)
    have hy : |1 - σ.a r.start| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hσ.1 _).2)]
      exact sub_le_self _ (hσ.1 _).1
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
    exact ((mul_le_of_le_one_left h0 hy).trans h1).trans (pow_le_one₀ hθ hθ1)
  unfold Run.multiplier
  dsimp only
  cases he : r.label with
  | some j =>
    rw [abs_mul, success_formula, abs_mul]
    have hint : |∫ u in (0 : ℝ)..1, ∏ k ∈ univ.erase j,
        (u * σ.side ⟨r.pos (r.len + 1), k⟩ + qd d)| ≤ 1 := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => ∏ k ∈ univ.erase j, (u * σ.side ⟨r.pos (r.len + 1), k⟩ + qd d))
        (a := 0) (b := 1) (C := 1) ?_).trans (by norm_num)
      intro u hu
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
      have hu' : u ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hu
      exact affine_side_norm (by omega) ⟨hu'.1.le, hu'.2⟩ (hσ.1 _) (hσ.2 _ k)
    have hdif : |pd d - σ.a (r.pos (r.len + 2))| ≤ 1 := by
      have hp0 : 0 ≤ pd d := by unfold pd; positivity
      have hp1 : pd d ≤ 1 := by
        have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
        exact (div_le_one (by linarith)).mpr (by linarith)
      rw [abs_le]; constructor <;> linarith [(hσ.1 (r.pos (r.len + 2))).1, (hσ.1 (r.pos (r.len + 2))).2]
    have ha : |thetaW d * (rhoW d - 1) * (pd d - σ.a (r.pos (r.len + 2)))| ≤ 5 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hθ (by linarith))]
      exact (mul_le_of_le_one_right (mul_nonneg hθ (by linarith)) hdif).trans (by nlinarith)
    have hb : |qd d * lamc d * (1 - σ.a (r.pos (r.len + 2)))| ≤ 4 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq hl),
        abs_of_nonneg (sub_nonneg.mpr (hσ.1 _).2)]
      have h1 : qd d * lamc d * (1 - σ.a (r.pos (r.len + 2))) ≤ qd d * lamc d :=
        mul_le_of_le_one_right (mul_nonneg hq hl) (sub_le_self _ (hσ.1 _).1)
      have h2 : qd d * lamc d ≤ lamc d := mul_le_of_le_one_left hl hq1
      linarith
    have hc : |thetaW d * (rhoW d - 1) * (pd d - σ.a (r.pos (r.len + 2))) -
        qd d * lamc d * (1 - σ.a (r.pos (r.len + 2)))| ≤ 9 :=
      (abs_sub _ _).trans (by linarith)
    have htail : |∫ u in (0 : ℝ)..1, ∏ k ∈ univ.erase j,
        (u * σ.side ⟨r.pos (r.len + 1), k⟩ + qd d)| *
        |thetaW d * (rhoW d - 1) * (pd d - σ.a (r.pos (r.len + 2))) -
          qd d * lamc d * (1 - σ.a (r.pos (r.len + 2)))| ≤ 9 := by
      simpa using mul_le_mul hint hc (abs_nonneg _) (by norm_num)
    simpa using mul_le_mul hf htail (by positivity) (by norm_num)
  | none =>
    dsimp only
    split
    · exact (y_le hd (hσ.1 _) (hσ.1 _)).trans (by norm_num)
    · have ha : |aFac d (σ.blocked (r.pos r.len))| ≤ 5 := by
        cases hbl : σ.blocked (r.pos r.len)
        · simp only [aFac, Bool.false_eq_true, ↓reduceIte, mul_one, add_sub_cancel]
          rw [abs_of_nonneg (mul_nonneg hθ (by linarith))]; exact hθρ5
        · simp only [aFac, ↓reduceIte, mul_zero, add_zero, mul_one]
          rw [abs_of_nonneg hθ]; linarith
      have hpath : |σ.path (r.pos r.len) r.dir| ≤ 1 := y_le hd (hσ.1 _) (hσ.1 _)
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * 5 * 1 :=
            mul_le_mul (mul_le_mul hf ha (abs_nonneg _) (by norm_num)) hpath
              (abs_nonneg _) (by norm_num)
        _ ≤ 9 := by norm_num

theorem pair_run_cap {d : ℕ} (hd : 2 ≤ d) (rs : List (D3.Run d)) (hr : rs.length ≤ 2) :
    Bounded (runProduct rs).mul 81 := by
  intro σ hσ
  change |(rs.map fun r => r.multiplier σ).prod| ≤ 81
  have hpow : |(rs.map fun r => r.multiplier σ).prod| ≤ (9 : ℝ) ^ rs.length := by
    clear hr
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ']
      exact mul_le_mul (run_sharp hd r σ hσ) ih (abs_nonneg _) (by norm_num)
  exact hpow.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr).trans (by norm_num))

/-! ## 2. Envelope, primary and step bounds -/

def envelope {d : ℕ} (σ : Spins d) (f : D3.Factor d) : ℝ :=
  |f.mul σ| * (2 * (d : ℝ)) ^ f.forward.length

theorem env_mul {d : ℕ} (σ : Spins d) (f g : D3.Factor d) :
    envelope σ (f.times g) = envelope σ f * envelope σ g := by
  simp only [envelope, D3.Factor.times, abs_mul, List.length_append, pow_add]; ring

theorem env_nn {d : ℕ} (σ : Spins d) (f : D3.Factor d) : 0 ≤ envelope σ f := by
  unfold envelope; positivity

private theorem abs_list {α : Type} {b : ℝ} (f : α → ℝ) (h : ∀ a, |f a| ≤ b) (xs : List α) :
    |(xs.map f).prod| ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ']
    exact mul_le_mul (h _) ih (abs_nonneg _) ((abs_nonneg _).trans (h a))

private theorem forward_cap {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ) (y : ℕ × FM) :
    |σ.forward y| ≤ 2 * (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hf : |fPiv d (σ.a y.1) (σ.a (y.1 + 1))| ≤ 1 := y_le hd (hs.1 _) (hs.1 _)
  unfold Spins.forward
  dsimp only
  split
  · exact hf.trans (by linarith)
  · have hz : |∑ j, σ.side ⟨y.1, j⟩| ≤ (d : ℝ) - 1 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun j _ => y_le hd (hs.1 y.1) (hs.2 y.1 j)).trans ?_
      simp [Nat.cast_sub (by omega : 1 ≤ d)]
    refine (abs_sub ..).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1)]
    nlinarith

private theorem erase_le {α : Type} [BEq α] [LawfulBEq α] (ys xs : List α) :
    (ys.foldl List.erase xs).length ≤ xs.length := by
  induction ys generalizing xs with
  | nil => exact le_rfl
  | cons y ys ih => exact (ih (xs.erase y)).trans List.erase_sublist.length_le

theorem eval_le_env {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ)
    (f : D3.Factor d) : |f.eval σ| ≤ envelope σ f := by
  have hsides := abs_list σ.side (fun y => y_le hd (hs.1 y.piv) (hs.2 y.piv y.lab)) f.sides
  rw [one_pow] at hsides
  have hf := abs_list σ.forward (forward_cap hd hs) f.forward
  simp only [D3.Factor.eval, abs_mul, envelope]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hsides) hf (abs_nonneg _) (abs_nonneg _)

theorem env_le {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ)
    (f : D3.Factor d) (st : WSt d) : |f.multiplier st σ| ≤ envelope σ f := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsides := abs_list σ.side (fun y => y_le hd (hs.1 y.piv) (hs.2 y.piv y.lab))
    ((keptSides st).foldl List.erase f.sides)
  rw [one_pow] at hsides
  have hf := abs_list σ.forward (forward_cap hd hs)
    ((keptForward st).foldl List.erase f.forward)
  simp only [D3.Factor.multiplier, D3.Factor.eval, abs_mul, envelope]
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hsides)
    (hf.trans (pow_le_pow_right₀ (by linarith) (erase_le _ _))) (abs_nonneg _) (abs_nonneg _)

theorem expose_le {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} {u : Table d} {b : ℝ}
    (st : WSt d) (hu : |u σ| ≤ b) : envelope σ (expose st u) ≤ b * (2 * (d : ℝ)) := by
  have h : (expose st u).forward.length ≤ 1 := by cases st <;> simp [expose, keptForward]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine mul_le_mul hu ?_ (by positivity) ((abs_nonneg _).trans hu)
  simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * (d : ℝ)) h

private theorem single_coeff {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    |singletonCoeff d k| ≤ 4 * (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq := qd_pos hd
  have hl := lamc_pos hd
  unfold singletonCoeff
  split
  · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ (d : ℝ) - 1),
      abs_of_pos hl, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (mul_nonneg (by linarith) hl.le)
      (pow_le_one₀ hq.le (qd_lt_one hd).le)).trans (by nlinarith [lamc_le_four hd])
  · rw [abs_zero]; positivity

private theorem env_chain {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ)
    (i : ℕ) (e f b : ℝ) (he : |e| ≤ b) (ha : |f + ((d : ℝ) - 1) * e| ≤ b) (es : List (Ev d)) :
    envelope σ (chain i e f es) ≤ 4 * d * b := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb := (abs_nonneg _).trans he
  let a := f + ((d : ℝ) - 1) * e
  let c := a / (2 * (d : ℝ))
  have hc : |c| ≤ b := by
    unfold c
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * (d : ℝ))]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans ha
  have hp (p) (dir) : |σ.path p dir| ≤ 1 := y_le hd (hs.1 _) (hs.1 _)
  have hh (y : ℝ) (hy : |y| ≤ 2 * b) : |y| * (2 * (d : ℝ)) ≤ 4 * d * b :=
    (mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 2 * (d : ℝ))).trans (le_of_eq (by ring))
  unfold chain
  dsimp only
  split
  · rw [envelope, List.length_singleton, pow_one]
    exact hh _ ((abs_sub ..).trans (by change |e| + |c| ≤ _; linarith))
  · rename_i js bk fw tail
    have hv (q : Bool) (dir) : |if q then σ.path i dir else 1| ≤ 1 := by
      split
      · exact hp _ _
      · simp
    simp only [envelope, singletonFactor, List.length_nil, pow_zero, mul_one, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hv _ _)).trans
      ((mul_le_of_le_one_right (by positivity) (hv _ _)).trans
        ((mul_le_mul hc (single_coeff hd _) (abs_nonneg _) hb).trans (le_of_eq (mul_comm ..))))
  · simp only [envelope, List.length_singleton, pow_one]
    apply hh; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · simp only [envelope, List.length_singleton, pow_one, abs_neg]
    apply hh; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  · simp only [envelope, Pi.zero_apply, abs_zero, zero_mul]; positivity

def primaryPrice (d : ℕ) : ℝ := 4 * (d : ℝ) * max 1 (w4C d)

def stepCap (d : ℕ) : ℝ := 1296 * (d : ℝ) ^ 3 * max 1 (w4C d)

theorem stepCap_one {d : ℕ} (hd : 2 ≤ d) : 1 ≤ stepCap d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (1 : ℝ) ≤ max 1 (w4C d) := le_max_left _ _
  unfold stepCap
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hd' 3]

theorem env_primary {d : ℕ} (hd : 2 ≤ d) {σ : Spins d} (hs : UnitSpins σ)
    (w : WWord d) {u : Table d} {b : ℝ} (hu : Bounded u b) (es : List (Ev d)) :
    envelope σ (primary w u es) ≤ primaryPrice d * b := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hm := mean_le hd hu w
  have hb := (abs_nonneg _).trans hm
  have ht : 4 * (d : ℝ) * b ≤ primaryPrice d * b :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hb
  have hf (f : FM) : |outgoing d f| ≤ d := by
    cases f <;> simp only [outgoing, abs_neg, abs_one, abs_of_pos hd1] <;> linarith
  have pair (e : Ev d) (c : ℝ) (xs : List (Side d)) (hc : |c| ≤ d) :
      envelope σ (pairFactor w u e c xs) ≤ primaryPrice d * b := by
    simp only [envelope, pairFactor, List.length_nil, pow_zero, mul_one, abs_mul]
    have hp := projected_le hd hu w ((leaf w e).getD (0, 0)) σ hs
    refine (mul_le_mul hc hp (abs_nonneg _) (by positivity)).trans ?_
    unfold primaryPrice
    have h : w4C d * ((d : ℝ) * b) ≤ max 1 (w4C d) * ((d : ℝ) * b) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  have he : |D3.mean w u / ((d : ℝ) - 1)| ≤ b := by
    rw [abs_div, abs_of_pos hd1]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hm
  have ha : 0 + ((d : ℝ) - 1) * (D3.mean w u / ((d : ℝ) - 1)) = D3.mean w u := by field_simp; ring
  have h0 : |(1 : ℝ)| ≤ d := by rw [abs_one]; linarith
  unfold primary
  split
  · exact (expose_le hd _ (hu _ hs)).trans (le_trans (by nlinarith) ht)
  · exact (env_chain hd hs _ _ _ b he (by rw [ha]; exact hm) _).trans ht
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact (env_chain hd hs _ _ _ b (by simpa using hb) (by simpa using hm) _).trans ht
  · simp only [envelope, List.length_singleton, pow_one]
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2 * (d : ℝ))).trans
      (le_trans (by nlinarith) ht)
  · exact pair _ _ _ h0
  · exact pair _ _ _ h0
  · exact pair _ _ _ (hf _)
  · exact pair _ _ _ (hf _)
  · simp [envelope]; exact (hu _ hs).trans (le_trans (by nlinarith) ht)
  · simp only [envelope, List.length_nil, pow_zero, mul_one, abs_mul]
    exact (mul_le_mul (hf _) (hu _ hs) (abs_nonneg _) (by positivity)).trans (le_trans (by nlinarith) ht)
  · simp [envelope]; exact (hu _ hs).trans (le_trans (by nlinarith) ht)
  · simp only [envelope, List.length_nil, pow_zero, mul_one, abs_mul]
    exact (mul_le_mul (hf _) (hu _ hs) (abs_nonneg _) (by positivity)).trans (le_trans (by nlinarith) ht)
  · simp only [envelope, Pi.zero_apply, abs_zero, zero_mul]; exact le_trans (by positivity) ht

/-! ## 3. Move degree and run-count accounting -/

def prepaid {d : ℕ} (f : WWord d → ℕ) (j : Bool) (b : Item d) : ℕ :=
  match j, b with
  | true, .wd w => f w
  | _, _ => 0

def ScalarStage {d : ℕ} (v : WWord d) (es : List (Ev d)) (u : WWord d) : Prop :=
  (∃ x, v.st = .U1 x ∧ es = [.rowB0, .sM] ∧ u.st = .CD x.piv) ∨
  (∃ i, v.st = .U2 i .F ∧ es = [.rowC0, .sM] ∧ u.st = .CD i) ∨
  (∃ i, v.st = .U2 i .M ∧ es = [.rowC0] ∧ u.st = .CD i)

structure StepInfo {d : ℕ} (b : Item d) (v : WWord d) (c : Item d) (u : WWord d)
    (l r : Bool) (es : List (Ev d)) (rs : List (D3.Run d)) : Prop where
  left : l = true → ∃ y, b = .wd y
  right : r = true → ∃ y, c = .wd y
  deg : u.deg = v.deg + prepaid (·.deg) l b + prepaid (·.deg) r c
  bare : u.st.cdPiv.isSome → l = false ∧ r = false ∧ rs = [] ∧ ScalarStage v es u

theorem move_runs_le_two {d g : ℕ} {w : List (Item d)} {m : Move d}
    (hm : m ∈ moves g w) : m.runs.length ≤ 2 := by
  have h := (Coordinates.move_focus (l := ⟨w, fun _ _ => 1, []⟩) hm).2.2
  obtain ⟨B, hB, ho⟩ := Option.bind_eq_some_iff.mp h
  unfold Move.runs
  rw [hB]
  cases B with
  | fin _ _ _ _ => simp
  | tp _ => simp
  | tm _ _ => simp
  | pair ev wi xs ls rs tail =>
    simp only [nwBr] at ho
    unfold nwPair at ho
    split at ho
    · simp
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases ho

private theorem no_cd {d : ℕ} {mk : Bool} {s : ℕ} {ord : List (Side d)} {j : Option ℕ}
    {st : WSt d} (h : stOf mk s ord j = some st) : st.cdPiv.isSome = false := by
  unfold stOf at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  split at h
  · split at h
    · cases h; rfl
    · contradiction
  split at h
  · split at h <;> first | contradiction | (cases h; rfl)
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private theorem cl_info {d : ℕ} {b c : Item d} {v u : WWord d} {a : SC.Phi.Rec d}
    {xs : List (Side d)} {l r : Bool} {es : List (Ev d)} {rs : List (D3.Run d)}
    (ha : a.deg = v.deg) (hy : clNew b a v.mrk xs l r c = some (.wd u)) :
    StepInfo b v c u l r es rs := by
  unfold clNew at hy
  split at hy
  · cases hy
  dsimp only at hy
  split at hy
  · cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at hy
  · rename_i hno
    obtain ⟨st, hst, h⟩ := Option.map_eq_some_iff.mp hy
    cases Item.wd.inj h
    refine ⟨?_, ?_, ?_, fun hp => Bool.false_ne_true ((no_cd hst).symm.trans hp) |>.elim⟩
    · intro he; cases b <;> simp [jo, he] at hno ⊢
    · intro he; cases c <;> simp [jo, he] at hno ⊢
    · cases b <;> cases c <;> cases l <;> cases r <;>
        simp [jw, SC.Phi.Rec.absorb, prepaid, ha] <;> omega

private theorem applyRun_deg_eq {d : ℕ} (dir : Dir) (a : SC.Phi.Rec d)
    (xs : List (Side d)) (o : ROut d) : (applyRun dir a xs o).1.deg = a.deg := by
  cases dir <;> cases o <;> rfl

private theorem pair_info {d g : ℕ} {b c : Item d} {v u : WWord d} {a : SC.Phi.Rec d}
    {xs : List (Side d)} {ls rs : Option D2.Span} {ev es : List (Ev d)}
    (ha : a.deg = v.deg) (hy : nwPair g b v c a xs ls rs es = some (.wd u)) :
    StepInfo b v c u (jLE es) (jRE es) ev (es.filterMap (runEvent ls rs)) := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some (.wd u))
      (ll : jLE es = isExh o) (rr : jRE es = isExh o') :
      StepInfo b v c u (jLE es) (jRE es) ev (es.filterMap (runEvent ls rs)) := by
    rw [ll, rr]
    simp only [pairNew, applyRun_j] at h
    exact cl_info (by rw [applyRun_deg_eq, applyRun_deg_eq, ha]) h
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl
  · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp o .none h (by simp [jLE, (decRun_L ho).1]) (by simp [jRE, (decRun_L ho).2, isExh])
  · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp .none o h (by simp [jLE, (decRun_R ho).2, isExh]) (by simp [jRE, (decRun_R ho).1])
  · obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o', ho', h⟩ := Option.bind_eq_some_iff.mp h
    exact hp o o' h (by simp [jLE, (decRun_L ho).1, (decRun_R ho').2])
      (by simp [jRE, (decRun_L ho).2, (decRun_R ho').1])
  · cases hy

private theorem ch_fin {d : ℕ} {v : WWord d} {pre es : List (Ev d)} {p : ℕ} {ev wi st mk}
    (h : chBr v pre p es = some (.fin ev wi st mk)) (hn : st.cdPiv.isSome) :
    ev = pre ++ [.sM] ∧ st = .CD p := by
  unfold chBr at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · split at h <;> cases h; contradiction
    · cases h
  all_goals cases h

private theorem fin_cd {d : ℕ} {v u : WWord d} {es ev wi st mk}
    (h : brOf v es = some (.fin ev wi st mk)) (hn : st.cdPiv.isSome) (he : u.st = st) :
    ScalarStage v ev u := by
  unfold brOf at h
  split at h <;> try (cases h <;> contradiction)
  · obtain ⟨hh, ht⟩ := ch_fin h hn; exact Or.inl ⟨_, by assumption, hh, he.trans ht⟩
  · cases h; exact Or.inr (Or.inr ⟨_, by assumption, rfl, he⟩)
  · obtain ⟨hh, ht⟩ := ch_fin h hn; exact Or.inr (Or.inl ⟨_, by assumption, hh, he.trans ht⟩)

theorem move_step_info {d g : ℕ} {w : List (Item d)} {m : Move d} {u : WWord d}
    (hm : m ∈ moves g w) (hu : m.result = .wd u) :
    StepInfo m.left m.word m.right u (jLE m.events) (jRE m.events) m.events m.runs := by
  have h := (Coordinates.move_focus (l := ⟨w, fun _ _ => 1, []⟩) hm).2.2
  rw [hu] at h
  obtain ⟨B, hB, ho⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he, hcl⟩ := brOf_spec hB
  unfold Move.runs
  rw [hB, he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp only [nwBr, Option.some.injEq, Item.wd.injEq] at ho
    subst u
    rw [brEvs, jLE_of_clean hcl, jRE_of_clean hcl]
    exact ⟨by simp, by simp, rfl, fun hn => ⟨rfl, rfl, rfl, fin_cd hB hn rfl⟩⟩
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    exact pair_info (a := evR m.word ev wi) rfl ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases hc : m.right with
      | ob => simp [hc, tpNew] at ho
      | wd y =>
        cases hy : y.st <;> simp [hc, tpNew, hy] at ho <;> subst u <;>
          exact ⟨by simp [jLE, isJL], fun _ => ⟨y, rfl⟩, rfl, by simp [WSt.cdPiv]⟩
    · cases ho
  | tm ev j =>
    simp only [brPre] at hcl
    rw [brEvs, jLE_clean hcl, jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · cases hb : m.left with
      | ob => simp [hb, tmNew] at ho
      | wd y =>
        simp only [hb, tmNew] at ho
        split at ho
        · obtain rfl := Item.wd.inj (Option.some.inj ho)
          exact ⟨fun _ => ⟨y, rfl⟩, by simp [jRE, isJR], rfl, by simp [WSt.cdPiv]⟩
        · cases ho
    · cases ho

theorem finishes_without_join {d g : ℕ} {w : List (Item d)} {m : Move d} {u : WWord d}
    (hm : m ∈ moves g w) (hu : m.result = .wd u)
    (hl : jLE m.events = false) (hr : jRE m.events = false) :
    u.st.unfinished = false := by
  have hf : focus w = some (m.pre, m.left, m.word, m.right, m.post) :=
    (Coordinates.move_focus (l := ⟨w, fun _ _ => 1, []⟩) hm).1
  obtain ⟨he, hv, _⟩ := focus_spec hf
  have h0 : unfinishedAny w = true := List.any_eq_true.mpr ⟨.wd m.word, by rw [he]; simp, hv⟩
  have hw : m.work ∈ (moves g w).map Move.work := List.mem_map_of_mem hm
  rw [exact_stages _ h0] at hw
  obtain ⟨o, ho, he'⟩ := List.mem_filterMap.mp hw
  change o = some m.work at he'
  subst o
  have hp := SC.Phi.N.lemmaT_pot_step ho
  rw [he, Move.work, hu, hl, hr] at hp
  cases hx : u.st.unfinished
  · rfl
  · simp [pot, wrap, Item.free, Item.unf, hv, hx] at hp

theorem bare_bound {d : ℕ} (hd : 2 ≤ d) {l : Layer d} {m : Move d} {w : WWord d} {b : ℝ}
    (hu : Bounded (l.free m.word) b)
    (hl : jLE m.events = false) (hr : jRE m.events = false) (hrs : m.runs = [])
    (hst : ScalarStage m.word m.events w) :
    Bounded ((l.product m).multiplier w.st) b := by
  have hm := mean_le hd hu m.word
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hp : 0 < 2 * (d : ℝ) := by linarith
  intro σ _
  simp only [Layer.product, hl, hr, hrs, Layer.neighbor]
  rcases hst with ⟨x, hw, he, hf⟩ | ⟨i, hw, he, hf⟩ | ⟨i, hw, he, hf⟩ <;>
    simp [hw, he, hf, primary, chain, D3.Factor.multiplier, keptSides, keptForward,
      D3.Factor.eval, D3.Factor.times, runProduct]
  · rw [show D3.mean m.word (l.free m.word) / ((d : ℝ) - 1) -
        ((d : ℝ) - 1) * (D3.mean m.word (l.free m.word) / ((d : ℝ) - 1)) / (2 * d) =
        D3.mean m.word (l.free m.word) / ((d : ℝ) - 1) * (1 - ((d : ℝ) - 1) / (2 * d)) by ring,
      abs_mul]
    have hq : 0 ≤ ((d : ℝ) - 1) / (2 * d) := div_nonneg hd1.le hp.le
    have hq' : ((d : ℝ) - 1) / (2 * d) ≤ 1 := (div_le_one hp).mpr (by linarith)
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
    rw [abs_div, abs_of_pos hd1]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hm
  · rw [abs_div, abs_of_nonneg hp.le]
    exact (div_le_self (abs_nonneg _) (by linarith)).trans hm
  · exact hm

/-! ## 4. Initial table bounds and `Used` counting -/

def B0 (d : ℕ) : ℝ := (4 : ℝ) ^ (d + 1)

theorem B0_ge_one (d : ℕ) : 1 ≤ B0 d :=
  one_le_pow₀ (by norm_num)

private theorem initialVal_le {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (pin : Bool) :
    |D2.initialVal d a pin| ≤ 2 := by
  cases pin with
  | false => simp [D2.initialVal]
  | true =>
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hp0 : 0 < p0 d := by unfold p0; positivity
    have hp1 : p0 d ≤ 1 / 3 := by
      unfold p0; rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
    have hden : 2 / 3 ≤ 1 - p0 d := by linarith
    unfold D2.initialVal
    rw [if_pos rfl, abs_div, abs_of_pos (by linarith : 0 < 1 - p0 d),
      div_le_iff₀ (by linarith : 0 < 1 - p0 d)]
    have hnum : |p0 d - a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith

private theorem armWeight_le {d t : ℕ} (hd : 2 ≤ d) (s : Source d t) (ys : List (ℕ × FM))
    {σ : Spins d} (hσ : UnitSpins σ) (k : Fin t) :
    |armWeight s ys σ k| ≤ if s.transition k = none then 1 else 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : 1 / 2 ≤ qd d := by
    unfold qd; rw [le_div_iff₀ (by linarith)]; linarith
  have hqd_pos : 0 < qd d := by linarith
  have hpd0 : 0 ≤ pd d := by unfold pd; positivity
  have hpd1 : pd d ≤ 1 := by unfold pd; rw [div_le_one (by linarith)]; linarith
  have hp00 : 0 ≤ p0 d := by unfold p0; positivity
  have hp01 : p0 d ≤ 1 := by unfold p0; rw [div_le_one (by linarith)]; linarith
  have harm : ∀ j, |D2.armVal d σ.a k.val j| ≤ 1 := by
    intro j
    rcases j with _ | _ | r
    · simp [D2.armVal]
    · simp [D2.armVal, abs_of_nonneg hp00, hp01]
    · unfold D2.armVal
      dsimp only
      split_ifs
      · rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hpd0]
        have hd1 : |σ.a r - p0 d| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hσ.1 r).1, (hσ.1 r).2]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hpd0 hpd1)).trans hd1
      · simp
  unfold armWeight
  cases ht : s.transition k with
  | none =>
    simp only [if_true]
    split_ifs <;> simp [D2.transitionVal]
  | some j =>
    simp only [reduceCtorEq, if_false]
    split_ifs
    · rw [abs_div, abs_of_pos hqd_pos, div_le_iff₀ hqd_pos]
      linarith [harm j]
    · simp
    · unfold D2.transitionVal
      split_ifs
      · rw [abs_div, abs_of_pos hqd_pos, div_le_iff₀ hqd_pos, abs_mul]
        have hf : |fPiv d (σ.a k.val) (σ.a (k.val + 1))| ≤ 1 := y_le hd (hσ.1 _) (hσ.1 _)
        have hm : |D2.armVal d σ.a k.val j| * |fPiv d (σ.a k.val) (σ.a (k.val + 1))| ≤ 1 :=
          (mul_le_of_le_one_right (abs_nonneg _) hf).trans (harm j)
        linarith
      · simp

private theorem priority_le {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (v : D2.Row d) (e : Letter d × Fin m) : |D2.priority Q v e| ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp00 : 0 ≤ p0 d := by unfold p0; positivity
  have hp01 : p0 d ≤ 1 := by unfold p0; rw [div_le_one (by linarith)]; linarith
  have hnd := Q.node_mem e.2
  have h1 : |Q.node e.2 - p0 d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h2 : ∀ j, |markOf e.1 (D2.sideSlot (slotL e.1) j) - Q.node e.2| ≤ 1 := fun j => by
    unfold markOf; split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  unfold D2.priority
  rw [abs_mul, abs_pow, Finset.abs_prod]
  exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) h1) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => h2 j)

private theorem priorityMean_le {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (v : D2.Row d) (J : Fin d) : |D2.priorityMean Q v J| ≤ 1 := by
  unfold D2.priorityMean
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc ∑ e, |piS Q (fun _ : Fin 1 => J) 0 e * D2.priority Q v e|
      ≤ ∑ e, piS Q (fun _ : Fin 1 => J) 0 e := by
        refine sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (piS_nonneg Q _ _ e)]
        exact mul_le_of_le_one_right (piS_nonneg Q _ _ e) (priority_le hd Q v e)
    _ = 1 := piS_sum (by omega) Q _ _

private theorem sideScalar_le {d : ℕ} (hd : 2 ≤ d) (c : D2.SideChoice) :
    |sideScalar d c| ≤ 4 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqd : 1 / 2 ≤ qd d := by unfold qd; rw [le_div_iff₀ (by linarith)]; linarith
  have hqd_pos : 0 < qd d := by linarith
  have hp00 : 0 ≤ p0 d := by unfold p0; positivity
  have hp01 : p0 d ≤ 1 / 2 := by unfold p0; rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
  have h1p : 1 / 2 ≤ 1 - p0 d := by linarith
  have hinv : |(1 - p0 d)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  unfold sideScalar
  rw [abs_div, abs_of_pos hqd_pos, div_le_iff₀ hqd_pos, abs_mul]
  have h1 : |if c.1 then p0 d else 1| ≤ 1 := by split_ifs <;> simp [abs_of_nonneg hp00]; linarith
  have h2 : |if c.2.isSome then (1 - p0 d)⁻¹ else 1| ≤ 2 := by
    split_ifs
    · exact hinv
    · norm_num
  have h12 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  linarith

private theorem sideVal_le {d : ℕ} (hd : 2 ≤ d) {a z : ℝ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (c : D2.SideChoice) : |D2.sideVal d a z c| ≤ 4 := by
  unfold D2.sideVal
  by_cases hs : D2.selected c
  · rw [if_pos hs]
    have heq : (if c.1 then p0 d else 1) * (if c.2.isSome then (1 - p0 d)⁻¹ else 1) *
        (yInc d a z / qd d) = sideScalar d c * yInc d a z := by
      unfold sideScalar; ring
    rw [heq, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (y_le hd ha hz)).trans (sideScalar_le hd c)
  · rw [if_neg hs]; norm_num

private theorem rowWeight_le {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (s : Source d t)
    (hcen : ∀ k ∈ s.centered, (D2.labels (D2.row s k)).Nonempty)
    (e : Draw d m t) (xs : List (Side d)) {σ : Spins d} (hσ : UnitSpins σ) (k : Fin t) :
    |rowWeight Q s e xs σ k| ≤
      (if (D2.labels (D2.row s k)).Nonempty then 2 * (4 : ℝ) ^ (d - 1)
       else (4 : ℝ) ^ (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card) := by
  unfold rowWeight
  dsimp only
  rw [abs_mul, Finset.abs_prod]
  by_cases hne : (D2.labels (D2.row s k)).Nonempty
  · simp only [hne, ↓reduceIte]
    have hc : |if k ∈ s.centered then D2.priority Q (D2.row s k) (e k) -
        D2.priorityMean Q (D2.row s k) (slotL (e k).1)
        else D2.priorityMean Q (D2.row s k) (slotL (e k).1)| ≤ 2 := by
      split_ifs
      · have h1 := priority_le hd Q (D2.row s k) (e k)
        have h2 := priorityMean_le hd Q (D2.row s k) (slotL (e k).1)
        exact (abs_sub ..).trans (by linarith)
      · exact (priorityMean_le hd Q (D2.row s k) (slotL (e k).1)).trans (by norm_num)
    have hp : ∏ j : Fin (d - 1), |if (⟨k.val, j⟩ : Side d) ∈ xs then sideScalar d (D2.row s k j)
        else D2.sideVal d (σ.a k.val) (σ.z k.val j) (D2.row s k j)| ≤ (4 : ℝ) ^ (d - 1) := by
      calc _ ≤ ∏ _j : Fin (d - 1), (4 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
              split_ifs
              · exact sideScalar_le hd _
              · exact sideVal_le hd (hσ.1 _) (hσ.2 _ _) _
        _ = (4 : ℝ) ^ (d - 1) := by simp
    exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  · rw [if_neg hne]
    have hnc : k ∉ s.centered := fun hc => hne (hcen k hc)
    rw [if_neg hnc, if_neg hne, abs_one, one_mul]
    have hsel : ∀ j : Fin (d - 1), D2.selected (D2.row s k j) = false := fun j => by
      by_contra h
      exact hne ⟨j, mem_filter.mpr ⟨mem_univ _, by simpa using h⟩⟩
    calc ∏ j : Fin (d - 1), |if (⟨k.val, j⟩ : Side d) ∈ xs then sideScalar d (D2.row s k j)
          else D2.sideVal d (σ.a k.val) (σ.z k.val j) (D2.row s k j)|
        ≤ ∏ j : Fin (d - 1), (if (⟨k.val, j⟩ : Side d) ∈ xs then (4 : ℝ) else 1) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
          split_ifs
          · exact sideScalar_le hd _
          · simp [D2.sideVal, hsel j]
      _ = (4 : ℝ) ^ (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem card_xs_hits_le {t d : ℕ} (ks : Finset (Fin t)) (xs : List (Side d)) :
    ∑ k ∈ ks, (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card ≤ xs.length := by
  let S : Finset (Fin t × Fin (d - 1)) :=
    (ks ×ˢ (univ : Finset (Fin (d - 1)))).filter fun p => (⟨p.1.val, p.2⟩ : Side d) ∈ xs
  have hsum : ∑ k ∈ ks, (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card =
      S.card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine sum_congr rfl fun k _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hinj : Set.InjOn (fun p : Fin t × Fin (d - 1) => (⟨p.1.val, p.2⟩ : Side d)) (S : Set _) := by
    intro p₁ _ p₂ _ heq
    have h1 : p₁.1.val = p₂.1.val := congrArg Side.piv heq
    have h2 : p₁.2 = p₂.2 := congrArg Side.lab heq
    exact Prod.ext (Fin.ext h1) h2
  have hmap : Set.MapsTo (fun p : Fin t × Fin (d - 1) => (⟨p.1.val, p.2⟩ : Side d))
      (S : Set _) (xs.toFinset : Set (Side d)) := fun p hp =>
    List.mem_toFinset.mpr (mem_filter.mp hp).2
  exact (card_le_card_of_injOn _ hmap hinj).trans (List.toFinset_card_le xs)

theorem initialTable_le {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (s : Source d t)
    (hcen : ∀ k ∈ s.centered, (D2.labels (D2.row s k)).Nonempty)
    (e : Draw d m t) (z : D2.Span) (xs : List (Side d)) (ys : List (ℕ × FM))
    {σ : Spins d} (hσ : UnitSpins σ) :
    |initialTable Q s e z xs ys σ| ≤
      (if z.1 = 0 ∧ s.initial = true then 2 else 1) * (4 : ℝ) ^ xs.length *
        (4 : ℝ) ^ (d * (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ Used s k).card) := by
  let ks := univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2
  have hinit : |if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1| ≤
      if z.1 = 0 ∧ s.initial = true then 2 else 1 := by
    split_ifs with h1 h2 h3
    · exact initialVal_le hd (hσ.1 0) s.initial
    · cases hs : s.initial
      · simp [D2.initialVal]
      · exact False.elim (h2 ⟨h1, hs⟩)
    · norm_num
    · norm_num
  have hprod : |∏ k ∈ ks, armWeight s ys σ k| * |∏ k ∈ ks, rowWeight Q s e xs σ k| ≤
      (4 : ℝ) ^ xs.length *
        (4 : ℝ) ^ (d * (ks.filter fun k : Fin t => Used s k).card) := by
    rw [← abs_mul, ← Finset.prod_mul_distrib, Finset.abs_prod]
    let f : Fin t → ℝ := fun k =>
      if Used s k then (4 : ℝ) ^ d
      else (4 : ℝ) ^ (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card
    have hpt : ∀ k ∈ ks, |armWeight s ys σ k * rowWeight Q s e xs σ k| ≤ f k := by
      intro k _
      rw [abs_mul]
      have ha := armWeight_le hd s ys hσ k
      have hr := rowWeight_le hd Q s hcen e xs hσ k
      dsimp only [f]
      by_cases hu : Used s k
      · rw [if_pos hu]
        have ha2 : |armWeight s ys σ k| ≤ 2 := ha.trans (by split_ifs <;> norm_num)
        have hr2 : |rowWeight Q s e xs σ k| ≤ 2 * (4 : ℝ) ^ (d - 1) := by
          refine hr.trans ?_
          split_ifs
          · exact le_rfl
          · have hcard : (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card ≤ d - 1 := by
              simpa using card_filter_le (univ : Finset (Fin (d - 1))) _
            exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hcard).trans
              (le_mul_of_one_le_left (by positivity) (by norm_num))
        calc |armWeight s ys σ k| * |rowWeight Q s e xs σ k|
            ≤ 2 * (2 * (4 : ℝ) ^ (d - 1)) := mul_le_mul ha2 hr2 (abs_nonneg _) (by norm_num)
          _ = (4 : ℝ) ^ d := by
              conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
              ring
      · rw [if_neg hu]
        have htr : s.transition k = none := by_contra fun h => hu (Or.inl h)
        have hlb : ¬ (D2.labels (D2.row s k)).Nonempty := fun h => hu (Or.inr h)
        rw [if_pos htr] at ha
        rw [if_neg hlb] at hr
        simpa using mul_le_mul ha hr (abs_nonneg _) zero_le_one
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt).trans ?_
    have hsplit : ∏ k ∈ ks, f k =
        (∏ k ∈ ks.filter (fun k => Used s k), (4 : ℝ) ^ d) *
        (∏ k ∈ ks.filter (fun k => ¬ Used s k),
          (4 : ℝ) ^ (univ.filter fun j : Fin (d - 1) => (⟨k.val, j⟩ : Side d) ∈ xs).card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not ks (fun k => Used s k) f]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => by simp [f, (mem_filter.mp hk).2]
      · refine Finset.prod_congr rfl fun k hk => by simp [f, (mem_filter.mp hk).2]
    rw [hsplit, Finset.prod_const, ← pow_mul, mul_comm, Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4)
      ((sum_le_sum_of_subset (filter_subset _ _)).trans (card_xs_hits_le ks xs))
  have hfilt : ks.filter (fun k : Fin t => Used s k) =
      univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ Used s k := by
    ext k; simp [ks, and_assoc]
  rw [hfilt] at hprod
  unfold initialTable
  change |(if z.1 = 0 then D2.initialVal d (σ.a 0) s.initial else 1) *
      (∏ k ∈ ks, armWeight s ys σ k) * (∏ k ∈ ks, rowWeight Q s e xs σ k)| ≤ _
  rw [abs_mul, abs_mul, mul_assoc, mul_assoc]
  exact mul_le_mul hinit hprod (by positivity) (by split_ifs <;> norm_num)

/-! ## 5. Counting `Used` sites and bounding initial layer / frozen factors -/

private theorem used_mem_marks {d t R : ℕ} {s : Source d t} (hr : 1 ≤ R)
    (hlong : ∀ k : Fin t, ∀ r, s.transition k = some (r + 2) → r < k.val)
    (hneed : ∀ k : Fin t, (∀ j, s.transition k = some j →
        match j with
        | 0 => k.val + 1 ∈ s.need
        | 1 => k.val ∈ s.need
        | r + 2 => Ioc r k.val ⊆ s.need) ∧
      ((∃ j, (D2.row s k j).1 = true) → k.val ∈ s.need))
    {k : Fin t} (hu : Used s k) : k.val ∈ P5.marks R s := by
  rcases hu with htr | hlb
  · cases h : s.transition k with
    | none => exact False.elim (htr h)
    | some j =>
      have hn := (hneed k).1 j h
      rcases j with _ | _ | r
      · have h1 : k.val + 1 ∈ s.need := hn
        exact (P5.mark_need hr h1).2
      · exact (P5.mark_need hr hn).1
      · have hlt := hlong k r h
        exact (P5.mark_need hr (hn (mem_Ioc.mpr ⟨hlt, le_rfl⟩))).1
  · obtain ⟨j, hj⟩ := hlb
    have hsel : D2.selected (D2.row s k j) = true := (mem_filter.mp hj).2
    cases h1 : (D2.row s k j).1
    · cases h2 : (D2.row s k j).2 with
      | none => simp [D2.selected, h1, h2] at hsel
      | some b =>
        refine mem_union_right _ ?_
        have hax : k.val ∈ P5.axes s b :=
          mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, ⟨j, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩, rfl⟩
        cases b
        · exact mem_union_left _ hax
        · exact mem_union_right _ hax
    · exact (P5.mark_need hr ((hneed k).2 ⟨j, h1⟩)).1

theorem restrictSource_props {d t : ℕ} {s : Source d t} (hs : s ∈ D2.sources d t)
    (z : D2.Span) :
    let s' := D4.restrictSource s z
    (∀ k ∈ s'.centered, (D2.labels (D2.row s' k)).Nonempty) ∧
    (∀ k : Fin t, ∀ r, s'.transition k = some (r + 2) → r < k.val) ∧
    (∀ k : Fin t, (∀ j, s'.transition k = some j →
        match j with
        | 0 => k.val + 1 ∈ s'.need
        | 1 => k.val ∈ s'.need
        | r + 2 => Ioc r k.val ⊆ s'.need) ∧
      ((∃ j, (D2.row s' k j).1 = true) → k.val ∈ s'.need)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp only [D4.restrictSource, D2.source, mem_filter] at hk
    obtain ⟨pin, f, e, v, C, rfl, htr, hC⟩ := source_mem hs
    have hkC : k ∈ C := hk.1
    have hkp : k ∈ D2.priorityTimes v := hC hkC
    obtain ⟨j, hj⟩ := (mem_filter.mp hkp).2
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp only [D4.restrictSource, D2.row_source, hk.2, if_true, D2.selected, hj, Bool.or_true]
  · intro k r htr
    simp only [D4.restrictSource, D2.source] at htr
    split_ifs at htr with hin
    exact long_valid hs k htr
  · intro k
    constructor
    · intro j hj
      have hsub : D2.armNeed k.val
          (if D4.inside z k.val = true then (decide ((s.branch k)[0]? = some 1),
            decide ((s.branch k)[1]? = some 1)) else (false, false))
          ((D4.restrictSource s z).transition k) ⊆ (D4.restrictSource s z).need := by
        intro i hi
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, hi⟩))
      rw [hj] at hsub
      rcases j with _ | _ | r
      · exact hsub (by simp [D2.armNeed])
      · exact hsub (by simp [D2.armNeed])
      · intro i hi; exact hsub (mem_union_left _ (mem_union_left _ hi))
    · rintro ⟨j, hj⟩
      refine mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩)
      simp only [D4.restrictSource, D2.row_source] at hj
      simp only [D4.restrictSource, D2.source, D2.requested, D2.sideNeed]
      rw [if_pos ⟨j, hj⟩]
      exact mem_singleton_self _

theorem used_count_le_two_deg {d t R : ℕ} {s : Source d t} (hs : s ∈ D2.sources d t)
    (hr : 1 ≤ R) (z : D2.Span) :
    let s' := D4.restrictSource s z
    (univ.filter fun k : Fin t => Used s' k).card ≤ 2 * P5.total (s'.degree R) := by
  let s' := D4.restrictSource s z
  obtain ⟨-, hlong, hneed⟩ := restrictSource_props hs z
  have hinj : Set.InjOn Fin.val (univ.filter fun k : Fin t => Used s' k : Set (Fin t)) :=
    fun _ _ _ _ h => Fin.ext h
  have hmap : Set.MapsTo Fin.val (univ.filter fun k : Fin t => Used s' k : Set (Fin t))
      (P5.marks R s' : Set ℕ) := fun k hk =>
    used_mem_marks hr hlong hneed (mem_filter.mp hk).2
  exact (card_le_card_of_injOn Fin.val hmap hinj).trans (P5.marks_card s z R)

theorem freeWord_deg_pos_and_used {d t g R : ℕ} {s : Source d t} (hs : s ∈ D2.sources d t)
    (hr : 1 ≤ R) (z : D2.Span) (P : Finset ℕ) (h0P : 0 ∈ P)
    {a : D2.Span} (ha : a ∈ D2.spans g t (D2.support R (D4.restrictSource s z) ∪ P))
    (hdisj : Disjoint P (Icc a.1 a.2)) :
    let s' := D4.restrictSource s z
    let w := D2.freeWord R s' a
    1 ≤ w.deg ∧ a.1 ≠ 0 ∧
    (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k).card ≤ 2 * w.deg := by
  let s' := D4.restrictSource s z
  let U := D2.support R s'
  let C := D2.closeSet g t (U ∪ P)
  obtain ⟨-, hlong, hneed⟩ := restrictSource_props hs z
  obtain ⟨x, hx, heq⟩ := List.mem_map.mp ha
  have ha1 : a.1 = x := (Prod.mk.inj heq).1.symm
  have ha2 : a.2 = D2.runEnd t C x := (Prod.mk.inj heq).2.symm
  have hx_rs : x ∈ D2.runStarts C := (Finset.mem_sort _).mp hx
  have hxC : x ∈ C := (mem_filter.mp hx_rs).1
  have hx_prev : x = 0 ∨ x - 1 ∉ C := (mem_filter.mp hx_rs).2
  have hx_le : x ≤ D2.runEnd t C x := by
    have hx_t : x ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hxC).1)
    have hsat : x ≤ x ∧ Icc x x ⊆ C := ⟨le_rfl, by intro y hy; rw [mem_Icc] at hy; rwa [show y = x by omega]⟩
    exact (Nat.le_findGreatest hx_t hsat)
  have ha_le : a.1 ≤ a.2 := by omega
  have ha1_ne0 : a.1 ≠ 0 := fun h0 =>
    disjoint_left.mp hdisj h0P (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hprev_notC : a.1 - 1 ∉ C := by
    rw [ha1]
    exact hx_prev.resolve_left (by omega)
  have hprev_notU : a.1 - 1 ∉ U := by
    intro hmem
    have hlt : a.1 - 1 < t + 1 := by
      have := mem_range.mp (mem_filter.mp hxC).1; omega
    exact hprev_notC (mem_filter.mpr ⟨mem_range.mpr hlt, a.1 - 1, mem_union_left _ hmem,
      a.1 - 1, mem_union_left _ hmem, le_rfl, le_rfl, by omega⟩)
  have hraw_mem : ∀ i ∈ s'.need, i + R - 1 ∈ D2.raw R s' ∧ (i + R - 1) - R = i - 1 := fun i hi =>
    ⟨mem_biUnion.mpr ⟨i, hi, mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  have hloc_used : ∀ k : Fin t, k.val ∈ Icc a.1 a.2 → Used s' k →
      k.val ∈ (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q - R)) ∪
              (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q + 1 - R)) ∪
              ((univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
                  (D2.axisLabels (D2.row s' k) false).Nonempty).image Fin.val ∪
               (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
                  (D2.axisLabels (D2.row s' k) true).Nonempty).image Fin.val) := by
    intro k hk hu
    have hneed_in : ∀ i ∈ s'.need, (i = k.val ∨ i = k.val + 1) →
        k.val ∈ (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q - R)) ∪
                (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q + 1 - R)) := by
      intro i hi hor
      obtain ⟨hq, hqsub⟩ := hraw_mem i hi
      rcases hor with rfl | rfl
      · have hkm1_U : k.val - 1 ∈ U :=
          mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_, hq, hqsub⟩)))
        have hne : k.val ≠ a.1 := fun heq' => hprev_notU (heq' ▸ hkm1_U)
        have hkm1_in : k.val - 1 ∈ Icc a.1 a.2 := by rw [mem_Icc] at hk ⊢; omega
        exact mem_union_right _ (mem_image.mpr ⟨k.val + R - 1,
          mem_filter.mpr ⟨hq, by rwa [hqsub]⟩, by omega⟩)
      · have hq' : k.val + 1 + R - 1 ∈ D2.raw R s' := hq
        have hqsub' : (k.val + 1 + R - 1) - R = k.val := by omega
        exact mem_union_left _ (mem_image.mpr ⟨k.val + 1 + R - 1,
          mem_filter.mpr ⟨hq', by rwa [hqsub']⟩, hqsub'⟩)
    rcases hu with htr | hlb
    · cases h : s'.transition k with
      | none => exact False.elim (htr h)
      | some j =>
        have hn := (hneed k).1 j h
        rcases j with _ | _ | r
        · exact mem_union_left _ (hneed_in (k.val + 1) hn (Or.inr rfl))
        · exact mem_union_left _ (hneed_in k.val hn (Or.inl rfl))
        · exact mem_union_left _ (hneed_in k.val (hn (mem_Ioc.mpr ⟨hlong k r h, le_rfl⟩)) (Or.inl rfl))
    · obtain ⟨j, hj⟩ := hlb
      have hsel : D2.selected (D2.row s' k j) = true := (mem_filter.mp hj).2
      cases h1 : (D2.row s' k j).1
      · cases h2 : (D2.row s' k j).2 with
        | none => simp [D2.selected, h1, h2] at hsel
        | some b =>
          refine mem_union_right _ ?_
          have hax : (D2.axisLabels (D2.row s' k) b).Nonempty :=
            ⟨j, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          cases b
          · exact mem_union_left _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk, hax⟩, rfl⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk, hax⟩, rfl⟩)
      · exact mem_union_left _ (hneed_in k.val ((hneed k).2 ⟨j, h1⟩) (Or.inl rfl))
  have hcard_used : (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k).card ≤
      2 * (D2.freeWord R s' a).deg := by
    let T_used : Finset ℕ :=
      (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q - R) ∪
        ((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).image (fun q => q + 1 - R)) ∪
       ((univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
          (D2.axisLabels (D2.row s' k) false).Nonempty).image Fin.val ∪
        (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
          (D2.axisLabels (D2.row s' k) true).Nonempty).image Fin.val)
    have hinj : Set.InjOn Fin.val (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k : Set (Fin t)) :=
      fun _ _ _ _ h => Fin.ext h
    have hmap : Set.MapsTo Fin.val
        (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k : Set (Fin t))
        (T_used : Set ℕ) := fun k hk =>
      hloc_used k (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2
    have hA : ∀ b : Bool,
        ((univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
            (D2.axisLabels (D2.row s' k) b).Nonempty).image Fin.val).card ≤
        ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2),
          (D2.axisLabels (D2.row s' k) b).card := fun b =>
      card_image_le.trans <| by
        calc (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
                (D2.axisLabels (D2.row s' k) b).Nonempty).card
            = ∑ _k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
                (D2.axisLabels (D2.row s' k) b).Nonempty), 1 := by simp
          _ ≤ ∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧
                (D2.axisLabels (D2.row s' k) b).Nonempty),
                (D2.axisLabels (D2.row s' k) b).card :=
              sum_le_sum fun k hk => card_pos.mpr (mem_filter.mp hk).2.2
          _ ≤ _ := sum_le_sum_of_subset fun k hk =>
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.1⟩
    have hle : (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k).card ≤ T_used.card :=
      card_le_card_of_injOn Fin.val hmap hinj
    have hT_le : T_used.card ≤
        (((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).card +
          ((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).card) +
        ((∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2),
            (D2.axisLabels (D2.row s' k) false).card) +
          (∑ k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2),
            (D2.axisLabels (D2.row s' k) true).card)) :=
      (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        ((card_union_le _ _).trans (Nat.add_le_add (hA false) (hA true))))
    have hle' := hle.trans hT_le
    change _ ≤ 2 * ((D2.degreeAt R s' a).1 + (D2.degreeAt R s' a).2.1 + (D2.degreeAt R s' a).2.2)
    unfold D2.degreeAt
    dsimp only
    omega
  have hdeg_pos : 1 ≤ (D2.freeWord R s' a).deg := by
    have ha1_in_UP : a.1 ∈ U ∪ P := by
      obtain ⟨u, hu, v, hv, hux, hxv, hvug⟩ := (mem_filter.mp hxC).2
      rw [← ha1] at hux hxv
      rcases lt_or_eq_of_le hux with hlt | rfl
      · exfalso
        have hprev_C : a.1 - 1 ∈ C :=
          mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp hxC).1; omega),
            u, hu, v, hv, by omega, by omega, hvug⟩
        exact hprev_notC hprev_C
      · exact hu
    have ha1_U : a.1 ∈ U := (mem_union.mp ha1_in_UP).resolve_right fun hP =>
      disjoint_left.mp hdisj hP (mem_Icc.mpr ⟨le_rfl, ha_le⟩)
    simp only [U, D2.support, mem_union] at ha1_U
    rcases ha1_U with ((h0 | hraw) | harm) | hside
    · unfold D2.optional at h0; split_ifs at h0 <;> simp at h0; exact False.elim (ha1_ne0 h0)
    · obtain ⟨q, hq, hqeq⟩ := mem_image.mp hraw
      have hpos : 1 ≤ ((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).card :=
        card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, by rw [hqeq]; exact mem_Icc.mpr ⟨le_rfl, ha_le⟩⟩⟩
      change 1 ≤ (D2.degreeAt R s' a).1 + (D2.degreeAt R s' a).2.1 + (D2.degreeAt R s' a).2.2
      unfold D2.degreeAt; dsimp only; omega
    · obtain ⟨k, -, hk⟩ := mem_biUnion.mp harm
      cases htr : s'.transition k with
      | none => rw [htr] at hk; simp [D2.armSites] at hk
      | some j =>
        rw [htr] at hk
        rcases j with _ | _ | r
        · simp only [D2.armSites, mem_singleton] at hk
          have h1 := (hneed k).1 0 htr
          obtain ⟨hq, hqsub⟩ := hraw_mem (k.val + 1) h1
          have hpos : 1 ≤ ((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).card :=
            card_pos.mpr ⟨k.val + 1 + R - 1, mem_filter.mpr ⟨hq,
              by rw [show k.val + 1 + R - 1 - R = a.1 by omega]; exact mem_Icc.mpr ⟨le_rfl, ha_le⟩⟩⟩
          change 1 ≤ (D2.degreeAt R s' a).1 + (D2.degreeAt R s' a).2.1 + (D2.degreeAt R s' a).2.2
          unfold D2.degreeAt; dsimp only; omega
        · simp only [D2.armSites, mem_singleton] at hk
          have h1 := (hneed k).1 1 htr
          obtain ⟨hq, hqsub⟩ := hraw_mem k.val h1
          exact False.elim (hprev_notU (mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_image.mpr ⟨_, hq, by omega⟩)))))
        · simp only [D2.armSites, mem_Icc] at hk
          have hlt := hlong k r htr
          by_cases heq' : a.1 = r
          · have h1 : r + 1 ∈ s'.need := (hneed k).1 (r + 2) htr (mem_Ioc.mpr ⟨by omega, by omega⟩)
            obtain ⟨hq, hqsub⟩ := hraw_mem (r + 1) h1
            have hpos : 1 ≤ ((D2.raw R s').filter fun q => q - R ∈ Icc a.1 a.2).card :=
              card_pos.mpr ⟨r + 1 + R - 1, mem_filter.mpr ⟨hq,
                by rw [show r + 1 + R - 1 - R = a.1 by omega]; exact mem_Icc.mpr ⟨le_rfl, ha_le⟩⟩⟩
            change 1 ≤ (D2.degreeAt R s' a).1 + (D2.degreeAt R s' a).2.1 + (D2.degreeAt R s' a).2.2
            unfold D2.degreeAt; dsimp only; omega
          · exact False.elim (hprev_notU (mem_union_left _ (mem_union_right _
              (mem_biUnion.mpr ⟨k, mem_univ _, by rw [htr]; simp [D2.armSites]; omega⟩))))
    · obtain ⟨k, -, hk⟩ := mem_biUnion.mp hside
      split_ifs at hk with hlb
      · rw [mem_singleton] at hk
        have hmem_used : k ∈ univ.filter (fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k) :=
          mem_filter.mpr ⟨mem_univ _, by rw [← hk]; exact mem_Icc.mpr ⟨le_rfl, ha_le⟩, Or.inr hlb⟩
        have hpos : 1 ≤ (univ.filter fun k : Fin t => k.val ∈ Icc a.1 a.2 ∧ Used s' k).card :=
          card_pos.mpr ⟨k, hmem_used⟩
        omega
      · simp at hk
  exact ⟨hdeg_pos, ha1_ne0, hcard_used⟩

theorem sum_disjoint_filter_le {α : Type*} {xs : List (ℕ × ℕ)}
    (hpw : xs.Pairwise (fun u v => u.2 < v.1)) (A : Finset α) (pos : α → ℕ) (f : α → ℕ) :
    (xs.map fun z => ∑ a ∈ A.filter (fun a => pos a ∈ Icc z.1 z.2), f a).sum ≤ ∑ a ∈ A, f a := by
  have hsum : (xs.map fun z => ∑ a ∈ A.filter (fun a => pos a ∈ Icc z.1 z.2), f a).sum =
      ∑ a ∈ A, (xs.map fun z => if pos a ∈ Icc z.1 z.2 then f a else 0).sum := by
    clear hpw
    induction xs with
    | nil => simp
    | cons z xs ih =>
      rw [List.map_cons, List.sum_cons, ih, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_; simp only [List.map_cons, List.sum_cons]
  rw [hsum]
  refine sum_le_sum fun a _ => ?_
  clear hsum
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.map_cons, List.sum_cons]
    by_cases h : pos a ∈ Icc z.1 z.2
    · rw [if_pos h]
      have hzero : (xs.map fun z' => if pos a ∈ Icc z'.1 z'.2 then f a else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hv
        have hlt := hpw.1 z' hz'
        rw [mem_Icc] at h
        rw [if_neg (by rw [mem_Icc]; omega)]
      omega
    · rw [if_neg h, zero_add]; exact ih hpw.2

theorem prod_disjoint_initialTable_le {d m t : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (s : Source d t) (hcen : ∀ k ∈ s.centered, (D2.labels (D2.row s k)).Nonempty)
    (e : Draw d m t) (zs : List (D2.Span × List (Side d) × List (ℕ × FM)))
    (hpw : (zs.map Prod.fst).Pairwise (fun u v => u.2 < v.1))
    {σ : Spins d} (hσ : UnitSpins σ) :
    |(zs.map fun q => initialTable Q s e q.1 q.2.1 q.2.2 σ).prod| ≤
      (if s.initial = true then 2 else 1) *
        (4 : ℝ) ^ (zs.map fun q => q.2.1.length).sum *
        (4 : ℝ) ^ (d * (univ.filter fun k : Fin t => Used s k).card) := by
  have h1 : |(zs.map fun q => initialTable Q s e q.1 q.2.1 q.2.2 σ).prod| ≤
      (zs.map fun q => if q.1.1 = 0 ∧ s.initial = true then (2 : ℝ) else 1).prod *
      (4 : ℝ) ^ (zs.map fun q => q.2.1.length).sum *
      (4 : ℝ) ^ (d * ((zs.map Prod.fst).map fun z =>
        (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ Used s k).card).sum) := by
    clear hpw
    induction zs with
    | nil => simp
    | cons q zs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, Nat.mul_add, pow_add]
      have hq := initialTable_le hd Q s hcen e q.1 q.2.1 q.2.2 hσ
      have hmul := mul_le_mul hq ih (abs_nonneg _) (by split_ifs <;> positivity)
      exact hmul.trans (le_of_eq (by ring))
  have h2 : (zs.map fun q => if q.1.1 = 0 ∧ s.initial = true then (2 : ℝ) else 1).prod ≤
      if s.initial = true then 2 else 1 := by
    clear h1
    induction zs with
    | nil => split_ifs <;> norm_num
    | cons q zs ih =>
      rw [List.map_cons, List.pairwise_cons] at hpw
      simp only [List.map_cons, List.prod_cons]
      by_cases hq0 : q.1.1 = 0 ∧ s.initial = true
      · rw [if_pos hq0, if_pos hq0.2]
        have hrest : (zs.map fun q' => if q'.1.1 = 0 ∧ s.initial = true then (2 : ℝ) else 1).prod = 1 := by
          apply List.prod_eq_one
          intro r hr
          obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hr
          have hlt := hpw.1 q'.1 (List.mem_map_of_mem hq')
          rw [if_neg (by omega)]
        rw [hrest, mul_one]
      · rw [if_neg hq0, one_mul]; exact ih hpw.2
  have h3 : ((zs.map Prod.fst).map fun z =>
      (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ Used s k).card).sum ≤
      (univ.filter fun k : Fin t => Used s k).card := by
    have heq := sum_disjoint_filter_le hpw (univ.filter fun k : Fin t => Used s k) Fin.val (fun _ => 1)
    have hrew : ((zs.map Prod.fst).map fun z =>
        (univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2 ∧ Used s k).card) =
        ((zs.map Prod.fst).map fun z =>
          ∑ _a ∈ (univ.filter fun k : Fin t => Used s k).filter (fun a => a.val ∈ Icc z.1 z.2), 1) := by
      refine List.map_congr_left fun z _ => ?_
      rw [sum_const, smul_eq_mul, mul_one]
      congr 1; ext k; simp [and_comm]
    rw [hrew]
    simpa [sum_const] using heq
  refine h1.trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.mul_le_mul_left d h3))
    (by positivity) (by split_ifs <;> positivity)

end Tables
end CritFPTAS.CA1V2J.P25.altAgy
end
