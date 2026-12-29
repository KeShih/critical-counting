import CritFPTAS.SCStaticDefs
import CritFPTAS.ScaleHYPM
import CritFPTAS.ScaleDampLemmas
import CritFPTAS.AHULocal

/-!
# SC-STATIC: proved helpers and the proved glue nodes [FINAL], [ABSORB-GLUE]

Design log: `formalization/reports/SCSTATIC-design.md` §4. Sorry-free.

* Augmented-sum algebra: `augLiveSum_mono`, `augLiveSum_add`, `augLiveSum_smul`, `augLiveSum_rho`.
* Elementary bounds: `oddsF_pos`, `oddsF_le_one`, `ordFac_pos`, `ordFac_le_one`, `actG_subcrit`,
  `actH_subcrit`, `actH_supp`, `D0_nonneg`, `Y0_nonneg`, `biasAt_sq_le_one`.
* **[FINAL]** `v9q_of_parts` (`static.md:254`: "Apply (Y3) and Hölder with the higher actual moment
  for the cost `Z`. This proves (V9)"): `Y3Stmt d hd → AbsorbStmt d → AH.V9Hypq d hd`, using HYP-M
  (`hypm`), `AHULocal.dampU_antitone`, `AH.exists_quadrature` and the three-term weighted AM–GM
  `Real.geom_mean_le_arith_mean3_weighted` at weights `1/2, 1/p₀, (p₀−2)/(2p₀)`.
* Bridges: `gibbsMarg_mem`, `biasAt_sq_le_one`, `vertexCost_le_ballSum` (`N[v] ⊆ B(v,1)`),
  `biasCharge_eq_sum` (`𝒴 = Σ_k c(v_{k+1})` on live words, via `AH.pivAt_castSucc`, `AH.bareAt_last`,
  `DirectedProblem.live_bare`).
* **[ABSORB-GLUE]** `absorb_of_parts` (`static.md:245–252`): `TransportStmt d → Y1Stmt d →
  Y6Stmt d → AbsorbStmt d`, with the per-site split `absorb_S`, the scalar absorption
  `absorb_scalar`, `amgm_xi`, `amgm_eps`, `exp_add_le_avg`.

Reused: `AH.augLiveSum`, `AH.postW_nonneg`, `AH.postW_sum`, `AH.exists_quadrature`,
`DirectedProblem.sdl_sandwich_bounds`, `AH.dampU_antitone`, `DeletionTree.Aw_nonneg`,
`DeletionTree.sdl_Avee_nonneg`, `le_liveMax`, `liveMaxFrom_nonneg`, `hypm`, `ScaleMain.DampedMoments`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic

open Finset

/-! ## Augmented sums -/

section aug

variable {V : Type*} [DecidableEq V] {d m : ℕ}

theorem mass_nonneg' (d t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity

theorem augLiveSum_mono (P : DirectedProblem V d) (Qd : AH.Quadrature d m) {F G : AH.AugFn d m}
    (t : ℕ) (h : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w → F t w ρ ≤ G t w ρ) :
    AH.augLiveSum P Qd F t ≤ AH.augLiveSum P Qd G t := by
  unfold AH.augLiveSum
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with hl
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ =>
      mul_le_mul_of_nonneg_left (h w ρ hl) (AH.postW_nonneg Qd w ρ)) (mass_nonneg' d t)
  · exact le_rfl

theorem augLiveSum_add (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (F G : AH.AugFn d m)
    (t : ℕ) :
    AH.augLiveSum P Qd (fun t w ρ => F t w ρ + G t w ρ) t =
      AH.augLiveSum P Qd F t + AH.augLiveSum P Qd G t := by
  unfold AH.augLiveSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => by ring
  · ring

theorem augLiveSum_smul (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (a : ℝ)
    (F : AH.AugFn d m) (t : ℕ) :
    AH.augLiveSum P Qd (fun t w ρ => a * F t w ρ) t = a * AH.augLiveSum P Qd F t := by
  unfold AH.augLiveSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  · ring

open Classical in
/-- A priority-free augmented function: the augmented live sum is the live sum. -/
theorem augLiveSum_rho (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (hd : 2 ≤ d) (f : Fn d)
    (t : ℕ) :
    AH.augLiveSum P Qd (fun t w _ => f t w) t =
      ∑ w : Word d t, (if P.live w then mass d t * f t w else 0) := by
  unfold AH.augLiveSum
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
  · rfl

end aug

/-! ## Elementary bounds on the objects -/

section bounds

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

theorem oddsF_pos (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < oddsF d a := by
  have h : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold oddsF
  exact div_pos (by linarith) (by have := div_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith)

theorem oddsF_le_one (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1) : oddsF d a ≤ 1 := by
  have h : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha0 (by linarith)
  unfold oddsF
  rw [div_le_one (by linarith)]
  linarith

theorem priAt_mem {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (ρ : Fin t → Fin m) (k : Fin t) :
    0 < priAt Qd ρ k ∧ priAt Qd ρ k < 1 :=
  Qd.node_mem _

theorem ordFac_pos (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (z : V) : 0 < ordFac P Qd w ρ z := by
  classical
  unfold ordFac
  refine Finset.prod_pos fun k _ => ?_
  split_ifs
  · exact one_pos
  · refine Finset.prod_pos fun s _ => ?_
    split_ifs
    · exact oddsF_pos hd (priAt_mem Qd ρ k).1.le (priAt_mem Qd ρ k).2
    · exact one_pos

theorem ordFac_le_one (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (z : V) : ordFac P Qd w ρ z ≤ 1 := by
  classical
  unfold ordFac
  refine Finset.prod_le_one₀ (fun k _ => ?_) (fun k _ => ?_)
  · split_ifs
    · exact zero_le_one
    · refine Finset.prod_nonneg fun s _ => ?_
      split_ifs
      · exact (oddsF_pos hd (priAt_mem Qd ρ k).1.le (priAt_mem Qd ρ k).2).le
      · exact zero_le_one
  · split_ifs
    · exact le_rfl
    · refine Finset.prod_le_one₀ (fun s _ => ?_) (fun s _ => ?_)
      · split_ifs
        · exact (oddsF_pos hd (priAt_mem Qd ρ k).1.le (priAt_mem Qd ρ k).2).le
        · exact zero_le_one
      · split_ifs
        · exact oddsF_le_one hd (priAt_mem Qd ρ k).1.le (priAt_mem Qd ρ k).2
        · exact le_rfl

theorem actG_subcrit (hd : 2 ≤ d) : SCPositive.IsSubcrit d (actG P) := by
  classical
  intro z
  unfold actG
  split_ifs
  · exact ⟨(lamc_pos hd).le, le_rfl⟩
  · exact ⟨le_rfl, (lamc_pos hd).le⟩

theorem actH_subcrit (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) : SCPositive.IsSubcrit d (actH P Qd w ρ) := by
  classical
  intro z
  unfold actH
  split_ifs
  · have h1 := ordFac_pos P hd Qd w ρ z
    have h2 := ordFac_le_one P hd Qd w ρ z
    have hl := lamc_pos hd
    exact ⟨by positivity, by nlinarith⟩
  · exact ⟨le_rfl, (lamc_pos hd).le⟩

/-- `supp λ_H ⊆ supp λ_G` (so `π_H ≪ π_G`, and `Irep` is a genuine relative entropy). -/
theorem actH_supp {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m)
    (z : V) (h : actG P z = 0) : actH P Qd w ρ z = 0 := by
  classical
  unfold actG at h
  unfold actH
  by_cases hz : z ∈ P.S
  · rw [if_pos hz] at h
    split_ifs
    · rw [h, zero_mul]
    · rfl
  · rw [if_neg (fun h' => hz h'.1)]

theorem D0_nonneg {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) :
    0 ≤ D0 P Qd w ρ := by
  classical
  unfold D0
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun s _ => ?_
    split
    · exact sq_nonneg _
    · exact le_rfl

theorem Y0_nonneg {t : ℕ} (w : Word d t) : 0 ≤ Y0 P w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end bounds

/-! ## [FINAL]: (Y3) + ABSORB + HYP-M ⇒ (V9) -/

/-- The three-term AM–GM step of [FINAL]: for `x ≥ 0`, `X, Z ≥ 0`, `p > 2` and `γ = (p−2)/(2p)`,
`x² e^{(c₃/2)X + γ c_Z Z} ≤ (x² e^{c₃X})/2 + x^p/p + γ e^{c_Z Z}`. -/
theorem amgm3 {x X Zv c₃ cZ p : ℝ} (hx : 0 ≤ x) (hp : 2 < p) :
    x ^ 2 * Real.exp (c₃ / 2 * X + (p - 2) / (2 * p) * cZ * Zv) ≤
      (1 / 2) * (x ^ 2 * Real.exp (c₃ * X)) + (1 / p) * x ^ p +
        (p - 2) / (2 * p) * Real.exp (cZ * Zv) := by
  have hp0 : 0 < p := by linarith
  set γ := (p - 2) / (2 * p) with hγ
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (by linarith)
  have hw : (1 / 2 : ℝ) + 1 / p + γ = 1 := by rw [hγ]; field_simp; ring
  have h1 : 0 ≤ x ^ 2 * Real.exp (c₃ * X) := by positivity
  have h2 : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  have h3 : 0 ≤ Real.exp (cZ * Zv) := (Real.exp_pos _).le
  have key := Real.geom_mean_le_arith_mean3_weighted (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / p) hγ0 h1 h2 h3 hw
  have e1 : (x ^ 2 * Real.exp (c₃ * X)) ^ (1 / 2 : ℝ) = x * Real.exp (c₃ / 2 * X) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    have : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    rw [this]; congr 1; ring_nf
  have e2 : (x ^ p) ^ (1 / p) = x := by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have e3 : Real.exp (cZ * Zv) ^ γ = Real.exp (γ * cZ * Zv) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [e1, e2, e3] at key
  calc x ^ 2 * Real.exp (c₃ / 2 * X + γ * cZ * Zv)
      = x * Real.exp (c₃ / 2 * X) * x * Real.exp (γ * cZ * Zv) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := key

/-- The numerical last step of [FINAL]. -/
theorem final_numeric {A B Cc N H H' p γ : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ N) (_hB0 : 0 ≤ B)
    (hB : B ≤ H) (_hCc0 : 0 ≤ Cc) (hCc : Cc ≤ N) (hp : 2 < p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hN1 : 1 ≤ N) (hH'1 : 1 ≤ H') (hHH : H ≤ H') :
    1 / 2 * A + 1 / p * B + γ * Cc ≤ N * (3 * H') := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 / p ≤ 1 / 2 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hp0' : 0 ≤ 1 / p := by positivity
  have h1 : 1 / 2 * A ≤ 1 / 2 * N := by linarith
  have h2 : 1 / p * B ≤ 1 / 2 * H' := by
    have : 1 / p * B ≤ 1 / p * H' := mul_le_mul_of_nonneg_left (hB.trans hHH) hp0'
    have : 1 / p * H' ≤ 1 / 2 * H' := mul_le_mul_of_nonneg_right hp1 (by linarith)
    linarith
  have h3 : γ * Cc ≤ 1 / 2 * N := by
    have : γ * Cc ≤ γ * N := mul_le_mul_of_nonneg_left hCc hγ0
    have : γ * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hγ1 (by linarith)
    linarith
  have hNH : N ≤ N * H' := by nlinarith
  have hHN : H' ≤ N * H' := by nlinarith
  linarith

open Classical in
/-- **[FINAL]** (`static.md:254`): "Apply (Y3) and Hölder with the higher actual moment for the
cost `Z`. This proves (V9)." -/
theorem v9q_of_parts {d : ℕ} (hd : 2 ≤ d) (H_y3 : Y3Stmt d hd) (H_abs : AbsorbStmt d) :
    AH.V9Hypq d hd := by
  obtain ⟨m, ⟨Qd⟩⟩ := AH.exists_quadrature d
  obtain ⟨C₀, hC₀, ε₁, hε₁, h3⟩ := H_y3 m Qd
  obtain ⟨ε₀, hε₀, hA⟩ := H_abs m Qd C₀ hC₀
  have hε : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  obtain ⟨c₃, C₃, rb₁, bexp₁, hc₃, h3'⟩ := h3 (min ε₀ ε₁) hε (min_le_right _ _)
  obtain ⟨CA, cZ, CZ, hCA, hcZ, hA'⟩ := hA (min ε₀ ε₁) hε (min_le_left _ _)
  obtain ⟨r, Nf, tab, Cb, p₀, Cm, -, -, hp₀, -, -, hdamp⟩ := hypm hd
  obtain ⟨bexp₀, hbexp⟩ := hdamp (max rb₁ Nf) (le_max_right _ _)
  obtain ⟨a, CH, -, hDM⟩ := hbexp (max bexp₁ bexp₀) (le_max_right _ _)
  have hp₀pos : 0 < p₀ := by linarith
  set γ : ℝ := (p₀ - 2) / (2 * p₀) with hγ
  have hγ0 : 0 < γ := div_pos (by linarith) (by linarith)
  have hγ1 : γ ≤ 1 / 2 := by
    rw [hγ, div_le_iff₀ (by linarith)]; linarith
  set K : ℝ := max CA 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  set c : ℝ := min (c₃ / 2) (γ * cZ) / K with hc
  have hc0 : 0 < c := div_pos (lt_min (by linarith) (mul_pos hγ0 hcZ)) hK0
  set M : ℝ := max (max C₃ CZ) 0 with hM
  set L : ℝ := Real.logb 2 (3 * max CH 1) with hL
  refine ⟨c, M + L, max rb₁ Nf, max bexp₁ bexp₀, hc0, ?_⟩
  intro V _ _ P Dp n hS hVn hD t
  obtain ⟨Z, hZ0, hZm, hZp⟩ := hA' V P Dp n hS hVn hD
  have hY3 := h3' V P Dp n hS hVn hD t
  have hHM := (hDM V P n (fun v => (Dp v : ℝ)) hS hD).1 t
  have hDp : ∀ v, 0 ≤ (Dp v : ℝ) ∧ (Dp v : ℝ) ≤ 2 := fun v => by
    have := P.sdl_sandwich_bounds hD v; constructor <;> linarith [this.1, this.2]
  set Dp' : V → ℝ := fun v => (Dp v : ℝ) with hDp'
  set T := P.toTree hd with hT
  -- the two dampings
  set E : Fn d := fun t w => T.exactA (P.dampStep Dp' (max rb₁ Nf) (max bexp₁ bexp₀)) t w with hE
  set E₁ : Fn d := fun t w => T.exactA (P.dampStep Dp' rb₁ bexp₁) t w with hE₁
  have hEe : ∀ t w, E t w = P.dampU Dp' (max rb₁ Nf) (max bexp₁ bexp₀) t w * T.Aw t w :=
    fun _ _ => rfl
  have hE₁e : ∀ t w, E₁ t w = P.dampU Dp' rb₁ bexp₁ t w * T.Aw t w := fun _ _ => rfl
  have hE0 : ∀ (w : Word d t), P.live w → 0 ≤ E t w := fun w hl => by
    rw [hEe]
    exact mul_nonneg (AH.dampU_antitone P hDp (le_refl _) (le_refl _) t w).1
      (T.Aw_nonneg hd t w hl)
  have hEE₁ : ∀ (w : Word d t), P.live w → E t w ^ 2 ≤ E₁ t w ^ 2 := fun w hl => by
    obtain ⟨h0, h1, -⟩ := AH.dampU_antitone P hDp (le_max_left rb₁ Nf) (le_max_left bexp₁ bexp₀) t w
    rw [hEe, hE₁e, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (sq_nonneg _)
  -- the pointwise bound on live augmented histories
  set X : AH.AugFn d m := fun t w ρ => D0 P Qd w ρ +
      max 0 (Irep P Qd (min ε₀ ε₁) w ρ - C₀ * min ε₀ ε₁ * AH.biasCharge P t w) with hX
  have hX0 : ∀ t w ρ, 0 ≤ X t w ρ := fun t w ρ =>
    add_nonneg (D0_nonneg P Qd w ρ) (le_max_left _ _)
  have hpt : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
      E t w ^ 2 * Real.exp (c * AH.biasCharge P t w) ≤
        (1 / 2) * (E₁ t w ^ 2 * Real.exp (c₃ * X t w ρ)) + (1 / p₀) * E t w ^ p₀ +
          γ * Real.exp (cZ * Z t w ρ) := by
    intro w ρ hl
    have hY := hZp t w ρ hl
    have hXZ : 0 ≤ X t w ρ + Z t w ρ := add_nonneg (hX0 t w ρ) (hZ0 t w ρ)
    have hYK : AH.biasCharge P t w ≤ K * (X t w ρ + Z t w ρ) := by
      have e : D0 P Qd w ρ + Z t w ρ +
          max 0 (Irep P Qd (min ε₀ ε₁) w ρ - C₀ * min ε₀ ε₁ * AH.biasCharge P t w) =
          X t w ρ + Z t w ρ := by rw [hX]; ring
      rw [e] at hY
      exact hY.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hXZ)
    have hexp : c * AH.biasCharge P t w ≤ c₃ / 2 * X t w ρ + γ * cZ * Z t w ρ := by
      have h1 : c * AH.biasCharge P t w ≤ c * (K * (X t w ρ + Z t w ρ)) :=
        mul_le_mul_of_nonneg_left hYK hc0.le
      have h2 : c * (K * (X t w ρ + Z t w ρ)) =
          min (c₃ / 2) (γ * cZ) * (X t w ρ + Z t w ρ) := by
        rw [hc]; field_simp
      have h3 : min (c₃ / 2) (γ * cZ) * (X t w ρ + Z t w ρ) ≤
          c₃ / 2 * X t w ρ + γ * cZ * Z t w ρ := by
        have i1 := mul_le_mul_of_nonneg_right (min_le_left (c₃ / 2) (γ * cZ)) (hX0 t w ρ)
        have i2 := mul_le_mul_of_nonneg_right (min_le_right (c₃ / 2) (γ * cZ)) (hZ0 t w ρ)
        rw [mul_add]; linarith
      linarith
    have hm := amgm3 (x := E t w) (X := X t w ρ) (Zv := Z t w ρ) (c₃ := c₃) (cZ := cZ)
      (hE0 w hl) hp₀
    rw [← hγ] at hm
    calc E t w ^ 2 * Real.exp (c * AH.biasCharge P t w)
        ≤ E t w ^ 2 * Real.exp (c₃ / 2 * X t w ρ + γ * cZ * Z t w ρ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) (sq_nonneg _)
      _ ≤ (1 / 2) * (E t w ^ 2 * Real.exp (c₃ * X t w ρ)) + (1 / p₀) * E t w ^ p₀ +
            γ * Real.exp (cZ * Z t w ρ) := hm
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right (hEE₁ w hl) (Real.exp_pos (c₃ * X t w ρ)).le
          linarith
  -- the HYP-M term
  have hHYP : AH.augLiveSum P Qd (fun t w _ => E t w ^ p₀) t ≤ CH := by
    rw [augLiveSum_rho P Qd hd]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) hHM
    split_ifs with hl
    · refine mul_le_mul_of_nonneg_left ?_ (mass_nonneg' d t)
      have hlv : P.liveP t w := hl
      refine le_trans ?_ (le_liveMax P.liveP _ t w hlv)
      rw [hEe]
      have := Real.rpow_nonneg (mul_nonneg (AH.dampU_antitone P hDp (le_refl (max rb₁ Nf))
        (le_refl (max bexp₁ bexp₀)) t w).1 (T.sdl_Avee_nonneg hd t w)) p₀
      linarith
    · exact mul_nonneg (mass_nonneg' d t) (liveMaxFrom_nonneg _ _ _ t w)
  -- assemble
  have hstep : (∑ w : Word d t, (if P.live w then mass d t * E t w ^ 2 *
        Real.exp (c * AH.biasCharge P t w) else 0)) =
      AH.augLiveSum P Qd (fun t w _ => E t w ^ 2 * Real.exp (c * AH.biasCharge P t w)) t := by
    rw [augLiveSum_rho P Qd hd]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  show (∑ w : Word d t, (if P.live w then mass d t * E t w ^ 2 *
        Real.exp (c * AH.biasCharge P t w) else 0)) ≤ _
  rw [hstep]
  have hsum := augLiveSum_mono P Qd (F := fun t w _ => E t w ^ 2 * Real.exp (c * AH.biasCharge P t w))
    (G := fun t w ρ => (1 / 2) * (E₁ t w ^ 2 * Real.exp (c₃ * X t w ρ)) + (1 / p₀) * E t w ^ p₀ +
      γ * Real.exp (cZ * Z t w ρ)) t hpt
  rw [augLiveSum_add, augLiveSum_add, augLiveSum_smul, augLiveSum_smul, augLiveSum_smul] at hsum
  have hY3' : AH.augLiveSum P Qd (fun t w ρ => E₁ t w ^ 2 * Real.exp (c₃ * X t w ρ)) t ≤
      (2 * (n : ℝ) + 2) ^ C₃ := hY3
  have hZm' := hZm t
  -- numerics
  have hb1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hb2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hPM : 1 ≤ (2 * (n : ℝ) + 2) ^ M := Real.one_le_rpow hb1 (le_max_right _ _)
  have hC3M : (2 * (n : ℝ) + 2) ^ C₃ ≤ (2 * (n : ℝ) + 2) ^ M :=
    Real.rpow_le_rpow_of_exponent_le hb1 ((le_max_left _ _).trans (le_max_left _ _))
  have hCZM : (2 * (n : ℝ) + 2) ^ CZ ≤ (2 * (n : ℝ) + 2) ^ M :=
    Real.rpow_le_rpow_of_exponent_le hb1 ((le_max_right _ _).trans (le_max_left _ _))
  have hH1 : 1 ≤ max CH 1 := le_max_right _ _
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hPL : 3 * max CH 1 ≤ (2 * (n : ℝ) + 2) ^ L := by
    calc 3 * max CH 1 = (2 : ℝ) ^ L := by
          rw [hL, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hb2 hL0
  have hsplit : (2 * (n : ℝ) + 2) ^ (M + L) =
      (2 * (n : ℝ) + 2) ^ M * (2 * (n : ℝ) + 2) ^ L := Real.rpow_add (by linarith) _ _
  have hp1 : 1 / p₀ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp₀pos (by norm_num)]; linarith
  have hS1 : 0 ≤ AH.augLiveSum P Qd (fun t w ρ => E₁ t w ^ 2 * Real.exp (c₃ * X t w ρ)) t := by
    unfold AH.augLiveSum
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact mul_nonneg (mass_nonneg' d t) (Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (AH.postW_nonneg Qd w ρ) (by positivity))
    · exact le_rfl
  have hS2 : 0 ≤ AH.augLiveSum P Qd (fun t w _ => E t w ^ p₀) t := by
    unfold AH.augLiveSum
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs with hl
    · exact mul_nonneg (mass_nonneg' d t) (Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (AH.postW_nonneg Qd w ρ) (Real.rpow_nonneg (hE0 w hl) _))
    · exact le_rfl
  have hS3 : 0 ≤ AH.augLiveSum P Qd (fun t w ρ => Real.exp (cZ * Z t w ρ)) t := by
    unfold AH.augLiveSum
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact mul_nonneg (mass_nonneg' d t) (Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (AH.postW_nonneg Qd w ρ) (Real.exp_pos _).le)
    · exact le_rfl
  refine hsum.trans ?_
  rw [hsplit]
  exact (final_numeric hS1 (hY3'.trans hC3M) hS2 hHYP hS3 (hZm'.trans hCZM) hp₀ hγ0.le hγ1 hPM
    hH1 (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left hPL (by positivity))

/-! ## Bridges: `𝒴` along the departures, `N[v] ⊆ B(v,1)`, `y² ≤ 1` -/

section bridge

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `0 ≤ E_G σ_v ≤ 1`. -/
theorem gibbsMarg_mem (hd : 2 ≤ d) (v : V) : 0 ≤ AH.gibbsMarg P v ∧ AH.gibbsMarg P v ≤ 1 := by
  classical
  unfold AH.gibbsMarg AH.hardcoreProb
  have hZ : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hl := (lamc_pos hd).le
  refine ⟨div_nonneg (Finset.sum_nonneg fun I _ => ?_) hZ.le, (div_le_one hZ).2 ?_⟩
  · split_ifs
    · exact pow_nonneg hl _
    · exact le_rfl
  · unfold Z
    refine Finset.sum_le_sum fun I _ => ?_
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hl _

/-- `y(v)² ≤ 1` (`y = E_Gσ_v − p₀ ∈ [−p₀, 1 − p₀]`). -/
theorem biasAt_sq_le_one (hd : 2 ≤ d) (v : V) : AH.biasAt P v ^ 2 ≤ 1 := by
  obtain ⟨h0, h1⟩ := gibbsMarg_mem P hd v
  have hp0 := AH.p0_pos d
  have hp1 := AH.p0_lt_one (by omega : 1 ≤ d)
  unfold AH.biasAt
  have ha : -1 ≤ AH.gibbsMarg P v - AH.p0 d := by linarith
  have hb : AH.gibbsMarg P v - AH.p0 d ≤ 1 := by linarith
  nlinarith

/-- `N[v] ⊆ B_{G[S]}(v,1)`: the vertex cost is at most the radius-one ball sum of `y²`. -/
theorem vertexCost_le_ballSum (v : V) :
    AH.vertexCost P v ≤ SCClkRows.ballSum P.GS (fun x => AH.biasAt P x ^ 2) 1 v := by
  classical
  unfold AH.vertexCost SCClkRows.ballSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro x hx
  unfold SCClkRows.ballG
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases Finset.mem_insert.1 hx with h | h
  · subst h; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · rw [SimpleGraph.mem_neighborFinset] at h
    exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simp⟩

/-- **`𝒴` along the chronological departures** (`static.md:7`): on a live word,
`𝒴 = Σ_{k} c(v_{k+1})` with `c` the vertex cost. -/
theorem biasCharge_eq_sum : ∀ (t : ℕ) (w : Word d t), P.live w →
    AH.biasCharge P t w = ∑ k : Fin t, AH.vertexCost P (AH.pivAt P w k)
  | 0, w, _ => by simp [AH.biasCharge, cumSum]
  | t + 1, w, hl => by
    classical
    have hw : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hlt : P.live (Fin.tail w) := P.live_of_ext (Fin.tail w) (w 0) (by rw [← hw]; exact hl)
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlt
    obtain ⟨bs, hbs, hcur, -, -⟩ := P.live_bare (Fin.tail w) st hst
    have ih := biasCharge_eq_sum t (Fin.tail w) hlt
    rw [Fin.sum_univ_castSucc]
    simp only [AH.pivAt_castSucc]
    rw [← ih]
    have e1 : AH.biasCharge P (t + 1) w = AH.biasCharge P t (Fin.tail w) +
        (if P.liveP t (Fin.tail w) then (match P.run (Fin.tail w) with
          | some st => AH.vertexCost P st.cur
          | none => 0) else 0) := rfl
    rw [e1, if_pos (show P.liveP t (Fin.tail w) from hlt), hst]
    congr 1
    have hp : AH.pivAt P w (Fin.last t) = bs.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hbs]
    rw [hp, hcur]

end bridge

/-! ## [ABSORB-GLUE]: TRANSPORT + (Y1) + (Y6) ⇒ ABSORB (`static.md:245–252`) -/

/-- `|a||b| ≤ ξa² + b²/(4ξ)`. -/
theorem amgm_xi {a b ξ : ℝ} (hξ : 0 < ξ) : |a| * |b| ≤ ξ * a ^ 2 + b ^ 2 / (4 * ξ) := by
  have h4 : 0 < 4 * ξ := by positivity
  have key : ξ * a ^ 2 + b ^ 2 / (4 * ξ) - |a| * |b| = (2 * ξ * |a| - |b|) ^ 2 / (4 * ξ) := by
    rw [← sq_abs a, ← sq_abs b]; field_simp; ring
  have : 0 ≤ (2 * ξ * |a| - |b|) ^ 2 / (4 * ξ) := div_nonneg (sq_nonneg _) h4.le
  linarith

/-- `K|y||Δ|B ≤ εy²Δ²/2 + K²B²/(2ε)`. -/
theorem amgm_eps {K y Δ B ε : ℝ} (hε : 0 < ε) :
    K * |y| * |Δ| * B ≤ ε * y ^ 2 * Δ ^ 2 / 2 + K ^ 2 / (2 * ε) * B ^ 2 := by
  have h2 : 0 < 2 * ε := by positivity
  have key : ε * y ^ 2 * Δ ^ 2 / 2 + K ^ 2 / (2 * ε) * B ^ 2 - K * |y| * |Δ| * B =
      (ε * |y| * |Δ| - K * B) ^ 2 / (2 * ε) := by
    rw [← sq_abs y, ← sq_abs Δ]; field_simp; ring
  have : 0 ≤ (ε * |y| * |Δ| - K * B) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) h2.le
  linarith

/-- **The per-site case split of `static.md:246`**: with `B_* = Σ_i B_i`, `L = min(B_*, t)`,
`t = εy²`, and the support `|y_i| ≤ K|y(z)|` on `{B_i(z) > 0}`. -/
theorem absorb_S {ι W : Type*} [Fintype ι] [Fintype W] (B : ι → W → ℝ) (y : ι → ℝ) (yz Δ : W → ℝ)
    {K ξ ε : ℝ} (hB0 : ∀ i z, 0 ≤ B i z) (hsupp : ∀ i z, 0 < B i z → |y i| ≤ K * |yz z|)
    (hξ : 0 < ξ) (hε : 0 < ε) (_hK : 0 ≤ K) :
    ∑ i, ∑ z, |y i| * B i z * |Δ z| ≤
      ξ * ∑ i, y i ^ 2 * ∑ z, B i z +
        (1 / (4 * ξ) + 1 / 2) * ∑ z, min (∑ i, B i z) (ε * yz z ^ 2) * Δ z ^ 2 +
          K ^ 2 / (2 * ε) * ∑ z, (∑ i, B i z) ^ 2 := by
  rw [Finset.sum_comm]
  have hswap : ξ * ∑ i, y i ^ 2 * ∑ z, B i z = ∑ z, ξ * ∑ i, B i z * y i ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  set Bs := ∑ i, B i z with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun i _ => hB0 i z
  have hT1 : 0 ≤ ξ * ∑ i, B i z * y i ^ 2 :=
    mul_nonneg hξ.le (Finset.sum_nonneg fun i _ => mul_nonneg (hB0 i z) (sq_nonneg _))
  have hT3 : 0 ≤ K ^ 2 / (2 * ε) * Bs ^ 2 := by positivity
  have hc : 0 ≤ 1 / (4 * ξ) + 1 / 2 := by positivity
  rcases le_or_gt Bs (ε * yz z ^ 2) with hle | hgt
  · rw [min_eq_left hle]
    have h1 : ∑ i, |y i| * B i z * |Δ z| ≤ ∑ i, B i z * (ξ * y i ^ 2 + Δ z ^ 2 / (4 * ξ)) :=
      Finset.sum_le_sum fun i _ => by
        have := amgm_xi (a := y i) (b := Δ z) hξ
        have := mul_le_mul_of_nonneg_left this (hB0 i z)
        linarith [show |y i| * B i z * |Δ z| = B i z * (|y i| * |Δ z|) by ring]
    have h2 : ∑ i, B i z * (ξ * y i ^ 2 + Δ z ^ 2 / (4 * ξ)) =
        ξ * ∑ i, B i z * y i ^ 2 + 1 / (4 * ξ) * (Bs * Δ z ^ 2) := by
      rw [hBs, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : 0 ≤ Bs * Δ z ^ 2 := mul_nonneg hBs0 (sq_nonneg _)
    have h4 : 1 / (4 * ξ) * (Bs * Δ z ^ 2) ≤ (1 / (4 * ξ) + 1 / 2) * (Bs * Δ z ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) h3
    linarith
  · rw [min_eq_right hgt.le]
    have h1 : ∑ i, |y i| * B i z * |Δ z| ≤ ∑ i, K * |yz z| * |Δ z| * B i z :=
      Finset.sum_le_sum fun i _ => by
        rcases (hB0 i z).lt_or_eq with hpos | h0
        · have := mul_le_mul_of_nonneg_right (hsupp i z hpos)
            (mul_nonneg (hB0 i z) (abs_nonneg (Δ z)))
          calc |y i| * B i z * |Δ z| = |y i| * (B i z * |Δ z|) := by ring
            _ ≤ K * |yz z| * (B i z * |Δ z|) := this
            _ = K * |yz z| * |Δ z| * B i z := by ring
        · rw [← h0]; simp
    have h2 : ∑ i, K * |yz z| * |Δ z| * B i z = K * |yz z| * |Δ z| * Bs := by
      rw [hBs, Finset.mul_sum]
    have h3 := amgm_eps (K := K) (y := yz z) (Δ := Δ z) (B := Bs) hε
    have h4 : 0 ≤ ε * yz z ^ 2 * Δ z ^ 2 := by positivity
    have h5 : ε * yz z ^ 2 * Δ z ^ 2 / 2 ≤ (1 / (4 * ξ) + 1 / 2) * (ε * yz z ^ 2 * Δ z ^ 2) := by
      have : 0 ≤ 1 / (4 * ξ) * (ε * yz z ^ 2 * Δ z ^ 2) := by positivity
      linarith
    linarith

/-- **The scalar absorption of `static.md:250–252`** ("Choose `ξ` small first. Then choose `ε`
small … Finally choose `a_0` small"). -/
theorem absorb_scalar {Y D ZT S I Ip Yc Z1 BB K Cξ C₀ C₁ ε κ : ℝ}
    (hY : 0 ≤ Y) (hD : 0 ≤ D) (hZT : 0 ≤ ZT) (hZ1 : 0 ≤ Z1) (hIp : 0 ≤ Ip) (hK : 1 ≤ K)
    (hCξ : 0 ≤ Cξ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hε : 0 < ε)
    (h1 : Y ≤ K * (D + ZT + S))
    (h2 : S ≤ Y / (4 * K) + Cξ * I + (Cξ + K ^ 2 / (2 * ε)) * BB)
    (h3 : BB ≤ ZT + κ * Y) (h4 : I ≤ Ip + C₀ * ε * Yc) (h5 : Yc ≤ C₁ * Y + Z1)
    (h6 : K * Cξ * C₀ * C₁ * ε ≤ 1 / 4) (h7 : K * (Cξ + K ^ 2 / (2 * ε)) * κ ≤ 1 / 4) :
    Yc ≤ (4 * C₁ * K * max 1 Cξ + 1) *
      (D + ((1 + Cξ + K ^ 2 / (2 * ε)) * ZT + (Cξ * C₀ * ε + 1) * Z1) + Ip) := by
  have hK0 : 0 < K := by linarith
  set A := Cξ + K ^ 2 / (2 * ε) with hA
  have hA0 : 0 ≤ A := by positivity
  have hKC : 0 ≤ K * Cξ := by positivity
  have hKCε : 0 ≤ K * Cξ * C₀ * ε := by positivity
  have hKA : 0 ≤ K * A := by positivity
  -- Y ≤ K D + K ZT + K S
  have e0 : K * (D + ZT + S) = K * D + K * ZT + K * S := by ring
  -- K S ≤ Y/4 + K Cξ I + K A BB
  have e1a := mul_le_mul_of_nonneg_left h2 hK0.le
  have e1b : K * (Y / (4 * K) + Cξ * I + A * BB) = Y / 4 + K * Cξ * I + K * A * BB := by
    field_simp
  -- K Cξ I ≤ K Cξ Ip + K Cξ C₀ ε Yc
  have e2a := mul_le_mul_of_nonneg_left h4 hKC
  have e2b : K * Cξ * (Ip + C₀ * ε * Yc) = K * Cξ * Ip + K * Cξ * C₀ * ε * Yc := by ring
  -- K Cξ C₀ ε Yc ≤ (K Cξ C₀ C₁ ε) Y + K Cξ C₀ ε Z1
  have e3a := mul_le_mul_of_nonneg_left h5 hKCε
  have e3b : K * Cξ * C₀ * ε * (C₁ * Y + Z1) =
      (K * Cξ * C₀ * C₁ * ε) * Y + K * Cξ * C₀ * ε * Z1 := by ring
  have e3c := mul_le_mul_of_nonneg_right h6 hY
  -- K A BB ≤ K A ZT + (K A κ) Y
  have e4a := mul_le_mul_of_nonneg_left h3 hKA
  have e4b : K * A * (ZT + κ * Y) = K * A * ZT + (K * A * κ) * Y := by ring
  have e4c := mul_le_mul_of_nonneg_right h7 hY
  have hYb : Y ≤ 4 * (K * D + K * ZT + K * A * ZT + K * Cξ * Ip + K * Cξ * C₀ * ε * Z1) := by
    linarith
  have hYc : Yc ≤ C₁ * (4 * (K * D + K * ZT + K * A * ZT + K * Cξ * Ip + K * Cξ * C₀ * ε * Z1)) +
      Z1 := by
    have := mul_le_mul_of_nonneg_left hYb hC₁
    linarith
  refine hYc.trans ?_
  have hB1 : 0 ≤ max 1 Cξ - 1 := sub_nonneg.2 (le_max_left _ _)
  have hBC : 0 ≤ max 1 Cξ - Cξ := sub_nonneg.2 (le_max_right _ _)
  have hC1K : 0 ≤ 4 * C₁ * K := by positivity
  have key : (4 * C₁ * K * max 1 Cξ + 1) *
        (D + ((1 + A) * ZT + (Cξ * C₀ * ε + 1) * Z1) + Ip) -
      (C₁ * (4 * (K * D + K * ZT + K * A * ZT + K * Cξ * Ip + K * Cξ * C₀ * ε * Z1)) + Z1) =
      4 * C₁ * K * (max 1 Cξ - 1) * D + D + 4 * C₁ * K * (max 1 Cξ - 1) * ZT + ZT +
        4 * C₁ * K * (max 1 Cξ - 1) * (A * ZT) + A * ZT + 4 * C₁ * K * (max 1 Cξ - Cξ) * Ip + Ip +
        4 * C₁ * K * (max 1 Cξ - 1) * (Cξ * C₀ * ε * Z1) + 4 * C₁ * K * max 1 Cξ * Z1 +
        Cξ * C₀ * ε * Z1 := by ring
  have t1 : 0 ≤ 4 * C₁ * K * (max 1 Cξ - 1) * D := mul_nonneg (mul_nonneg hC1K hB1) hD
  have t2 : 0 ≤ 4 * C₁ * K * (max 1 Cξ - 1) * ZT := mul_nonneg (mul_nonneg hC1K hB1) hZT
  have t3 : 0 ≤ 4 * C₁ * K * (max 1 Cξ - 1) * (A * ZT) :=
    mul_nonneg (mul_nonneg hC1K hB1) (mul_nonneg hA0 hZT)
  have t4 : 0 ≤ A * ZT := mul_nonneg hA0 hZT
  have t5 : 0 ≤ 4 * C₁ * K * (max 1 Cξ - Cξ) * Ip := mul_nonneg (mul_nonneg hC1K hBC) hIp
  have t6 : 0 ≤ 4 * C₁ * K * (max 1 Cξ - 1) * (Cξ * C₀ * ε * Z1) :=
    mul_nonneg (mul_nonneg hC1K hB1) (by positivity)
  have t7 : 0 ≤ 4 * C₁ * K * max 1 Cξ * Z1 :=
    mul_nonneg (mul_nonneg hC1K (le_trans zero_le_one (le_max_left _ _))) hZ1
  have t8 : 0 ≤ Cξ * C₀ * ε * Z1 := by positivity
  linarith

/-- `e^{a+b} ≤ (e^{2a} + e^{2b})/2`. -/
theorem exp_add_le_avg (a b : ℝ) :
    Real.exp (a + b) ≤ 1 / 2 * Real.exp (2 * a) + 1 / 2 * Real.exp (2 * b) := by
  have h := sq_nonneg (Real.exp a - Real.exp b)
  have e1 : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_add, e1, e2]
  nlinarith

open Classical in
/-- **[ABSORB-GLUE]** (`static.md:245–252`): "For `B_*(z)≤t_z` bound `a_i|Δ_z|≤ξa_i²+C_ξΔ_z²`. For
`B_*(z)>t_z` use the support `a_i≤4|y(z)|` to bound the whole contribution at `z` by
`t_zΔ_z²+4B_*(z)²/ε`. With `L=min(B_*,t)` in (Y6), the sum is at most
`2ξY_0+C_ξI+(C_ξ+4/ε)Σ_zB_*(z)²`. Choose `ξ` small first. Then choose `ε` small to absorb
`C_ξC_0ε𝒴` using (Y1). Finally choose `a_0` small to absorb the last term of (Y7) … We obtain
`𝒴≤C(D_0+Z+(I−C_0ε𝒴)_+)`." Constants: `K = max CT 1`, `ξ = 1/(4K²)`,
`C_ξ = (1/(4ξ)+1/2)C₆`, `ε₀ = min 1 (1/(4KC_ξC₀C₁+1))`, `κ = 1/(4K(C_ξ+K²/(2ε))+1)`;
`Z = (1+C_ξ+K²/(2ε))Z_T + (C_ξC₀ε+1)Z₁`, `C_A = 4C₁K max(1,C_ξ) + 1`. -/
theorem absorb_of_parts {d : ℕ} (hd : 2 ≤ d) (H_tr : TransportStmt d) (H_y1 : Y1Stmt d)
    (H_y6 : Y6Stmt d) : AbsorbStmt d := by
  intro m Qd C₀ hC₀
  obtain ⟨CT, hCT, hTr⟩ := H_tr m Qd
  obtain ⟨C₁, c₁, Cc₁, hC₁, hc₁, hY1⟩ := H_y1 1
  obtain ⟨C₆, hC₆, hY6⟩ := H_y6
  set K : ℝ := max CT 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have hCTK : CT ≤ K := le_max_left _ _
  set ξ : ℝ := 1 / (4 * K ^ 2) with hξ
  have hξ0 : 0 < ξ := by positivity
  set Cξ : ℝ := (1 / (4 * ξ) + 1 / 2) * C₆ with hCξ
  have hCξ0 : 0 ≤ Cξ := by positivity
  set x₀ : ℝ := K * Cξ * C₀ * C₁ with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  refine ⟨min 1 (1 / (4 * x₀ + 1)), lt_min one_pos (by positivity), fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hεx : K * Cξ * C₀ * C₁ * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * x₀ + 1) := hεle.trans (min_le_right _ _)
    have h2 : x₀ * ε ≤ x₀ * (1 / (4 * x₀ + 1)) := mul_le_mul_of_nonneg_left h1 hx₀0
    have h3 : x₀ * (1 / (4 * x₀ + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have e : K * Cξ * C₀ * C₁ * ε = x₀ * ε := by rw [hx₀]
    linarith
  set y₀ : ℝ := K * (Cξ + K ^ 2 / (2 * ε)) with hy₀
  have hy₀0 : 0 ≤ y₀ := by positivity
  set κ : ℝ := 1 / (4 * y₀ + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hyκ : K * (Cξ + K ^ 2 / (2 * ε)) * κ ≤ 1 / 4 := by
    show y₀ * κ ≤ 1 / 4
    rw [hκ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨cT, CTm, hcT, hTr'⟩ := hTr κ hκ0
  set α₁ : ℝ := 1 + Cξ + K ^ 2 / (2 * ε) with hα₁
  set α₂ : ℝ := Cξ * C₀ * ε + 1 with hα₂
  have hα₁0 : 0 < α₁ := by positivity
  have hα₂0 : 0 < α₂ := by positivity
  set c : ℝ := min (cT / (2 * α₁)) (c₁ / (2 * α₂)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hcα₁ : c * (2 * α₁) ≤ cT := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hcα₂ : c * (2 * α₂) ≤ c₁ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨4 * C₁ * K * max 1 Cξ + 1, c, max CTm Cc₁, by positivity, hc0, ?_⟩
  intro V _ _ P Dp n hS hVn hD
  obtain ⟨ZT, hZT0, hZTm, hZTp⟩ := hTr' V P Dp n hS hVn hD
  obtain ⟨Z₁, hZ₁0, hZ₁m, hZ₁p⟩ := hY1 V P n hS hVn (fun x => AH.biasAt P x ^ 2)
    (fun x => ⟨sq_nonneg _, biasAt_sq_le_one P hd x⟩)
  refine ⟨fun t w ρ => α₁ * ZT t w ρ + α₂ * Z₁ t w, fun t w ρ => ?_, fun t => ?_,
    fun t w ρ hl => ?_⟩
  · exact add_nonneg (mul_nonneg hα₁0.le (hZT0 t w ρ)) (mul_nonneg hα₂0.le (hZ₁0 t w))
  · -- the charge: `e^{c(α₁Z_T+α₂Z₁)} ≤ (e^{c_T Z_T} + e^{c₁Z₁})/2`
    have hpt : ∀ (w : Word d t) (ρ : Fin t → Fin m), P.live w →
        Real.exp (c * (α₁ * ZT t w ρ + α₂ * Z₁ t w)) ≤
          1 / 2 * Real.exp (cT * ZT t w ρ) + 1 / 2 * Real.exp (c₁ * Z₁ t w) := by
      intro w ρ _
      have ha : 2 * (c * α₁ * ZT t w ρ) ≤ cT * ZT t w ρ := by
        have := mul_le_mul_of_nonneg_right hcα₁ (hZT0 t w ρ)
        have e : 2 * (c * α₁ * ZT t w ρ) = c * (2 * α₁) * ZT t w ρ := by ring
        linarith
      have hb : 2 * (c * α₂ * Z₁ t w) ≤ c₁ * Z₁ t w := by
        have := mul_le_mul_of_nonneg_right hcα₂ (hZ₁0 t w)
        have e : 2 * (c * α₂ * Z₁ t w) = c * (2 * α₂) * Z₁ t w := by ring
        linarith
      have key := exp_add_le_avg (c * α₁ * ZT t w ρ) (c * α₂ * Z₁ t w)
      have e : c * (α₁ * ZT t w ρ + α₂ * Z₁ t w) = c * α₁ * ZT t w ρ + c * α₂ * Z₁ t w := by ring
      rw [e]
      have i1 := Real.exp_le_exp.2 ha
      have i2 := Real.exp_le_exp.2 hb
      linarith
    have hmono := augLiveSum_mono P Qd
      (F := fun t w ρ => Real.exp (c * (α₁ * ZT t w ρ + α₂ * Z₁ t w)))
      (G := fun t w ρ => 1 / 2 * Real.exp (cT * ZT t w ρ) + 1 / 2 * Real.exp (c₁ * Z₁ t w)) t hpt
    rw [augLiveSum_add, augLiveSum_smul, augLiveSum_smul] at hmono
    have hm1 := hZTm t
    have hm2 : AH.augLiveSum P Qd (fun t w _ => Real.exp (c₁ * Z₁ t w)) t ≤
        (2 * (n : ℝ) + 2) ^ Cc₁ := by
      rw [augLiveSum_rho P Qd hd (fun t w => Real.exp (c₁ * Z₁ t w))]; exact hZ₁m t
    have hb1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hp1 : (2 * (n : ℝ) + 2) ^ CTm ≤ (2 * (n : ℝ) + 2) ^ max CTm Cc₁ :=
      Real.rpow_le_rpow_of_exponent_le hb1 (le_max_left _ _)
    have hp2 : (2 * (n : ℝ) + 2) ^ Cc₁ ≤ (2 * (n : ℝ) + 2) ^ max CTm Cc₁ :=
      Real.rpow_le_rpow_of_exponent_le hb1 (le_max_right _ _)
    linarith
  · -- the pathwise absorption
    obtain ⟨B, hB0, hBm, hBs, hB7, hBY⟩ := hZTp t w ρ hl
    have hτ0 : ∀ z, 0 ≤ repRate P ε z := fun z => mul_nonneg hε.le (sq_nonneg _)
    have hτ1 : ∀ z, repRate P ε z ≤ 1 := fun z => by
      have := biasAt_sq_le_one P hd z
      have h2 : ε * AH.biasAt P z ^ 2 ≤ 1 * 1 := mul_le_mul hε1 this (sq_nonneg _) zero_le_one
      show ε * AH.biasAt P z ^ 2 ≤ 1
      linarith
    have hBs0 : ∀ z, 0 ≤ ∑ i, B i z := fun z => Finset.sum_nonneg fun i _ => hB0 i z
    have hLc : ∀ z, 0 ≤ min (∑ i, B i z) (repRate P ε z) ∧
        min (∑ i, B i z) (repRate P ε z) ≤ repRate P ε z ∧ repRate P ε z ≤ 1 := fun z =>
      ⟨le_min (hBs0 z) (hτ0 z), min_le_right _ _, hτ1 z⟩
    -- (Y6) at `L = min(B_*, t)`
    have h6 := hY6 V P.GS (fun v => P.GS_degree_le v) (actG P) (actH P Qd w ρ) (actG_subcrit P hd)
      (actH_subcrit P hd Qd w ρ) (actH_supp P Qd w ρ) (repRate P ε)
      (fun z => min (∑ i, B i z) (repRate P ε z)) hLc
    -- (Y1) at radius one: `𝒴 ≤ C₁ Y₀ + Z₁`
    have hYc : AH.biasCharge P t w ≤ C₁ * Y0 P w + Z₁ t w := by
      rw [biasCharge_eq_sum P t w hl]
      exact le_trans (Finset.sum_le_sum fun k _ => vertexCost_le_ballSum P (AH.pivAt P w k))
        (hZ₁p t w hl)
    -- the case split
    have hS := absorb_S B (fun i => AH.biasAt P (AH.pivAt P w i)) (fun z => AH.biasAt P z)
      (fun z => occH P Qd w ρ z - occG P z) (K := K) (ξ := ξ) (ε := ε) hB0
      (fun i z h => (hBs i z h).trans (mul_le_mul_of_nonneg_right hCTK (abs_nonneg _))) hξ0 hε
      hK0.le
    -- the three pieces
    have hS1 : ξ * ∑ i, AH.biasAt P (AH.pivAt P w i) ^ 2 * ∑ z, B i z ≤ Y0 P w / (4 * K) := by
      have h1 : ∑ i, AH.biasAt P (AH.pivAt P w i) ^ 2 * ∑ z, B i z ≤
          ∑ i, AH.biasAt P (AH.pivAt P w i) ^ 2 * K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hBm i).trans hCTK) (sq_nonneg _)
      have h2 : ∑ i, AH.biasAt P (AH.pivAt P w i) ^ 2 * K = K * Y0 P w := by
        unfold Y0; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have h3 := mul_le_mul_of_nonneg_left h1 hξ0.le
      rw [h2] at h3
      have e : ξ * (K * Y0 P w) = Y0 P w / (4 * K) := by rw [hξ]; field_simp
      linarith
    have hS2 : (1 / (4 * ξ) + 1 / 2) * ∑ z, min (∑ i, B i z) (ε * AH.biasAt P z ^ 2) *
          (occH P Qd w ρ z - occG P z) ^ 2 ≤
        Cξ * Irep P Qd ε w ρ + Cξ * ∑ z, (∑ i, B i z) ^ 2 := by
      have hc' : 0 ≤ 1 / (4 * ξ) + 1 / 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left h6 hc'
      have hL2 : ∑ z, min (∑ i, B i z) (repRate P ε z) ^ 2 ≤ ∑ z, (∑ i, B i z) ^ 2 :=
        Finset.sum_le_sum fun z _ =>
          pow_le_pow_left₀ (hLc z).1 (min_le_left _ _) 2
      have h2 := mul_le_mul_of_nonneg_left hL2 hCξ0
      have e : (1 / (4 * ξ) + 1 / 2) * (C₆ * (Irep P Qd ε w ρ +
          ∑ z, min (∑ i, B i z) (repRate P ε z) ^ 2)) =
          Cξ * Irep P Qd ε w ρ + Cξ * ∑ z, min (∑ i, B i z) (repRate P ε z) ^ 2 := by
        rw [hCξ]; ring
      have e2 : (∑ z, min (∑ i, B i z) (ε * AH.biasAt P z ^ 2) *
            (occH P Qd w ρ z - occG P z) ^ 2) =
          ∑ z, min (∑ i, B i z) (repRate P ε z) *
            (SCPositive.hcMean P.GS (actH P Qd w ρ) z - SCPositive.hcMean P.GS (actG P) z) ^ 2 :=
        rfl
      have e3 : Irep P Qd ε w ρ = SCProb.kl (repLaw (SCProb.hcMu P.GS (actH P Qd w ρ))
          (repRate P ε)) (repLaw (SCProb.hcMu P.GS (actG P)) (repRate P ε)) := rfl
      rw [e2]
      rw [← e3] at h1
      linarith
    have hSb : ∑ i, ∑ z, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| ≤
        Y0 P w / (4 * K) + Cξ * Irep P Qd ε w ρ +
          (Cξ + K ^ 2 / (2 * ε)) * ∑ z, (∑ i, B i z) ^ 2 := by
      have hS' : ∑ i, ∑ z, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| ≤
          ξ * ∑ i, AH.biasAt P (AH.pivAt P w i) ^ 2 * ∑ z, B i z +
            (1 / (4 * ξ) + 1 / 2) * ∑ z, min (∑ i, B i z) (ε * AH.biasAt P z ^ 2) *
              (occH P Qd w ρ z - occG P z) ^ 2 +
            K ^ 2 / (2 * ε) * ∑ z, (∑ i, B i z) ^ 2 := hS
      have e : (Cξ + K ^ 2 / (2 * ε)) * ∑ z, (∑ i, B i z) ^ 2 =
          Cξ * ∑ z, (∑ i, B i z) ^ 2 + K ^ 2 / (2 * ε) * ∑ z, (∑ i, B i z) ^ 2 := by ring
      linarith
    -- TRANSPORT's `Y₀` bound with `CT ≤ K`
    have hpar : 0 ≤ D0 P Qd w ρ + ZT t w ρ +
        ∑ i, ∑ z, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| :=
      add_nonneg (add_nonneg (D0_nonneg P Qd w ρ) (hZT0 t w ρ))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ =>
          mul_nonneg (mul_nonneg (abs_nonneg _) (hB0 i z)) (abs_nonneg _))
    have hY0 := hBY.trans (mul_le_mul_of_nonneg_right hCTK hpar)
    have h4 : Irep P Qd ε w ρ ≤ max 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w) +
        C₀ * ε * AH.biasCharge P t w := by
      have := le_max_right 0 (Irep P Qd ε w ρ - C₀ * ε * AH.biasCharge P t w)
      linarith
    exact absorb_scalar (Y0_nonneg P w) (D0_nonneg P Qd w ρ) (hZT0 t w ρ) (hZ₁0 t w)
      (le_max_left _ _) hK1 hCξ0 hC₀ hC₁ hε hY0 hSb hB7 h4 hYc hεx hyκ

end SCStatic
end CritFPTAS
