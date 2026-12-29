import CritFPTAS.GeomG37Defs

/-!
# F7a node `g7_retain_long` (`geometry.md:79`)

Proves `CritFPTAS.GeomG37.N.g7_retain_long_proof` (sorry-free), matching `GeomG37Nodes.lean:99`
verbatim. Never imports `GeomG37Nodes`.

Retains the pair of `LongCycle.hret` (`OutUn`, `OutSh`, or `InUn`), sums the remaining cycle
vertices via `cyc_pin_le_out` / `cyc_pin_le_in`, and applies `g3Q ≤ C₃ d^{-cr}` (using
`UnPair.transpose` when `r < s`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

private lemma prod_const_mid {m : ℕ} (M : ℝ) :
    ∏ _k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m), M = M ^ m := by
  rw [prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have h0 : ¬ (1 ≤ ((0 : Fin (m + 2)) : ℕ) ∧ ((0 : Fin (m + 2)) : ℕ) ≤ m) := by simp
  have hL : ¬ (1 ≤ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ∧
      ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ≤ m) := by simp
  have hmid : ∀ j : Fin m, 1 ≤ ((j.succ.castSucc : Fin (m + 2)) : ℕ) ∧
      ((j.succ.castSucc : Fin (m + 2)) : ℕ) ≤ m := fun j => by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  rw [Fin.castSucc_zero, if_neg h0, if_neg hL, one_mul, mul_one]
  calc ∏ j : Fin m, (if 1 ≤ ((j.succ.castSucc : Fin (m + 2)) : ℕ) ∧
          ((j.succ.castSucc : Fin (m + 2)) : ℕ) ≤ m then M else 1)
      = ∏ _j : Fin m, M := prod_congr rfl fun j _ => if_pos (hmid j)
    _ = M ^ m := by simp

private lemma unpair_ratio_le_of_g3Q {d Cm : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    (θ : Param) {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s))
    (hQ : ∀ r s : ℕ, s ≤ r → g3Q d Cm θ r s ≤ C₃ * (d : ℝ) ^ (-(c * r)))
    {r s A : ℕ} (hA : A ≤ 2 * max r s) (p : UnPair d Cm θ r s) :
    p.ratio ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : p.ratio ≤ C₃ * (d : ℝ) ^ (-(c * (max r s : ℕ))) := by
    by_cases hsr : s ≤ r
    · rw [max_eq_left hsr]
      exact (le_csSup (hBdd r s hsr) (Or.inl ⟨p, rfl⟩)).trans (hQ r s hsr)
    · have hrs : r ≤ s := by omega
      rw [max_eq_right hrs, ← p.transpose_ratio]
      exact (le_csSup (hBdd s r hrs) (Or.inl ⟨p.transpose, rfl⟩)).trans (hQ s r hrs)
  have hAR : (A : ℝ) / 2 ≤ ((max r s : ℕ) : ℝ) := by
    have : (A : ℝ) ≤ 2 * ((max r s : ℕ) : ℝ) := by exact_mod_cast hA
    linarith
  have hexp : (d : ℝ) ^ (-(c * (max r s : ℕ))) ≤ (d : ℝ) ^ (-(c * A / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith)
  have h1 : C₃ * (d : ℝ) ^ (-(c * (max r s : ℕ))) ≤ C₃ * (d : ℝ) ^ (-(c * A / 2)) :=
    mul_le_mul_of_nonneg_left hexp hC₃
  have h2 : 0 ≤ (d : ℝ) ^ (-(c * A / 2)) := (Real.rpow_pos_of_pos hd0 _).le
  linarith

/-- **Node `g7_retain_long`** (`GeomG37Nodes.lean:99`, verbatim type). -/
theorem g7_retain_long_proof {d Cm : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc0 : 0 < c)
    (θ : Param) {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hBdd : ∀ r s : ℕ, s ≤ r → BddAbove (g3RatioSet d Cm θ r s))
    (hQ : ∀ r s : ℕ, s ≤ r → g3Q d Cm θ r s ≤ C₃ * (d : ℝ) ^ (-(c * r))) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m A B : ℕ, ∀ u : LongCycle d Cm θ m A B,
      u.ratio ≤ C ^ (m + 2) * (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by
  classical
  set M := max 1 (max θ.Csup (max θ.Cb θ.Cf)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMsup : θ.Csup ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb : θ.Cb ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hMf : θ.Cf ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM0 : 0 ≤ M := by linarith
  have hMsq1 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  refine ⟨M ^ 2, hMsq1, fun m A B u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hγ0 : 0 ≤ SCGeom.gammaG1 Cm := by unfold SCGeom.gammaG1; positivity
  have hbM : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ, ∑ ℓ', u.D.A (u.c k) ℓ ℓ' * u.D.μ (u.c (finRotate (m + 2) k)) ℓ' ≤ M := by
    intro k _ hkm ℓ
    have h1 := u.hb k hkm ℓ
    have hdn : SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.rV (finRotate (m + 2) k) : ℝ)) ≤ 1 :=
      SCGeom.dneg_le_one hlog (mul_nonneg hγ0 (Nat.cast_nonneg _))
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hdn θ.hCb])
  have haM : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ', ∑ ℓ, u.D.μ (u.c k) ℓ * u.D.A (u.c k) ℓ ℓ' ≤ M := by
    intro k hk1 _ ℓ'
    have h1 := u.ha k hk1 ℓ'
    have hdn : SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.sV k : ℝ)) ≤ 1 :=
      SCGeom.dneg_le_one hlog (mul_nonneg hγ0 (Nat.cast_nonneg _))
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hdn θ.hCf])
  have hpowM : (M ^ (m + 1)) ^ 2 ≤ (M ^ 2) ^ (m + 2) := by
    have e : (M ^ (m + 1)) ^ 2 = (M ^ 2) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e]
    exact pow_le_pow_right₀ hMsq1 (Nat.le_succ _)
  rcases u.hret with
    ⟨r₀, s₁, arm₀, arm₁, ipos₁, hA2, -, -, harm₀, hcap₀, hext₀, harm₁, hcap₁, hext₁, hsupp⟩ |
    ⟨r₀, arm₀, k₁, hA2, -, harm₀, hcap₀, hext₀, hpiv₁, hsupp⟩ |
    ⟨rLast, s₀, armLast, arm₀, iposLast, hA2, -, -, harmL, hcapL, hextL, harm₀, hcap₀, hext₀, hsupp⟩
  · -- Branch 1 (`OutUn`): retain `c 0 → c 1`.
    let p : UnPair d Cm θ r₀ s₁ :=
      { V := u.V, X := u.X, hdeg := u.hdeg, hbb := u.hbb, Λ₁ := u.Λ, Λ₂ := u.Λ,
        ipos₁ := fun x => (u.pivR x).val, arm₁ := arm₀, μ₁ := u.D.μ (u.c 0),
        ipos₂ := ipos₁, arm₂ := arm₁, μ₂ := u.D.μ (u.c (finRotate (m + 2) 0)),
        Aker := u.D.A (u.c 0), hμ₁ := u.hD.1 (u.c 0), hμ₂ := u.hD.1 _,
        hAker0 := u.hD.2 (u.c 0), hAkerSup := u.hsup 0, harm₁ := harm₀, harm₂ := harm₁,
        hcap₁ := hcap₀, hcap₂ := hcap₁, hext₁ := hext₀, hext₂ := hext₁, hsupp := hsupp }
    have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
        M ^ (m + 1) * ∑ y, u.D.A (u.c 0) ℓR y * u.D.μ (u.c (finRotate (m + 2) 0)) y := by
      intro ℓR
      rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
      have h := cyc_pin_le_out (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
        (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
        hbM (fun ℓ => (u.hsup (Fin.last (m + 1)) ℓ ℓR).trans hMsup)
      rw [prod_const_mid] at h
      simpa [pow_succ'] using h
    have hsum : g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤ (M ^ (m + 1)) ^ 2 * p.sqSum := by
      unfold g7Sum
      have hperI : ∀ i : Fin (u.X.N + 1),
          (∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c)) ^ 2 ≤
          (M ^ (m + 1)) ^ 2 * (∑ j ∈ range (u.X.N + 1), p.P i.val j) ^ 2 := by
        intro i
        have hlin : ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
              u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
            M ^ (m + 1) * ∑ j ∈ range (u.X.N + 1), p.P i.val j := by
          rw [p.row_sum_eq, Finset.mul_sum]
          have hfilt : univ.filter (fun ℓ => u.pivR ℓ = i) =
              univ.filter (fun ℓ => p.ipos₁ ℓ = i.val) := by
            ext ℓ; simp only [mem_filter, mem_univ, true_and, p, Fin.ext_iff]
          rw [hfilt]
          refine sum_le_sum fun ℓ _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
          refine h1.trans_eq ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun y _ => by simp only [p]; ring
        have h0 : 0 ≤ ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) :=
          sum_nonneg fun ℓ _ => mul_nonneg (u.hD.1 (u.c 0) ℓ)
            (SCGen.massOn_nonneg _ (SCGen.pin_pos u.D u.hD (u.c 0) ℓ) u.ℓ₀ _)
        calc _ ≤ (M ^ (m + 1) * ∑ j ∈ range (u.X.N + 1), p.P i.val j) ^ 2 :=
              pow_le_pow_left₀ h0 hlin 2
          _ = _ := by ring
      calc _ ≤ ∑ i : Fin (u.X.N + 1),
              (M ^ (m + 1)) ^ 2 * (∑ j ∈ range (u.X.N + 1), p.P i.val j) ^ 2 :=
            sum_le_sum fun i _ => hperI i
        _ = (M ^ (m + 1)) ^ 2 *
              ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), p.P i j) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Fin.sum_univ_eq_sum_range (fun i => (∑ j ∈ range (u.X.N + 1), p.P i j) ^ 2) _
        _ ≤ (M ^ (m + 1)) ^ 2 * p.sqSum := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            unfold UnPair.sqSum
            have h2 : 0 ≤ ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), p.P i j) ^ 2 :=
              sum_nonneg fun _ _ => sq_nonneg _
            linarith
    have hrat : u.ratio ≤ (M ^ (m + 1)) ^ 2 * p.ratio := by
      unfold LongCycle.ratio UnPair.ratio
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsum hZ.le
    have hp := unpair_ratio_le_of_g3Q hd hc0 θ hC₃ hBdd hQ
      (hA2.trans (Nat.mul_le_mul_left 2 (le_max_left r₀ s₁))) p
    calc u.ratio ≤ (M ^ (m + 1)) ^ 2 * p.ratio := hrat
      _ ≤ (M ^ 2) ^ (m + 2) * ((1 + C₃) * (d : ℝ) ^ (-(c * A / 2))) :=
          mul_le_mul hpowM hp (p.ratio_nonneg (hd := hd)) (by positivity)
      _ = _ := by ring
  · -- Branch 2 (`OutSh`): retain shifted `c 0 → c 1`.
    let sh : ShPair d Cm θ r₀ :=
      { V := u.V, X := u.X, hdeg := u.hdeg, hbb := u.hbb, Λ₁ := u.Λ, Λ₂ := u.Λ,
        ipos₁ := fun x => (u.pivR x).val, arm₁ := arm₀, μ₁ := u.D.μ (u.c 0),
        k₂ := k₁, μ₂ := u.D.μ (u.c (finRotate (m + 2) 0)),
        Aker := u.D.A (u.c 0), hμ₁ := u.hD.1 (u.c 0), hμ₂ := u.hD.1 _,
        hAker0 := u.hD.2 (u.c 0), hAkerSup := u.hsup 0, harm₁ := harm₀,
        hcap₁ := hcap₀, hext₁ := hext₀, hpiv₂ := hpiv₁, hsupp := hsupp }
    have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
        M ^ (m + 1) * ∑ y, u.D.A (u.c 0) ℓR y * u.D.μ (u.c (finRotate (m + 2) 0)) y := by
      intro ℓR
      rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
      have h := cyc_pin_le_out (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
        (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
        hbM (fun ℓ => (u.hsup (Fin.last (m + 1)) ℓ ℓR).trans hMsup)
      rw [prod_const_mid] at h
      simpa [pow_succ'] using h
    have hsum : g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤ (M ^ (m + 1)) ^ 2 * sh.sqSum := by
      unfold g7Sum
      have hperI : ∀ i : Fin (u.X.N + 1),
          (∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c)) ^ 2 ≤
          (M ^ (m + 1)) ^ 2 * (∑ j ∈ range (u.X.N + 1), sh.P i.val j) ^ 2 := by
        intro i
        have hlin : ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
              u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
            M ^ (m + 1) * ∑ j ∈ range (u.X.N + 1), sh.P i.val j := by
          rw [sh.row_sum_eq, Finset.mul_sum]
          have hfilt : univ.filter (fun ℓ => u.pivR ℓ = i) =
              univ.filter (fun ℓ => sh.ipos₁ ℓ = i.val) := by
            ext ℓ; simp only [mem_filter, mem_univ, true_and, sh, Fin.ext_iff]
          rw [hfilt]
          refine sum_le_sum fun ℓ _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
          refine h1.trans_eq ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun y _ => by simp only [sh]; ring
        have h0 : 0 ≤ ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) :=
          sum_nonneg fun ℓ _ => mul_nonneg (u.hD.1 (u.c 0) ℓ)
            (SCGen.massOn_nonneg _ (SCGen.pin_pos u.D u.hD (u.c 0) ℓ) u.ℓ₀ _)
        calc _ ≤ (M ^ (m + 1) * ∑ j ∈ range (u.X.N + 1), sh.P i.val j) ^ 2 :=
              pow_le_pow_left₀ h0 hlin 2
          _ = _ := by ring
      calc _ ≤ ∑ i : Fin (u.X.N + 1),
              (M ^ (m + 1)) ^ 2 * (∑ j ∈ range (u.X.N + 1), sh.P i.val j) ^ 2 :=
            sum_le_sum fun i _ => hperI i
        _ = (M ^ (m + 1)) ^ 2 *
              ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), sh.P i j) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Fin.sum_univ_eq_sum_range (fun i => (∑ j ∈ range (u.X.N + 1), sh.P i j) ^ 2) _
        _ ≤ (M ^ (m + 1)) ^ 2 * sh.sqSum := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            unfold ShPair.sqSum
            have h2 : 0 ≤ ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), sh.P i j) ^ 2 :=
              sum_nonneg fun _ _ => sq_nonneg _
            linarith
    have hrat : u.ratio ≤ (M ^ (m + 1)) ^ 2 * sh.ratio := by
      unfold LongCycle.ratio ShPair.ratio
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsum hZ.le
    have hsh : sh.ratio ≤ (1 + C₃) * (d : ℝ) ^ (-(c * A / 2)) := by
      have h1 := (le_csSup (hBdd r₀ 0 (Nat.zero_le r₀)) (Or.inr ⟨rfl, sh, rfl⟩)).trans
        (hQ r₀ 0 (Nat.zero_le r₀))
      have hAR : (A : ℝ) / 2 ≤ (r₀ : ℝ) := by
        have : (A : ℝ) ≤ 2 * (r₀ : ℝ) := by exact_mod_cast hA2
        linarith
      have hexp : (d : ℝ) ^ (-(c * r₀)) ≤ (d : ℝ) ^ (-(c * A / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hd1 (by nlinarith)
      have h2 := mul_le_mul_of_nonneg_left hexp hC₃
      have h3 : 0 ≤ (d : ℝ) ^ (-(c * A / 2)) := (Real.rpow_pos_of_pos hd0 _).le
      linarith
    calc u.ratio ≤ (M ^ (m + 1)) ^ 2 * sh.ratio := hrat
      _ ≤ (M ^ 2) ^ (m + 2) * ((1 + C₃) * (d : ℝ) ^ (-(c * A / 2))) :=
          mul_le_mul hpowM hsh (sh.ratio_nonneg (hd := hd)) (by positivity)
      _ = _ := by ring
  · -- Branch 3 (`InUn`): retain incoming arrow `c (m+1) → c 0`.
    let p : UnPair d Cm θ rLast s₀ :=
      { V := u.V, X := u.X, hdeg := u.hdeg, hbb := u.hbb, Λ₁ := u.Λ, Λ₂ := u.Λ,
        ipos₁ := iposLast, arm₁ := armLast, μ₁ := u.D.μ (u.c (Fin.last (m + 1))),
        ipos₂ := fun x => (u.pivR x).val, arm₂ := arm₀, μ₂ := u.D.μ (u.c 0),
        Aker := u.D.A (u.c (Fin.last (m + 1))), hμ₁ := u.hD.1 _, hμ₂ := u.hD.1 (u.c 0),
        hAker0 := u.hD.2 _, hAkerSup := u.hsup (Fin.last (m + 1)), harm₁ := harmL, harm₂ := harm₀,
        hcap₁ := hcapL, hcap₂ := hcap₀, hext₁ := hextL, hext₂ := hext₀, hsupp := hsupp }
    have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
        M ^ (m + 1) * ∑ y, u.D.μ (u.c (Fin.last (m + 1))) y *
          u.D.A (u.c (Fin.last (m + 1))) y ℓR := by
      intro ℓR
      rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
      have h := cyc_pin_le_in (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
        (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
        haM (fun ℓ' => (u.hsup 0 ℓR ℓ').trans hMsup)
      rw [prod_const_mid] at h
      simpa [pow_succ'] using h
    have hsum : g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤ (M ^ (m + 1)) ^ 2 * p.sqSum := by
      unfold g7Sum
      have hperJ : ∀ j : Fin (u.X.N + 1),
          (∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = j),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c)) ^ 2 ≤
          (M ^ (m + 1)) ^ 2 * (∑ i ∈ range (u.X.N + 1), p.P i j.val) ^ 2 := by
        intro j
        have hlin : ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = j),
              u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
            M ^ (m + 1) * ∑ i ∈ range (u.X.N + 1), p.P i j.val := by
          rw [p.col_sum_eq, Finset.mul_sum]
          have hfilt : univ.filter (fun ℓ => u.pivR ℓ = j) =
              univ.filter (fun ℓ => p.ipos₂ ℓ = j.val) := by
            ext ℓ; simp only [mem_filter, mem_univ, true_and, p, Fin.ext_iff]
          rw [hfilt]
          refine sum_le_sum fun ℓ _ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
          refine h1.trans_eq ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun y _ => by simp only [p]; ring
        have h0 : 0 ≤ ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = j),
            u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) :=
          sum_nonneg fun ℓ _ => mul_nonneg (u.hD.1 (u.c 0) ℓ)
            (SCGen.massOn_nonneg _ (SCGen.pin_pos u.D u.hD (u.c 0) ℓ) u.ℓ₀ _)
        calc _ ≤ (M ^ (m + 1) * ∑ i ∈ range (u.X.N + 1), p.P i j.val) ^ 2 :=
              pow_le_pow_left₀ h0 hlin 2
          _ = _ := by ring
      calc _ ≤ ∑ j : Fin (u.X.N + 1),
              (M ^ (m + 1)) ^ 2 * (∑ i ∈ range (u.X.N + 1), p.P i j.val) ^ 2 :=
            sum_le_sum fun j _ => hperJ j
        _ = (M ^ (m + 1)) ^ 2 *
              ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), p.P i j) ^ 2 := by
            rw [← Finset.mul_sum]
            congr 1
            exact Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ range (u.X.N + 1), p.P i j) ^ 2) _
        _ ≤ (M ^ (m + 1)) ^ 2 * p.sqSum := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            unfold UnPair.sqSum
            have h1 : 0 ≤ ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), p.P i j) ^ 2 :=
              sum_nonneg fun _ _ => sq_nonneg _
            linarith
    have hrat : u.ratio ≤ (M ^ (m + 1)) ^ 2 * p.ratio := by
      unfold LongCycle.ratio UnPair.ratio
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hsum hZ.le
    have hp := unpair_ratio_le_of_g3Q hd hc0 θ hC₃ hBdd hQ
      (hA2.trans (Nat.mul_le_mul_left 2 (le_max_right rLast s₀))) p
    calc u.ratio ≤ (M ^ (m + 1)) ^ 2 * p.ratio := hrat
      _ ≤ (M ^ 2) ^ (m + 2) * ((1 + C₃) * (d : ℝ) ^ (-(c * A / 2))) :=
          mul_le_mul hpowM hp (p.ratio_nonneg (hd := hd)) (by positivity)
      _ = _ := by ring

end CritFPTAS.GeomG37.N
