import CritFPTAS.GeomG37Defs

/-!
# F7a node `g7_cs_long` (`geometry.md:69–73, :79`)

Proves `CritFPTAS.GeomG37.N.g7_cs_long_proof` (sorry-free), matching `GeomG37Nodes.lean:116`
verbatim. Never imports `GeomG37Nodes`.

Combines `SCGeom.g5_pivot` (via `hpiv_of_hext`), `SCGen.adl_l2_le`, the `(G6)` supremum bound via
`SCGen.adl_cycle_fix`, and the `(G6)` `L¹` bound via `cyc_pin_le_out`/`cyc_pin_le_in` +
`SCHrel.g3un_count`/`g3sh_count`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

private lemma prod_const_mid_cs {m : ℕ} (M : ℝ) :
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

private lemma prod_le_m_eq_succ {m : ℕ} (f : Fin (m + 2) → ℝ) :
    ∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), f (finRotate (m + 2) k) =
      ∏ k ∈ univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)), f k := by
  rw [prod_filter, prod_filter]
  conv_lhs => rw [Fin.prod_univ_castSucc]
  conv_rhs => rw [Fin.prod_univ_succ]
  have hL : ¬ (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) ≤ m) := by simp
  have h0 : ¬ (1 ≤ ((0 : Fin (m + 2)) : ℕ)) := by simp
  rw [if_neg hL, mul_one, if_neg h0, one_mul]
  refine prod_congr rfl fun i _ => ?_
  have h1 : ((i.castSucc : Fin (m + 2)) : ℕ) ≤ m := by simp only [Fin.val_castSucc]; omega
  have h2 : 1 ≤ ((i.succ : Fin (m + 2)) : ℕ) := by simp
  have hrot : finRotate (m + 2) i.castSucc = i.succ := by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  rw [if_pos h1, if_pos h2, hrot]

private lemma card_ge_one {m : ℕ} :
    (univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ))).card = m + 1 := by
  have hsub : univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)) = univ.erase 0 := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, Fin.val_zero, and_true]
    exact Nat.one_le_iff_ne_zero
  rw [hsub, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  omega

/-- **Node `g7_cs_long`** (`GeomG37Nodes.lean:116`, verbatim type). -/
theorem g7_cs_long_proof {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (θ : Param) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m A B : ℕ, ∀ u : LongCycle d Cm θ m A B,
      u.ratio ≤ C ^ (m + 2) * (1 + (A : ℝ) + B) ^ 4 *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) := by
  classical
  have hCpiv_ge : 0 ≤ max 1 θ.Cpiv := le_trans zero_le_one (le_max_left _ _)
  set M := max 1 (max θ.Csup (max θ.Cb θ.Cf)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMsup : θ.Csup ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb : θ.Cb ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hMf : θ.Cf ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM0 : 0 ≤ M := by linarith
  set Cpiv0 := θ.Cext * (((d : ℝ) + 1) / d) with hCpiv0
  have hCpiv0_0 : 0 ≤ Cpiv0 := by rw [hCpiv0]; have := θ.hCext; positivity
  set Cpair := max (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext)
    (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv)) with hCpair
  have hCpair0 : 0 ≤ Cpair := le_trans (mul_nonneg zero_le_two
    (SC.Hrel.g3C_nonneg d θ.D0 θ.hCext θ.hCext)) (le_max_left _ _)
  set C0 := max 1 (Cpiv0 * θ.Csup * θ.Csup * Cpair) with hC0
  have hC0_1 : 1 ≤ C0 := le_max_left _ _
  have hC1 : 1 ≤ C0 * M ^ 2 := by nlinarith [one_le_pow₀ hM1 (n := 2)]
  refine ⟨C0 * M ^ 2, hC1, fun m A B u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hγ := SCGeom.gammaG1_pos_le hCm
  set Sge := univ.filter (fun k : Fin (m + 2) => 1 ≤ (k : ℕ)) with hSge
  -- Step 1: `(G6)` supremum bound via `SCGen.adl_cycle_fix`.
  have hsupC : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
      θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) := by
    intro ℓR
    rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
    let b : Fin (m + 2) → ℝ := fun k =>
      M * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.rV (finRotate (m + 2) k) : ℝ))
    let a : Fin (m + 2) → ℝ := fun k =>
      M * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.sV k : ℝ))
    have hb : ∀ k : Fin (m + 2), (k : ℕ) ≤ m →
        ∀ ℓ, ∑ ℓ', u.D.A (u.c k) ℓ ℓ' * u.D.μ (u.c (finRotate (m + 2) k)) ℓ' ≤ b k := by
      intro k hkm ℓ
      exact (u.hb k hkm ℓ).trans (mul_le_mul_of_nonneg_right hMb (SCGeom.dneg_pos _ _).le)
    have ha : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) →
        ∀ ℓ', ∑ ℓ, u.D.μ (u.c k) ℓ * u.D.A (u.c k) ℓ ℓ' ≤ a k := by
      intro k hk1 ℓ'
      exact (u.ha k hk1 ℓ').trans (mul_le_mul_of_nonneg_right hMf (SCGeom.dneg_pos _ _).le)
    have hfix := SCGen.adl_cycle_fix (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
      (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR (s := θ.Csup)
      (s' := θ.Csup) a b hb (fun k _ ℓ => u.hsup k ℓ ℓR) ha (fun k _ ℓ' => u.hsup k ℓR ℓ')
    have hprodB : ∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), b k =
        M ^ (m + 1) * SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) := by
      have hrew := prod_le_m_eq_succ (m := m)
        (fun j => M * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.rV j : ℝ)))
      rw [show (∏ k ∈ univ.filter (fun k : Fin (m + 2) => (k : ℕ) ≤ m), b k) =
          ∏ j ∈ Sge, (M * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.rV j : ℝ))) from hrew]
      rw [prod_mul_distrib, prod_const, card_ge_one, SCGeom.prod_dneg]
    have hprodA : ∏ k ∈ Sge, a k =
        M ^ (m + 1) * SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ)) := by
      rw [show (∏ k ∈ Sge, a k) =
          ∏ j ∈ Sge, (M * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.sV j : ℝ))) from rfl]
      rw [prod_mul_distrib, prod_const, card_ge_one, SCGeom.prod_dneg]
    rw [hprodB, hprodA] at hfix
    have hB_le : SCGeom.gammaG1 Cm * (B : ℝ) ≤
        (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) +
          ∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ) := by
      have hBeq : (B : ℝ) = ∑ j ∈ Sge, (u.lenV j : ℝ) := by
        exact_mod_cast u.hB.symm
      rw [hBeq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hlen : (u.lenV j : ℝ) ≤ (u.rV j : ℝ) + (u.sV j : ℝ) := by
        exact_mod_cast u.hrs j (mem_filter.1 hj).2
      nlinarith [hγ.1]
    have hdn : SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) *
          SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ)) ≤
        SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) ^ 2 := by
      rw [← SCGeom.dneg_add, sq, ← SCGeom.dneg_add]
      exact SCGeom.dneg_anti hlog (by linarith)
    refine hfix.trans ?_
    have hrad : ((M ^ (m + 1) * SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) *
          θ.Csup) * (θ.Csup * (M ^ (m + 1) *
            SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ))))) ≤
        (θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2)) ^ 2 := by
      have heq : (M ^ (m + 1) * SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) *
            θ.Csup) * (θ.Csup * (M ^ (m + 1) *
              SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ)))) =
          (θ.Csup * M ^ (m + 1)) ^ 2 *
            (SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.rV j : ℝ)) *
              SCGeom.dneg (Real.log d) (∑ j ∈ Sge, SCGeom.gammaG1 Cm * (u.sV j : ℝ))) := by ring
      have hrhs : (θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2)) ^ 2 =
          (θ.Csup * M ^ (m + 1)) ^ 2 * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) ^ 2 := by
        ring
      rw [heq, hrhs]
      exact mul_le_mul_of_nonneg_left hdn (sq_nonneg _)
    calc Real.sqrt _ ≤ Real.sqrt ((θ.Csup * M ^ (m + 1) *
            SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2)) ^ 2) := Real.sqrt_le_sqrt hrad
      _ = θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) :=
          Real.sqrt_sq (by have := θ.hCsup; have := (SCGeom.dneg_pos (Real.log d) (SCGeom.gammaG1 Cm * B / 2)).le; positivity)
  -- Step 2: `HPiv` at `c 0` and `(G6)` `L¹` bound, from `u.hret`.
  have hbM : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ, ∑ ℓ', u.D.A (u.c k) ℓ ℓ' * u.D.μ (u.c (finRotate (m + 2) k)) ℓ' ≤ M := by
    intro k _ hkm ℓ
    have hdn : SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.rV (finRotate (m + 2) k) : ℝ)) ≤ 1 :=
      SCGeom.dneg_le_one hlog (mul_nonneg hγ.1.le (Nat.cast_nonneg _))
    exact (u.hb k hkm ℓ).trans (by nlinarith [mul_le_mul_of_nonneg_left hdn θ.hCb])
  have haM : ∀ k : Fin (m + 2), 1 ≤ (k : ℕ) → (k : ℕ) ≤ m →
      ∀ ℓ', ∑ ℓ, u.D.μ (u.c k) ℓ * u.D.A (u.c k) ℓ ℓ' ≤ M := by
    intro k hk1 _ ℓ'
    have hdn : SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * (u.sV k : ℝ)) ≤ 1 :=
      SCGeom.dneg_le_one hlog (mul_nonneg hγ.1.le (Nat.cast_nonneg _))
    exact (u.ha k hk1 ℓ').trans (by nlinarith [mul_le_mul_of_nonneg_left hdn θ.hCf])
  have hpiv_and_L1 : (∀ i : Fin (u.X.N + 1),
      ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i), u.D.μ (u.c 0) ℓ ≤ Cpiv0) ∧
      ∑ ℓ, u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
        M ^ (m + 1) * θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
          GeomG2.zG u.X.G d u.X.v u.X.N := by
    have hpiv_from : ∀ {r : ℕ} (arm : u.Λ → List u.V),
        (∀ x, SC.Hrel.IsArm u.X (u.pivR x).val (arm x) ∧ (arm x).length = r + 1) →
        SC.Hrel.HExt d θ.Cext arm (u.D.μ (u.c 0)) →
        ∀ i : Fin (u.X.N + 1), ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i), u.D.μ (u.c 0) ℓ ≤ Cpiv0 := by
      intro r arm harm hext i
      have h := hpiv_of_hext hd u.X u.hdeg θ.hCext (fun ℓ => (u.pivR ℓ).val) arm (u.D.μ (u.c 0))
        (u.hD.1 (u.c 0)) harm hext i.val
      have hfilt : univ.filter (fun ℓ => u.pivR ℓ = i) =
          univ.filter (fun ℓ => (u.pivR ℓ).val = i.val) := by
        ext ℓ; simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
      rwa [hfilt]
    have hpc := pcN1a_le_zG hd u.X u.hdeg
    have hpc0 : 0 ≤ SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X) :=
      (pcN1a_ge_one d u.X.G (SC.Hrel.bb u.X)).trans' zero_le_one
    rcases u.hret with
      ⟨r₀, s₁, arm₀, arm₁, ipos₁, -, hr₀A, hs₁B, harm₀, -, hext₀, harm₁, -, hext₁, hsupp⟩ |
      ⟨r₀, arm₀, k₁, -, hr₀A, harm₀, -, hext₀, hpiv₁, hsupp⟩ |
      ⟨rLast, s₀, armLast, arm₀, iposLast, -, hs₀A, hrLB, harmL, -, hextL, harm₀, -, hext₀, hsupp⟩
    · refine ⟨hpiv_from arm₀ harm₀ hext₀, ?_⟩
      have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ y, u.D.A (u.c 0) ℓR y * u.D.μ (u.c (finRotate (m + 2) 0)) y := by
        intro ℓR
        rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
        have h := cyc_pin_le_out (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
          (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
          hbM (fun ℓ => (u.hsup (Fin.last (m + 1)) ℓ ℓR).trans hMsup)
        rw [prod_const_mid_cs] at h
        simpa [pow_succ'] using h
      have hpair : ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
            u.D.A (u.c 0) x y ≤
          θ.Csup * (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) * (1 + (A : ℝ) + B) ^ 4 *
            GeomG2.zG u.X.G d u.X.v u.X.N := by
        have hpt : ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y * u.D.A (u.c 0) x y ≤
            θ.Csup * ((∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
                SC.Hrel.g3UnInd u.X θ.D0 (u.pivR x).val (arm₀ x) (ipos₁ y) (arm₁ y)) +
              (∑ y, ∑ x, u.D.μ (u.c (finRotate (m + 2) 0)) y * u.D.μ (u.c 0) x *
                SC.Hrel.g3UnInd u.X θ.D0 (ipos₁ y) (arm₁ y) (u.pivR x).val (arm₀ x))) := by
          have hcomm : ∑ y, ∑ x, u.D.μ (u.c (finRotate (m + 2) 0)) y * u.D.μ (u.c 0) x *
                SC.Hrel.g3UnInd u.X θ.D0 (ipos₁ y) (arm₁ y) (u.pivR x).val (arm₀ x) =
              ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
                SC.Hrel.g3UnInd u.X θ.D0 (ipos₁ y) (arm₁ y) (u.pivR x).val (arm₀ x) := by
            rw [Finset.sum_comm]; refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
          rw [hcomm, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine sum_le_sum fun x _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine sum_le_sum fun y _ => ?_
          by_cases hA : u.D.A (u.c 0) x y = 0
          · rw [hA, mul_zero]
            have := θ.hCsup; have := u.hD.1 (u.c 0) x; have := u.hD.1 (u.c (finRotate (m + 2) 0)) y
            have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (u.pivR x).val (arm₀ x) (ipos₁ y) (arm₁ y)
            have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (ipos₁ y) (arm₁ y) (u.pivR x).val (arm₀ x)
            positivity
          · have hrel : SC.Hrel.relUnInd u.X θ.D0 (u.pivR x).val (arm₀ x) (ipos₁ y) (arm₁ y) = 1 := by
              unfold SC.Hrel.relUnInd; exact if_pos (hsupp x y hA)
            have hadd := SC.Hrel.relUnInd_le_add u.X θ.D0 (u.pivR x).val (arm₀ x) (ipos₁ y) (arm₁ y)
            rw [hrel] at hadd
            have hμ0 : 0 ≤ u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y :=
              mul_nonneg (u.hD.1 _ x) (u.hD.1 _ y)
            calc _ ≤ θ.Csup * (u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y) := by
                  have := mul_le_mul_of_nonneg_left (u.hsup 0 x y) hμ0; linarith
              _ ≤ θ.Csup * (u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y * _) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ0 hadd) θ.hCsup
              _ = _ := by ring
        have h1 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X r₀ s₁
          (fun x => (u.pivR x).val) arm₀ (u.D.μ (u.c 0)) ipos₁ arm₁
          (u.D.μ (u.c (finRotate (m + 2) 0))) (u.hD.1 _) (u.hD.1 _)
          (fun x => (harm₀ x).2) (fun y => (harm₁ y).2) hext₀ hext₁
        have h2 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X s₁ r₀
          ipos₁ arm₁ (u.D.μ (u.c (finRotate (m + 2) 0))) (fun x => (u.pivR x).val) arm₀
          (u.D.μ (u.c 0)) (u.hD.1 _) (u.hD.1 _)
          (fun y => (harm₁ y).2) (fun x => (harm₀ x).2) hext₁ hext₀
        have hpoly : (1 + (r₀ : ℝ) + s₁) ^ 4 ≤ (1 + (A : ℝ) + B) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by
            have hA' : (r₀ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hr₀A
            have hB' : (s₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hs₁B
            linarith) 4
        have hpoly2 : (1 + (s₁ : ℝ) + r₀) ^ 4 ≤ (1 + (A : ℝ) + B) ^ 4 := by
          rw [show 1 + (s₁ : ℝ) + r₀ = 1 + (r₀ : ℝ) + s₁ by ring]; exact hpoly
        have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext θ.hCext
        have ha1 := mul_le_mul (mul_le_mul_of_nonneg_left hpoly hg3C0) hpc hpc0 (by positivity)
        have hb1 := mul_le_mul (mul_le_mul_of_nonneg_left hpoly2 hg3C0) hpc hpc0 (by positivity)
        calc _ ≤ θ.Csup * _ := hpt
          _ ≤ θ.Csup * ((2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) * (1 + (A : ℝ) + B) ^ 4 *
                GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_left (by linarith) θ.hCsup
          _ = _ := by ring
      have hstep : ∑ ℓ, u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
            u.D.A (u.c 0) x y := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun ℓ _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
        refine h1.trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun y _ => by ring
      calc _ ≤ M ^ (m + 1) * (θ.Csup * (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) *
              (1 + (A : ℝ) + B) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) :=
            hstep.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
        _ ≤ M ^ (m + 1) * (θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
              GeomG2.zG u.X.G d u.X.v u.X.N) := by
            have := mul_le_mul_of_nonneg_left (le_max_left (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext)
              (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv))) θ.hCsup
            have hfac := mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity : 0 ≤ (1 + (A : ℝ) + B) ^ 4) hZ.le)
            have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ M ^ (m + 1))
            linarith
        _ = _ := by ring
    · refine ⟨hpiv_from arm₀ harm₀ hext₀, ?_⟩
      have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ y, u.D.A (u.c 0) ℓR y * u.D.μ (u.c (finRotate (m + 2) 0)) y := by
        intro ℓR
        rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
        have h := cyc_pin_le_out (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
          (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
          hbM (fun ℓ => (u.hsup (Fin.last (m + 1)) ℓ ℓR).trans hMsup)
        rw [prod_const_mid_cs] at h
        simpa [pow_succ'] using h
      have hpair : ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
            u.D.A (u.c 0) x y ≤
          θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (A : ℝ) + B) ^ 4 *
            GeomG2.zG u.X.G d u.X.v u.X.N := by
        have hpt : ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y * u.D.A (u.c 0) x y ≤
            θ.Csup * ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
              SC.Hrel.relShInd u.X θ.D0 (u.pivR x).val (arm₀ x) (k₁ y) := by
          rw [Finset.mul_sum]
          refine sum_le_sum fun x _ => ?_
          rw [Finset.mul_sum]
          refine sum_le_sum fun y _ => ?_
          by_cases hA : u.D.A (u.c 0) x y = 0
          · rw [hA, mul_zero]
            have := θ.hCsup; have := u.hD.1 (u.c 0) x; have := u.hD.1 (u.c (finRotate (m + 2) 0)) y
            have := SC.Hrel.relShInd_nonneg u.X θ.D0 (u.pivR x).val (arm₀ x) (k₁ y)
            positivity
          · have hrel : SC.Hrel.relShInd u.X θ.D0 (u.pivR x).val (arm₀ x) (k₁ y) = 1 := by
              unfold SC.Hrel.relShInd; exact if_pos (hsupp x y hA)
            rw [hrel, mul_one]
            have hμ0 : 0 ≤ u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y :=
              mul_nonneg (u.hD.1 _ x) (u.hD.1 _ y)
            have := mul_le_mul_of_nonneg_left (u.hsup 0 x y) hμ0
            linarith
        have hsh := SC.Hrel.g3sh_count hd θ.D0 θ.hCext hCpiv_ge u.X r₀
          (fun x => (u.pivR x).val) arm₀ (u.D.μ (u.c 0)) k₁ (u.D.μ (u.c (finRotate (m + 2) 0)))
          (u.hD.1 _) (u.hD.1 _) (fun x => (harm₀ x).2) hext₀ hpiv₁
        have hpoly : (1 + (r₀ : ℝ)) ^ 4 ≤ (1 + (A : ℝ) + B) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by
            have hA' : (r₀ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hr₀A
            have hB' : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
            linarith) 4
        have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext hCpiv_ge
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hpoly hg3C0) hpc hpc0 (by positivity)
        calc _ ≤ θ.Csup * _ := hpt
          _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (A : ℝ) + B) ^ 4 *
                GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_left (hsh.trans h2) θ.hCsup
          _ = _ := by ring
      have hstep : ∑ ℓ, u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (finRotate (m + 2) 0)) y *
            u.D.A (u.c 0) x y := by
        rw [Finset.mul_sum]
        refine sum_le_sum fun ℓ _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
        refine h1.trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun y _ => by ring
      calc _ ≤ M ^ (m + 1) * (θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) *
              (1 + (A : ℝ) + B) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) :=
            hstep.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
        _ ≤ M ^ (m + 1) * (θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
              GeomG2.zG u.X.G d u.X.v u.X.N) := by
            have := mul_le_mul_of_nonneg_left (le_max_right (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext)
              (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv))) θ.hCsup
            have hfac := mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity : 0 ≤ (1 + (A : ℝ) + B) ^ 4) hZ.le)
            have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ M ^ (m + 1))
            linarith
        _ = _ := by ring
    · refine ⟨hpiv_from arm₀ harm₀ hext₀, ?_⟩
      have hpin : ∀ ℓR, (u.D.pin (u.c 0) ℓR).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ y, u.D.μ (u.c (Fin.last (m + 1))) y *
            u.D.A (u.c (Fin.last (m + 1))) y ℓR := by
        intro ℓR
        rw [pin_massOn_cycle_eq u.D u.ℓ₀ u.c u.hc ℓR]
        have h := cyc_pin_le_in (fun k => u.D.μ (u.c k)) (fun k => u.D.A (u.c k))
          (fun k ℓ => u.hD.1 (u.c k) ℓ) (fun k ℓ ℓ' => u.hD.2 (u.c k) ℓ ℓ') ℓR hM0 (fun _ => M)
          haM (fun ℓ' => (u.hsup 0 ℓR ℓ').trans hMsup)
        rw [prod_const_mid_cs] at h
        simpa [pow_succ'] using h
      have hpair : ∑ y, ∑ x, u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x *
            u.D.A (u.c (Fin.last (m + 1))) y x ≤
          θ.Csup * (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) * (1 + (A : ℝ) + B) ^ 4 *
            GeomG2.zG u.X.G d u.X.v u.X.N := by
        have hpt : ∑ y, ∑ x, u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x *
              u.D.A (u.c (Fin.last (m + 1))) y x ≤
            θ.Csup * ((∑ y, ∑ x, u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x *
                SC.Hrel.g3UnInd u.X θ.D0 (iposLast y) (armLast y) (u.pivR x).val (arm₀ x)) +
              (∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (Fin.last (m + 1))) y *
                SC.Hrel.g3UnInd u.X θ.D0 (u.pivR x).val (arm₀ x) (iposLast y) (armLast y))) := by
          have hcomm : ∑ x, ∑ y, u.D.μ (u.c 0) x * u.D.μ (u.c (Fin.last (m + 1))) y *
                SC.Hrel.g3UnInd u.X θ.D0 (u.pivR x).val (arm₀ x) (iposLast y) (armLast y) =
              ∑ y, ∑ x, u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x *
                SC.Hrel.g3UnInd u.X θ.D0 (u.pivR x).val (arm₀ x) (iposLast y) (armLast y) := by
            rw [Finset.sum_comm]; refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
          rw [hcomm, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine sum_le_sum fun y _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine sum_le_sum fun x _ => ?_
          by_cases hA : u.D.A (u.c (Fin.last (m + 1))) y x = 0
          · rw [hA, mul_zero]
            have := θ.hCsup; have := u.hD.1 (u.c (Fin.last (m + 1))) y; have := u.hD.1 (u.c 0) x
            have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (iposLast y) (armLast y) (u.pivR x).val (arm₀ x)
            have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (u.pivR x).val (arm₀ x) (iposLast y) (armLast y)
            positivity
          · have hrel : SC.Hrel.relUnInd u.X θ.D0 (iposLast y) (armLast y) (u.pivR x).val (arm₀ x) = 1 := by
              unfold SC.Hrel.relUnInd; exact if_pos (hsupp y x hA)
            have hadd := SC.Hrel.relUnInd_le_add u.X θ.D0 (iposLast y) (armLast y) (u.pivR x).val (arm₀ x)
            rw [hrel] at hadd
            have hμ0 : 0 ≤ u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x :=
              mul_nonneg (u.hD.1 _ y) (u.hD.1 _ x)
            calc _ ≤ θ.Csup * (u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x) := by
                  have := mul_le_mul_of_nonneg_left (u.hsup (Fin.last (m + 1)) y x) hμ0; linarith
              _ ≤ θ.Csup * (u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x * _) :=
                  mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ0 hadd) θ.hCsup
              _ = _ := by ring
        have h1 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X rLast s₀
          iposLast armLast (u.D.μ (u.c (Fin.last (m + 1)))) (fun x => (u.pivR x).val) arm₀
          (u.D.μ (u.c 0)) (u.hD.1 _) (u.hD.1 _) (fun y => (harmL y).2) (fun x => (harm₀ x).2)
          hextL hext₀
        have h2 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X s₀ rLast
          (fun x => (u.pivR x).val) arm₀ (u.D.μ (u.c 0)) iposLast armLast
          (u.D.μ (u.c (Fin.last (m + 1)))) (u.hD.1 _) (u.hD.1 _)
          (fun x => (harm₀ x).2) (fun y => (harmL y).2) hext₀ hextL
        have hpoly : (1 + (rLast : ℝ) + s₀) ^ 4 ≤ (1 + (A : ℝ) + B) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by
            have hA' : (s₀ : ℝ) ≤ (A : ℝ) := by exact_mod_cast hs₀A
            have hB' : (rLast : ℝ) ≤ (B : ℝ) := by exact_mod_cast hrLB
            linarith) 4
        have hpoly2 : (1 + (s₀ : ℝ) + rLast) ^ 4 ≤ (1 + (A : ℝ) + B) ^ 4 := by
          rw [show 1 + (s₀ : ℝ) + rLast = 1 + (rLast : ℝ) + s₀ by ring]; exact hpoly
        have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext θ.hCext
        have ha1 := mul_le_mul (mul_le_mul_of_nonneg_left hpoly hg3C0) hpc hpc0 (by positivity)
        have hb1 := mul_le_mul (mul_le_mul_of_nonneg_left hpoly2 hg3C0) hpc hpc0 (by positivity)
        calc _ ≤ θ.Csup * _ := hpt
          _ ≤ θ.Csup * ((2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) * (1 + (A : ℝ) + B) ^ 4 *
                GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_left (by linarith) θ.hCsup
          _ = _ := by ring
      have hstep : ∑ ℓ, u.D.μ (u.c 0) ℓ * (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c) ≤
          M ^ (m + 1) * ∑ y, ∑ x, u.D.μ (u.c (Fin.last (m + 1))) y * u.D.μ (u.c 0) x *
            u.D.A (u.c (Fin.last (m + 1))) y x := by
        rw [Finset.sum_comm (s := univ) (t := univ), Finset.mul_sum]
        refine sum_le_sum fun ℓ _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hpin ℓ) (u.hD.1 (u.c 0) ℓ)
        refine h1.trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun y _ => by ring
      calc _ ≤ M ^ (m + 1) * (θ.Csup * (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext) *
              (1 + (A : ℝ) + B) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) :=
            hstep.trans (mul_le_mul_of_nonneg_left hpair (by positivity))
        _ ≤ M ^ (m + 1) * (θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
              GeomG2.zG u.X.G d u.X.v u.X.N) := by
            have := mul_le_mul_of_nonneg_left (le_max_left (2 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext)
              (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv))) θ.hCsup
            have hfac := mul_le_mul_of_nonneg_right this (mul_nonneg (by positivity : 0 ≤ (1 + (A : ℝ) + B) ^ 4) hZ.le)
            have hmul := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ M ^ (m + 1))
            linarith
        _ = _ := by ring
  -- Step 3: combine `g5_pivot` + `adl_l2_le` + `hsupC` + `hL1`.
  have hcs := SCGeom.g5_pivot (u.D.μ (u.c 0))
    (fun ℓ => (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c))
    (u.hD.1 (u.c 0)) u.pivR hCpiv0_0 hpiv_and_L1.1
  have hl2 := SCGen.adl_l2_le (u.D.μ (u.c 0))
    (fun ℓ => (u.D.pin (u.c 0) ℓ).massOn u.ℓ₀ (univ.map u.c))
    (u.hD.1 (u.c 0))
    (fun ℓ => SCGen.massOn_nonneg _ (SCGen.pin_pos u.D u.hD (u.c 0) ℓ) u.ℓ₀ _)
    hsupC
  have hdn_eq : SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) =
      (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) :=
    (SCGeom.rpow_neg_eq_dneg hd0 _).symm
  have hsup0 : 0 ≤ θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2) := by
    have := θ.hCsup; have := (SCGeom.dneg_pos (Real.log d) (SCGeom.gammaG1 Cm * B / 2)).le; positivity
  have htot : g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR ≤
      (Cpiv0 * θ.Csup * θ.Csup * Cpair) * (M ^ 2) ^ (m + 1) * (1 + (A : ℝ) + B) ^ 4 *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) * GeomG2.zG u.X.G d u.X.v u.X.N := by
    calc g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR
        ≤ Cpiv0 * ((θ.Csup * M ^ (m + 1) * SCGeom.dneg (Real.log d) (SCGeom.gammaG1 Cm * B / 2)) *
            (M ^ (m + 1) * θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
              GeomG2.zG u.X.G d u.X.v u.X.N)) :=
          hcs.trans (mul_le_mul_of_nonneg_left
            (hl2.trans (mul_le_mul_of_nonneg_left hpiv_and_L1.2 hsup0)) hCpiv0_0)
      _ = (Cpiv0 * θ.Csup * θ.Csup * Cpair) * (M ^ 2) ^ (m + 1) * (1 + (A : ℝ) + B) ^ 4 *
            (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) * GeomG2.zG u.X.G d u.X.v u.X.N := by
          rw [hdn_eq, ← pow_mul]
          have : M ^ (m + 1) * M ^ (m + 1) = M ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; omega
          linear_combination (Cpiv0 * θ.Csup * θ.Csup * Cpair * (1 + (A : ℝ) + B) ^ 4 *
            (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) * GeomG2.zG u.X.G d u.X.v u.X.N) * this
  have hCpow : (Cpiv0 * θ.Csup * θ.Csup * Cpair) * (M ^ 2) ^ (m + 1) ≤ (C0 * M ^ 2) ^ (m + 2) := by
    rw [mul_pow]
    have h1 : Cpiv0 * θ.Csup * θ.Csup * Cpair ≤ C0 ^ (m + 2) :=
      (le_max_right 1 _).trans (le_self_pow₀ hC0_1 (by omega))
    have h2 : (M ^ 2) ^ (m + 1) ≤ (M ^ 2) ^ (m + 2) :=
      pow_le_pow_right₀ (one_le_pow₀ hM1) (Nat.le_succ _)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [LongCycle.ratio, div_le_iff₀ hZ]
  have hfac0 : 0 ≤ (1 + (A : ℝ) + B) ^ 4 * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) *
      GeomG2.zG u.X.G d u.X.v u.X.N :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le) hZ.le
  calc g7Sum u.D u.ℓ₀ (univ.map u.c) (u.c 0) u.pivR
      ≤ ((Cpiv0 * θ.Csup * θ.Csup * Cpair) * (M ^ 2) ^ (m + 1)) *
          ((1 + (A : ℝ) + B) ^ 4 * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) *
            GeomG2.zG u.X.G d u.X.v u.X.N) := by linarith
    _ ≤ (C0 * M ^ 2) ^ (m + 2) *
          ((1 + (A : ℝ) + B) ^ 4 * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * B / 2)) *
            GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_right hCpow hfac0
    _ = _ := by ring

end CritFPTAS.GeomG37.N
