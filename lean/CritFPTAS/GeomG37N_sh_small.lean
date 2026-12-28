import CritFPTAS.GeomG37Defs

/-!
# F7a node `sh_small` (`geometry.md:44`)

Proves `CritFPTAS.GeomG37.N.sh_small_proof` (sorry-free), matching `GeomG37Nodes.lean:74` verbatim.
Never imports `GeomG37Nodes`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

private lemma sh_aG3_absorb {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (r : ℕ) :
    let a := SCGeom.aG3 (SCGeom.gammaG1 Cm) r
    a ≤ r ∧
    (1 + ((6 * a : ℕ) : ℝ)) ^ 6 ≤ 6 ^ 6 * (1 + (r : ℝ)) ^ 6 ∧
    (d : ℝ) ^ (2 * (6 * a) + 1) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) ≤
      (d : ℝ) * (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) := by
  intro a
  have hγ := SCGeom.gammaG1_pos_le hCm
  have ha_le : (a : ℝ) ≤ SCGeom.gammaG1 Cm * r / 32 :=
    Nat.floor_le (by have := hγ.1; positivity)
  have ha_le_r : (a : ℝ) ≤ r := by
    have : SCGeom.gammaG1 Cm * r / 32 ≤ r := by nlinarith [hγ.2]
    linarith
  have har : a ≤ r := by exact_mod_cast ha_le_r
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨har, ?_, ?_⟩
  · have h6 : 1 + ((6 * a : ℕ) : ℝ) ≤ 6 * (1 + (r : ℝ)) := by push_cast; linarith
    calc (1 + ((6 * a : ℕ) : ℝ)) ^ 6 ≤ (6 * (1 + (r : ℝ))) ^ 6 :=
          pow_le_pow_left₀ (by positivity) h6 6
      _ = 6 ^ 6 * (1 + (r : ℝ)) ^ 6 := by ring
  · have hpow : (d : ℝ) ^ (2 * (6 * a) + 1) = (d : ℝ) ^ (((2 * (6 * a) + 1 : ℕ) : ℝ)) :=
      (Real.rpow_natCast (d : ℝ) _).symm
    rw [hpow, ← Real.rpow_add hd0]
    have hexp : (((2 * (6 * a) + 1 : ℕ) : ℝ)) + -(SCGeom.gammaG1 Cm * r) ≤ 1 + -(a : ℝ) := by
      push_cast; linarith
    calc (d : ℝ) ^ ((((2 * (6 * a) + 1 : ℕ) : ℝ)) + -(SCGeom.gammaG1 Cm * r))
        ≤ (d : ℝ) ^ ((1 : ℝ) + -(a : ℝ)) := Real.rpow_le_rpow_of_exponent_le hd1 hexp
      _ = (d : ℝ) * (d : ℝ) ^ (-(a : ℝ)) := by rw [Real.rpow_add hd0, Real.rpow_one]
      _ ≤ (d : ℝ) * (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) := by
          have ha0 : (1 : ℝ) ≤ 1 + (a : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
          have hda0 : 0 ≤ (d : ℝ) ^ (-(a : ℝ)) := (Real.rpow_pos_of_pos hd0 _).le
          nlinarith [mul_le_mul_of_nonneg_left ha0 hd0.le]

private lemma sh_small_row_le {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) {r : ℕ} (u : ShPair d Cm θ r)
    (i : ℕ) :
    ∑ j ∈ range (u.X.N + 1), u.P i j ≤
      θ.Cext * (((d : ℝ) + 1) / d) * θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv := by
  classical
  rw [u.row_sum_eq]
  have hCpiv : 0 ≤ max 1 θ.Cpiv := le_trans zero_le_one (le_max_left _ _)
  have hperX : ∀ x : u.Λ₁, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y ≤
      u.μ₁ x * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv) := by
    intro x
    have hrew : ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y = u.μ₁ x * ∑ y, u.μ₂ y * u.Aker x y := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun y _ => by ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (u.hμ₁ x)
    have hne : u.arm₁ x ≠ [] := by intro h; have := (u.harm₁ x).2; rw [h] at this; simp at this
    set w₁ := (u.arm₁ x).getLast hne with hw₁
    have hlast₁ : (u.arm₁ x).getLast? = some w₁ := List.getLast?_eq_some_getLast hne
    set Bk := (range (u.X.N + 1)).filter (fun k => u.X.G.edist w₁ (u.X.v k) ≤ (θ.D0 : ℕ∞)) with hBk
    have hBcard : (Bk.card : ℝ) ≤ 3 * (d : ℝ) ^ θ.D0 := by
      exact_mod_cast GeomG2.card_pivots_near u.X.G hd u.hdeg u.hbb w₁ θ.D0
    set Fy := univ.filter (fun y : u.Λ₂ => u.k₂ y ∈ Bk) with hFy
    have h1 : ∑ y, u.μ₂ y * u.Aker x y ≤ θ.Csup * ∑ y ∈ Fy, u.μ₂ y := by
      rw [Finset.mul_sum, hFy, Finset.sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hA : u.Aker x y = 0
      · rw [hA, mul_zero]; split_ifs <;> [exact mul_nonneg θ.hCsup (u.hμ₂ y); exact le_rfl]
      · obtain ⟨-, hkN, w₁', hw1', hdist⟩ := edist_last_of_g3Sh u.X (u.hsupp x y hA)
        have hw1eq : w₁' = w₁ := Option.some.inj (hw1'.symm.trans hlast₁)
        subst hw1eq
        have hmem : u.k₂ y ∈ Bk := by
          rw [hBk, mem_filter, mem_range]; exact ⟨Nat.lt_succ_of_le hkN, hdist⟩
        rw [if_pos hmem, mul_comm θ.Csup]
        exact mul_le_mul_of_nonneg_left (u.hAkerSup x y) (u.hμ₂ y)
    refine h1.trans ?_
    have hsumK : ∑ y ∈ Fy, u.μ₂ y ≤ (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := u.k₂) (t := Bk) (fun y hy => (mem_filter.1 hy).2)]
      calc _ ≤ ∑ _k ∈ Bk, max 1 θ.Cpiv := by
            refine sum_le_sum fun k _ => le_trans
              (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => u.hμ₂ y) (u.hpiv₂ k)
            rw [mem_filter] at hy ⊢; exact ⟨mem_univ _, hy.2⟩
        _ = (Bk.card : ℝ) * max 1 θ.Cpiv := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv := mul_le_mul_of_nonneg_right hBcard hCpiv
    calc θ.Csup * ∑ y ∈ Fy, u.μ₂ y ≤ θ.Csup * ((3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv) :=
          mul_le_mul_of_nonneg_left hsumK θ.hCsup
      _ = _ := by ring
  have hK0 : 0 ≤ θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv := by have := θ.hCsup; positivity
  have hpiv := hpiv_of_hext hd u.X u.hdeg θ.hCext u.ipos₁ u.arm₁ u.μ₁ u.hμ₁ u.harm₁ u.hext₁ i
  calc ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y
      ≤ ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
          u.μ₁ x * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv) :=
        sum_le_sum fun x _ => hperX x
    _ = (∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), u.μ₁ x) *
          (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv) := by rw [← Finset.sum_mul]
    _ ≤ (θ.Cext * (((d : ℝ) + 1) / d)) * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv) :=
        mul_le_mul_of_nonneg_right hpiv hK0
    _ = _ := by ring

private lemma sh_small_col_le {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) {r : ℕ} (u : ShPair d Cm θ r) (j : ℕ) :
    ∑ i ∈ range (u.X.N + 1), u.P i j ≤
      max 1 θ.Cpiv * θ.Csup * (3 * (d : ℝ) ^ θ.D0) *
        (θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d)) *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := by
  classical
  rw [u.col_sum_eq]
  set Ccol := θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d) with hCcol
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hCcol0 : 0 ≤ Ccol := by rw [hCcol]; unfold SCGeom.CG1; have := θ.hCext; positivity
  set Bw := univ.filter (fun z : u.V => u.X.G.edist z (u.X.v j) ≤ (θ.D0 : ℕ∞)) with hBw
  have hBcard : (Bw.card : ℝ) ≤ 3 * (d : ℝ) ^ θ.D0 := by
    exact_mod_cast GeomG2.card_ball_le u.X.G hd u.hdeg (u.X.v j) θ.D0
  have hperY : ∀ y ∈ univ.filter (fun y : u.Λ₂ => u.k₂ y = j),
      ∑ x, u.μ₁ x * u.μ₂ y * u.Aker x y ≤
        u.μ₂ y * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
    intro y hy
    have hjy : u.k₂ y = j := (mem_filter.1 hy).2
    have hrew : ∑ x, u.μ₁ x * u.μ₂ y * u.Aker x y = u.μ₂ y * ∑ x, u.μ₁ x * u.Aker x y := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun x _ => by ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (u.hμ₂ y)
    set Fx := univ.filter (fun x : u.Λ₁ => (u.arm₁ x).getLastD (u.X.v j) ∈ Bw) with hFx
    have h1 : ∑ x, u.μ₁ x * u.Aker x y ≤ θ.Csup * ∑ x ∈ Fx, u.μ₁ x := by
      rw [Finset.mul_sum, hFx, Finset.sum_filter]
      refine sum_le_sum fun x _ => ?_
      by_cases hA : u.Aker x y = 0
      · rw [hA, mul_zero]; split_ifs <;> [exact mul_nonneg θ.hCsup (u.hμ₁ x); exact le_rfl]
      · obtain ⟨-, -, w₁, hxw₁, hdist⟩ := edist_last_of_g3Sh u.X (u.hsupp x y hA)
        rw [hjy] at hdist
        have hD : (u.arm₁ x).getLastD (u.X.v j) = w₁ := by rw [List.getLastD_eq_getLast?, hxw₁]; rfl
        have hmem : (u.arm₁ x).getLastD (u.X.v j) ∈ Bw := by
          rw [hD, hBw, mem_filter]; exact ⟨mem_univ _, hdist⟩
        rw [if_pos hmem, mul_comm θ.Csup]
        exact mul_le_mul_of_nonneg_left (u.hAkerSup x y) (u.hμ₁ x)
    refine h1.trans ?_
    have hsumZ : ∑ x ∈ Fx, u.μ₁ x ≤
        (3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => (u.arm₁ x).getLastD (u.X.v j)) (t := Bw)
        (fun x hx => (mem_filter.1 hx).2)]
      calc _ ≤ ∑ z ∈ Bw, ∑ x ∈ univ.filter (fun x => (u.arm₁ x).getLast? = some z), u.μ₁ x := by
            refine sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => u.hμ₁ x
            rw [mem_filter] at hx ⊢
            have hne : u.arm₁ x ≠ [] := by intro h; have := (u.harm₁ x).2; rw [h] at this; simp at this
            have hEq : (u.arm₁ x).getLast? = some z := by
              rw [List.getLast?_eq_some_getLast hne]
              have hD := hx.2
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne] at hD
              simpa using hD
            exact ⟨mem_univ _, hEq⟩
        _ ≤ ∑ _z ∈ Bw, Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) :=
            sum_le_sum fun z _ => arm_col_of_hext hd hCm u.X u.hdeg u.hbb hN6 θ.hCext
              u.ipos₁ u.arm₁ u.μ₁ u.hμ₁ u.harm₁ u.hcap₁ u.hext₁ z
        _ = (Bw.card : ℝ) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
            mul_le_mul_of_nonneg_right hBcard
              (mul_nonneg hCcol0 (Real.rpow_pos_of_pos hd0 _).le)
    calc θ.Csup * ∑ x ∈ Fx, u.μ₁ x ≤
          θ.Csup * ((3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)))) :=
        mul_le_mul_of_nonneg_left hsumZ θ.hCsup
      _ = _ := by ring
  have hK0 : 0 ≤ θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := by
    have := θ.hCsup; have := (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * r))).le; positivity
  calc ∑ y ∈ univ.filter (fun y => u.k₂ y = j), ∑ x, u.μ₁ x * u.μ₂ y * u.Aker x y
      ≤ ∑ y ∈ univ.filter (fun y => u.k₂ y = j),
          u.μ₂ y * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
        sum_le_sum fun y hy => hperY y hy
    _ = (∑ y ∈ univ.filter (fun y => u.k₂ y = j), u.μ₂ y) *
          (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
        rw [← Finset.sum_mul]
    _ ≤ max 1 θ.Cpiv *
          (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
        mul_le_mul_of_nonneg_right (u.hpiv₂ j) hK0
    _ = _ := by ring

private lemma sh_small_total_le {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) {r : ℕ} (u : ShPair d Cm θ r) :
    ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j ≤
      θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (r : ℝ)) ^ 6 *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
  rw [u.sum_P_eq_total]
  have hCpiv : 0 ≤ max 1 θ.Cpiv := le_trans zero_le_one (le_max_left _ _)
  have hpt : ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y ≤
      θ.Csup * ∑ x, ∑ y, u.μ₁ x * u.μ₂ y *
        SC.Hrel.relShInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.k₂ y) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hA : u.Aker x y = 0
    · rw [hA, mul_zero]
      have := θ.hCsup; have := u.hμ₁ x; have := u.hμ₂ y
      have := SC.Hrel.relShInd_nonneg u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.k₂ y)
      positivity
    · have hrel : SC.Hrel.relShInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.k₂ y) = 1 := by
        unfold SC.Hrel.relShInd; exact if_pos (u.hsupp x y hA)
      rw [hrel, mul_one]
      have hμ0 : 0 ≤ u.μ₁ x * u.μ₂ y := mul_nonneg (u.hμ₁ x) (u.hμ₂ y)
      have := mul_le_mul_of_nonneg_left (u.hAkerSup x y) hμ0
      linarith
  have hsh := SC.Hrel.g3sh_count hd θ.D0 θ.hCext hCpiv u.X r u.ipos₁ u.arm₁ u.μ₁ u.k₂ u.μ₂
    u.hμ₁ u.hμ₂ (fun x => (u.harm₁ x).2) u.hext₁ u.hpiv₂
  have hpc := pcN1a_le_zG hd u.X u.hdeg
  have h1r : (1 : ℝ) ≤ 1 + (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hpow46 : (1 + (r : ℝ)) ^ 4 ≤ (1 + (r : ℝ)) ^ 6 := pow_le_pow_right₀ h1r (by norm_num)
  have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext hCpiv
  have hpc0 : 0 ≤ SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X) :=
    (pcN1a_ge_one d u.X.G (SC.Hrel.bb u.X)).trans' zero_le_one
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hpow46 hg3C0) hpc hpc0 (by positivity)
  calc ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y ≤ θ.Csup * _ := hpt
    _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (r : ℝ)) ^ 6 *
          GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_left (hsh.trans h2) θ.hCsup
    _ = _ := by ring

/-- **Node `sh_small`** (`GeomG37Nodes.lean:74`, verbatim type). -/
theorem sh_small_proof {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm)
    (hN5 : SCLevels.LVN5Stmt d) (hN6 : SCLevels.LVN6Stmt d)
    (hProx : ReceiverProxStmt d) (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ,
      0 < SCGeom.aG3 (SCGeom.gammaG1 Cm) r → θ.D0 + 1 < SCGeom.aG3 (SCGeom.gammaG1 Cm) r →
      ∀ u : ShPair d Cm θ r,
        u.ratio ≤ C * (1 + (r : ℝ)) ^ 6 *
          ((d : ℝ) ^ ((6 * SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ) - SCGeom.gammaG1 Cm * r) +
            (1 + SCGeom.aG3 (SCGeom.gammaG1 Cm) r) *
              (d : ℝ) ^ (-(SCGeom.aG3 (SCGeom.gammaG1 Cm) r : ℝ)) +
            (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
  classical
  obtain ⟨C₅, hC₅, hN5'⟩ := hN5
  have hCpiv : 0 ≤ max 1 θ.Cpiv := le_trans zero_le_one (le_max_left _ _)
  set Crow := θ.Cext * (((d : ℝ) + 1) / d) * θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv with hCrow
  set Ccol := max 1 θ.Cpiv * θ.Csup * (3 * (d : ℝ) ^ θ.D0) *
    (θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d)) with hCcol
  set Ctot := θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) with hCtot
  set Cgood := 12 * (θ.Csup * θ.Cext * max 1 θ.Cpiv * (((d : ℝ) + 1) / d) *
    (3 * (d : ℝ) ^ θ.D0)) with hCgood
  have hCrow0 : 0 ≤ Crow := by rw [hCrow]; have := θ.hCext; have := θ.hCsup; positivity
  have hCcol0 : 0 ≤ Ccol := by rw [hCcol]; unfold SCGeom.CG1; have := θ.hCext; have := θ.hCsup; positivity
  have hCtot0 : 0 ≤ Ctot := by
    rw [hCtot]; have := θ.hCsup; have := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext hCpiv; positivity
  have hCgood0 : 0 ≤ Cgood := by rw [hCgood]; have := θ.hCsup; have := θ.hCext; positivity
  set Cbad := 2 * Crow * Ccol * C₅ * 6 ^ 6 * (d : ℝ) with hCbad
  have hCbad0 : 0 ≤ Cbad := by rw [hCbad]; positivity
  refine ⟨Cbad + 2 * Cgood * Ctot + Ccol * Ctot, by positivity, fun r h0a haD u => ?_⟩
  set a := SCGeom.aG3 (SCGeom.gammaG1 Cm) r with haDef
  obtain ⟨har, h6poly, habs⟩ := sh_aG3_absorb hd hCm r
  have hZ := zG_pos hd u.X u.hdeg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set B := GeomG2.badT u.X.G u.X.v u.X.N (6 * a) with hB
  set G := (range (u.X.N + 1)).filter (fun j => j ∉ B) with hG
  have htot := sh_small_total_le hd θ u
  have hsplit : ∀ i, ∑ j ∈ range (u.X.N + 1), u.P i j =
      (∑ j ∈ B, u.P i j) + ∑ j ∈ G, u.P i j := by
    intro i
    have h1 := (Finset.sum_filter_add_sum_filter_not (range (u.X.N + 1)) (· ∈ B) (u.P i)).symm
    have hBeq : (range (u.X.N + 1)).filter (· ∈ B) = B := by
      ext j; rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨GeomG2.badT_subset u.X.G u.X.v u.X.N (6 * a) h, h⟩⟩
    rw [hBeq] at h1
    exact h1
  have hrow_split : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      2 * (∑ i ∈ range (u.X.N + 1), (∑ j ∈ B, u.P i j) ^ 2) +
        2 * (∑ i ∈ range (u.X.N + 1), (∑ j ∈ G, u.P i j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [hsplit i]
    nlinarith [sq_nonneg ((∑ j ∈ B, u.P i j) - ∑ j ∈ G, u.P i j)]
  -- 1. Bad-receiver contribution
  have hbad_row : ∀ i, ∑ j ∈ B, u.P i j ≤ Crow := fun i =>
    (sum_le_sum_of_subset_of_nonneg (GeomG2.badT_subset u.X.G u.X.v u.X.N (6 * a))
      fun j _ _ => u.P_nonneg i j).trans (sh_small_row_le hd θ u i)
  have hbad_card : (B.card : ℝ) ≤
      C₅ * (1 + ((6 * a : ℕ) : ℝ)) ^ 6 * (d : ℝ) ^ (2 * (6 * a) + 1) *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    rw [hB, GeomG2.card_badT]
    exact (hN5' u.V u.X.G u.hdeg u.X.v u.X.N u.hbb (6 * a)).2
  have hbad_sum : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ B, u.P i j) ^ 2 ≤
      Crow * Ccol * C₅ * 6 ^ 6 * (d : ℝ) * (1 + (r : ℝ)) ^ 6 *
        ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) * GeomG2.zG u.X.G d u.X.v u.X.N := by
    have h1 : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ B, u.P i j) ^ 2 ≤
        Crow * ∑ j ∈ B, ∑ i ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hs0 : 0 ≤ ∑ j ∈ B, u.P i j := sum_nonneg fun j _ => u.P_nonneg i j
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hbad_row i) hs0
    have h2 : ∑ j ∈ B, ∑ i ∈ range (u.X.N + 1), u.P i j ≤
        (B.card : ℝ) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
      calc _ ≤ ∑ _j ∈ B, Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) :=
            sum_le_sum fun j _ => sh_small_col_le hd hCm hN6 θ u j
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h3 : (B.card : ℝ) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) ≤
        Ccol * C₅ * 6 ^ 6 * (d : ℝ) * (1 + (r : ℝ)) ^ 6 *
          ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) * GeomG2.zG u.X.G d u.X.v u.X.N := by
      calc (B.card : ℝ) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)))
          ≤ (C₅ * (1 + ((6 * a : ℕ) : ℝ)) ^ 6 * (d : ℝ) ^ (2 * (6 * a) + 1) *
              GeomG2.zG u.X.G d u.X.v u.X.N) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) :=
            mul_le_mul_of_nonneg_right hbad_card
              (mul_nonneg hCcol0 (Real.rpow_pos_of_pos hd0 _).le)
        _ = Ccol * C₅ * (1 + ((6 * a : ℕ) : ℝ)) ^ 6 *
              ((d : ℝ) ^ (2 * (6 * a) + 1) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) *
              GeomG2.zG u.X.G d u.X.v u.X.N := by ring
        _ ≤ Ccol * C₅ * (6 ^ 6 * (1 + (r : ℝ)) ^ 6) *
              ((d : ℝ) * (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) *
              GeomG2.zG u.X.G d u.X.v u.X.N := by
            have hstep := mul_le_mul h6poly habs
              (by have := (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * r))).le; positivity)
              (by positivity)
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstep (mul_nonneg hCcol0 hC₅)) hZ.le
            linarith
        _ = _ := by ring
    calc _ ≤ Crow * ∑ j ∈ B, ∑ i ∈ range (u.X.N + 1), u.P i j := h1
      _ ≤ Crow * _ := mul_le_mul_of_nonneg_left (h2.trans h3) hCrow0
      _ = _ := by ring
  -- 2. Good-receiver contribution (via `hProx` at `s = 0`)
  have hgood_row : ∀ i ∈ range (u.X.N + 1),
      ∑ j ∈ G, u.P i j ≤ Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) := by
    intro i hi
    have hiN : i ≤ u.X.N := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hrew : ∑ j ∈ G, u.P i j =
        ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
          ∑ y ∈ univ.filter (fun y => u.k₂ y ≤ u.X.N ∧ u.k₂ y ∉ B),
            u.μ₁ x * u.μ₂ y * u.Aker x y := by
      unfold ShPair.P
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => ?_
      have hmaps : ∀ y ∈ univ.filter (fun y => u.k₂ y ≤ u.X.N ∧ u.k₂ y ∉ B), u.k₂ y ∈ G := by
        intro y hy
        rw [mem_filter] at hy
        rw [hG, mem_filter, mem_range]
        exact ⟨Nat.lt_succ_of_le hy.2.1, hy.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
      ext y
      simp only [mem_filter, mem_univ, true_and]
      have hjN : j ≤ u.X.N := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hj).1)
      have hjB : j ∉ B := (mem_filter.1 hj).2
      exact ⟨fun h => ⟨⟨h ▸ hjN, h ▸ hjB⟩, h⟩, fun h => h.2⟩
    rw [hrew]
    have hw₂_le : ∀ y, u.k₂ y ≤ u.X.N → u.X.G.edist (u.X.v (u.k₂ y)) (u.X.v (u.k₂ y)) ≤ ((0 : ℕ) : ℕ∞) := by
      intro y _; simp
    have hsupp' : ∀ x y, u.Aker x y ≠ 0 → u.k₂ y ≤ u.X.N ∧
        ∃ w₁, (u.arm₁ x).getLast? = some w₁ ∧ u.X.G.edist w₁ (u.X.v (u.k₂ y)) ≤ (θ.D0 : ℕ∞) := by
      intro x y hA
      obtain ⟨-, hkN, w₁, hxw₁, hdist⟩ := edist_last_of_g3Sh u.X (u.hsupp x y hA)
      exact ⟨hkN, w₁, hxw₁, hdist⟩
    have hp := hProx u.V u.X u.hdeg u.hbb θ.hCsup θ.hCext hCpiv har h0a haD
      u.ipos₁ u.arm₁ u.μ₁ u.k₂ (fun y => u.X.v (u.k₂ y)) u.μ₂ u.Aker u.hμ₁ u.hμ₂ u.hAker0 u.hAkerSup
      u.harm₁ u.hext₁ u.hpiv₂ hw₂_le hsupp' i hiN
    refine hp.trans ?_
    have hda : ((d : ℝ)⁻¹) ^ a = (d : ℝ) ^ (-(a : ℝ)) := by
      rw [← SCGeom.dneg_log_nat (by omega : 0 < d), ← SCGeom.rpow_neg_eq_dneg hd0]
    rw [hda]
    have h12 : 12 * (a : ℝ) + 1 ≤ 12 * (1 + (a : ℝ)) := by linarith
    have hpre : 0 ≤ θ.Csup * θ.Cext * max 1 θ.Cpiv * (((d : ℝ) + 1) / d) *
        (3 * (d : ℝ) ^ θ.D0) * (d : ℝ) ^ (-(a : ℝ)) := by
      have := θ.hCsup; have := θ.hCext; have := (Real.rpow_pos_of_pos hd0 (-(a : ℝ))).le; positivity
    have := mul_le_mul_of_nonneg_left h12 hpre
    rw [hCgood]; linarith
  have hgood_sum : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ G, u.P i j) ^ 2 ≤
      Cgood * Ctot * (1 + (r : ℝ)) ^ 6 * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    have h1 : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ G, u.P i j) ^ 2 ≤
        Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) *
          ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hs0 : 0 ≤ ∑ j ∈ G, u.P i j := sum_nonneg fun j _ => u.P_nonneg i j
      have hsub : ∑ j ∈ G, u.P i j ≤ ∑ j ∈ range (u.X.N + 1), u.P i j :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => u.P_nonneg i j
      calc (∑ j ∈ G, u.P i j) ^ 2 = (∑ j ∈ G, u.P i j) * (∑ j ∈ G, u.P i j) := sq _
        _ ≤ Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) * (∑ j ∈ G, u.P i j) :=
            mul_le_mul_of_nonneg_right (hgood_row i hi) hs0
        _ ≤ Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) * (∑ j ∈ range (u.X.N + 1), u.P i j) :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg hCgood0
              (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le))
    have hfac0 : 0 ≤ Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) :=
      mul_nonneg hCgood0 (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le)
    calc _ ≤ _ := h1
      _ ≤ Cgood * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) *
            (Ctot * (1 + (r : ℝ)) ^ 6 * GeomG2.zG u.X.G d u.X.v u.X.N) :=
          mul_le_mul_of_nonneg_left htot hfac0
      _ = _ := by ring
  -- 3. Column contribution
  have hcols : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      Ccol * Ctot * (1 + (r : ℝ)) ^ 6 * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    have h1 : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
        Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
          ∑ j ∈ range (u.X.N + 1), ∑ i ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hs0 : 0 ≤ ∑ i ∈ range (u.X.N + 1), u.P i j := sum_nonneg fun i _ => u.P_nonneg i j
      rw [sq]
      exact mul_le_mul_of_nonneg_right (sh_small_col_le hd hCm hN6 θ u j) hs0
    rw [Finset.sum_comm] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left htot
      (mul_nonneg hCcol0 (Real.rpow_pos_of_pos hd0 _).le))
    linarith
  -- Combine all three parts
  rw [ShPair.ratio, div_le_iff₀ hZ]
  unfold ShPair.sqSum
  have ht1 : 0 ≤ (d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) := (Real.rpow_pos_of_pos hd0 _).le
  have ht2 : 0 ≤ (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos hd0 _).le
  have ht3 : 0 ≤ (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := (Real.rpow_pos_of_pos hd0 _).le
  have hr6 : 0 ≤ (1 + (r : ℝ)) ^ 6 := by positivity
  have hcomb : (∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2) +
      (∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2) ≤
      ((Cbad + 2 * Cgood * Ctot) * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) +
        (Ccol * Ctot) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) *
        ((1 + (r : ℝ)) ^ 6 * GeomG2.zG u.X.G d u.X.v u.X.N) := by
    rw [hCbad]; linarith
  refine hcomb.trans ?_
  have hle_sum :
      (Cbad + 2 * Cgood * Ctot) * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) +
        (Ccol * Ctot) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) ≤
      (Cbad + 2 * Cgood * Ctot + Ccol * Ctot) *
        ((d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) +
          (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) +
          (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
    have hA0 : 0 ≤ Cbad + 2 * Cgood * Ctot := by positivity
    have hB0 : 0 ≤ Ccol * Ctot := mul_nonneg hCcol0 hCtot0
    have h1 : 0 ≤ (Cbad + 2 * Cgood * Ctot + Ccol * Ctot) *
        (d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) := mul_nonneg (add_nonneg hA0 hB0) ht1
    have h2 : 0 ≤ (Ccol * Ctot) * ((1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ))) := mul_nonneg hB0 ht2
    have h3 : 0 ≤ (Cbad + 2 * Cgood * Ctot) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := mul_nonneg hA0 ht3
    linarith
  have hmul := mul_le_mul_of_nonneg_right hle_sum (mul_nonneg hr6 hZ.le)
  have hre : ((Cbad + 2 * Cgood * Ctot + Ccol * Ctot) *
        ((d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) +
          (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) +
          (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)))) *
        ((1 + (r : ℝ)) ^ 6 * GeomG2.zG u.X.G d u.X.v u.X.N) =
      (Cbad + 2 * Cgood * Ctot + Ccol * Ctot) * (1 + (r : ℝ)) ^ 6 *
        ((d : ℝ) ^ ((6 * a : ℝ) - SCGeom.gammaG1 Cm * r) +
          (1 + (a : ℝ)) * (d : ℝ) ^ (-(a : ℝ)) +
          (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) *
        GeomG2.zG u.X.G d u.X.v u.X.N := by ring
  exact hmul.trans_eq hre

end CritFPTAS.GeomG37.N
