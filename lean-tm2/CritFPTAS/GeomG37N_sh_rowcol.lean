import CritFPTAS.GeomG37Defs

/-!
# F7a node `sh_rowcol` (`geometry.md:44`)

Proves `CritFPTAS.GeomG37.N.sh_rowcol_proof` (sorry-free), matching `GeomG37Nodes.lean:50` verbatim.
Never imports `GeomG37Nodes`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

/-- Row sum bound for a `ShPair`: `∑_j P_{ij} ≤ C` (`= C · d^{-γ·0}`). -/
private lemma sh_row_le {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) {r : ℕ} (u : ShPair d Cm θ r) (i : ℕ) :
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
    have hne : u.arm₁ x ≠ [] := by
      intro h; have := (u.harm₁ x).2; rw [h] at this; simp at this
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
  have hK0 : 0 ≤ θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv := by
    have := θ.hCsup; positivity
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

/-- Column sum bound for a `ShPair`: `∑_i P_{ij} ≤ C · d^{-γ r}`. -/
private lemma sh_col_le {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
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
        have hD : (u.arm₁ x).getLastD (u.X.v j) = w₁ := by
          rw [List.getLastD_eq_getLast?, hxw₁]; rfl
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
            have hne : u.arm₁ x ≠ [] := by
              intro h; have := (u.harm₁ x).2; rw [h] at this; simp at this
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

/-- Total pair mass bound for a `ShPair`: `∑_{i,j} P_{ij} ≤ Csup · g3C · (1+r)^4 · Z`. -/
private lemma sh_total_le {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) {r : ℕ} (u : ShPair d Cm θ r) :
    ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j ≤
      θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (r : ℝ)) ^ 4 *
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
      calc u.μ₁ x * u.μ₂ y * u.Aker x y ≤ u.μ₁ x * u.μ₂ y * θ.Csup :=
            mul_le_mul_of_nonneg_left (u.hAkerSup x y) hμ0
        _ = θ.Csup * (u.μ₁ x * u.μ₂ y) := by ring
  have hsh := SC.Hrel.g3sh_count hd θ.D0 θ.hCext hCpiv u.X r u.ipos₁ u.arm₁ u.μ₁ u.k₂ u.μ₂
    u.hμ₁ u.hμ₂ (fun x => (u.harm₁ x).2) u.hext₁ u.hpiv₂
  have hpc := pcN1a_le_zG hd u.X u.hdeg
  have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext hCpiv
  calc ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y
      ≤ θ.Csup * _ := hpt
    _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (r : ℝ)) ^ 4 *
          SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X)) := mul_le_mul_of_nonneg_left hsh θ.hCsup
    _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) * (1 + (r : ℝ)) ^ 4 *
          GeomG2.zG u.X.G d u.X.v u.X.N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpc (by positivity)) θ.hCsup
    _ = _ := by ring

/-- **Node `sh_rowcol`** (`GeomG37Nodes.lean:50`, verbatim type). -/
theorem sh_rowcol_proof {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, ∀ u : ShPair d Cm θ r,
      u.ratio ≤ C * (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ))) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
  have hCpiv : 0 ≤ max 1 θ.Cpiv := le_trans zero_le_one (le_max_left _ _)
  set Crow := θ.Cext * (((d : ℝ) + 1) / d) * θ.Csup * (3 * (d : ℝ) ^ θ.D0) * max 1 θ.Cpiv with hCrow
  set Ccol := max 1 θ.Cpiv * θ.Csup * (3 * (d : ℝ) ^ θ.D0) *
    (θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d)) with hCcol
  set Crc := max Crow Ccol with hCrc
  set Ctot := θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext (max 1 θ.Cpiv) with hCtot
  have hCrow0 : 0 ≤ Crow := by rw [hCrow]; have := θ.hCext; have := θ.hCsup; positivity
  have hCrc0 : 0 ≤ Crc := le_trans hCrow0 (le_max_left _ _)
  have hCtot0 : 0 ≤ Ctot := by
    rw [hCtot]; have := θ.hCsup; have := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext hCpiv; positivity
  refine ⟨Crc * Ctot, mul_nonneg hCrc0 hCtot0, fun r u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have htot := sh_total_le hd θ u
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hzero : (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ))) = 1 := by simp
  have hrows : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      Crc * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ))) *
        (Ctot * (1 + (r : ℝ)) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) := by
    rw [hzero, mul_one]
    have h1 : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
        Crc * ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hs0 : 0 ≤ ∑ j ∈ range (u.X.N + 1), u.P i j := sum_nonneg fun j _ => u.P_nonneg i j
      rw [sq]
      exact mul_le_mul_of_nonneg_right ((sh_row_le hd θ u i).trans (le_max_left _ _)) hs0
    exact h1.trans (mul_le_mul_of_nonneg_left htot hCrc0)
  have hcols : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      Crc * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
        (Ctot * (1 + (r : ℝ)) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) := by
    have h1 : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
        Crc * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
          ∑ j ∈ range (u.X.N + 1), ∑ i ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hs0 : 0 ≤ ∑ i ∈ range (u.X.N + 1), u.P i j := sum_nonneg fun i _ => u.P_nonneg i j
      have hcol : ∑ i ∈ range (u.X.N + 1), u.P i j ≤ Crc * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) :=
        (sh_col_le hd hCm hN6 θ u j).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hd0 _).le)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hcol hs0
    rw [Finset.sum_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htot
      (mul_nonneg hCrc0 (Real.rpow_pos_of_pos hd0 _).le))
  rw [ShPair.ratio, div_le_iff₀ hZ]
  unfold ShPair.sqSum
  linarith

end CritFPTAS.GeomG37.N
