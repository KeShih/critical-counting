import CritFPTAS.GeomG37Defs

/-!
# F7a node `un_rowcol` (`geometry.md:44`)

Proves `CritFPTAS.GeomG37.N.un_rowcol_proof` (sorry-free), matching `GeomG37Nodes.lean:42` verbatim.
Never imports `GeomG37Nodes`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

/-- Row sum bound for an `UnPair`: `∑_j P_{ij} ≤ C · d^{-γ s}`. -/
private lemma un_row_le {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) {r s : ℕ} (u : UnPair d Cm θ r s) (i : ℕ) :
    ∑ j ∈ range (u.X.N + 1), u.P i j ≤
      θ.Cext * (((d : ℝ) + 1) / d) * θ.Csup * (3 * (d : ℝ) ^ θ.D0) *
        (θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d)) *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) := by
  classical
  rw [u.row_sum_eq]
  set Ccol := θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d) with hCcol
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hCcol0 : 0 ≤ Ccol := by
    rw [hCcol]; unfold SCGeom.CG1; have := θ.hCext; positivity
  have hperX : ∀ x : u.Λ₁, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y ≤
      u.μ₁ x * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) := by
    intro x
    have hrew : ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y = u.μ₁ x * ∑ y, u.μ₂ y * u.Aker x y := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun y _ => by ring
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (u.hμ₁ x)
    have hne : u.arm₁ x ≠ [] := by
      intro h; have := (u.harm₁ x).2; rw [h] at this; simp at this
    set w₁ := (u.arm₁ x).getLast hne with hw₁
    have hlast₁ : (u.arm₁ x).getLast? = some w₁ := List.getLast?_eq_some_getLast hne
    set Bw := univ.filter (fun z : u.V => u.X.G.edist z w₁ ≤ (θ.D0 : ℕ∞)) with hBw
    have hBcard : (Bw.card : ℝ) ≤ 3 * (d : ℝ) ^ θ.D0 := by
      exact_mod_cast GeomG2.card_ball_le u.X.G hd u.hdeg w₁ θ.D0
    have hpt : ∑ y, u.μ₂ y * u.Aker x y ≤
        θ.Csup * ∑ z ∈ Bw, ∑ y ∈ univ.filter (fun y => (u.arm₂ y).getLast? = some z), u.μ₂ y := by
      set Fy := univ.filter (fun y : u.Λ₂ => (u.arm₂ y).getLastD w₁ ∈ Bw) with hFy
      have h1 : ∑ y, u.μ₂ y * u.Aker x y ≤ θ.Csup * ∑ y ∈ Fy, u.μ₂ y := by
        rw [Finset.mul_sum, hFy, Finset.sum_filter]
        refine sum_le_sum fun y _ => ?_
        by_cases hA : u.Aker x y = 0
        · rw [hA, mul_zero]; split_ifs <;> [exact mul_nonneg θ.hCsup (u.hμ₂ y); exact le_rfl]
        · obtain ⟨-, -, w₁', w₂, hw1', hw2, hdist⟩ := edist_last_of_relUn u.X (u.hsupp x y hA)
          have hw1eq : w₁' = w₁ := Option.some.inj (hw1'.symm.trans hlast₁)
          subst hw1eq
          have hD : (u.arm₂ y).getLastD w₁ = w₂ := by
            rw [List.getLastD_eq_getLast?, hw2]; rfl
          have hmem : (u.arm₂ y).getLastD w₁ ∈ Bw := by
            rw [hD, hBw, mem_filter, SimpleGraph.edist_comm]; exact ⟨mem_univ _, hdist⟩
          rw [if_pos hmem, mul_comm θ.Csup]
          exact mul_le_mul_of_nonneg_left (u.hAkerSup x y) (u.hμ₂ y)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ θ.hCsup)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => (u.arm₂ y).getLastD w₁) (t := Bw)
        (fun y hy => (mem_filter.1 hy).2)]
      refine sum_le_sum fun z _ => sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => u.hμ₂ y
      rw [mem_filter] at hy ⊢
      have hne2 : u.arm₂ y ≠ [] := by
        intro h; have := (u.harm₂ y).2; rw [h] at this; simp at this
      have hEq : (u.arm₂ y).getLast? = some z := by
        rw [List.getLast?_eq_some_getLast hne2]
        have hD := hy.2
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2] at hD
        simpa using hD
      exact ⟨mem_univ _, hEq⟩
    refine hpt.trans ?_
    have hsumZ : ∑ z ∈ Bw, ∑ y ∈ univ.filter (fun y => (u.arm₂ y).getLast? = some z), u.μ₂ y ≤
        (3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) := by
      calc _ ≤ ∑ _z ∈ Bw, Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) :=
            sum_le_sum fun z _ => arm_col_of_hext hd hCm u.X u.hdeg u.hbb hN6 θ.hCext
              u.ipos₂ u.arm₂ u.μ₂ u.hμ₂ u.harm₂ u.hcap₂ u.hext₂ z
        _ = (Bw.card : ℝ) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) :=
            mul_le_mul_of_nonneg_right hBcard
              (mul_nonneg hCcol0 (Real.rpow_pos_of_pos hd0 _).le)
    calc θ.Csup * _ ≤ θ.Csup * ((3 * (d : ℝ) ^ θ.D0) * (Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)))) :=
          mul_le_mul_of_nonneg_left hsumZ θ.hCsup
      _ = _ := by ring
  have hK0 : 0 ≤ θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) := by
    have := θ.hCsup; have := (Real.rpow_pos_of_pos hd0 (-(SCGeom.gammaG1 Cm * s))).le; positivity
  have hpiv := hpiv_of_hext hd u.X u.hdeg θ.hCext u.ipos₁ u.arm₁ u.μ₁ u.hμ₁ u.harm₁ u.hext₁ i
  calc ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y
      ≤ ∑ x ∈ univ.filter (fun x => u.ipos₁ x = i),
          u.μ₁ x * (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) :=
        sum_le_sum fun x _ => hperX x
    _ = (∑ x ∈ univ.filter (fun x => u.ipos₁ x = i), u.μ₁ x) *
          (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) := by
        rw [← Finset.sum_mul]
    _ ≤ (θ.Cext * (((d : ℝ) + 1) / d)) *
          (θ.Csup * (3 * (d : ℝ) ^ θ.D0) * Ccol * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s))) :=
        mul_le_mul_of_nonneg_right hpiv hK0
    _ = _ := by ring

/-- Total pair mass bound for an `UnPair`: `∑_{i,j} P_{ij} ≤ 32 · Csup · g3C · (1+r)^4 · Z`. -/
private lemma un_total_le {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) {r s : ℕ} (hsr : s ≤ r)
    (u : UnPair d Cm θ r s) :
    ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j ≤
      32 * θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ)) ^ 4 *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
  rw [u.sum_P_eq_total]
  have hpt : ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y ≤
      θ.Csup * ((∑ x, ∑ y, u.μ₁ x * u.μ₂ y *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y)) +
        (∑ y, ∑ x, u.μ₂ y * u.μ₁ x *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x))) := by
    have hcomm : ∑ y, ∑ x, u.μ₂ y * u.μ₁ x *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x) =
        ∑ x, ∑ y, u.μ₁ x * u.μ₂ y *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hcomm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hA : u.Aker x y = 0
    · rw [hA, mul_zero]
      have := θ.hCsup; have := u.hμ₁ x; have := u.hμ₂ y
      have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y)
      have := SC.Hrel.g3UnInd_nonneg u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x)
      positivity
    · have hrel : SC.Hrel.relUnInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y) = 1 := by
        unfold SC.Hrel.relUnInd; exact if_pos (u.hsupp x y hA)
      have hadd := SC.Hrel.relUnInd_le_add u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y)
      rw [hrel] at hadd
      have hμ0 : 0 ≤ u.μ₁ x * u.μ₂ y := mul_nonneg (u.hμ₁ x) (u.hμ₂ y)
      have h1 : u.μ₁ x * u.μ₂ y * u.Aker x y ≤ θ.Csup * (u.μ₁ x * u.μ₂ y) := by
        calc u.μ₁ x * u.μ₂ y * u.Aker x y ≤ u.μ₁ x * u.μ₂ y * θ.Csup :=
              mul_le_mul_of_nonneg_left (u.hAkerSup x y) hμ0
          _ = θ.Csup * (u.μ₁ x * u.μ₂ y) := by ring
      have h2 : u.μ₁ x * u.μ₂ y ≤ u.μ₁ x * u.μ₂ y *
          (SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y) +
            SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x)) :=
        le_mul_of_one_le_right hμ0 hadd
      calc u.μ₁ x * u.μ₂ y * u.Aker x y ≤ θ.Csup * (u.μ₁ x * u.μ₂ y) := h1
        _ ≤ θ.Csup * _ := mul_le_mul_of_nonneg_left h2 θ.hCsup
        _ = _ := by ring
  have h1 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X r s u.ipos₁ u.arm₁ u.μ₁
    u.ipos₂ u.arm₂ u.μ₂ u.hμ₁ u.hμ₂ (fun x => (u.harm₁ x).2) (fun y => (u.harm₂ y).2)
    u.hext₁ u.hext₂
  have h2 := SC.Hrel.g3un_count hd θ.D0 θ.hCext θ.hCext u.X s r u.ipos₂ u.arm₂ u.μ₂
    u.ipos₁ u.arm₁ u.μ₁ u.hμ₂ u.hμ₁ (fun y => (u.harm₂ y).2) (fun x => (u.harm₁ x).2)
    u.hext₂ u.hext₁
  have hsrR : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr
  have hpoly : (1 + (r : ℝ) + s) ^ 4 ≤ 16 * (1 + (r : ℝ)) ^ 4 := by
    have hle : 1 + (r : ℝ) + s ≤ 2 * (1 + (r : ℝ)) := by linarith
    calc (1 + (r : ℝ) + s) ^ 4 ≤ (2 * (1 + (r : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hle 4
      _ = 16 * (1 + (r : ℝ)) ^ 4 := by ring
  have hpoly2 : (1 + (s : ℝ) + r) ^ 4 ≤ 16 * (1 + (r : ℝ)) ^ 4 := by
    have : (1 + (s : ℝ) + r) = (1 + (r : ℝ) + s) := by ring
    rw [this]; exact hpoly
  have hpc := pcN1a_le_zG hd u.X u.hdeg
  have hpc0 : 0 ≤ SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X) :=
    (pcN1a_ge_one d u.X.G (SC.Hrel.bb u.X)).trans' zero_le_one
  have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext θ.hCext
  have hsum_le :
      (∑ x, ∑ y, u.μ₁ x * u.μ₂ y *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₁ x) (u.arm₁ x) (u.ipos₂ y) (u.arm₂ y)) +
        (∑ y, ∑ x, u.μ₂ y * u.μ₁ x *
          SC.Hrel.g3UnInd u.X θ.D0 (u.ipos₂ y) (u.arm₂ y) (u.ipos₁ x) (u.arm₁ x)) ≤
      32 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ)) ^ 4 *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    have ha : SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ) + s) ^ 4 *
          SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X) ≤
        16 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ)) ^ 4 *
          GeomG2.zG u.X.G d u.X.v u.X.N := by
      have h1a := mul_le_mul (mul_le_mul_of_nonneg_left hpoly hg3C0) hpc hpc0 (by positivity)
      linarith
    have hb : SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (s : ℝ) + r) ^ 4 *
          SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X) ≤
        16 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ)) ^ 4 *
          GeomG2.zG u.X.G d u.X.v u.X.N := by
      have h2a := mul_le_mul (mul_le_mul_of_nonneg_left hpoly2 hg3C0) hpc hpc0 (by positivity)
      linarith
    linarith
  calc ∑ x, ∑ y, u.μ₁ x * u.μ₂ y * u.Aker x y
      ≤ θ.Csup * _ := hpt
    _ ≤ θ.Csup * (32 * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext * (1 + (r : ℝ)) ^ 4 *
          GeomG2.zG u.X.G d u.X.v u.X.N) := mul_le_mul_of_nonneg_left hsum_le θ.hCsup
    _ = _ := by ring

/-- **Node `un_rowcol`** (`GeomG37Nodes.lean:42`, verbatim type). -/
theorem un_rowcol_proof {d Cm : ℕ} (hd : 2 ≤ d) (hCm : 1 ≤ Cm) (hN6 : SCLevels.LVN6Stmt d)
    (θ : Param) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s : ℕ, s ≤ r → ∀ u : UnPair d Cm θ r s,
      u.ratio ≤ C * (1 + (r : ℝ)) ^ 4 *
        ((d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) + (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by
  set Crow := θ.Cext * (((d : ℝ) + 1) / d) * θ.Csup * (3 * (d : ℝ) ^ θ.D0) *
    (θ.Cext * SCGeom.CG1 d θ.Cdisp (((d : ℝ) + 1) / d)) with hCrow
  set Ctot := 32 * θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext θ.Cext with hCtot
  have hCrow0 : 0 ≤ Crow := by
    rw [hCrow]; unfold SCGeom.CG1; have := θ.hCext; have := θ.hCsup; positivity
  have hCtot0 : 0 ≤ Ctot := by
    rw [hCtot]; have := θ.hCsup; have := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext θ.hCext; positivity
  refine ⟨Crow * Ctot, mul_nonneg hCrow0 hCtot0, fun r s hsr u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  have htot := un_total_le hd θ hsr u
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hrows : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      Crow * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) *
        (Ctot * (1 + (r : ℝ)) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) := by
    have h1 : ∑ i ∈ range (u.X.N + 1), (∑ j ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
        Crow * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * s)) *
          ∑ i ∈ range (u.X.N + 1), ∑ j ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hs0 : 0 ≤ ∑ j ∈ range (u.X.N + 1), u.P i j := sum_nonneg fun j _ => u.P_nonneg i j
      rw [sq]
      exact mul_le_mul_of_nonneg_right (un_row_le hd hCm hN6 θ u i) hs0
    exact h1.trans (mul_le_mul_of_nonneg_left htot
      (mul_nonneg hCrow0 (Real.rpow_pos_of_pos hd0 _).le))
  have hcols : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
      Crow * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
        (Ctot * (1 + (r : ℝ)) ^ 4 * GeomG2.zG u.X.G d u.X.v u.X.N) := by
    have h1 : ∑ j ∈ range (u.X.N + 1), (∑ i ∈ range (u.X.N + 1), u.P i j) ^ 2 ≤
        Crow * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) *
          ∑ j ∈ range (u.X.N + 1), ∑ i ∈ range (u.X.N + 1), u.P i j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun j _ => ?_
      have hs0 : 0 ≤ ∑ i ∈ range (u.X.N + 1), u.P i j := sum_nonneg fun i _ => u.P_nonneg i j
      have hcol : ∑ i ∈ range (u.X.N + 1), u.P i j ≤ Crow * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := by
        have h := un_row_le hd hCm hN6 θ u.transpose j
        simp_rw [UnPair.transpose_P] at h
        exact h
      rw [sq]
      exact mul_le_mul_of_nonneg_right hcol hs0
    rw [Finset.sum_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htot
      (mul_nonneg hCrow0 (Real.rpow_pos_of_pos hd0 _).le))
  rw [UnPair.ratio, div_le_iff₀ hZ]
  unfold UnPair.sqSum
  linarith

end CritFPTAS.GeomG37.N
