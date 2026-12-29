import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `fixedRecv_ext_bound` (`ties.md:60`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset
open CritFPTAS.SCCube
open CritFPTAS.Probe2A2

/-- Class-1 `H60` external receiver sum via `SCGeom.count_total_small` and `(M2)` budget shift (`ties.md:60`). -/
theorem fixedRecv_ext_bound_proof : H60Stmt := by
  constructor
  · intro Name Row Word SetId Comp EIdx Shp _ _ _ _ _ _ _ _
      S Ext extOf shp kσ Mσ hk hExt hrows N q ε κ hN hq hNq hε hεκ hcard hbd
    classical
    have hC : (1 : ℝ) ≤ tieCstar := Real.one_le_exp (by norm_num)
    have hsub : univ.filter (fun c => S.ctype c = .fixedRecv) ⊆
        Ext.biUnion (fun x => univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x)) := by
      intro c hc
      have hct : S.ctype c = .fixedRecv := (mem_filter.mp hc).2
      obtain ⟨x, hxExt, hxc⟩ := hExt c hct
      exact mem_biUnion.mpr ⟨x, hxExt, mem_filter.mpr ⟨mem_univ _, hct, hxc⟩⟩
    have hdisj : (Ext : Set EIdx).PairwiseDisjoint
        (fun x => univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x)) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hcx hcy
      have hx := (mem_filter.mp hcx).2.2
      have hy := (mem_filter.mp hcy).2.2
      exact hxy (Option.some.inj (hx.symm.trans hy))
    have hstep1 : S.mass1 .fixedRecv ≤
        ∑ x ∈ Ext, ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x),
          S.w c * tieCstar ^ kσ (shp c) := by
      unfold CompSys.mass1
      calc ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv), S.w c * tieCstar ^ (S.names c).card
          ≤ ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv), S.w c * tieCstar ^ kσ (shp c) := by
            refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (S.w_nonneg c)
            exact pow_le_pow_right₀ hC ((SCGeom.names_card_le_rows S c).trans
              (hrows c (mem_filter.mp hc).2))
        _ ≤ ∑ c ∈ Ext.biUnion (fun x => univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x)),
              S.w c * tieCstar ^ kσ (shp c) :=
            sum_le_sum_of_subset_of_nonneg hsub fun c _ _ =>
              mul_nonneg (S.w_nonneg c) (pow_nonneg (by linarith) _)
        _ = ∑ x ∈ Ext, ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x),
              S.w c * tieCstar ^ kσ (shp c) :=
            sum_biUnion hdisj
    have hper_x : ∀ x ∈ Ext,
        ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x),
          S.w c * tieCstar ^ kσ (shp c) ≤
        2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹ := by
      intro x hx
      rw [SCGeom.sum_filter_fiber (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x) shp]
      have hcnt := SCGeom.count_total_small kσ Mσ hk hN hq hNq hε hεκ zero_le_one hcard
        (fun σ => ∑ c ∈ univ.filter (fun c => (S.ctype c = .fixedRecv ∧ extOf c = some x) ∧ shp c = σ),
          S.w c * tieCstar ^ kσ (shp c))
        (fun σ => by
          rw [mul_one]
          have heq : ∑ c ∈ univ.filter (fun c => (S.ctype c = .fixedRecv ∧ extOf c = some x) ∧ shp c = σ),
                S.w c * tieCstar ^ kσ (shp c) =
              ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x ∧ shp c = σ),
                S.w c * tieCstar ^ kσ σ := by
            refine sum_congr ?_ fun c hc => ?_
            · ext c; simp [and_assoc]
            · rw [(mem_filter.mp hc).2.2.2]
          rw [heq]
          exact hbd x hx σ)
      simpa only [mul_one] using hcnt
    calc S.mass1 .fixedRecv
        ≤ ∑ x ∈ Ext, ∑ c ∈ univ.filter (fun c => S.ctype c = .fixedRecv ∧ extOf c = some x),
            S.w c * tieCstar ^ kσ (shp c) := hstep1
      _ ≤ ∑ _x ∈ Ext, (2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹) :=
          sum_le_sum hper_x
      _ = (2 * (N * q) * (1 - Real.exp (-(κ - ε)))⁻¹) * (Ext.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro Name Comp _ _ _ _ D a E b60 ha0 ha hE hb60 hC1 hG hOp hHS hKJ F
    set E' := E + b60 / a
    have hE' : 1 ≤ E' := by
      have : 0 ≤ b60 / a := div_nonneg hb60 ha0.le
      linarith
    have hEE' : E ≤ E' := by
      have : 0 ≤ b60 / a := div_nonneg hb60 ha0.le
      linarith
    have hM1 : D.M1Hyp a E' :=
      { ha0 := ha0
        ha := ha
        hE := hE'
        class1 := by
          have : a * E' = a * E + b60 := by dsimp only [E']; field_simp [ha0.ne']
          linarith
        class2 := hG.trans (mul_le_mul_of_nonneg_left hEE' (sq_nonneg a))
        opnorm := hOp
        hs := hHS.trans (mul_le_mul_of_nonneg_left hEE' (sq_nonneg a))
        KJ := hKJ }
    have hm2 := D.m2 a E' hM1 F
    have hexp : 4 * a * E' = 4 * a * E + 4 * b60 := by
      dsimp only [E']; field_simp [ha0.ne']
    rwa [hexp] at hm2

end CritFPTAS.SCTies.N
