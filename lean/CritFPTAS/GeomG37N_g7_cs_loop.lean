import CritFPTAS.GeomG37Defs

/-!
# F7a node `g7_cs_loop` (`geometry.md:73, :79`)

Proves `CritFPTAS.GeomG37.N.g7_cs_loop_proof` (sorry-free), matching `GeomG37Nodes.lean:108`
verbatim. Never imports `GeomG37Nodes`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG37.N

open Finset CritFPTAS.GeomG37

/-- **Node `g7_cs_loop`** (`GeomG37Nodes.lean:108`, verbatim type). -/
theorem g7_cs_loop_proof {d Cm : ℕ} (hd : 2 ≤ d) (θ : Param) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : ℕ, ∀ u : LoopCycle d Cm θ A,
      u.ratio ≤ C * (1 + (A : ℝ) + (0 : ℕ)) ^ 4 *
        (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * (0 : ℕ) / 2)) := by
  classical
  set Cpiv0 := θ.Cext * (((d : ℝ) + 1) / d) with hCpiv0
  have hCpiv0_nonneg : 0 ≤ Cpiv0 := by rw [hCpiv0]; have := θ.hCext; positivity
  set C := max 1 (Cpiv0 * θ.Csup * θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext 1) with hC
  refine ⟨C, le_max_left _ _, fun A u => ?_⟩
  have hZ := zG_pos hd u.X u.hdeg
  -- Step 1: `g5_pivot` with `hpiv_of_hext`.
  have hpiv : ∀ i : Fin (u.X.N + 1),
      ∑ ℓ ∈ univ.filter (fun ℓ => u.pivR ℓ = i), u.D.μ u.R ℓ ≤ Cpiv0 := by
    intro i
    have h := hpiv_of_hext hd u.X u.hdeg θ.hCext (fun ℓ => (u.pivR ℓ).val) u.armR (u.D.μ u.R)
      (u.hD.1 u.R) u.harmR u.hextR i.val
    have hfilt : univ.filter (fun ℓ => u.pivR ℓ = i) =
        univ.filter (fun ℓ => (u.pivR ℓ).val = i.val) := by
      ext ℓ; simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
    rwa [hfilt]
  have hcs := SCGeom.g5_pivot (u.D.μ u.R) (fun ℓ => (u.D.pin u.R ℓ).massOn u.ℓ₀ {u.R})
    (u.hD.1 u.R) u.pivR hCpiv0_nonneg hpiv
  -- Step 2: `adl_l2_le` with loop sup `θ.Csup`.
  have hl2 : ∑ ℓ, u.D.μ u.R ℓ * ((u.D.pin u.R ℓ).massOn u.ℓ₀ {u.R}) ^ 2 ≤
      θ.Csup * ∑ ℓ, u.D.μ u.R ℓ * u.D.A u.R ℓ ℓ := by
    have h1 := SCGen.adl_l2_le (u.D.μ u.R) (fun ℓ => (u.D.pin u.R ℓ).massOn u.ℓ₀ {u.R})
      (u.hD.1 u.R) (fun ℓ => by rw [SCGen.pin_massOn_loop u.D u.ℓ₀ u.hR ℓ]; exact u.hD.2 u.R ℓ ℓ)
      (fun ℓ => by rw [SCGen.pin_massOn_loop u.D u.ℓ₀ u.hR ℓ]; exact u.hsupR ℓ)
    refine h1.trans_eq ?_
    congr 1
    refine sum_congr rfl fun ℓ _ => by rw [SCGen.pin_massOn_loop u.D u.ℓ₀ u.hR ℓ]
  -- Step 3: `L¹` loop bound via `SCHrel.g3sh_count`.
  let kStar : u.Λ → ℕ := fun ℓ =>
    if h : u.D.A u.R ℓ ℓ ≠ 0 then Classical.choose (u.hsh ℓ h) else 0
  have hL1 : ∑ ℓ, u.D.μ u.R ℓ * u.D.A u.R ℓ ℓ ≤
      θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext 1 * (1 + (A : ℝ)) ^ 4 *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    have hpt : ∑ ℓ, u.D.μ u.R ℓ * u.D.A u.R ℓ ℓ ≤
        θ.Csup * ∑ ℓ, ∑ y : Fin (u.X.N + 1),
          u.D.μ u.R ℓ * (1 : ℝ) * SC.Hrel.relShInd u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y.val := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun ℓ _ => ?_
      by_cases hA : u.D.A u.R ℓ ℓ = 0
      · rw [hA, mul_zero]
        have := θ.hCsup
        exact mul_nonneg this (sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (u.hD.1 u.R ℓ) zero_le_one)
            (SC.Hrel.relShInd_nonneg u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y.val))
      · have hk_le : kStar ℓ ≤ u.X.N := by
          simp only [kStar, dif_pos hA]; exact (Classical.choose_spec (u.hsh ℓ hA)).1
        have hk_sh : SC.Hrel.G3Sh u.X θ.D0 (u.pivR ℓ).val (kStar ℓ) (u.armR ℓ) := by
          simp only [kStar, dif_pos hA]; exact (Classical.choose_spec (u.hsh ℓ hA)).2
        let y₀ : Fin (u.X.N + 1) := ⟨kStar ℓ, Nat.lt_succ_of_le hk_le⟩
        have hterm : u.D.μ u.R ℓ ≤
            ∑ y : Fin (u.X.N + 1),
              u.D.μ u.R ℓ * (1 : ℝ) * SC.Hrel.relShInd u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y.val := by
          have hy₀ : u.D.μ u.R ℓ =
              u.D.μ u.R ℓ * (1 : ℝ) * SC.Hrel.relShInd u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y₀.val := by
            unfold SC.Hrel.relShInd
            rw [if_pos hk_sh]; ring
          calc u.D.μ u.R ℓ =
                u.D.μ u.R ℓ * (1 : ℝ) * SC.Hrel.relShInd u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y₀.val := hy₀
            _ ≤ _ := Finset.single_le_sum
                (f := fun y : Fin (u.X.N + 1) =>
                  u.D.μ u.R ℓ * (1 : ℝ) * SC.Hrel.relShInd u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y.val)
                (fun y _ => mul_nonneg (mul_nonneg (u.hD.1 u.R ℓ) zero_le_one)
                  (SC.Hrel.relShInd_nonneg u.X θ.D0 (u.pivR ℓ).val (u.armR ℓ) y.val)) (mem_univ y₀)
        calc u.D.μ u.R ℓ * u.D.A u.R ℓ ℓ ≤ u.D.μ u.R ℓ * θ.Csup :=
              mul_le_mul_of_nonneg_left (u.hsupR ℓ) (u.hD.1 u.R ℓ)
          _ = θ.Csup * u.D.μ u.R ℓ := by ring
          _ ≤ θ.Csup * _ := mul_le_mul_of_nonneg_left hterm θ.hCsup
    have hpiv1 : SC.Hrel.HPiv 1 (Fin.val : Fin (u.X.N + 1) → ℕ) (fun _ => (1 : ℝ)) := by
      intro k
      have hcard : (univ.filter (fun y : Fin (u.X.N + 1) => y.val = k)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        exact Fin.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      simpa using (show ((univ.filter (fun y : Fin (u.X.N + 1) => y.val = k)).card : ℝ) ≤ 1 by
        exact_mod_cast hcard)
    have hsh := SC.Hrel.g3sh_count hd θ.D0 θ.hCext zero_le_one u.X A (fun ℓ => (u.pivR ℓ).val)
      u.armR (u.D.μ u.R) Fin.val (fun _ => 1) (u.hD.1 u.R) (fun _ => zero_le_one)
      (fun ℓ => (u.harmR ℓ).2) u.hextR hpiv1
    have hpc := pcN1a_le_zG hd u.X u.hdeg
    have hg3C0 := SC.Hrel.g3C_nonneg d θ.D0 θ.hCext zero_le_one
    calc ∑ ℓ, u.D.μ u.R ℓ * u.D.A u.R ℓ ℓ ≤ θ.Csup * _ := hpt
      _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext 1 * (1 + (A : ℝ)) ^ 4 *
            SCPathCount.pcN1a d u.V u.X.G (SC.Hrel.bb u.X)) :=
          mul_le_mul_of_nonneg_left hsh θ.hCsup
      _ ≤ θ.Csup * (SC.Hrel.g3C d θ.D0 θ.Cext 1 * (1 + (A : ℝ)) ^ 4 *
            GeomG2.zG u.X.G d u.X.v u.X.N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpc (by positivity)) θ.hCsup
      _ = _ := by ring
  -- Combine.
  have htot : g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR ≤
      (Cpiv0 * θ.Csup * θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext 1) * (1 + (A : ℝ)) ^ 4 *
        GeomG2.zG u.X.G d u.X.v u.X.N := by
    calc g7Sum u.D u.ℓ₀ {u.R} u.R u.pivR
        ≤ Cpiv0 * (θ.Csup * (θ.Csup * SC.Hrel.g3C d θ.D0 θ.Cext 1 * (1 + (A : ℝ)) ^ 4 *
            GeomG2.zG u.X.G d u.X.v u.X.N)) :=
          hcs.trans (mul_le_mul_of_nonneg_left
            (hl2.trans (mul_le_mul_of_nonneg_left hL1 θ.hCsup)) hCpiv0_nonneg)
      _ = _ := by ring
  rw [LoopCycle.ratio, div_le_iff₀ hZ]
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_div, neg_zero, Real.rpow_zero, mul_one]
  exact htot.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hZ.le)

end CritFPTAS.GeomG37.N
