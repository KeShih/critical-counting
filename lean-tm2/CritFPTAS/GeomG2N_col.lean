import CritFPTAS.GeomG2Defs

/-!
# GEOM-G2: proof of the node `col` (`GeomG2N_col`, sorry-free)

Source `proof/geometry.md:25` ("The second bound follows from (G1) on a ball"). The witness arms
toward `o` end in the ball of radius `D = ⌊δr + C₀⌋` about `v o` (`card_witArms_le`, at most `3 d^D`
points, `card_ball_le`); the issuing pivots pass the cap test `r − Cdisp ≤ H_i` built into
`witMassK`, so by `SCGeom.N.g1_cap_arith` they satisfy `a_i^- ≥ 2h+1` for `h = SCGeom.hG1`, and the
column part of the interface `SCLevels.LVN6Stmt d` bounds each ball point by `((d+1)/d) d^{-h}`;
`SCGeom.N.g1_dneg` turns `d^{-h}` into `d^{Cdisp+3} d^{-γ r}` with `γ = SCGeom.gammaG1 Cm`.
So `γ` here is exactly the `γ` of the root (G1) target `SCGeom.g1_col`, and the cap of `witMassK`
is exactly the class `SCGeom.Jcap` of (G1). Constant `C = 3 d^{C₀} ((d+1)/d) d^{Cdisp+3}`.

Interface hypothesis: `hN6 : SCLevels.LVN6Stmt d` (`SCLevelsStmts.lean`, frozen sha256 `870c8118…`).
Reused: `SCGeom.N.g1_cap_arith`, `SCGeom.N.g1_dneg`, `SCGeom.Jcap`, `SCGeom.hG1`,
`SCGeom.rpow_neg_eq_dneg`, `SCLevels.armT`, `GeomG2.{card_witArms_le, card_ball_le}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-- The `FGeom` with backbone data `(G, N, v)` and no rows (used to call (G1) lemmas stated on
`FGeom`). -/
def bbFGeom {V : Type} (G : SimpleGraph V) (N : ℕ) (v : ℕ → V) : SC.Phi.Filter.FGeom V where
  G := G
  N := N
  v := v
  Own := Empty
  kind := Empty.elim
  α := Empty.elim
  ω := Empty.elim
  μ := Empty.elim
  Obs := ∅
  Row := Empty
  owner := Empty.elim
  pos := Empty.elim
  isD := Empty.elim
  stop := Empty.elim
  legs := Empty.elim
  main := Empty.elim
  succSlot := Empty.elim
  isFore := Empty.elim
  strMem := Empty.elim
  i₁ := Empty.elim

/-- Proof of the node `col` (`geometry.md:25`). -/
theorem col_proof {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp C0 : ℕ)
    (hN6 : SCLevels.LVN6Stmt d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ →
        ∀ (r : ℕ), 1 ≤ r → ∀ o ∈ range (N + 1),
          ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
            C * (d : ℝ) ^ (-((SCGeom.gammaG1 Cm - δ) * r)) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨3 * (d : ℝ) ^ C0 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (Cdisp + 3), by positivity,
    fun V _ _ G _ hdeg v N hbb geo hgeo δ hδ r hr o ho => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊δ * r + C0⌋₊ := ⟨_, rfl⟩
  have hDle : (d : ℝ) ^ D ≤ (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) C0, ← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have h0 : (0 : ℝ) ≤ δ * r + C0 := by positivity
    have := Nat.floor_le h0
    rw [← hD] at this
    linarith
  set h := SCGeom.hG1 Cm Cdisp r with hhdef
  have hhr : h ≤ r := le_trans (Nat.sub_le _ _) (Nat.div_le_self _ _)
  set J := (range (N + 1)).filter
    (fun i => (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i) with hJdef
  have hJ : ∀ i ∈ J, i ≤ N ∧ ((2 * h + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus G v i := by
    intro i hi
    have hiX : i ∈ SCGeom.Jcap (bbFGeom G N v) Cm Cdisp r := by
      unfold SCGeom.Jcap
      simp only [hJdef, mem_filter] at hi ⊢
      exact hi
    refine ⟨?_, SCGeom.N.g1_cap_arith (bbFGeom G N v) hCm hiX⟩
    simp only [hJdef, mem_filter, mem_range] at hi
    omega
  have hcolN6 := (hN6 V G hdeg v N hbb h J hJ).2.1 r hhr
  -- reduce to the capped pivots
  have hterm : ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
      ∑ i ∈ J, ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) := by
    rw [hJdef, sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hc : (((r - Cdisp : ℕ)) : ℕ∞) ≤ SC.Phi.Geo3.capHi G v Cm i
    · rw [if_pos hc]
      unfold witMassK
      split_ifs
      · exact le_rfl
      · positivity
    · rw [if_neg hc]
      unfold witMassK
      rw [if_neg (fun h' => hc h'.2.2.2)]
  have hball : ∀ i ∈ J, ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) ≤
      ∑ z ∈ univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞)), SCLevels.armT G d v i r z := by
    intro i _
    unfold SCLevels.armT
    rw [← sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hD]
    exact_mod_cast card_witArms_le G
  have hdneg : ((d : ℝ)⁻¹) ^ h ≤ (d : ℝ) ^ (Cdisp + 3) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)) := by
    rw [SCGeom.rpow_neg_eq_dneg hd0]
    exact SCGeom.N.g1_dneg hd hCm Cdisp r
  calc ∑ i ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r
      ≤ ∑ i ∈ J, ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) := hterm
    _ ≤ ∑ i ∈ J, ∑ z ∈ univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞)),
          SCLevels.armT G d v i r z := sum_le_sum hball
    _ = ∑ z ∈ univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞)),
          ∑ i ∈ J, SCLevels.armT G d v i r z := sum_comm
    _ ≤ ∑ _z ∈ univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞)),
          ((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h := sum_le_sum fun z _ => hcolN6 z
    _ = ((univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞))).card : ℝ) *
          (((d : ℝ) + 1) / d * ((d : ℝ)⁻¹) ^ h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (3 * (d : ℝ) ^ D) * (((d : ℝ) + 1) / d *
          ((d : ℝ) ^ (Cdisp + 3) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact_mod_cast card_ball_le G hd hdeg (v o) D
        · exact mul_le_mul_of_nonneg_left hdneg (by positivity)
    _ ≤ (3 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r))) * (((d : ℝ) + 1) / d *
          ((d : ℝ) ^ (Cdisp + 3) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r)))) := by gcongr
    _ = 3 * (d : ℝ) ^ C0 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ (Cdisp + 3) *
          ((d : ℝ) ^ (δ * r) * (d : ℝ) ^ (-(SCGeom.gammaG1 Cm * r))) := by ring
    _ = _ := by
        rw [← Real.rpow_add hd0]
        congr 2
        ring

end CritFPTAS.GeomG2.N
