import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[QUERY]` from `[ROOT-GEN]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table §14.1, hint §14.2).
Proves

`query_proof (hd : 2 ≤ d) (h_root_gen : PosRootGenStmt d) : PosQueryStmt d`

(the implication from the frozen statement `PosRootGenStmt` of `SCPositiveSplit.lean:151`, listed
in `may_assume`, to the frozen statement `PosQueryStmt` of `SCPositiveStmts.lean:378`), with
constant `C_Q = 2 C_R` (`C_R` the constant of [ROOT-GEN]). AI work, not human-reviewed.

Source (positive.md §2): "At a vertex query the last update has bounded derivatives, so the spin
mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`." (Here with the dart values `u_{v→y}`, which are at
most `f(y)`.)

Proof.
1. `hcMean G λ v = occf G λ univ v` (`query_hcMean_eq_occf`): `SCProb.hc_transfer` at `S = univ`
   with `g = 1_{v ∈ ·}` (numerator) and `g = 1` (denominator), `SCGen.occf_eq_hcOcc`
   (`occf = SCClock.hcOcc = hcE (occ v)`).
2. `occf G a` is an ordered recursion family (`IsRecFam`) at every activity `a ≥ 0`
   (`query_occf_rec`, the vacancy form of `SCGen.op_rec`; same argument as [EXT-DOM]): both laws
   are instances, `P = occf G λ` with `θ = 0` (`Real.exp_zero`) and `P' = occf G (λe^h)` with
   `θ_T(v) = h_v` (`tiltAct λ h v = λ_v e^{h_v}` by definition), `|h_v| ≤ b_v`; the canonical slot
   order (`SCGen.isSlotOrder_canon`), `S = univ`.
3. `h_root_gen` at `S = univ` bounds `|angY P'(univ, v) − angY P(univ, v)|` by
   `C_R (b_v + Σ_{y∼v} extDart v y)`.
4. `|p − p'| ≤ 2 |angY p − angY p'|` on `[0, 1)` (`query_abs_sub_le_angY`): `p = tanh²(angY p)`
   (`CritFPTAS.cs_v_eq` at `v = 1 − p`, since `angY p = am_ang (1 − p)`) and `tanh²` is
   `2`-Lipschitz (`CritFPTAS.cs_tanh_sq_lip`). Occupancies lie in `[0, 1)` (`query_occf_mem`:
   `occ ≥ 0`, and `1 − occ = vac = Z(T − v)/Z(T) > 0` by `SCGen.one_le_Zf`).

Reused (exact names): `CritFPTAS.SCProb.hc_transfer`, `SCProb.hcMu`, `SCProb.hcWeight`,
`SCProb.occSet` (snprob, root); `CritFPTAS.SCGen.occf_eq_hcOcc` (`SCGenAPI`),
`CritFPTAS.SCClock.hcOcc`, `SCClock.hcE`, `SCClock.Zw`, `SCClock.occ` (`SCClockHC`);
`CritFPTAS.SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.Zf_delete`, `SCGen.one_le_Zf`,
`SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`, `SCGen.isSlotOrder_canon` (`SCGenOrdPath`);
`CritFPTAS.cs_v_eq`, `CritFPTAS.cs_tanh_sq_lip` (`CritSSM`); `recProd`, `IsRecFam`,
`PosRootGenStmt` (`SCPositiveSplit`), `PosQueryStmt`, `hcMean`, `expect`, `spinR`, `tiltAct`,
`angY` (`SCPositiveStmts`, `SCPositiveDefs`); Mathlib `Finset.sum_div`, `Finset.erase_eq_of_notMem`,
`List.map_congr_left`, `Real.exp_zero`, `Real.exp_pos`. The two bridge helpers `query_one_sub_occf`,
`query_occf_rec` are prefixed copies of `ext_dom_one_sub_occf`, `ext_dom_occf_rec`
(`SCPositiveN_ext_dom.lean`, a parallel round-1 file that may not be imported; at assembly either
copy serves). Helper names carry the prefix `query_` (the assembly imports all proof files together).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section query_aux

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vacancy is one minus occupancy, at every vertex `u` (for `u ∉ T` both sides are `1`), at
nonnegative real activities. -/
lemma query_one_sub_occf {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (T : Finset V) (u : V) :
    1 - SCGen.occf G a T u = SCGen.vacf G a T u := by
  have hZ : SCGen.Zf G a T ≠ 0 := (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha T)).ne'
  by_cases hu : u ∈ T
  · have hdel := SCGen.Zf_delete (G := G) a hu
    rw [SCGen.occf_self a hu]
    unfold SCGen.vacf
    rw [eq_div_iff hZ, sub_mul, div_mul_cancel₀ _ hZ]
    linarith
  · rw [SCGen.occf_of_notMem a hu]
    unfold SCGen.vacf
    rw [Finset.erase_eq_of_notMem hu, div_self hZ, sub_zero]

/-- Occupancies at nonnegative real activities lie in `[0, 1)`. -/
lemma query_occf_mem {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (T : Finset V) (u : V) :
    0 ≤ SCGen.occf G a T u ∧ SCGen.occf G a T u < 1 := by
  have hZT : 0 < SCGen.Zf G a T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha T)
  have hZe : 0 < SCGen.Zf G a (T.erase u) :=
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha _)
  refine ⟨?_, ?_⟩
  · unfold SCGen.occf
    exact div_nonneg (sum_nonneg fun J _ => prod_nonneg fun v _ => ha v) hZT.le
  · have h := query_one_sub_occf (G := G) ha T u
    have hv : 0 < SCGen.vacf G a T u := by
      unfold SCGen.vacf
      exact div_pos hZe hZT
    linarith

/-- **The bridge "`occf` is an ordered recursion family"** (positive.md §2 "Compare the two angle
recursions `artanh √p` on the same deletion tree"; the vacancy form of `SCGen.op_rec`): at
nonnegative activities `a` and any slot order, for `v ∈ T`,
`occ_T(v) = a_v R / (1 + a_v R)` with `R = Π_k (1 − occ_{T_k}(u_k))` over the ordered-deletion
children. -/
lemma query_occf_rec {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {v : V} (hv : v ∈ T) :
    SCGen.occf G a T v = a v * recProd ord (SCGen.occf G a) T v /
      (1 + a v * recProd ord (SCGen.occf G a) T v) := by
  have hZ : ∀ R ⊆ T, SCGen.Zf G a R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha R)).ne'
  have hR : recProd ord (SCGen.occf G a) T v =
      ((SCGen.kids (T.erase v) (ord T v)).map (fun p => SCGen.vacf G a p.1 p.2)).prod := by
    unfold recProd
    congr 1
    exact List.map_congr_left (fun p _ => query_one_sub_occf ha p.1 p.2)
  have hkp := SCGen.vacf_kids_prod a (ord T v) (SCGen.sdiff_ord_eq_delN hord T v) hZ
  have hdel := SCGen.Zf_delete (G := G) a hv
  have hZ1 : 0 < SCGen.Zf G a (T.erase v) :=
    lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha _)
  have hZT : 0 < SCGen.Zf G a T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha _)
  rw [hR, SCGen.occf_self a hv, hkp]
  set Pr := ((SCGen.kids (T.erase v) (ord T v)).map (fun p => SCGen.vacf G a p.1 p.2)).prod
    with hPr
  have e : SCGen.Zf G a T = SCGen.Zf G a (T.erase v) * (1 + a v * Pr) := by
    rw [hdel, hkp]; ring
  have hne : (1 + a v * Pr) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    exact hZT.ne' e
  rw [e]
  field_simp

end query_aux

section query_mean

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **`hcMean = occf … univ`**: the spin mean of the hard-core law `SCProb.hcMu G λ` on
configurations `V → Bool` is the ordered-path occupancy of the whole vertex set
(`SCProb.hc_transfer` at `S = univ`, `SCGen.occf_eq_hcOcc`). No sign condition on `λ` is needed
(both sides are the same quotient). -/
lemma query_hcMean_eq_occf (lam : V → ℝ) (v : V) :
    hcMean G lam v = SCGen.occf G lam univ v := by
  have hS : ∀ z, z ∉ (univ : Finset V) → lam z = 0 := fun z hz => absurd (mem_univ z) hz
  have h1 := SCProb.hc_transfer G lam univ hS (SCClock.occ v)
  have h2 := SCProb.hc_transfer G lam univ hS (fun _ => (1 : ℝ))
  simp only [mul_one] at h2
  have hspin : ∀ σ : V → Bool, spinR σ v = SCClock.occ v (SCProb.occSet σ) := by
    intro σ
    unfold spinR SCClock.occ SCProb.occSet
    by_cases hσ : σ v = true <;> simp [hσ]
  rw [SCGen.occf_eq_hcOcc]
  unfold SCClock.hcOcc SCClock.hcE SCClock.Zw hcMean expect SCProb.hcMu
  rw [← h1, ← h2, Finset.sum_div]
  refine sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [hspin σ]
  ring

end query_mean

/-- `|p' − p| ≤ 2 |angY p' − angY p|` for `p, p' ∈ [0, 1)`: `p = tanh²(angY p)` (`cs_v_eq` at the
vacancy `1 − p`, `angY p = am_ang (1 − p)`) and `tanh²` is `2`-Lipschitz (`cs_tanh_sq_lip`). -/
lemma query_abs_sub_le_angY {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hp0' : 0 ≤ p')
    (hp1' : p' < 1) : |p' - p| ≤ 2 * |angY p' - angY p| := by
  have e : p = Real.tanh (angY p) ^ 2 := by
    have := cs_v_eq (v := 1 - p) (by linarith) (by linarith)
    unfold angY
    linarith
  have e' : p' = Real.tanh (angY p') ^ 2 := by
    have := cs_v_eq (v := 1 - p') (by linarith) (by linarith)
    unfold angY
    linarith
  have h := cs_tanh_sq_lip (angY p') (angY p)
  rw [← e, ← e'] at h
  exact h

/-- **[QUERY] from [ROOT-GEN]** (positive.md §2: "At a vertex query the last update has bounded
derivatives, so the spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`."). The hard-core instance
of the root update: `S = univ`, the canonical slot order, `P = occf G λ` (`θ = 0`),
`P' = occf G (λe^h)` (`θ_T(v) = h_v`), then the `2`-Lipschitz map `angY p ↦ p`. -/
theorem query_proof {d : ℕ} (hd : 2 ≤ d) (h_root_gen : PosRootGenStmt d) : PosQueryStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄ hF4
  obtain ⟨C, hC0, hC⟩ := h_root_gen q c C₄ hq1 hq2 hc hC₄ hF4
  refine ⟨2 * C, by positivity, ?_⟩
  intro V _ _ G _ hdeg lam hlam h b hhb v
  have hb : ∀ y, 0 ≤ b y ∧ b y ≤ 1 := fun y => ⟨(abs_nonneg _).trans (hhb y).1, (hhb y).2⟩
  have hlam0 : ∀ y, 0 ≤ lam y := fun y => (hlam y).1
  have htilt0 : ∀ y, 0 ≤ tiltAct lam h y := fun y => mul_nonneg (hlam0 y) (Real.exp_pos _).le
  have hord := SCGen.isSlotOrder_canon (G := G)
  have hR := hC V G hdeg lam hlam b hb (fun T v => ((T.erase v).filter (G.Adj v)).toList) hord
    univ (fun _ y => h y) (SCGen.occf G lam) (SCGen.occf G (tiltAct lam h))
    (fun _ _ y _ => (hhb y).1)
    (fun R _ y hy => by rw [Real.exp_zero, mul_one]; exact query_occf_rec hlam0 hord hy)
    (fun R _ y hy => query_occf_rec htilt0 hord hy) v (mem_univ v)
  rw [query_hcMean_eq_occf, query_hcMean_eq_occf]
  obtain ⟨hp0, hp1⟩ := query_occf_mem (G := G) hlam0 univ v
  obtain ⟨hp0', hp1'⟩ := query_occf_mem (G := G) htilt0 univ v
  calc |SCGen.occf G (tiltAct lam h) univ v - SCGen.occf G lam univ v|
      ≤ 2 * |angY (SCGen.occf G (tiltAct lam h) univ v) - angY (SCGen.occf G lam univ v)| :=
        query_abs_sub_le_angY hp0 hp1 hp0' hp1'
    _ ≤ 2 * (C * (b v + ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y)) := by gcongr
    _ = 2 * C * (b v + ∑ y ∈ G.neighborFinset v, extDart G d q c C₄ b v y) := by ring

end CritFPTAS.SCPositive
