import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[EXT-DOM]` from `[EXT-DOM-GEN]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14 (node table §14.1, hint §14.2).
Proves `ext_dom_proof : PosExtDomGenStmt d → PosExtDomStmt d`. AI work, not human-reviewed.
Optional node: off the critical path, no target uses [EXT-DOM] after the round-1 split.

Source (positive.md §2): "These numbers are uniformly bounded by the constant supersolution, and
dominate the angle changes on every deletion tree upon arrival on the same dart. This follows by
monotonicity and forgetting previous exclusions."

Proof. [EXT-DOM] is the hard-core instance of [EXT-DOM-GEN]: subproblems `T ⊆ S = univ`, the
canonical slot order (`SCGen.isSlotOrder_canon`), `P = occf G λ` (parent log-factor `θ = 0`),
`P' = occf G (λe^h)` (parent log-factor `θ_T(v) = h_v`, `|h_v| ≤ b_v`). The only work is the bridge
"`occf G a` is an `IsRecFam` with activity `a ≥ 0`" (`ext_dom_occf_rec`):
* `1 − occ_T(u) = vac_T(u)` for every `u` (`ext_dom_one_sub_occf`; for `u ∈ T` by `occf_self` and
  `Zf_delete`, for `u ∉ T` both sides are `1`), so `recProd ord (occf G a) T v` is the vacancy
  product `Π_k vac_{T_k}(u_k)`;
* `Z(T − N[v]) = Z(T − v) Π_k vac_{T_k}(u_k)` (`vacf_kids_prod` with `sdiff_ord_eq_delN`) and
  `Z(T) = Z(T − v) + a_v Z(T − N[v])` (`Zf_delete`), so
  `occ_T(v) = a_v Z(T−N[v]) / Z(T) = a_v R / (1 + a_v R)` (`occf_self`), the vacancy form of
  `SCGen.op_rec`; all partition functions are `≥ 1` (`one_le_Zf`).
For the tilt `a = tiltAct λ h`, `a_v = λ_v e^{h_v}` by definition; for `θ = 0`, `e^0 = 1`.

Reused: `CritFPTAS.SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.Zf_delete`, `SCGen.one_le_Zf`,
`SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`, `SCGen.isSlotOrder_canon` (`SCGenOrdPath`);
`recProd`, `IsRecFam`, `PosExtDomGenStmt` (`SCPositiveSplit`), `PosExtDomStmt`, `tiltAct`
(`SCPositiveStmts`, `SCPositiveDefs`); Mathlib `Finset.erase_eq_of_notMem`, `List.map_congr_left`,
`Real.exp_zero`. Helper names carry the prefix `ext_dom_` (assembly imports all proof files
together).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section ext_dom_aux

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vacancy is one minus occupancy, at every vertex `u` (for `u ∉ T` both sides are `1`), at
nonnegative real activities. -/
lemma ext_dom_one_sub_occf {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) (T : Finset V) (u : V) :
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

/-- **The bridge "`occf` is an ordered recursion family"** (positive.md §2 "Compare the two angle
recursions `artanh √p` on the same deletion tree"; the vacancy form of `SCGen.op_rec`): at
nonnegative activities `a` and any slot order, for `v ∈ T`,
`occ_T(v) = a_v R / (1 + a_v R)` with `R = Π_k (1 − occ_{T_k}(u_k))` over the ordered-deletion
children. -/
lemma ext_dom_occf_rec {a : V → ℝ} (ha : ∀ v, 0 ≤ a v) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {v : V} (hv : v ∈ T) :
    SCGen.occf G a T v = a v * recProd ord (SCGen.occf G a) T v /
      (1 + a v * recProd ord (SCGen.occf G a) T v) := by
  have hZ : ∀ R ⊆ T, SCGen.Zf G a R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (G := G) ha R)).ne'
  have hR : recProd ord (SCGen.occf G a) T v =
      ((SCGen.kids (T.erase v) (ord T v)).map (fun p => SCGen.vacf G a p.1 p.2)).prod := by
    unfold recProd
    congr 1
    exact List.map_congr_left (fun p _ => ext_dom_one_sub_occf ha p.1 p.2)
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

end ext_dom_aux

/-- **[EXT-DOM] from [EXT-DOM-GEN]** (positive.md §2: "These numbers … dominate the angle changes
on every deletion tree upon arrival on the same dart. This follows by monotonicity and forgetting
previous exclusions."). The hard-core instance of the generic domination: `S = univ`, the canonical
slot order, `P = occf G λ` (`θ = 0`), `P' = occf G (λe^h)` (`θ_T(v) = h_v`). -/
theorem ext_dom_proof {d : ℕ} (hd : 2 ≤ d) (h_ext_dom_gen : PosExtDomGenStmt d) :
    PosExtDomStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄ hF4 V _ _ G _ hdeg lam hlam h b hhb T v x rest hv hxv hrest hnd
  have hb : ∀ y, 0 ≤ b y ∧ b y ≤ 1 := fun y => ⟨(abs_nonneg _).trans (hhb y).1, (hhb y).2⟩
  have hlam0 : ∀ y, 0 ≤ lam y := fun y => (hlam y).1
  have htilt0 : ∀ y, 0 ≤ tiltAct lam h y := fun y => mul_nonneg (hlam0 y) (Real.exp_pos _).le
  have hord := SCGen.isSlotOrder_canon (G := G)
  refine h_ext_dom_gen q c C₄ hq1 hq2 hc hC₄ hF4 V G hdeg lam hlam b hb
    (fun T v => ((T.erase v).filter (G.Adj v)).toList) hord univ
    (fun _ y => h y) (SCGen.occf G lam) (SCGen.occf G (tiltAct lam h))
    (fun _ _ y _ => (hhb y).1) ?_ ?_ T (subset_univ T) v x rest hv hxv hrest hnd
  · intro R _ y hy
    rw [Real.exp_zero, mul_one]
    exact ext_dom_occf_rec hlam0 hord hy
  · intro R _ y hy
    exact ext_dom_occf_rec htilt0 hord hy

end CritFPTAS.SCPositive
