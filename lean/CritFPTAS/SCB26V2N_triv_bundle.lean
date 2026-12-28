import CritFPTAS.SCB26V2Defs

/-!
# SC-B26 v2 node proof: `triv_bundle`

Proves `SCB26.N.triv_bundle` (`SCB26V2Nodes.lean:23`; `stops.md:93`, `SCStopsDefs.lean:493-525`):
with no slots every slot-indexed interface is vacuous, every count is `0`, and the two entropy
interfaces hold by Gibbs' inequality `SCProb.kl_nonneg_of_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCB26.N

open Finset Real
open CritFPTAS.SCB26

/-- Node proof for `triv_bundle` (`stops.md:93`); written to hold for the SC-STOPS statement repair of 2026-12-25 (`EllOK` out of `U3In`, `GapsPos` in `U5In`, padded `SpanLe`, `g ≥ 1` in (N15), `(1+r)²` in (N9′)) as well as before it. -/
theorem triv_bundle_proof (d : ℕ) : TrivBundleStmt d := by
  intro Ω _ μ hμ CB M Nst A0 M1 Ce eps β κ κ₁ lo hi Cobs Cg bp C5 C15 κN CK α ω CJ b Crho C9
    c1 c2 Cb κU δ' ε' κ'' κ' c17 C17 CZ2 Cx ηx Kmult c0 Z Yb hC5 hC15 hCrho hC9 hC17 hCZ2 hCx
    hZ hYb
  have hfilt : ∀ k : Unit, (univ.filter (fun i : Empty => (trivSys Ω).win i = k)) = ∅ :=
    fun _ => Finset.eq_empty_of_isEmpty _
  have hkl : ∀ ν, SCStops.IsLaw ν μ → 0 ≤ SCProb.kl ν μ := fun ν hν =>
    SCProb.kl_nonneg_of_le ν μ hν.1 hμ.1 hν.2.2 (by rw [hμ.2, hν.2.1])
  have hN15 : ∀ (pres : Empty → ℕ → Finset Unit) (k : Unit),
      (trivSys Ω).N15Iface M Nst (univ.filter (fun i => (trivSys Ω).win i = k)) pres μ C15 Cg
        κN Z := by
    intro pres k
    unfold SCStops.Sys.N15Iface
    intros
    rename_i ν hν
    rw [hfilt k]
    simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC15 (Real.exp_pos _).le) (Real.exp_pos _).le)
      (add_nonneg hZ (hkl ν hν))
  have hN9 : ∀ k : Unit, (trivSys Ω).N9pIface d A0 M Nst M1
      (univ.filter (fun i => (trivSys Ω).win i = k)) μ C9 c1 c2 := by
    intro k
    unfold SCStops.Sys.N9pIface
    intros
    rename_i ν hν
    rw [hfilt k]
    simp only [Finset.sum_empty, mul_zero, Finset.sum_const_zero, zero_add]
    refine mul_nonneg ?_ (hkl ν hν)
    repeat' first | exact hC9 | exact (Real.exp_pos _).le | positivity | apply mul_nonneg
  have hTU : (trivSys Ω).TUnit := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  have hFC : ∀ k : Unit,
      (trivSys Ω).FCount (univ.filter (fun i => (trivSys Ω).win i = k)) bp C5 Z := by
    intro k h
    rw [hfilt k]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hC5 (Real.exp_pos _).le) hZ
  have hRC : ∀ k : Unit,
      (trivSys Ω).RhoCount (univ.filter (fun i => (trivSys Ω).win i = k)) b Crho Z := by
    intro k s
    rw [hfilt k]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hCrho (Real.exp_pos _).le) hZ
  have hOff : (trivSys Ω).OffCount c0 := by
    intro h
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp [trivSys]
    · exact (Finset.card_le_univ _).trans (by simp only [Fintype.card_unit]; omega)
  have hN17 : (trivSys Ω).N17Iface d μ ε' κ' c17 C17 Z Yb := by
    show ∑ σ, μ σ * Real.exp (c17 * (trivSys Ω).n17score d ε' κ' σ) ≤ _
    simp only [SCStops.Sys.n17score, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      Real.exp_zero, mul_one]
    rw [hμ.2]
    exact Real.one_le_exp (mul_nonneg hC17 (add_nonneg hZ hYb))
  have hZ2 : (trivSys Ω).Z2Iface CZ2 Z := fun k => by
    show ∑ i ∈ univ.filter (fun i => (trivSys Ω).win i = k), (trivSys Ω).bstar i ^ 2 ≤ _
    rw [hfilt k, Finset.sum_empty]
    exact mul_nonneg hCZ2 hZ
  have hEx : (trivSys Ω).ExtraIface Cx ηx Z := fun k => by
    show ∑ i ∈ univ.filter (fun i => (trivSys Ω).win i = k), (trivSys Ω).extra i ^ 2 ≤ _
    rw [hfilt k, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg hCx (Real.exp_pos _).le) hZ
  refine ⟨⟨?_, fun k => ?_, fun k => ?_, ?_, ?_⟩, fun σ => ?_⟩
  · unfold SCStops.Sys.U6In
    and_intros
    all_goals exact fun i => i.elim
  · unfold SCStops.Sys.U3In
    and_intros
    all_goals first | exact fun i => i.elim | exact hTU | exact hFC k | exact hN15 _ k
  · unfold SCStops.Sys.U5In
    and_intros
    all_goals first | exact fun i => i.elim | exact hTU | exact hRC k | exact hN9 k |
      exact hN15 _ k
  · unfold SCStops.Sys.M3In
    and_intros
    all_goals first | exact fun i => i.elim | exact hOff
  · exact ⟨hN17, hZ2, hEx⟩
  · simp [SCStops.Sys.EU, SCStops.Sys.n17score]

end CritFPTAS.SCB26.N
