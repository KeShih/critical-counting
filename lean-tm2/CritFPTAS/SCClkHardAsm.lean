import CritFPTAS.SCClkHardSubDefs

/-!
# scclkhard: the assembly lemmas, sorry-free (round 1)

Design report: `formalization/reports/SCCLKHARD-design.md` §11. The final assembly
`SCClkHardFinal.lean` must not import the templates `SCScores.lean` / `SCClkHard.lean` (they import
the node skeletons, which contain `sorry`). This module therefore carries **verbatim copies** of the
proved template glue, in namespaces `CritFPTAS.SCScores.Asm` and `CritFPTAS.SCClkHard.Asm`:

* `SCScores.Asm.scores_b9_of_nodes` = template `SCScores.scores_b9_of_nodes` (`SCScores.lean`);
* `SCClkHard.Asm.c37_disc_of_nodes`, `SCClkHard.Asm.hard_of_disc_fixed` and the helpers
  `blockLaw_nonneg'`, `renyiSum_nonneg` = the template lemmas of `SCClkHard.lean` (the helpers
  `cube_of_isHardLabel`, `hardExp_valid`, `rowsLe_nonneg` are the identical `SCClkHard.L.*`);

and the round-1 assembly of HARD from the node propositions,
`SCClkHard.Asm.hard_c39_of_nodes` (with `c37_expand` from its three cases, `c37_expand_of_cases`).
Everything here is proved; no node is assumed except through explicit hypotheses.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores
namespace Asm

open Finset

/-- **Assembly of (B9)** from the multiaffine core `MAB9Stmt` and the hard-core instance nodes
(Lemma `score`: positivity, `‖z‖_∞ ≤ C`, `‖H₂‖_op ≤ C` through the row sums, `Σ_j r_j² ≤ CZ`), with
the covrows charge as `Z`. -/
theorem scores_b9_of_nodes {d : ℕ} (hrows : SCClkRows.CovRowsStmt d) (hb9 : MAB9Stmt)
    (hpos : LabPosStmt d) (hsc : LabScoreStmt d) (hrow : LabHessRowStmt d) (hrj : LabRjStmt d) :
    ScoresStmt d := by
  obtain ⟨Cs, hCs, Hs⟩ := hsc
  obtain ⟨Ch, hCh, Hh⟩ := hrow
  obtain ⟨Cr, hCr, Hr⟩ := hrj
  obtain ⟨cZ, C₁, C₂, hcZ, hC₂, Hrows⟩ := hrows
  have hC₀0 : 0 ≤ max Cs Ch := le_trans hCs (le_max_left _ _)
  obtain ⟨c, C, hc, hC, H9⟩ := hb9 (max Cs Ch) hC₀0
  refine ⟨c, C * (Cr * C₂ + 1), cZ, C₁, hc, by positivity, hcZ, fun V _ _ P n hn N => ?_⟩
  obtain ⟨Z, hZ, B⟩ := Hrows V P n hn N
  refine ⟨Z, hZ, fun w t ht hl ub hub => ?_⟩
  have hMB : MABounds (SCForest.exX P (SCClkRows.preP P w t ht))
      (labCoef P (SCClkRows.preP P w t ht)) (max Cs Ch) :=
    ⟨hpos V P _, fun u hu i hi => (Hs V P _ u hu i hi).trans (le_max_left _ _),
      fun u hu i hi => (Hh V P t (SCGreen.wpre w t ht) hl u hu i hi).trans (le_max_right _ _)⟩
  have hRL : RowsLe P (SCClkRows.preP P w t ht) (C₂ * Z w) := fun mdl hm => B w t ht hl mdl hm
  have h1 := H9 _ _ hMB ub hub
  have h2 := Hr V P _ (C₂ * Z w) hRL
  have hZ1 : 1 ≤ Z w := hZ.1 w
  have hz0 : 0 ≤ maZsq (SCForest.exX P (SCClkRows.preP P w t ht))
      (labCoef P (SCClkRows.preP P w t ht)) ub := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  show C * (_ + maZsq _ _ ub) ≤ C * (Cr * C₂ + 1) * (Z w + maZsq _ _ ub)
  calc C * (∑ j ∈ SCForest.exX P (SCClkRows.preP P w t ht),
          maR (SCForest.exX P (SCClkRows.preP P w t ht)) (labCoef P (SCClkRows.preP P w t ht)) j ^ 2 +
        maZsq (SCForest.exX P (SCClkRows.preP P w t ht)) (labCoef P (SCClkRows.preP P w t ht)) ub)
      ≤ C * (Cr * (C₂ * Z w) +
          maZsq (SCForest.exX P (SCClkRows.preP P w t ht))
            (labCoef P (SCClkRows.preP P w t ht)) ub) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * ((Cr * C₂ + 1) * (Z w +
          maZsq (SCForest.exX P (SCClkRows.preP P w t ht))
            (labCoef P (SCClkRows.preP P w t ht)) ub)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (mul_nonneg hCr hC₂) hz0]) hC
    _ = C * (Cr * C₂ + 1) * (Z w +
          maZsq (SCForest.exX P (SCClkRows.preP P w t ht))
            (labCoef P (SCClkRows.preP P w t ht)) ub) := by ring

end Asm
end SCScores

namespace SCClkHard
namespace Asm

open Finset SCScores Filter Topology

/-! ## Helpers (as in the template; the first three are `SCClkHard.L.*`) -/

theorem cube_of_isHardLabel {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {P : DirectedProblem V d} {l : List V} {u : V → ℝ} (hu : IsHardLabel P l u) :
    u ∈ cube (SCForest.exX P l) :=
  L.cube_of_isHardLabel hu

theorem hardExp_valid {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : u ∈ cube (SCForest.exX P l)) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (hardExp P l u ε).Valid :=
  L.hardExp_valid hd P l hu hε0 hε1

theorem rowsLe_nonneg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    {P : DirectedProblem V d} {l : List V} {ZZ : ℝ} (h : RowsLe P l ZZ) : 0 ≤ ZZ :=
  L.rowsLe_nonneg hd h

theorem blockLaw_nonneg' {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} (hM : M.Valid)
    {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (r : List (Finset V)) :
    0 ≤ M.blockLaw J Bs r :=
  Finset.prod_nonneg fun i _ =>
    SCClock.ClockData.recordProb_nonneg (SCClock.ClockData.restrictB_valid hM (Bs i)) _

theorem renyiSum_nonneg {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} (hM : M.Valid)
    {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (c₀ : ℝ) (K : ℕ) :
    0 ≤ renyiSum M J Bs c₀ K := by
  unfold renyiSum
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (SCClock.ClockData.recordProb_nonneg hM r) _)
      (Real.rpow_nonneg (blockLaw_nonneg' hM J Bs r) _)

/-! ## Glue 1: the discrete (C37) from the one-step bound -/

/-- **(C37), discrete form, from the nodes** `c37_iter`, `c37_expand`, `c37_gen`: with `K` steps of
size `ε = 1 − e^{−α/K}` the grid times `t_k = kα/K` stay in `[0,1]`, `γ_k ∈ [e^{−L}, 1]`, so every
one-step factor is at most `1 + εC·ZZ + C_nε² ≤ e^{εC·ZZ + C_nε²}`; iterating `K` times and `Kε ≤ α`
give `E_ν(dν/dπ)^{c₀} ≤ e^{CαZZ + C_nε}`. -/
theorem c37_disc_of_nodes {d : ℕ} (hd : 2 ≤ d) (hiter : C37IterStmt) (hexp : C37ExpandStmt d)
    (hgen : C37GenStmt d) : C37DiscStmt d := by
  obtain ⟨c₀, L, C, hc₀, hL, hc₀L, hC, Hgen⟩ := hgen
  refine ⟨c₀, C, hc₀, hC, fun V _ _ P t w hl u hu ZZ hZZ α hα0 hα1 => ?_⟩
  obtain ⟨Cn, hCn, Hexp⟩ := hexp c₀ L hc₀ hL V P (SCGreen.barePath P w) u hu
  refine ⟨Cn, ?_⟩
  have hZZ0 : 0 ≤ ZZ := rowsLe_nonneg hd hZZ
  filter_upwards [Filter.eventually_ge_atTop
    (max 1 (2 * (SCClkRows.extV P (SCGreen.barePath P w)).card))] with K hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hKpos : 0 < K := hK1
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  obtain ⟨-, hε0, hεle, hε1⟩ := SCClock.gridT_hit hα0.le hKpos
  set ε := SCClkRows.epsJ α K with hε
  have hε0' : 0 ≤ ε := hε0
  have hεle' : ε ≤ α / K := hεle
  have hε1' : ε < 1 := hε1
  have hεpos : 0 < ε := by
    show 0 < 1 - Real.exp (-(α / K))
    have : Real.exp (-(α / K)) < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < α / K := div_pos hα0 hKR
      linarith)
    linarith
  have h1ε : 1 - ε = Real.exp (-(α / K)) := by
    show 1 - (1 - Real.exp (-(α / K))) = _
    ring
  -- grid times in `[0, 1]`
  have hpow : ∀ k : ℕ, k ≤ K → Real.exp (-1) ≤ (1 - ε) ^ k ∧ (1 - ε) ^ k ≤ 1 := by
    intro k hk
    rw [h1ε, ← Real.exp_nat_mul]
    have hkK : (k : ℝ) ≤ K := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hαK : 0 ≤ α / K := (div_pos hα0 hKR).le
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
    · have : (k : ℝ) * (α / K) ≤ α := by
        calc (k : ℝ) * (α / K) ≤ K * (α / K) := mul_le_mul_of_nonneg_right hkK hαK
          _ = α := by field_simp
      nlinarith
    · nlinarith
  -- the size condition of the expansion
  have hsize : 2 * ((SCClkRows.extV P (SCGreen.barePath P w)).card : ℝ) * ε ≤ 1 := by
    have hK2 : (2 * ((SCClkRows.extV P (SCGreen.barePath P w)).card : ℝ)) ≤ K := by
      exact_mod_cast le_trans (le_max_right _ _) hK
    have hεK : ε ≤ 1 / K := hεle'.trans (by
      exact div_le_div_of_nonneg_right hα1 hKR.le)
    calc 2 * ((SCClkRows.extV P (SCGreen.barePath P w)).card : ℝ) * ε
        ≤ K * (1 / K) := mul_le_mul hK2 hεK hε0' hKR.le
      _ = 1 := by field_simp
  set M := hardExp P (SCGreen.barePath P w) u ε with hM
  have hMv : M.Valid := hardExp_valid hd P _ (cube_of_isHardLabel hu) hε0' hε1'.le
  set ρ : ℝ := 1 + ε * (C * ZZ) + Cn * ε ^ 2 with hρ
  have hstep : ∀ k < K, ∀ A ∈ indepSets M.G M.S, A ⊆ M.B →
      stepPhi M (sepRoots P (SCGreen.barePath P w)) (SCClkRows.nbH P (SCGreen.barePath P w))
        c₀ L A k ≤ ρ := by
    intro k hk A hA hAB
    have hk1 := hpow k hk.le
    have hreach : IsReach P (SCGreen.barePath P w) A := ⟨hA, hAB⟩
    have hγ1 : c₀ ≤ gam ε L k := by
      unfold gam
      rw [hc₀L]
      calc Real.exp (-L) = Real.exp (-1) ^ L := by
            rw [← Real.exp_mul]; ring_nf
        _ ≤ ((1 - ε) ^ k) ^ L := Real.rpow_le_rpow (Real.exp_pos _).le hk1.1 hL
    have hγ2 : gam ε L k ≤ 1 := by
      unfold gam
      exact Real.rpow_le_one (pow_nonneg (by linarith) k) hk1.2 hL
    have hg := Hgen V P t w hl u hu ZZ hZZ ε hε0' hε1' k hk1.1 A hreach (gam ε L k) hγ1 hγ2
    have he := Hexp ε hεpos hsize k hk1.1 A hreach
    calc stepPhi M _ _ c₀ L A k ≤ 1 + ε * genC37 M (sepRoots P (SCGreen.barePath P w))
            (SCClkRows.nbH P (SCGreen.barePath P w)) c₀ L (gam ε L k) A k + Cn * ε ^ 2 := he
      _ ≤ ρ := by
        have := mul_le_mul_of_nonneg_left hg hε0'
        rw [hρ]; linarith
  have hBs : ∀ i ∈ sepRoots P (SCGreen.barePath P w),
      SCClkRows.nbH P (SCGreen.barePath P w) i ⊆ M.B :=
    fun i hi => Finset.subset_biUnion_of_mem (SCClkRows.nbH P (SCGreen.barePath P w)) hi
  have hR := hiter M (sepRoots P (SCGreen.barePath P w)) (SCClkRows.nbH P (SCGreen.barePath P w))
    c₀ L ρ K hMv hBs hstep
  refine hR.trans ?_
  have hx0 : 0 ≤ ε * (C * ZZ) + Cn * ε ^ 2 := by positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; linarith
  calc ρ ^ K ≤ Real.exp (ε * (C * ZZ) + Cn * ε ^ 2) ^ K := by
        refine pow_le_pow_left₀ hρ0 ?_ K
        rw [hρ]
        have := Real.add_one_le_exp (ε * (C * ZZ) + Cn * ε ^ 2)
        linarith
    _ = Real.exp (K * (ε * (C * ZZ) + Cn * ε ^ 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (C * α * ZZ + Cn * ε) := by
        refine Real.exp_le_exp.mpr ?_
        have hKε : (K : ℝ) * ε ≤ α := by
          calc (K : ℝ) * ε ≤ K * (α / K) := mul_le_mul_of_nonneg_left hεle' hKR.le
            _ = α := by field_simp
        have h1 : (K : ℝ) * (ε * (C * ZZ)) ≤ C * α * ZZ := by
          have := mul_le_mul_of_nonneg_right hKε (mul_nonneg hC hZZ0)
          nlinarith
        have h2 : (K : ℝ) * (Cn * ε ^ 2) ≤ Cn * ε := by
          have h3 : (K : ℝ) * ε ≤ 1 := hKε.trans hα1
          have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCn hε0')
          nlinarith
        nlinarith

/-! ## Glue 2: the limit `ε → 0` and the choice of the constants -/

/-- **(C39) from the discrete (C37) and the fixed-grid bound**: for `η > 0` take
`α = min(1, η(1+c₀)/(4(CC₂+1)))` and then `r = min(θ₀(α), η/2)` ("Choose first `α` and then `s` small
enough"); let `K → ∞` along `ε_K = 1 − e^{−α/K}` (CLOCK-DISCRETE `tendsto_gridHit`). The charge is
the covrows charge. -/
theorem hard_of_disc_fixed {d : ℕ} (hd : 2 ≤ d) (hrows : SCClkRows.CovRowsStmt d)
    (hdisc : C37DiscStmt d) (hfix : C39FixedStmt d) : HardStmt d := by
  obtain ⟨cZ, C₁, C₂, hcZ, hC₂, Hrows⟩ := hrows
  obtain ⟨c₀, C, hc₀, hC, Hdisc⟩ := hdisc
  set α : ℝ → ℝ := fun η => min 1 (η * (1 + c₀) / (4 * (C * C₂ + 1))) with hα_def
  have hα : ∀ η : ℝ, 0 < η → 0 < α η ∧ α η ≤ 1 := fun η hη =>
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hfixη : ∀ η : ℝ, 0 < η → ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (l : List V)
        (u : V → ℝ), u ∈ cube (SCForest.exX P l) → ∀ K : ℕ, 0 < K →
          hardSum P l θ u ≤
            renyiSum (hardExp P l u (SCClkRows.epsJ (α η) K)) (sepRoots P l) (SCClkRows.nbH P l)
                c₀ K ^ (2 / (1 + c₀)) * Real.exp (2 * θ * hcZsq P l u) :=
    fun η hη => hfix c₀ hc₀ (α η) (hα η hη).1 (hα η hη).2
  choose θ₀ hθ₀pos hθ₀ using hfixη
  set rr : ℝ → ℝ := fun η => if h : 0 < η then min (θ₀ η h) (η / 2) else 1 with hrr_def
  have hrr : ∀ η (hη : 0 < η), rr η = min (θ₀ η hη) (η / 2) := fun η hη => by
    simp only [hrr_def, dif_pos hη]
  refine ⟨cZ, C₁, rr, hcZ, fun η hη => ?_, fun V _ _ P n hn N => ?_⟩
  · rw [hrr η hη]
    exact lt_min (hθ₀pos η hη) (by linarith)
  obtain ⟨Z, hZ, B⟩ := Hrows V P n hn N
  refine ⟨Z, hZ, fun w t ht hl u hu η hη => ?_⟩
  have hRL : RowsLe P (SCClkRows.preP P w t ht) (C₂ * Z w) := fun mdl hm => B w t ht hl mdl hm
  obtain ⟨Cn, hev⟩ := Hdisc V P t (SCGreen.wpre w t ht) hl u hu (C₂ * Z w) hRL (α η)
    (hα η hη).1 (hα η hη).2
  have hθpos : 0 < rr η := by
    rw [hrr η hη]
    exact lt_min (hθ₀pos η hη) (by linarith)
  have hθle : rr η ≤ θ₀ η hη := by rw [hrr η hη]; exact min_le_left _ _
  have hθη : rr η ≤ η / 2 := by rw [hrr η hη]; exact min_le_right _ _
  have hcube : u ∈ cube (SCForest.exX P (SCClkRows.preP P w t ht)) := cube_of_isHardLabel hu
  have hfixK := hθ₀ η hη (rr η) hθpos hθle V P (SCClkRows.preP P w t ht) u hcube
  set zz := hcZsq P (SCClkRows.preP P w t ht) u with hzz
  set ZZ := C₂ * Z w with hZZ
  set q : ℝ := 2 / (1 + c₀) with hq
  have hq0 : 0 ≤ q := by positivity
  have hev2 : ∀ᶠ K : ℕ in atTop, hardSum P (SCClkRows.preP P w t ht) (rr η) u ≤
      Real.exp ((C * α η * ZZ + Cn * SCClkRows.epsJ (α η) K) * q) *
        Real.exp (2 * rr η * zz) := by
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with K hK hK1
    obtain ⟨-, hε0, -, hε1⟩ := SCClock.gridT_hit (hα η hη).1.le (j := K) hK1
    have hMv : (hardExp P (SCClkRows.preP P w t ht) u (SCClkRows.epsJ (α η) K)).Valid :=
      hardExp_valid hd P _ hcube hε0 hε1.le
    have hR0 := renyiSum_nonneg hMv (sepRoots P (SCClkRows.preP P w t ht))
      (SCClkRows.nbH P (SCClkRows.preP P w t ht)) c₀ K
    calc hardSum P (SCClkRows.preP P w t ht) (rr η) u
        ≤ renyiSum (hardExp P (SCClkRows.preP P w t ht) u (SCClkRows.epsJ (α η) K))
            (sepRoots P (SCClkRows.preP P w t ht)) (SCClkRows.nbH P (SCClkRows.preP P w t ht))
            c₀ K ^ q * Real.exp (2 * rr η * zz) := hfixK K hK1
      _ ≤ Real.exp (C * α η * ZZ + Cn * SCClkRows.epsJ (α η) K) ^ q *
            Real.exp (2 * rr η * zz) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR0 hK hq0) (Real.exp_pos _).le
      _ = Real.exp ((C * α η * ZZ + Cn * SCClkRows.epsJ (α η) K) * q) *
            Real.exp (2 * rr η * zz) := by rw [← Real.exp_mul]
  have hlim : Tendsto (fun K : ℕ => Real.exp ((C * α η * ZZ + Cn * SCClkRows.epsJ (α η) K) * q) *
      Real.exp (2 * rr η * zz)) atTop
        (𝓝 (Real.exp ((C * α η * ZZ + Cn * 0) * q) * Real.exp (2 * rr η * zz))) := by
    have h0 : Tendsto (fun K : ℕ => SCClkRows.epsJ (α η) K) atTop (𝓝 0) :=
      SCClock.tendsto_gridHit (α η)
    have h1 : Tendsto (fun K : ℕ => (C * α η * ZZ + Cn * SCClkRows.epsJ (α η) K) * q) atTop
        (𝓝 ((C * α η * ZZ + Cn * 0) * q)) :=
      (tendsto_const_nhds.add (h0.const_mul Cn)).mul_const q
    exact ((Real.continuous_exp.tendsto _).comp h1).mul_const _
  have hmain := ge_of_tendsto hlim hev2
  refine hmain.trans ?_
  rw [mul_zero, add_zero, ← Real.exp_add]
  have hZ1 : 1 ≤ Z w := hZ.1 w
  have hzz0 : 0 ≤ zz := Finset.sum_nonneg fun i _ => sq_nonneg _
  have haq : α η * q ≤ η / (2 * (C * C₂ + 1)) := by
    have h1 : α η ≤ η * (1 + c₀) / (4 * (C * C₂ + 1)) := min_le_right _ _
    calc α η * q ≤ η * (1 + c₀) / (4 * (C * C₂ + 1)) * q := mul_le_mul_of_nonneg_right h1 hq0
      _ = η / (2 * (C * C₂ + 1)) := by rw [hq]; field_simp; ring
  have hkey : C * α η * ZZ * q ≤ η * Z w / 2 := by
    have e1 : C * α η * ZZ * q = (C * C₂ * Z w) * (α η * q) := by rw [hZZ]; ring
    have e2 : (C * C₂ * Z w) * (η / (2 * (C * C₂ + 1))) =
        (η * Z w / 2) * (C * C₂ / (C * C₂ + 1)) := by field_simp
    have h3 : C * C₂ / (C * C₂ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [e1]
    calc (C * C₂ * Z w) * (α η * q) ≤ (C * C₂ * Z w) * (η / (2 * (C * C₂ + 1))) :=
          mul_le_mul_of_nonneg_left haq (by positivity)
      _ = (η * Z w / 2) * (C * C₂ / (C * C₂ + 1)) := e2
      _ ≤ (η * Z w / 2) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = η * Z w / 2 := mul_one _
  have hexp : Real.exp (C * α η * ZZ * q + 2 * rr η * zz) ≤ Real.exp (η * (Z w + zz)) := by
    refine Real.exp_le_exp.mpr ?_
    have h4 : 2 * rr η * zz ≤ η * zz := by nlinarith
    nlinarith
  linarith [Real.exp_pos (η * (Z w + zz))]

/-! ## Round-1 assembly of HARD from the node propositions -/

/-- **HARD = (C39) from the node propositions** (round-1 DAG, report §11): `c37_iter`, the three
cases of `c37_expand`, `c37_gen` and the fixed-grid bound `c39_fixed`, with the covrows charge. -/
theorem hard_c39_of_nodes {d : ℕ} (hd : 2 ≤ d) (hrows : SCClkRows.CovRowsStmt d)
    (hiter : C37IterStmt) (hq : C37QuietStmt d) (ha : C37AnnStmt d) (hm : C37MultiStmt d)
    (hgen : C37GenStmt d) (hfix : C39FixedStmt d) : HardStmt d :=
  hard_of_disc_fixed hd hrows (c37_disc_of_nodes hd hiter (c37_expand_of_cases hq ha hm) hgen) hfix

end Asm
end SCClkHard
end CritFPTAS
