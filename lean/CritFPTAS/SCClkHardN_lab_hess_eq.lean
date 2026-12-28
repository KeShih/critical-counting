import CritFPTAS.SCScoresDefs
import CritFPTAS.SCScoresSubDefs
import CritFPTAS.SCClkHardLib

/-!
# SC-SCORES node `lab_hess_eq` (proof; obligation `scclkhard`)

Proves `SCScores.LabHessEqStmt d` (`SCScoresNodes.lean:89`, `proof/scores.md:20`).
Imports only sorry-free modules (`SCScoresDefs`, `SCScoresSubDefs`, `SCClkHardLib`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCScores
namespace N

open Finset Filter Topology

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `X_k(J)` unfolded (`SCScoresDefs.lean:119`). -/
theorem lab_hess_eq_Xsp_eq (J : Finset V) (k : V) :
    AH.Xsp (d := d) J (some k) = (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl

/-- `X_k(J) = −1` at an occupied site (`SCScoresDefs.lean:119`). -/
theorem lab_hess_eq_Xsp_mem {J : Finset V} {k : V} (hk : k ∈ J) :
    AH.Xsp (d := d) J (some k) = -1 := by
  rw [lab_hess_eq_Xsp_eq, if_pos hk]
  simp

/-- `X_k(J) = 1/(d−1)` at a vacant site (`SCScoresDefs.lean:119`). -/
theorem lab_hess_eq_Xsp_not_mem (hd : 2 ≤ d) {J : Finset V} {k : V} (hk : k ∉ J) :
    AH.Xsp (d := d) J (some k) = 1 / ((d : ℝ) - 1) := by
  rw [lab_hess_eq_Xsp_eq, if_neg hk, sub_zero]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold qd
  field_simp
  ring

/-- `b(x) ≥ 1` for `x ≥ 0` (`SCScoresDefs.lean:136`). -/
theorem lab_hess_eq_one_le_labB (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  unfold labB
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := div_nonneg hx hd1.le
  linarith

/-- Per-configuration activity reweighting when `b_k ≠ 0` on `X` (`proof/scores.md:20`). -/
theorem lab_hess_eq_perJ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0) (J : Finset V) :
    (∏ _v ∈ J, lamc d) * ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have h1 : ∀ k ∈ SCForest.exX P l, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    by_cases hkJ : k ∈ J
    · rw [lab_hess_eq_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hk
      field_simp
      ring
    · rw [lab_hess_eq_Xsp_not_mem hd hkJ, if_neg hkJ]
      unfold labB
      ring
  have h2 : ∀ v, labAct P l u v =
      lamc d * (if v ∈ SCForest.exX P l then (1 - u v) / labB d (u v) else 1) := by
    intro v
    unfold labAct
    split_ifs <;> ring
  rw [prod_congr rfl h1, prod_mul_distrib, prod_congr rfl (fun v _ => h2 v), prod_mul_distrib,
    prod_ite_mem, prod_ite_mem, inter_comm]
  ring

/-- Activity representation of `F(u)` whenever `b_k ≠ 0` on `X` (`proof/scores.md:20`). -/
theorem lab_hess_eq_F (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0) :
    maEval (SCForest.exX P l) (labCoef P l) u =
      (∏ i ∈ SCForest.exX P l, labB d (u i)) *
          SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  rw [← labF_eq_maEval]
  unfold labF SCClock.hcE
  congr 1
  unfold SCClock.Zw
  rw [mul_sum]
  exact sum_congr rfl fun J _ => lab_hess_eq_perJ hd P l hb J

/-- Slope uniqueness for an affine function (`SCScoresDefs.lean:360`). -/
theorem lab_hess_eq_deriv_unique {f : ℝ → ℝ} {a b c : ℝ} (hf : ∀ s, f s = a + s * b)
    (h : HasDerivAt f c 0) : c = b := by
  have hfun : f = fun s => a + s * b := funext hf
  subst hfun
  have h2 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  exact h.unique h2

/-- First partial derivative of `F` expanded as an expectation (`SCScoresDefs.lean:360`). -/
theorem lab_hess_eq_maDer (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {i : V}
    (hi : i ∈ SCForest.exX P l) :
    maDer (SCForest.exX P l) (labCoef P l) {i} u =
      (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          (AH.Xsp (d := d) J (some i) * ∏ k ∈ (SCForest.exX P l).erase i,
            (1 + u k * AH.Xsp (d := d) J (some k)))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  have hR : ∀ (s : ℝ) (J : Finset V), ∏ k ∈ SCForest.exX P l,
      (1 + Function.update u i s k * AH.Xsp (d := d) J (some k)) =
      (1 + s * AH.Xsp (d := d) J (some i)) * ∏ k ∈ (SCForest.exX P l).erase i,
        (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro s J
    rw [← mul_prod_erase _ _ hi, Function.update_self]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hk)]
  refine lab_hess_eq_deriv_unique
    (f := fun s => maDer (SCForest.exX P l) (labCoef P l) ∅ (Function.update u i s))
    (a := (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
          ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l)) ?_
    (hasDerivAt_maDer (SCForest.exX P l) (labCoef P l) ∅ u (notMem_empty i) 0)
  intro s
  rw [maDer_empty, ← labF_eq_maEval]
  unfold labF SCClock.hcE
  simp_rw [hR s]
  rw [mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  ring

/-- Reweighted numerator of `∂_i F` whenever `b_k ≠ 0` on `X` (`proof/scores.md:20`). -/
theorem lab_hess_eq_N (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0) {i : V} (hi : i ∈ SCForest.exX P l) :
    (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
        (AH.Xsp (d := d) J (some i) * ∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k)))) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) *
          (1 / ((d : ℝ) - 1) * SCClock.Zw P.GS (labAct P l u) ((SCClkRows.extV P l).erase i) -
            lamc d * SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i)) /
        labB d (u i) := by
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  rw [eq_div_iff (hb i hi)]
  have key : ∀ J : Finset V, i ∉ J →
      (∏ _v ∈ J, lamc d) * (∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k))) * labB d (u i) =
        (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
    intro J hiJ
    rw [← lab_hess_eq_perJ hd P l hb J, ← mul_prod_erase _ _ hi, lab_hess_eq_Xsp_not_mem hd hiJ]
    unfold labB
    ring
  have hRins : ∀ J : Finset V, ∏ k ∈ (SCForest.exX P l).erase i,
      (1 + u k * AH.Xsp (d := d) (insert i J) (some k)) =
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    refine prod_congr rfl fun k hk => ?_
    have hki := ne_of_mem_erase hk
    rw [lab_hess_eq_Xsp_eq, lab_hess_eq_Xsp_eq]
    simp [mem_insert, hki]
  have hfilt : (indepSets P.GS (SCClkRows.extV P l)).filter (fun J => ¬ i ∈ J) =
      indepSets P.GS ((SCClkRows.extV P l).erase i) := by
    ext J
    rw [mem_filter, SCClock.mem_indepSets, SCClock.mem_indepSets]
    constructor
    · rintro ⟨⟨hJE, hJ⟩, hiJ⟩
      exact ⟨fun x hx => mem_erase.2 ⟨fun h => hiJ (h ▸ hx), hJE hx⟩, hJ⟩
    · rintro ⟨hJE, hJ⟩
      exact ⟨⟨fun x hx => (mem_erase.1 (hJE hx)).2, hJ⟩, fun h => (mem_erase.1 (hJE h)).1 rfl⟩
  rw [← sum_filter_add_sum_filter_not _ (fun J => i ∈ J), SCClock.sum_filter_mem_eq hiE, hfilt,
    add_mul, sum_mul, sum_mul]
  have hin : ∑ J ∈ indepSets P.GS (delN P.GS (SCClkRows.extV P l) i),
      (∏ _v ∈ insert i J, lamc d) * (AH.Xsp (d := d) (insert i J) (some i) *
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) (insert i J) (some k))) *
          labB d (u i) =
      -(lamc d) * ((∏ k ∈ SCForest.exX P l, labB d (u k)) *
        SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i)) := by
    rw [SCClock.Zw, mul_sum, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have hiJ : i ∉ J := fun h => by
      have := (SCClock.mem_indepSets.1 hJ).1 h
      unfold delN at this
      exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
    rw [prod_insert hiJ, lab_hess_eq_Xsp_mem (mem_insert_self i J), hRins J]
    linear_combination (-(lamc d)) * key J hiJ
  have hout : ∑ J ∈ indepSets P.GS ((SCClkRows.extV P l).erase i),
      (∏ _v ∈ J, lamc d) * (AH.Xsp (d := d) J (some i) *
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k))) *
          labB d (u i) =
      1 / ((d : ℝ) - 1) * ((∏ k ∈ SCForest.exX P l, labB d (u k)) *
        SCClock.Zw P.GS (labAct P l u) ((SCClkRows.extV P l).erase i)) := by
    rw [SCClock.Zw, mul_sum, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    have hiJ : i ∉ J := fun h => notMem_erase i _ ((SCClock.mem_indepSets.1 hJ).1 h)
    rw [lab_hess_eq_Xsp_not_mem hd hiJ]
    linear_combination (1 / ((d : ℝ) - 1)) * key J hiJ
  rw [hin, hout]
  ring

/-- Field identity for the score representation (`proof/scores.md:20`). -/
theorem lab_hess_eq_alg {dd lam x b Pb Z0 N W A B : ℝ} (he : dd - 1 ≠ 0) (hb : b ≠ 0) (hPb : Pb ≠ 0)
    (hZ0 : Z0 ≠ 0) (hW : W ≠ 0) (hx : x = (dd - 1) * (b - 1)) (hA : A = W - lam * (1 - x) / b * B)
    (hN : N = Pb * (1 / (dd - 1) * A - lam * B) / b) :
    N / Z0 / (Pb * W / Z0) = 1 / (dd - 1) / b + -(lam * (dd / (dd - 1))) / b ^ 2 * (B / W) := by
  subst hN
  subst hA
  subst hx
  field_simp
  ring

/-- Score representation whenever `b_k ≠ 0` on `X` and `Zw(a(u)) ≠ 0` (`proof/scores.md:20`). -/
theorem lab_hess_eq_maZ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0)
    (hW : SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) ≠ 0)
    {i : V} (hi : i ∈ SCForest.exX P l) :
    maZ (SCForest.exX P l) (labCoef P l) u i =
      1 / ((d : ℝ) - 1) / labB d (u i) +
        labActD d (u i) *
          (SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l)) := by
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hPb : (∏ k ∈ SCForest.exX P l, labB d (u k)) ≠ 0 :=
    prod_ne_zero_iff.2 hb
  have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
  have hdel := SCClock.Zw_delete (G := P.GS) (labAct P l u) hiE
  have hai : labAct P l u i = lamc d * (1 - u i) / labB d (u i) := by
    unfold labAct
    rw [if_pos hi]
  unfold maZ maT
  rw [lab_hess_eq_maDer P l u hi, lab_hess_eq_F hd P l hb]
  unfold labActD
  refine lab_hess_eq_alg (x := u i) he (hb i hi) hPb hZ0 hW ?_ ?_ (lab_hess_eq_N hd P l hb hi)
  · unfold labB
    field_simp
    ring
  · rw [hdel, hai]
    ring

/-- Updating activity outside `U` does not change `Zw G b U` (`SCClockHC.lean:87`). -/
theorem lab_hess_eq_Zw_update_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    {U : Finset V} {x : V} (hx : x ∉ U) (t : ℝ) :
    SCClock.Zw G (Function.update b x t) U = SCClock.Zw G b U := by
  unfold SCClock.Zw
  refine sum_congr rfl fun J hJ => ?_
  refine prod_congr rfl fun v hv => ?_
  have hvx : v ≠ x := fun h => hx (h ▸ (SCClock.mem_indepSets.1 hJ).1 hv)
  exact Function.update_of_ne hvx t b

/-- Derivative of `t ↦ Zw G (b[x ↦ t]) U` (`SCClockHC.lean:87`). -/
theorem lab_hess_eq_hasDerivAt_Zw (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    (U : Finset V) (x : V) (t₀ : ℝ) :
    HasDerivAt (fun t => SCClock.Zw G (Function.update b x t) U)
      (if x ∈ U then SCClock.Zw G b (delN G U x) else 0) t₀ := by
  by_cases hx : x ∈ U
  · rw [if_pos hx]
    have hfun : (fun t => SCClock.Zw G (Function.update b x t) U) =
        fun t => SCClock.Zw G b (U.erase x) + t * SCClock.Zw G b (delN G U x) := by
      funext t
      rw [SCClock.Zw_delete (G := G) (Function.update b x t) hx, Function.update_self,
        lab_hess_eq_Zw_update_not_mem G b (notMem_erase x U) t,
        lab_hess_eq_Zw_update_not_mem G b (by simp [delN]) t]
    rw [hfun]
    simpa using ((hasDerivAt_id t₀).mul_const (SCClock.Zw G b (delN G U x))).const_add
      (SCClock.Zw G b (U.erase x))
  · rw [if_neg hx]
    have hfun : (fun t => SCClock.Zw G (Function.update b x t) U) = fun _ => SCClock.Zw G b U := by
      funext t
      exact lab_hess_eq_Zw_update_not_mem G b hx t
    rw [hfun]
    exact hasDerivAt_const t₀ (SCClock.Zw G b U)

/-- Derivative of the vacancy ratio `Zw(T−N[x])/Zw(T)` in `b_y` is `ncov(x,y)` (`SCClkRowsDefs.lean:160`). -/
theorem lab_hess_eq_hasDerivAt_vacRatio (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ)
    {T : Finset V} {x y : V} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hZ : SCClock.Zw G b T ≠ 0) :
    HasDerivAt
      (fun t => SCClock.Zw G (Function.update b y t) (delN G T x) /
        SCClock.Zw G (Function.update b y t) T)
      (SCClkRows.ncov G b T x y) (b y) := by
  have h1 := lab_hess_eq_hasDerivAt_Zw G b (delN G T x) y (b y)
  have h2 := lab_hess_eq_hasDerivAt_Zw G b T y (b y)
  rw [if_pos hy] at h2
  have hmem : y ∈ delN G T x ↔ ¬ G.Adj x y := by
    simp [delN, hy, hxy.symm]
  have hd1 : (if y ∈ delN G T x then SCClock.Zw G b (delN G (delN G T x) y) else 0) =
      if G.Adj x y then 0 else SCClock.Zw G b (delN G (delN G T x) y) := by
    by_cases hadj : G.Adj x y
    · rw [if_pos hadj, if_neg (by rwa [hmem, not_not])]
    · rw [if_neg hadj, if_pos (hmem.2 hadj)]
  rw [hd1] at h1
  have hdiv := h1.div h2 (by simpa [Function.update_eq_self] using hZ)
  refine hdiv.congr_deriv ?_
  rw [Function.update_eq_self]
  simp [SCClkRows.ncov, hx, hy, hxy]

/-- Derivative of `s ↦ λ_c(1−s)/b(s)` is `labActD d` (`SCScoresDefs.lean:146`). -/
theorem lab_hess_eq_hasDerivAt_labActJ (hd : 2 ≤ d) {x₀ : ℝ} (hb : labB d x₀ ≠ 0) :
    HasDerivAt (fun s => lamc d * (1 - s) / labB d s) (labActD d x₀) x₀ := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hnum : HasDerivAt (fun s => lamc d * (1 - s)) (lamc d * (0 - 1)) x₀ :=
    ((hasDerivAt_const x₀ (1 : ℝ)).sub (hasDerivAt_id x₀)).const_mul (lamc d)
  have hden : HasDerivAt (fun s => labB d s) (1 / ((d : ℝ) - 1)) x₀ := by
    unfold labB
    simpa using ((hasDerivAt_id x₀).div_const ((d : ℝ) - 1)).const_add (1 : ℝ)
  refine (hnum.div hden hb).congr_deriv ?_
  unfold labB at hb
  unfold labActD labB
  field_simp
  ring

/-- Updating label `j ∈ X` updates `labAct` only at `j` (`SCScoresDefs.lean:141`). -/
theorem lab_hess_eq_labAct_update (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {j : V}
    (hj : j ∈ SCForest.exX P l) (s : ℝ) :
    labAct P l (Function.update u j s) =
      Function.update (labAct P l u) j (lamc d * (1 - s) / labB d s) := by
  funext v
  by_cases hv : v = j
  · subst hv
    unfold labAct
    simp [hj]
  · unfold labAct
    simp [hv]

/-- Off-diagonal Hessian entry as the `j`-derivative of `z_i` (`SCScoresDefs.lean:66`). -/
theorem lab_hess_eq_hasDerivAt_maZ (X : Finset V) (c : Finset V → ℝ) (u : V → ℝ) {i j : V}
    (hij : i ≠ j) (hF : maEval X c u ≠ 0) :
    HasDerivAt (fun s => maZ X c (Function.update u j s) i) (maH X c u i j) (u j) := by
  have h1 : HasDerivAt (fun s => maDer X c {i} (Function.update u j s))
      (maDer X c {i, j} u) (u j) := by
    have h := hasDerivAt_maDer X c {i} u (i := j) (by simp [hij.symm]) (u j)
    simpa [Finset.pair_comm j i] using h
  have h2 : HasDerivAt (fun s => maEval X c (Function.update u j s))
      (maDer X c {j} u) (u j) := by
    have h := hasDerivAt_maDer X c ∅ u (notMem_empty j) (u j)
    simpa [maDer_empty] using h
  have hdiv := h1.div h2 (by simpa [Function.update_eq_self] using hF)
  refine hdiv.congr_deriv ?_
  unfold maH maT maZ maT
  rw [if_neg hij, Function.update_eq_self]
  field_simp

end aux

/-- **lab_hess_eq**, unconditional proof (`SCScoresNodes.lean:89`, `proof/scores.md:20`). -/
theorem lab_hess_eq_main {d : ℕ} (hd : 2 ≤ d) : LabHessEqStmt d := by
  intro V _ _ P l u hu i hi j hj hij
  have hiT : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hjT : j ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hj
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (lab_hess_eq_one_le_labB hd (hu k hk).1)).ne'
  have hZ : SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun v => (SCClkHard.L.labAct_nonneg_le hd hu v).1) _).ne'
  have hF : maEval (SCForest.exX P l) (labCoef P l) u ≠ 0 := by
    rw [lab_hess_eq_F hd P l hb]
    have hPb : (∏ k ∈ SCForest.exX P l, labB d (u k)) ≠ 0 := prod_ne_zero_iff.2 hb
    have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ≠ 0 :=
      (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
    exact div_ne_zero (mul_ne_zero hPb hZ) hZ0
  have hL : HasDerivAt
      (fun s => maZ (SCForest.exX P l) (labCoef P l) (Function.update u j s) i)
      (maH (SCForest.exX P l) (labCoef P l) u i j) (u j) :=
    lab_hess_eq_hasDerivAt_maZ (SCForest.exX P l) (labCoef P l) u hij hF
  set φ : ℝ → ℝ := fun s => lamc d * (1 - s) / labB d s
  have hφ_eq : φ (u j) = labAct P l u j := by
    unfold labAct
    rw [if_pos hj]
  have hφ : HasDerivAt φ (labActD d (u j)) (u j) := lab_hess_eq_hasDerivAt_labActJ hd (hb j hj)
  have hvac : HasDerivAt
      (fun t => SCClock.Zw P.GS (Function.update (labAct P l u) j t)
          (delN P.GS (SCClkRows.extV P l) i) /
        SCClock.Zw P.GS (Function.update (labAct P l u) j t) (SCClkRows.extV P l))
      (SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) i j) (φ (u j)) := by
    rw [hφ_eq]
    exact lab_hess_eq_hasDerivAt_vacRatio P.GS (labAct P l u) hiT hjT hij hZ
  have hR : HasDerivAt
      (fun s => 1 / ((d : ℝ) - 1) / labB d (u i) +
        labActD d (u i) *
          (SCClock.Zw P.GS (Function.update (labAct P l u) j (φ s))
              (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (Function.update (labAct P l u) j (φ s)) (SCClkRows.extV P l)))
      (labActD d (u i) * (SCClkRows.ncov P.GS (labAct P l u) (SCClkRows.extV P l) i j *
        labActD d (u j))) (u j) :=
    ((hvac.comp (u j) hφ).const_mul (labActD d (u i))).const_add
      (1 / ((d : ℝ) - 1) / labB d (u i))
  have hevB : ∀ᶠ s in 𝓝 (u j), labB d s ≠ 0 := by
    have hcont : ContinuousAt (fun s => labB d s) (u j) := by
      unfold labB
      exact (((hasDerivAt_id (u j)).div_const ((d : ℝ) - 1)).const_add (1 : ℝ)).continuousAt
    exact hcont.eventually_ne (hb j hj)
  have hevZ : ∀ᶠ s in 𝓝 (u j),
      SCClock.Zw P.GS (Function.update (labAct P l u) j (φ s)) (SCClkRows.extV P l) ≠ 0 := by
    have hZw_deriv := (lab_hess_eq_hasDerivAt_Zw P.GS (labAct P l u) (SCClkRows.extV P l) j
      (φ (u j))).comp (u j) hφ
    refine hZw_deriv.continuousAt.eventually_ne ?_
    simpa [hφ_eq, Function.update_eq_self] using hZ
  have hev : (fun s => maZ (SCForest.exX P l) (labCoef P l) (Function.update u j s) i) =ᶠ[𝓝 (u j)]
      (fun s => 1 / ((d : ℝ) - 1) / labB d (u i) +
        labActD d (u i) *
          (SCClock.Zw P.GS (Function.update (labAct P l u) j (φ s))
              (delN P.GS (SCClkRows.extV P l) i) /
            SCClock.Zw P.GS (Function.update (labAct P l u) j (φ s)) (SCClkRows.extV P l))) := by
    filter_upwards [hevB, hevZ] with s hsB hsZ
    have hbu : ∀ k ∈ SCForest.exX P l, labB d (Function.update u j s k) ≠ 0 := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; simpa using hsB
      · simpa [Function.update_of_ne hkj] using hb k hk
    have hact_s : labAct P l (Function.update u j s) = Function.update (labAct P l u) j (φ s) :=
      lab_hess_eq_labAct_update P l u hj s
    have hWs : SCClock.Zw P.GS (labAct P l (Function.update u j s)) (SCClkRows.extV P l) ≠ 0 := by
      rwa [hact_s]
    have hmaZ := lab_hess_eq_maZ hd P l hbu hWs hi
    simpa [Function.update_of_ne hij, hact_s] using hmaZ
  have hEq := hL.unique (hR.congr_of_eventuallyEq hev)
  rw [hEq]
  ring

set_option linter.unusedVariables false in
/-- Frozen node `lab_hess_eq` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:534`). -/
theorem lab_hess_eq {d : ℕ} (hd : 2 ≤ d) (H_lab_repr : _root_.CritFPTAS.SCScores.LabReprStmt d) :
    LabHessEqStmt d :=
  lab_hess_eq_main hd

end N

/-- **lab_hess_eq** (`SCScoresNodes.lean:89`, `proof/scores.md:20`). -/
theorem lab_hess_eq_proof {d : ℕ} (hd : 2 ≤ d) : LabHessEqStmt d :=
  N.lab_hess_eq_main hd

end SCScores
end CritFPTAS
