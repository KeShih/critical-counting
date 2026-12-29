import CritFPTAS.SCScoresSubDefs
import CritFPTAS.SCClkHardLib

/-!
# SC-SCORES shared sub-node `lab_repr` (proof; obligation `scclkhard`, round 1)

Proves the frozen statement `SCScores.lab_repr` (`SCScoresSubNodes.lean:28`, proposition
`LabReprStmt d` in `SCScoresSubDefs.lean`, frozen sha256
`3d22a5d15823e17b8f0ab709e064d2bfaa3973789e0f306408aab90b7724ed90`; skeleton `SCScoresSubNodes.lean`
sha256 `705cd1bc28a063f5acc42c627f9796b63eb3cc26e626b5db12ab74a054982788`). `may_assume`: none.
Imports only sorry-free modules (`SCScoresSubDefs`, `SCClkHardLib`).

Source (scores.md): "For an exterior label function, the logarithm is the log partition at
activities `a_i` on `X` plus `Σ_i log b_i` up to a constant. The activity score is the vacancy
probability on the closed neighborhood and is at most one."

## Proof

* (a) Per configuration `J`, `AH.Xsp J i = 1/(d−1)` if `i ∉ J` and `−1` if `i ∈ J`, so
  `1 + u_iX_i(J) = b_i·(if i ∈ J then (1−u_i)/b_i else 1)` (`b_i ≥ 1` on the cube), and
  `λ_c^{|J|}∏_{i∈X}(1+u_iX_i(J)) = ∏_X b_i · ∏_{v∈J} a_v` (`lab_repr_perJ`). Summing over the
  independent sets of `G[V(H)]` gives `F = ∏_X b · Z_H(a)/Z_H(λ_c)` (`lab_repr_F`).
* (b) `s ↦ F(u[i ↦ s])` is affine with slope `E_λ[X_i∏_{k≠i}(1+u_kX_k)]`, so by uniqueness of the
  derivative (`hasDerivAt_maDer` at `A = ∅`) this is `∂_iF(u)` (`lab_repr_maDer`). Splitting `J` by
  `i ∈ J` (`SCClock.sum_filter_mem_eq`) gives
  `b_i·∂_iF·Z_H(λ_c) = ∏_X b · ((c−1) Z_H(a; V(H)−i) − λ_c Z_H(a; V(H)−N[i]))` (`lab_repr_N`), and
  `SCClock.Zw_delete` (`Z_H(a) = Z_H(a; V(H)−i) + a_i Z_H(a; V(H)−N[i])`) finishes by field algebra
  (`lab_repr_alg`).

## Reuse (LOCAL_WORKFLOW §4a)

`SCScores.labF_eq_maEval`, `SCScores.hasDerivAt_maDer`, `SCScores.maDer_empty` (SCScoresDefs);
`SCClock.Zw_delete`, `SCClock.Zw_pos`, `SCClock.sum_filter_mem_eq`, `SCClock.mem_indepSets` (root,
`SCClockHC`); `SCClkHard.L.root_mem_extV`, `SCClkHard.L.labAct_nonneg_le` (SCClkHardLib); `lamc_pos`
(root); Mathlib `Finset.prod_ite_mem`, `Finset.mul_prod_erase`, `Finset.prod_insert`,
`Finset.sum_filter_add_sum_filter_not`, `HasDerivAt.unique`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS.SCScores.N

open Finset

section aux

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `X_k(J) = (1 − σ_k(J))/q − 1`, unfolded. -/
theorem lab_repr_Xsp_eq (J : Finset V) (k : V) :
    AH.Xsp (d := d) J (some k) = (1 - (if k ∈ J then (1 : ℝ) else 0)) / qd d - 1 := rfl

/-- `X_k(J) = −1` at an occupied site. -/
theorem lab_repr_Xsp_mem {J : Finset V} {k : V} (hk : k ∈ J) : AH.Xsp (d := d) J (some k) = -1 := by
  rw [lab_repr_Xsp_eq, if_pos hk]
  simp

/-- `X_k(J) = 1/q − 1 = 1/(d−1)` at a vacant site. -/
theorem lab_repr_Xsp_not_mem (hd : 2 ≤ d) {J : Finset V} {k : V} (hk : k ∉ J) :
    AH.Xsp (d := d) J (some k) = 1 / ((d : ℝ) - 1) := by
  rw [lab_repr_Xsp_eq, if_neg hk, sub_zero]
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
  unfold qd
  field_simp
  ring

/-- `b(x) = 1 + x/(d−1) ≥ 1` for `x ≥ 0`. -/
theorem lab_repr_one_le_labB (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ labB d x := by
  unfold labB
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := div_nonneg hx hd1.le
  linarith

/-- **Per-configuration reweighting** (part (a)): `λ_c^{|J|}∏_{k∈X}(1+u_kX_k(J)) =
∏_{k∈X} b_k · ∏_{v∈J} a_v(u)`. -/
theorem lab_repr_perJ (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) (J : Finset V) :
    (∏ _v ∈ J, lamc d) * ∏ k ∈ SCForest.exX P l, (1 + u k * AH.Xsp (d := d) J (some k)) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
  have hb : ∀ k ∈ SCForest.exX P l, labB d (u k) ≠ 0 := fun k hk =>
    (lt_of_lt_of_le one_pos (lab_repr_one_le_labB hd (hu k hk).1)).ne'
  have h1 : ∀ k ∈ SCForest.exX P l, 1 + u k * AH.Xsp (d := d) J (some k) =
      labB d (u k) * (if k ∈ J then (1 - u k) / labB d (u k) else 1) := by
    intro k hk
    by_cases hkJ : k ∈ J
    · rw [lab_repr_Xsp_mem hkJ, if_pos hkJ]
      have := hb k hk
      field_simp
      ring
    · rw [lab_repr_Xsp_not_mem hd hkJ, if_neg hkJ]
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

/-- **Part (a)**: `F(u) = ∏_{i∈X} b_i · Z_H(a(u))/Z_H(λ_c)` on the cube. -/
theorem lab_repr_F (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) :
    maEval (SCForest.exX P l) (labCoef P l) u =
      (∏ i ∈ SCForest.exX P l, labB d (u i)) *
          SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) /
        SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) := by
  rw [← labF_eq_maEval]
  unfold labF SCClock.hcE
  congr 1
  unfold SCClock.Zw
  rw [mul_sum]
  exact sum_congr rfl fun J _ => lab_repr_perJ hd P l hu J

/-- Uniqueness of the slope of an affine function. -/
theorem lab_repr_deriv_unique {f : ℝ → ℝ} {a b c : ℝ} (hf : ∀ s, f s = a + s * b)
    (h : HasDerivAt f c 0) : c = b := by
  have hfun : f = fun s => a + s * b := funext hf
  subst hfun
  have h2 : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  exact h.unique h2

/-- **The first derivative** `∂_iF(u) = E_λ[X_i∏_{k∈X∖i}(1+u_kX_k)]` (part (b), first step). -/
theorem lab_repr_maDer (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {i : V}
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
  refine lab_repr_deriv_unique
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

/-- **The numerator of the score** (part (b), second step):
`E_λ-numerator of X_i∏_{k≠i}(1+u_kX_k) = ∏_X b·((c−1)Z(a; T−i) − λ_c Z(a; T−N[i]))/b_i`. -/
theorem lab_repr_N (hd : 2 ≤ d) (P : DirectedProblem V d) (l : List V) {u : V → ℝ}
    (hu : u ∈ cube (SCForest.exX P l)) {i : V} (hi : i ∈ SCForest.exX P l) :
    (∑ J ∈ indepSets P.GS (SCClkRows.extV P l), (∏ _v ∈ J, lamc d) *
        (AH.Xsp (d := d) J (some i) * ∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k)))) =
      (∏ k ∈ SCForest.exX P l, labB d (u k)) *
          (1 / ((d : ℝ) - 1) * SCClock.Zw P.GS (labAct P l u) ((SCClkRows.extV P l).erase i) -
            lamc d * SCClock.Zw P.GS (labAct P l u) (delN P.GS (SCClkRows.extV P l) i)) /
        labB d (u i) := by
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hb : labB d (u i) ≠ 0 :=
    (lt_of_lt_of_le one_pos (lab_repr_one_le_labB hd (hu i hi).1)).ne'
  rw [eq_div_iff hb]
  have key : ∀ J : Finset V, i ∉ J →
      (∏ _v ∈ J, lamc d) * (∏ k ∈ (SCForest.exX P l).erase i,
          (1 + u k * AH.Xsp (d := d) J (some k))) * labB d (u i) =
        (∏ k ∈ SCForest.exX P l, labB d (u k)) * ∏ v ∈ J, labAct P l u v := by
    intro J hiJ
    rw [← lab_repr_perJ hd P l hu J, ← mul_prod_erase _ _ hi, lab_repr_Xsp_not_mem hd hiJ]
    unfold labB
    ring
  have hRins : ∀ J : Finset V, ∏ k ∈ (SCForest.exX P l).erase i,
      (1 + u k * AH.Xsp (d := d) (insert i J) (some k)) =
        ∏ k ∈ (SCForest.exX P l).erase i, (1 + u k * AH.Xsp (d := d) J (some k)) := by
    intro J
    refine prod_congr rfl fun k hk => ?_
    have hki := ne_of_mem_erase hk
    rw [lab_repr_Xsp_eq, lab_repr_Xsp_eq]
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
    rw [prod_insert hiJ, lab_repr_Xsp_mem (mem_insert_self i J), hRins J]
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
    rw [lab_repr_Xsp_not_mem hd hiJ]
    linear_combination (1 / ((d : ℝ) - 1)) * key J hiJ
  rw [hin, hout]
  ring

/-- The closing field identity of part (b). -/
theorem lab_repr_alg {dd lam x b Pb Z0 N W A B : ℝ} (he : dd - 1 ≠ 0) (hb : b ≠ 0) (hPb : Pb ≠ 0)
    (hZ0 : Z0 ≠ 0) (hW : W ≠ 0) (hx : x = (dd - 1) * (b - 1)) (hA : A = W - lam * (1 - x) / b * B)
    (hN : N = Pb * (1 / (dd - 1) * A - lam * B) / b) :
    N / Z0 / (Pb * W / Z0) = 1 / (dd - 1) / b + -(lam * (dd / (dd - 1))) / b ^ 2 * (B / W) := by
  subst hN
  subst hA
  subst hx
  field_simp
  ring

end aux

/-- **lab_repr** (frozen `SCScores.lab_repr`, `SCScoresSubNodes.lean:28`; scores.md: "For an
exterior label function, the logarithm is the log partition at activities `a_i` on `X` plus
`Σ_i log b_i` up to a constant. The activity score is the vacancy probability on the closed
neighborhood and is at most one."). -/
theorem lab_repr {d : ℕ} (hd : 2 ≤ d) : LabReprStmt d := by
  intro V _ _ P l u hu
  refine ⟨lab_repr_F hd P l hu, fun i hi => ?_⟩
  have hiE : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV hi
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hbpos : 0 < labB d (u i) := lt_of_lt_of_le one_pos (lab_repr_one_le_labB hd (hu i hi).1)
  have hPb : (∏ k ∈ SCForest.exX P l, labB d (u k)) ≠ 0 :=
    (prod_pos fun k hk => lt_of_lt_of_le one_pos (lab_repr_one_le_labB hd (hu k hk).1)).ne'
  have hZ0 : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun _ => (lamc_pos hd).le) _).ne'
  have hW : SCClock.Zw P.GS (labAct P l u) (SCClkRows.extV P l) ≠ 0 :=
    (SCClock.Zw_pos (fun v => (SCClkHard.L.labAct_nonneg_le hd hu v).1) _).ne'
  have hdel := SCClock.Zw_delete (G := P.GS) (labAct P l u) hiE
  have hai : labAct P l u i = lamc d * (1 - u i) / labB d (u i) := by
    unfold labAct
    rw [if_pos hi]
  unfold maZ maT
  rw [lab_repr_maDer P l u hi, lab_repr_F hd P l hu]
  unfold labActD
  refine lab_repr_alg (x := u i) he hbpos.ne' hPb hZ0 hW ?_ ?_ (lab_repr_N hd P l hu hi)
  · unfold labB
    field_simp
    ring
  · rw [hdel, hai]
    ring

/-- The node lemma under the name requested by the round-1 workflow (same type as `lab_repr`). -/
theorem lab_repr_proof {d : ℕ} (hd : 2 ≤ d) : LabReprStmt d := lab_repr hd

end CritFPTAS.SCScores.N
