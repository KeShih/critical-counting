import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `ze_norm_bound`: auxiliary partition ratio `q^{-t} Z_e(u)/(c_* Z(G[S])) ≤ exp(C_aux b_*)/N` (`proof/pivots.md:81`, `proof/chain.md:94–103`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private lemma extAct_omitLab_nn {V : Type*} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 ≤ 1 / 2) (X Y' S : Finset V) (v : V) :
    0 ≤ SCArms.extAct d X (omitLab d ε0 Y' S) v := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlam : 0 ≤ lamc d := (lamc_pos hd).le
  unfold SCArms.extAct SCArms.rootAct omitLab
  split_ifs
  · have hp0 : AH.p0 d ≤ 1 / 2 := by
      unfold AH.p0; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hden : 0 < 1 + AH.p0 d / ((d : ℝ) - 1) := by
      have : 0 ≤ AH.p0 d / ((d : ℝ) - 1) := div_nonneg (AH.p0_pos d).le (by linarith)
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · have hden : 0 < 1 + ε0 / ((d : ℝ) - 1) := by
      have : 0 ≤ ε0 / ((d : ℝ) - 1) := div_nonneg hε0.le (by linarith)
      linarith
    exact div_nonneg (mul_nonneg hlam (by linarith)) hden.le
  · simp [hlam]
  · exact hlam

private lemma cstar_pos {d : ℕ} (hd : 2 ≤ d) : 0 < AH.cstar d := by
  have h := AH.cstar_mul_eq hd
  have h1 : 0 < (1 - AH.p0 d)⁻¹ := inv_pos.2 (by linarith [AH.p0_lt_one (d := d) (by omega)])
  have h2 : 0 < qd d := qd_pos hd
  by_contra hc
  push Not at hc
  have : AH.cstar d * (1 - AH.p0 d)⁻¹ * qd d ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc h1.le) h2.le
  linarith

private lemma chainJ_pos_local {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (u : V → ℝ) (Y' D ω : Finset V)
    (hPos : RealPosOn Y' (SCSparse.Fw H X d u Y' D ω)) :
    0 < chainJ H X d P w u Y' D ω := by
  unfold chainJ
  have hpos_val : ∀ I : Fin t → Bool,
      0 < (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (fun i =>
        if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0))).re := by
    intro I
    refine (hPos _ fun i _ => ?_).2
    split_ifs
    · cases I _ <;> simp [AH.b2r]
    · exact ⟨le_rfl, zero_le_one⟩
  have hnn : ∀ I : Fin t → Bool,
      0 ≤ AH.statLaw d t I * (SCSparse.Fw H X d u Y' D ω (SCSparse.cl (fun i =>
        if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0))).re :=
    fun I => mul_nonneg (AH.statLaw_nonneg hd t I) (hpos_val I).le
  have hex : ∃ I : Fin t → Bool, 0 < AH.statLaw d t I := by
    by_contra h
    push Not at h
    have h0 : ∑ I : Fin t → Bool, AH.statLaw d t I = 0 :=
      Finset.sum_eq_zero fun I _ => le_antisymm (h I) (AH.statLaw_nonneg hd t I)
    linarith [AH.statLaw_sum hd t]
  obtain ⟨I₀, hI₀⟩ := hex
  exact Finset.sum_pos' (fun I _ => hnn I) ⟨I₀, Finset.mem_univ _, mul_pos hI₀ (hpos_val I₀)⟩

private lemma q_mul_ell_b2r {d : ℕ} (hd : 2 ≤ d) (Ik σ : Bool) :
    (if Ik then qd d else 1) * (1 + AH.b2r Ik * SCSparse.xSpin d σ) =
      if Ik && σ then 0 else 1 := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  cases Ik <;> cases σ <;>
    simp only [AH.b2r, SCSparse.xSpin, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, qd]
  · ring
  · ring
  · field_simp; ring
  · ring

/-- Auxiliary partition ratio `q^{−t} Z_e(u)/(c_* Z(G[S])) ≤ exp(C_aux · b_*) / N` and `0 < N` (`proof/pivots.md:81`, `proof/chain.md:94–103`). -/
theorem ze_norm_bound_proof {d : ℕ} (hd : 2 ≤ d)
    (hPath : StatLawPathActStmt d) (hDecomp : BarePathDecompStmt d) (hExt : ExtGibbsFwStmt d) :
    ZeNormBoundStmt d := by
  set M_lam : ℝ := max 1 (lamc d)
  have hM1 : 1 ≤ M_lam := le_max_left _ _
  have hM2 : 1 ≤ 2 * M_lam := by linarith
  set C_aux : ℝ := Real.log 2 + ((d : ℝ) + 1) * Real.log (2 * M_lam)
  have hC_aux : 0 ≤ C_aux := add_nonneg (Real.log_nonneg (by norm_num))
    (mul_nonneg (by positivity) (Real.log_nonneg hM2))
  refine ⟨C_aux, hC_aux, ?_⟩
  intro V _ _ P t ht w hlive
  dsimp only
  intro Y' D S ε0 hY'ord hFar hSsub hε0 hε0'
  set l := SCGreen.barePath P w
  set vs := l.toFinset
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set u := omitLab d ε0 Y' S
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam_nn : 0 ≤ lamc d := (lamc_pos hd).le
  have hM_nn : 0 ≤ M_lam := by linarith
  have hY'X : Y' ⊆ X := hY'ord.trans (SCInterp.ordRoots_subset P w)
  have hExtS := hExt V P w hlive Y' D S ε0 hY'X hFar hSsub hε0 hε0'
  have hD := hDecomp V P ht w hlive
  have hpiv_inj : Function.Injective (AH.pivAt P w) := hD.1
  have hvs_eq : vs = insert (SCInterp.termV P w) (univ.image (AH.pivAt P w)) := hD.2.2.1
  have hvs_sub : vs ⊆ P.S := hD.2.2.2.1
  have hDY' := hD.2.2.2.2.2.1 Y' hY'ord
  have hlt := hDY'.1
  have hordDeg_le := hDY'.2.1
  have hadj_iff : ∀ i ∈ Y', ∀ v ∈ vs, P.GS.Adj v i ↔ v = AH.pivAt P w (ordOwnerFin P w ht i) :=
    hDY'.2.2.2.1
  have hbad_le : (univ.filter (fun k : Fin t =>
      (∃ k' : Fin t, (k.1 + 1 < k'.1 ∨ k'.1 + 1 < k.1) ∧
        P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w k')) ∨
      (∃ v ∈ X \ Y', P.GS.Adj (AH.pivAt P w k) v))).card ≤
      2 * SCInterp.nExc P w + (d + 1) * (X \ Y').card := hDY'.2.2.2.2.2.2.2.2
  have hact_nn : ∀ v, 0 ≤ SCArms.extAct d X u v := extAct_omitLab_nn hd ε0 hε0 hε0' X Y' S
  have hZwPos : 0 < SCClock.Zw H (SCArms.extAct d X u) univ := SCClock.Zw_pos hact_nn univ
  -- Part 1: `0 < chainN`.
  have hJpos : ∀ ω, 0 < chainJ H X d P w u Y' D ω :=
    fun ω => chainJ_pos_local hd H X P w u Y' D ω (hExtS.2.1 ω).2
  have hNpos : 0 < chainN H X d P w u Y' D := by
    unfold chainN SCClock.hcE
    refine div_pos ?_ hZwPos
    have h0 : (∅ : Finset V) ∈ indepSets H univ := SCClock.empty_mem_indepSets univ
    have hnn : ∀ J ∈ indepSets H univ,
        0 ≤ (∏ v ∈ J, SCArms.extAct d X u v) * chainJ H X d P w u Y' D (J ∩ D) :=
      fun J _ => mul_nonneg (Finset.prod_nonneg fun v _ => hact_nn v) (hJpos _).le
    have hpos0 : 0 < (∏ v ∈ (∅ : Finset V), SCArms.extAct d X u v) *
        chainJ H X d P w u Y' D (∅ ∩ D) := by
      rw [Finset.prod_empty, one_mul]; exact hJpos _
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn h0)
  refine ⟨hNpos, ?_⟩
  -- Part 2: prove `(qd d)⁻¹ ^ t / cstar * Ze * chainN ≤ exp(C_aux * bStar) * Z(G[S])`.
  have hcsPos : 0 < AH.cstar d := cstar_pos hd
  have hZpos : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  rw [div_le_div_iff₀ (mul_pos hcsPos hZpos) hNpos]
  -- Express `Ze * hcE ... (Fw (cl yI)).re` via `hExtS.2.2`.
  let yI : (Fin t → Bool) → V → ℝ := fun I i =>
    if h : ordOwnerNat P w i < t then AH.b2r (I ⟨ordOwnerNat P w i, h⟩) else 0
  have hZe_hcE : ∀ I : Fin t → Bool,
      Ze P w u * SCClock.hcE H (SCArms.extAct d X u) univ
          (fun J => (SCSparse.Fw H X d u Y' D (J ∩ D) (SCSparse.cl (yI I))).re) =
        ∑ J ∈ indepSets H (P.S \ vs), lamc d ^ J.card *
          (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
          (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) := by
    intro I
    have hc := congrArg Complex.re (hExtS.2.2 (SCSparse.cl (yI I)))
    have hL_cast : (∑ J ∈ indepSets H (P.S \ vs),
          ((lamc d ^ J.card : ℝ) : ℂ) *
            (∏ i ∈ Y', SCSparse.ellC d (SCSparse.cl (yI I) i) (decide (i ∈ J))) *
            (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J)))).re =
        ∑ J ∈ indepSets H (P.S \ vs), lamc d ^ J.card *
          (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
          (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) := by
      have hcast : (∑ J ∈ indepSets H (P.S \ vs),
            ((lamc d ^ J.card : ℝ) : ℂ) *
              (∏ i ∈ Y', SCSparse.ellC d (SCSparse.cl (yI I) i) (decide (i ∈ J))) *
              (∏ v ∈ X \ Y', SCSparse.ellC d (u v : ℂ) (decide (v ∈ J)))) =
          ((∑ J ∈ indepSets H (P.S \ vs), lamc d ^ J.card *
            (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
            (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun J _ => ?_
        simp [SCSparse.ellC, SCSparse.cl]
      rw [hcast, Complex.ofReal_re]
    have hR_re : ((Ze P w u : ℂ) * hcEC H (SCArms.extAct d X u) univ
          (fun J => SCSparse.Fw H X d u Y' D (J ∩ D) (SCSparse.cl (yI I)))).re =
        Ze P w u * SCClock.hcE H (SCArms.extAct d X u) univ
          (fun J => (SCSparse.Fw H X d u Y' D (J ∩ D) (SCSparse.cl (yI I))).re) := by
      unfold hcEC SCClock.hcE
      rw [Complex.re_ofReal_mul, Complex.div_ofReal_re, Complex.re_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Complex.re_ofReal_mul]
    rw [← hR_re, ← hc, hL_cast]
  -- Expand `(qd d)⁻¹ ^ t / cstar * Ze * chainN`.
  have hLHS_eq : (qd d)⁻¹ ^ t / AH.cstar d * Ze P w u * chainN H X d P w u Y' D =
      ∑ I : Fin t → Bool,
        ((∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
          (∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1)) *
        ∑ J ∈ indepSets H (P.S \ vs), lamc d ^ J.card *
          (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
          (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) := by
    have hN_swap : chainN H X d P w u Y' D =
        ∑ I : Fin t → Bool, AH.statLaw d t I *
          SCClock.hcE H (SCArms.extAct d X u) univ
            (fun J => (SCSparse.Fw H X d u Y' D (J ∩ D) (SCSparse.cl (yI I))).re) := by
      unfold chainN SCClock.hcE chainJ
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      ring
    rw [hN_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← hZe_hcE I, hPath t ht I]
    ring
  -- Bound each `(I, J)` summand using `q_mul_ell_b2r`, `qd ≤ 1`, and `1 + u_v X_v ≤ 2`.
  let Bad : Finset (Fin t) := univ.filter (fun k : Fin t =>
    (∃ k' : Fin t, (k.1 + 1 < k'.1 ∨ k'.1 + 1 < k.1) ∧
      P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w k')) ∨
    (∃ v ∈ X \ Y', P.GS.Adj (AH.pivAt P w k) v))
  let Valid : (Fin t → Bool) → Finset V → Prop := fun I J =>
    (∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true)) ∧
    (∀ i ∈ Y', ¬ (I (ordOwnerFin P w ht i) = true ∧ i ∈ J))
  classical
  have hterm_le : ∀ (I : Fin t → Bool) (J : Finset V), J ∈ indepSets H (P.S \ vs) →
      ((∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
        (∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1)) *
        (lamc d ^ J.card *
          (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
          (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J))))) ≤
      (2 : ℝ) ^ (X \ Y').card *
        (if Valid I J then (∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card else 0) := by
    intro I J _hJ
    -- Nonnegativity and upper bound of `∏_{X \ Y'} (1 + u_v X_v)`.
    have hu_fac : ∀ v ∈ X \ Y', 0 ≤ 1 + u v * SCSparse.xSpin d (decide (v ∈ J)) ∧
        1 + u v * SCSparse.xSpin d (decide (v ∈ J)) ≤ 2 := by
      intro v hv
      have huv : 0 ≤ u v ∧ u v ≤ 1 / 2 := by
        unfold u omitLab
        split_ifs with h1
        · exact absurd h1 (Finset.mem_sdiff.1 hv).2
        · exact ⟨hε0.le, hε0'⟩
        · exact ⟨le_rfl, by norm_num⟩
      cases decide (v ∈ J)
      · simp only [SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
        have h1 : 0 ≤ u v * (1 / ((d : ℝ) - 1)) := mul_nonneg huv.1 (by positivity)
        have h2 : 1 / ((d : ℝ) - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        exact ⟨by linarith, by nlinarith⟩
      · simp only [SCSparse.xSpin, ↓reduceIte]; constructor <;> linarith
    have hprod_u_nn : 0 ≤ ∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J))) :=
      Finset.prod_nonneg fun v hv => (hu_fac v hv).1
    have hprod_u_le : ∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J))) ≤
        (2 : ℝ) ^ (X \ Y').card := by
      calc _ ≤ ∏ _v ∈ X \ Y', (2 : ℝ) := Finset.prod_le_prod₀ (fun v hv => (hu_fac v hv).1)
            (fun v hv => (hu_fac v hv).2)
        _ = (2 : ℝ) ^ (X \ Y').card := by simp
    -- Split `d + 1 - nPathNb t k = ordDeg + pivDeficit`.
    have hsplit_k : (∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1) =
        (∏ k : Fin t, if I k then lamc d else 1) *
        (∏ k : Fin t, if I k then qd d ^ pivDeficit P w Y' k else 1) *
        (∏ k : Fin t, if I k then qd d ^ ordDeg P w Y' k else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      cases I k
      · simp
      · simp only [↓reduceIte]
        have hnb : nPathNb t k ≤ 2 := by unfold nPathNb; split_ifs <;> omega
        have hdeg : ordDeg P w Y' k ≤ d + 1 - nPathNb t k := by have := hordDeg_le k; omega
        have hadd : pivDeficit P w Y' k + ordDeg P w Y' k = d + 1 - nPathNb t k := by
          unfold pivDeficit; omega
        rw [mul_assoc, ← pow_add, hadd]
    have hord_prod : (∏ k : Fin t, if I k then qd d ^ ordDeg P w Y' k else 1) =
        ∏ i ∈ Y', if I (ordOwnerFin P w ht i) then qd d else 1 := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := ordOwnerFin P w ht)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hfilt : Y'.filter (fun i => ordOwnerFin P w ht i = k) =
          Y'.filter (fun i => ordOwnerNat P w i = k.1) := by
        ext i
        simp only [Finset.mem_filter]
        refine and_congr_right fun hi => ?_
        unfold ordOwnerFin
        rw [dif_pos (hlt i hi), Fin.ext_iff]
      rw [hfilt]
      have hconst : ∀ i ∈ Y'.filter (fun i => ordOwnerNat P w i = k.1),
          (if I (ordOwnerFin P w ht i) then qd d else 1) = if I k then qd d else 1 := by
        intro i hi
        have heq : ordOwnerFin P w ht i = k := by
          unfold ordOwnerFin; rw [dif_pos (hlt i (Finset.mem_filter.1 hi).1)]
          exact Fin.ext (Finset.mem_filter.1 hi).2
        rw [heq]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      unfold ordDeg
      cases I k <;> simp
    have hY'_prod : (∏ i ∈ Y', if I (ordOwnerFin P w ht i) then qd d else 1) *
          (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) =
        ∏ i ∈ Y', if I (ordOwnerFin P w ht i) && decide (i ∈ J) then (0 : ℝ) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hy_eq : yI I i = AH.b2r (I (ordOwnerFin P w ht i)) := by
        dsimp only [yI]; unfold ordOwnerFin
        rw [dif_pos (hlt i hi), dif_pos (hlt i hi)]
      rw [hy_eq]
      exact q_mul_ell_b2r hd (I (ordOwnerFin P w ht i)) (decide (i ∈ J))
    have hq_nn : 0 ≤ qd d := (qd_pos hd).le
    have hdef_le1 : ∏ k : Fin t, (if I k then qd d ^ pivDeficit P w Y' k else 1) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by split_ifs <;> positivity)
        (fun k _ => by split_ifs; exact pow_le_one₀ hq_nn (qd_lt_one hd).le; exact le_rfl)
    have hdef_nn : 0 ≤ ∏ k : Fin t, (if I k then qd d ^ pivDeficit P w Y' k else 1) :=
      Finset.prod_nonneg fun k _ => by split_ifs <;> positivity
    -- Combine the two indicator products into `if Valid I J then 1 else 0`.
    have hind_eq : (∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
          (∏ i ∈ Y', if I (ordOwnerFin P w ht i) && decide (i ∈ J) then (0 : ℝ) else 1) =
        if Valid I J then 1 else 0 := by
      have h1 : (∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) =
          if ∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true) then 1 else 0 := by
        by_cases hc : ∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true)
        · rw [if_pos hc]
          refine Finset.prod_eq_one fun k _ => ?_
          have hck := hc k
          cases h1' : I ⟨k.1, by omega⟩ <;> cases h2' : I ⟨k.1 + 1, by omega⟩
          · simp
          · simp
          · simp
          · exact absurd ⟨h1', h2'⟩ hck
        · rw [if_neg hc]
          push Not at hc
          obtain ⟨k, h1', h2'⟩ := hc
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h1', h2'])
      have h2 : (∏ i ∈ Y', if I (ordOwnerFin P w ht i) && decide (i ∈ J) then (0 : ℝ) else 1) =
          if ∀ i ∈ Y', ¬ (I (ordOwnerFin P w ht i) = true ∧ i ∈ J) then 1 else 0 := by
        by_cases hc : ∀ i ∈ Y', ¬ (I (ordOwnerFin P w ht i) = true ∧ i ∈ J)
        · rw [if_pos hc]
          refine Finset.prod_eq_one fun i hi => ?_
          have hci := hc i hi
          cases h1' : I (ordOwnerFin P w ht i) <;> by_cases h2' : i ∈ J
          · simp
          · simp
          · exact absurd ⟨h1', h2'⟩ hci
          · simp [h2']
        · rw [if_neg hc]
          push Not at hc
          obtain ⟨i, hi, h1', h2'⟩ := hc
          exact Finset.prod_eq_zero hi (by simp [h1', h2'])
      rw [h1, h2]
      dsimp only [Valid]
      by_cases hA : ∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true)
      · by_cases hB : ∀ i ∈ Y', ¬ (I (ordOwnerFin P w ht i) = true ∧ i ∈ J)
        · rw [if_pos hA, if_pos hB, if_pos ⟨hA, hB⟩, mul_one]
        · rw [if_pos hA, if_neg hB, mul_zero, if_neg (fun h => hB h.2)]
      · rw [if_neg hA, zero_mul, if_neg (fun h => hA h.1)]
    have hrearr : ((∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1) *
          (∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - nPathNb t k) else 1)) *
          (lamc d ^ J.card *
            (∏ i ∈ Y', (1 + yI I i * SCSparse.xSpin d (decide (i ∈ J)))) *
            (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J))))) =
        (∏ v ∈ X \ Y', (1 + u v * SCSparse.xSpin d (decide (v ∈ J)))) *
          (∏ k : Fin t, if I k then qd d ^ pivDeficit P w Y' k else 1) *
          ((if Valid I J then 1 else 0) * ((∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card)) := by
      rw [hsplit_k, hord_prod, ← hind_eq, ← hY'_prod]; ring
    rw [hrearr]
    have hwt_nn : 0 ≤ (if Valid I J then (1 : ℝ) else 0) *
        ((∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card) := by
      have hlam : 0 ≤ lamc d := (lamc_pos hd).le
      refine mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (Finset.prod_nonneg fun k _ => by split_ifs <;> linarith) (pow_nonneg hlam _))
    calc _ ≤ (2 : ℝ) ^ (X \ Y').card * 1 *
            ((if Valid I J then 1 else 0) * ((∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hprod_u_le hdef_le1 hdef_nn (by positivity)) hwt_nn
      _ = (2 : ℝ) ^ (X \ Y').card *
            (if Valid I J then (∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card else 0) := by
          split_ifs <;> ring
  -- Define the map `(I, J) ↦ K ∈ indepSets P.G P.S` by zeroing `I` on `Bad`.
  let mapIJ : (Fin t → Bool) × Finset V → Finset V := fun p =>
    ((univ.filter (fun k : Fin t => k ∉ Bad ∧ p.1 k = true)).image (AH.pivAt P w)) ∪ p.2
  have hmap_mem : ∀ p : (Fin t → Bool) × Finset V, p.2 ∈ indepSets H (P.S \ vs) → Valid p.1 p.2 →
      mapIJ p ∈ indepSets P.G P.S := by
    rintro ⟨I, J⟩ hJ hVal
    obtain ⟨hJsub, hJind⟩ := SCClock.mem_indepSets.1 hJ
    refine SCClock.mem_indepSets.2 ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with h1 | h2
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
        exact hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      · exact (Finset.mem_sdiff.1 (hJsub h2)).1
    · intro x hx y hy hadj
      have hGS : P.GS.Adj x y := by
        have hxS : x ∈ P.S := by
          rcases Finset.mem_union.1 hx with h1 | h2
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
            exact hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
          · exact (Finset.mem_sdiff.1 (hJsub h2)).1
        have hyS : y ∈ P.S := by
          rcases Finset.mem_union.1 hy with h1 | h2
          · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
            exact hvs_sub (by rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
          · exact (Finset.mem_sdiff.1 (hJsub h2)).1
        exact ⟨hadj, hxS, hyS⟩
      rcases Finset.mem_union.1 hx with hx1 | hx2 <;> rcases Finset.mem_union.1 hy with hy1 | hy2
      · obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.1 hx1
        obtain ⟨k2, hk2, rfl⟩ := Finset.mem_image.1 hy1
        obtain ⟨-, hk1B, hk1I⟩ := Finset.mem_filter.1 hk1
        obtain ⟨-, hk2B, hk2I⟩ := Finset.mem_filter.1 hk2
        have hne : k1 ≠ k2 := fun h => P.G.loopless.irrefl _ (h ▸ hadj)
        by_cases h12 : k1.1 + 1 = k2.1
        · exact hVal.1 ⟨k1.1, by omega⟩ ⟨hk1I, by convert hk2I using 2; ext; exact h12⟩
        · by_cases h21 : k2.1 + 1 = k1.1
          · exact hVal.1 ⟨k2.1, by omega⟩ ⟨hk2I, by convert hk1I using 2; ext; exact h21⟩
          · have hfar : k1.1 + 1 < k2.1 ∨ k2.1 + 1 < k1.1 := by
              have : k1.1 ≠ k2.1 := fun h => hne (Fin.ext h)
              omega
            exact hk1B (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨k2, hfar, hGS⟩⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx1
        obtain ⟨-, hkB, hkI⟩ := Finset.mem_filter.1 hk
        have hy_not_vs : y ∉ vs := (Finset.mem_sdiff.1 (hJsub hy2)).2
        have hk_vs : AH.pivAt P w k ∈ vs := by
          rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hyX : y ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy_not_vs, AH.pivAt P w k, hk_vs, hGS⟩
        by_cases hyY' : y ∈ Y'
        · have heq := (hadj_iff y hyY' (AH.pivAt P w k) hk_vs).1 hGS
          have hk_eq : k = ordOwnerFin P w ht y := hpiv_inj heq
          exact hVal.2 y hyY' ⟨hk_eq ▸ hkI, hy2⟩
        · exact hkB (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Or.inr ⟨y, Finset.mem_sdiff.2 ⟨hyX, hyY'⟩, hGS⟩⟩)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy1
        obtain ⟨-, hkB, hkI⟩ := Finset.mem_filter.1 hk
        have hx_not_vs : x ∉ vs := (Finset.mem_sdiff.1 (hJsub hx2)).2
        have hk_vs : AH.pivAt P w k ∈ vs := by
          rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have hxX : x ∈ X := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_not_vs, AH.pivAt P w k, hk_vs, hGS.symm⟩
        by_cases hxY' : x ∈ Y'
        · have heq := (hadj_iff x hxY' (AH.pivAt P w k) hk_vs).1 hGS.symm
          have hk_eq : k = ordOwnerFin P w ht x := hpiv_inj heq
          exact hVal.2 x hxY' ⟨hk_eq ▸ hkI, hx2⟩
        · exact hkB (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Or.inr ⟨x, Finset.mem_sdiff.2 ⟨hxX, hxY'⟩, hGS.symm⟩⟩)
      · exact hJind x hx2 y hy2 ⟨hGS, (Finset.mem_sdiff.1 (hJsub hx2)).2, (Finset.mem_sdiff.1 (hJsub hy2)).2⟩
  -- Weight bound on `mapIJ`.
  have hwt_map : ∀ p : (Fin t → Bool) × Finset V, p.2 ∈ indepSets H (P.S \ vs) →
      (∏ k : Fin t, if p.1 k then lamc d else 1) * lamc d ^ p.2.card ≤
        M_lam ^ Bad.card * lamc d ^ (mapIJ p).card := by
    rintro ⟨I, J⟩ hJ
    have hJsub : J ⊆ P.S \ vs := (SCClock.mem_indepSets.1 hJ).1
    have hdisj : Disjoint ((univ.filter (fun k : Fin t => k ∉ Bad ∧ I k = true)).image (AH.pivAt P w)) J := by
      refine Finset.disjoint_left.2 fun v hv1 hv2 => ?_
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv1
      have hkv : AH.pivAt P w k ∈ vs := by
        rw [hvs_eq]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      exact (Finset.mem_sdiff.1 (hJsub hv2)).2 hkv
    have hcard_map : (mapIJ (I, J)).card =
        (univ.filter (fun k : Fin t => k ∉ Bad ∧ I k = true)).card + J.card := by
      dsimp only [mapIJ]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hpiv_inj]
    have hprod_split : (∏ k : Fin t, if I k then lamc d else 1) =
        (∏ k ∈ Bad, if I k then lamc d else 1) *
        (∏ k ∈ univ \ Bad, if I k then lamc d else 1) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hgood_eq : (∏ k ∈ univ \ Bad, if I k then lamc d else 1) =
        lamc d ^ (univ.filter (fun k : Fin t => k ∉ Bad ∧ I k = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 2; ext k; simp [Finset.mem_sdiff]
    have hbad_prod : (∏ k ∈ Bad, if I k then lamc d else 1) ≤ M_lam ^ Bad.card := by
      calc _ ≤ ∏ _k ∈ Bad, M_lam := Finset.prod_le_prod₀
            (fun k _ => by split_ifs; exact (lamc_pos hd).le; exact zero_le_one)
            (fun k _ => by split_ifs; exact le_max_right _ _; exact le_max_left _ _)
        _ = M_lam ^ Bad.card := by simp
    rw [hprod_split, hgood_eq, hcard_map, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_right hbad_prod (by positivity)
  -- Fiber cardinality `≤ 2 ^ Bad.card`.
  have hfiber_card : ∀ K : Finset V,
      (((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter
        (fun p => mapIJ p = K)).card ≤ 2 ^ Bad.card := by
    intro K
    let proj : (Fin t → Bool) × Finset V → (Bad → Bool) := fun p k => p.1 k.1
    have hinj : Set.InjOn proj
        ((((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter (fun p => mapIJ p = K)) : Set _) := by
      intro p1 hp1 p2 hp2 hproj
      have hp1' := Finset.mem_filter.1 (Finset.mem_coe.1 hp1)
      have hp2' := Finset.mem_filter.1 (Finset.mem_coe.1 hp2)
      have hJ1 : p1.2 ⊆ P.S \ vs := (SCClock.mem_indepSets.1 (Finset.mem_product.1 hp1'.1).2).1
      have hJ2 : p2.2 ⊆ P.S \ vs := (SCClock.mem_indepSets.1 (Finset.mem_product.1 hp2'.1).2).1
      have hmap_eq : mapIJ p1 = mapIJ p2 := hp1'.2.trans hp2'.2.symm
      have hJeq : p1.2 = p2.2 := by
        ext v
        have h1 : v ∈ mapIJ p1 \ vs ↔ v ∈ p1.2 := by
          simp only [mapIJ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨⟨k, -, rfl⟩ | hv, hnv⟩
            · exfalso; apply hnv; rw [hvs_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            · exact hv
          · intro hv; exact ⟨Or.inr hv, (Finset.mem_sdiff.1 (hJ1 hv)).2⟩
        have h2 : v ∈ mapIJ p2 \ vs ↔ v ∈ p2.2 := by
          simp only [mapIJ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨⟨k, -, rfl⟩ | hv, hnv⟩
            · exfalso; apply hnv; rw [hvs_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            · exact hv
          · intro hv; exact ⟨Or.inr hv, (Finset.mem_sdiff.1 (hJ2 hv)).2⟩
        rw [← h1, hmap_eq, h2]
      have hIeq : p1.1 = p2.1 := by
        funext k
        by_cases hkB : k ∈ Bad
        · exact congrFun hproj ⟨k, hkB⟩
        · have h1 : AH.pivAt P w k ∈ mapIJ p1 ↔ p1.1 k = true := by
            simp only [mapIJ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨k', ⟨-, hk'I⟩, heq⟩ | hv)
              · rw [← hpiv_inj heq]; exact hk'I
              · exfalso; apply (Finset.mem_sdiff.1 (hJ1 hv)).2; rw [hvs_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            · intro hI1; exact Or.inl ⟨k, ⟨hkB, hI1⟩, rfl⟩
          have h2 : AH.pivAt P w k ∈ mapIJ p2 ↔ p2.1 k = true := by
            simp only [mapIJ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨k', ⟨-, hk'I⟩, heq⟩ | hv)
              · rw [← hpiv_inj heq]; exact hk'I
              · exfalso; apply (Finset.mem_sdiff.1 (hJ2 hv)).2; rw [hvs_eq]
                exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k))
            · intro hI2; exact Or.inl ⟨k, ⟨hkB, hI2⟩, rfl⟩
          rw [hmap_eq] at h1
          have hiff : p1.1 k = true ↔ p2.1 k = true := h1.symm.trans h2
          cases h1' : p1.1 k <;> cases h2' : p2.1 k
          · rfl
          · exact absurd (hiff.2 h2') (by simp [h1'])
          · exact absurd (hiff.1 h1') (by simp [h2'])
          · rfl
      exact Prod.ext hIeq hJeq
    calc _ ≤ (univ : Finset (Bad → Bool)).card :=
          Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
      _ = 2 ^ Bad.card := by simp [Fintype.card_pi]
  -- Assemble the full sum bound.
  have hsum_bd : (qd d)⁻¹ ^ t / AH.cstar d * Ze P w u * chainN H X d P w u Y' D ≤
      (2 : ℝ) ^ (X \ Y').card * (2 * M_lam) ^ Bad.card * Z P.G (lamc d) P.S := by
    rw [hLHS_eq]
    calc _ ≤ ∑ I : Fin t → Bool, ∑ J ∈ indepSets H (P.S \ vs),
            (2 : ℝ) ^ (X \ Y').card *
              (if Valid I J then (∏ k : Fin t, if I k then lamc d else 1) * lamc d ^ J.card else 0) := by
          refine Finset.sum_le_sum fun I _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun J hJ => hterm_le I J hJ
      _ = (2 : ℝ) ^ (X \ Y').card *
            ∑ p ∈ (univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs),
              (if Valid p.1 p.2 then (∏ k : Fin t, if p.1 k then lamc d else 1) * lamc d ^ p.2.card else 0) := by
          rw [Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ (X \ Y').card *
            ∑ p ∈ ((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter
              (fun p => Valid p.1 p.2),
              M_lam ^ Bad.card * lamc d ^ (mapIJ p).card := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum fun p hp =>
            hwt_map p (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
      _ ≤ (2 : ℝ) ^ (X \ Y').card *
            ∑ K ∈ indepSets P.G P.S,
              ∑ p ∈ (((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter
                (fun p => Valid p.1 p.2)).filter (fun p => mapIJ p = K),
                M_lam ^ Bad.card * lamc d ^ K.card := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_fiberwise_of_maps_to (g := mapIJ) (t := indepSets P.G P.S)
            (fun p hp => hmap_mem p (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
              (Finset.mem_filter.1 hp).2)]
          refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun p hp => ?_
          rw [(Finset.mem_filter.1 hp).2]
      _ ≤ (2 : ℝ) ^ (X \ Y').card *
            ∑ K ∈ indepSets P.G P.S,
              ((2 : ℝ) ^ Bad.card * (M_lam ^ Bad.card * lamc d ^ K.card)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun K _ => ?_) (by positivity)
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : (((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter
              (fun p => Valid p.1 p.2)).filter (fun p => mapIJ p = K) ⊆
              ((univ : Finset (Fin t → Bool)) ×ˢ indepSets H (P.S \ vs)).filter
                (fun p => mapIJ p = K) := by
            intro p hp
            exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1,
              (Finset.mem_filter.1 hp).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (hfiber_card K)
      _ = (2 : ℝ) ^ (X \ Y').card * (2 * M_lam) ^ Bad.card * Z P.G (lamc d) P.S := by
          unfold Z
          rw [mul_pow, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  -- Bound `2^|X \ Y'| * (2 M_lam)^|Bad| ≤ exp(C_aux * bStar)`.
  have hpow_le : (2 : ℝ) ^ (X \ Y').card * (2 * M_lam) ^ Bad.card ≤
      Real.exp (C_aux * bStar P w Y') := by
    have h1 : ((X \ Y').card : ℝ) ≤ bStar P w Y' := by
      unfold bStar; have : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _; linarith
    have h2 : (Bad.card : ℝ) ≤ ((d : ℝ) + 1) * bStar P w Y' := by
      have hnat : Bad.card ≤ 2 * SCInterp.nExc P w + (d + 1) * (X \ Y').card := hbad_le
      have hcast : (Bad.card : ℝ) ≤ 2 * (SCInterp.nExc P w : ℝ) + ((d : ℝ) + 1) * ((X \ Y').card : ℝ) := by
        exact_mod_cast hnat
      unfold bStar
      have hexc : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hlog2 : (2 : ℝ) ^ (X \ Y').card = Real.exp (((X \ Y').card : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hlogM : (2 * M_lam) ^ Bad.card = Real.exp ((Bad.card : ℝ) * Real.log (2 * M_lam)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2 * M_lam), mul_comm]
    rw [hlog2, hlogM, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlM : 0 ≤ Real.log (2 * M_lam) := Real.log_nonneg hM2
    dsimp only [C_aux]
    nlinarith
  have hfinal : (qd d)⁻¹ ^ t * Ze P w u * chainN H X d P w u Y' D ≤
      Real.exp (C_aux * bStar P w Y') * (AH.cstar d * Z P.G (lamc d) P.S) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bd hcsPos.le
    have hL : AH.cstar d * ((qd d)⁻¹ ^ t / AH.cstar d * Ze P w u * chainN H X d P w u Y' D) =
        (qd d)⁻¹ ^ t * Ze P w u * chainN H X d P w u Y' D := by
      field_simp [hcsPos.ne']
    rw [hL] at h1
    calc (qd d)⁻¹ ^ t * Ze P w u * chainN H X d P w u Y' D
        ≤ AH.cstar d * ((2 : ℝ) ^ (X \ Y').card * (2 * M_lam) ^ Bad.card * Z P.G (lamc d) P.S) := h1
      _ = ((2 : ℝ) ^ (X \ Y').card * (2 * M_lam) ^ Bad.card) * (AH.cstar d * Z P.G (lamc d) P.S) := by ring
      _ ≤ Real.exp (C_aux * bStar P w Y') * (AH.cstar d * Z P.G (lamc d) P.S) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_pos hcsPos hZpos).le
  exact hfinal

end N
end SCV6
end CritFPTAS
