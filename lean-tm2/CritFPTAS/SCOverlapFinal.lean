import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCBatchesStmtsHb
import CritFPTAS.SCOverlapN_d1
import CritFPTAS.SCOverlapN_d2
import CritFPTAS.SCOverlapN_cut_rp
import CritFPTAS.SCOverlapN_cut_d3
import CritFPTAS.SCOverlapN_cut_exc
import CritFPTAS.SCOverlapN_cut_bias
import CritFPTAS.SCOverlapN_cut_count
import CritFPTAS.SCOverlapN_coef_prov
import CritFPTAS.SCOverlapN_coef_d5
import CritFPTAS.SCOverlapN_coef_d4
import CritFPTAS.SCOverlapN_coef_prefix
import CritFPTAS.SCOverlapN_coef_j11
import CritFPTAS.SCOverlapN_coef_occ

/-!
# SC-OVERLAP (obligation `scoverlap`): assembly of the node proofs

Restates verbatim every frozen node of `SCOverlapNodes.lean` and the target `p13`, proving each
leaf node from `N.<node>_proof` (`SCOverlapN_<node>.lean`), `N.cut`/`N.coef` through the proved
assemblies `cutSide_of`/`coef_of`, and `p13` through `p13_of`. `N.d7` is proved here by `d7_of`
(section `d7proof`, overlap.md:117–123), since `SCOverlapN_d7.lean` is still open. Never imports a
skeleton/`Nodes` file.
-/

namespace CritFPTAS.SCOverlap

/-! ## Core nodes: `d1`, `d2` -/

/-- **[D1]** `overlap.md:9–15`: "`sup_γΣ_{l≤C_*r}G_l(x,z(γ))≤Cd^{−c₂r}`,
`Σ_γd^{−|γ|}Σ_{l≤C_*r}G_l(x,z(γ))≤CV(x)`." Inputs: (P4). -/
theorem N.d1 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) : D1Stmt d :=
  N.d1_proof hd hP4

/-- **[D2]** `overlap.md:25–40`: "for some `ε,ξ>0` and each fixed `L<∞`,
`log E_μexp(Ld^{εs}Σ_jw_jB(F_j))≤C_Ld^{−ξs}Σ_jw_j`." Inputs: CUT-MARKOV; root (F10), (H13). -/
theorem N.d2 {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) : D2Stmt d :=
  N.d2_proof hd hCM

/-! ## `[CUT]` sub-nodes (`cut_rp`, `cut_d3`, `cut_exc`, `cut_bias`, `cut_count`) → `N.cut` -/

/-- **[CUT-RP]** `overlap.md:52–59`, `heat.md` (H12)/(H13): RP sensitivity decomposition of
`flipDiff` on a tested cut and rough bound `cutRpW ≤ C d^{-(1-ζ)|lf|}`. Inputs: CUT-MARKOV;
root (H12), (H13). -/
theorem N.cut_rp {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) : CutRpStmt d :=
  N.cut_rp_proof hd hCM

/-- **[CUT-D3]** `overlap.md:66–67`, `C3-overlap.md` Lemma F + Lemma C: tested bound
`cutRpW ≤ C d^{-|lf|} 𝓑_ε(cutTstList)`. Inputs: CUT-MARKOV; root (H13), `tree_rec`. -/
theorem N.cut_d3 {d : ℕ} (hd : 2 ≤ d) (hCM : SCCutsPre.CutMarkovStmt d) : CutD3Stmt d :=
  N.cut_d3_proof hd hCM

/-- **[CUT-EXC]** `overlap.md:60–64`, `C3-overlap.md` §5.3: excluded-leaf bare mass bound via (P4)
and (P6). Inputs: (P4), (P6). -/
theorem N.cut_exc {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d) :
    CutExcStmt d :=
  N.cut_exc_proof hd hP4 hP6

/-- **[CUT-BIAS]** `overlap.md:63–66`, `C3-overlap.md` §5.2: admissibility (`TstOK`) and scale
bound of `cutTstList` off `cutExc`. Inputs: (P4), (P6), (P7). -/
theorem N.cut_bias {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) : CutBiasStmt d :=
  N.cut_bias_proof hd hP4 hP6 hP7

/-- **[CUT-COUNT]** `overlap.md:66,121–123`: per-scale test count, cut-side reversal count, and
per-label leaf mass `≤ C d^{-r/2}`. Inputs: none (combinatorial on `TRow`). -/
theorem N.cut_count {d : ℕ} (hd : 2 ≤ d) : CutCountStmt d :=
  N.cut_count_proof hd

/-- **[CUT]** `overlap.md:52–67`: assembled from its 5 frozen sub-nodes via `cutSide_of`. -/
theorem N.cut {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) (hCM : SCCutsPre.CutMarkovStmt d) : CutSideStmt d :=
  cutSide_of hd (N.cut_rp hd hCM) (N.cut_d3 hd hCM) (N.cut_exc hd hP4 hP6)
    (N.cut_bias hd hP4 hP6 hP7) (N.cut_count hd)

/-! ## `[COEF]` sub-nodes (`coef_prov`, `coef_d5`, `coef_d4`, `coef_prefix`, `coef_j11`,
`coef_occ`) → `N.coef` -/

/-- **[COEF-PROV]** `overlap.md:79–87`: weak-return (H1) provider from root `SCHeat.heat_H2R`,
`weak_pt`, `h1_root_c`, `h1_nbr`. Inputs: none (root `SCHeat`). -/
theorem N.coef_prov {d : ℕ} (hd : 2 ≤ d) : CoefProvStmt d :=
  N.coef_prov_proof hd

/-- **[COEF-D5]** `overlap.md:88–97`, `C3-overlap.md` Lemma C/D/Cor T/(D5): shell bounds and
block defect-sum rate on live batch trees, descendant subtrees, and final balls. Inputs: (P4),
(P6), (P7). -/
theorem N.coef_d5 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) : CoefD5Stmt d :=
  N.coef_d5_proof hd hP4 hP6 hP7

/-- **[COEF-D4]** `overlap.md` §3.2, `C3-overlap.md` §4 (D4): provider with `D4TreeFor` from
`CoefProvStmt` and `CoefD5Stmt`. Inputs: [COEF-PROV], [COEF-D5]. -/
theorem N.coef_d4 {d : ℕ} (hd : 2 ≤ d) (hProv : CoefProvStmt d) (hD5 : CoefD5Stmt d) :
    D4ProvStmt d :=
  N.coef_d4_proof hd hProv hD5

/-- **[COEF-PREFIX]** `overlap.md:107–109`, `C3-overlap.md` §4 (D6): prefix multiplier bounds
(`multB`, `partP`, `Jm`) via (J7)–(J8) and (P4)/(P6)/(P7). Inputs: (P4), (P6), (P7), (J7), (J8). -/
theorem N.coef_prefix {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) (hJ7 : SCBatches.J7Stmt d) (hJ8 : SCBatches.J8Stmt d) :
    CoefPrefixStmt d :=
  N.coef_prefix_proof hd hP4 hP6 hP7 hJ7 hJ8

/-- **[COEF-J11]** `overlap.md:111–113`: `(D6)` bounds for `fieldBat` and `fieldFin` from
`D4TreeFor`, `CoefPrefixStmt`, and `(J11)`. Inputs: (J11), [COEF-PREFIX]. -/
theorem N.coef_j11 {d : ℕ} (hd : 2 ≤ d) (hJ11 : SCBatches.J11Stmt d) (hPre : CoefPrefixStmt d) :
    CoefJ11Stmt d :=
  N.coef_j11_proof hd hJ11 hPre

/-- **[COEF-OCC]** `overlap.md:119–123`: packaging `CoefFieldCertFor` into `CoefCertHalfFor` with
insertion and reversal counts. Inputs: none (combinatorial on `rowCoef`). -/
theorem N.coef_occ {d : ℕ} (hd : 2 ≤ d) : CoefOccStmt d :=
  N.coef_occ_proof hd

/-- **[COEF]** `overlap.md:72–113,121–123`: assembled from its 6 frozen sub-nodes via `coef_of`.
(`hJ5`, `hHB` retained in the signature for compatibility with `p13`.) -/
theorem N.coef {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) (_hJ5 : SCBatches.J5Stmt d) (hJ7 : SCBatches.J7Stmt d)
    (hJ8 : SCBatches.J8Stmt d) (hJ11 : SCBatches.J11Stmt d) (_hHB : SCBatches.HbBridgePosStmt d) :
    CoefStmt d :=
  coef_of hd (N.coef_d4 hd (N.coef_prov hd) (N.coef_d5 hd hP4 hP6 hP7))
    (N.coef_j11 hd hJ11 (N.coef_prefix hd hP4 hP6 hP7 hJ7 hJ8)) (N.coef_occ hd)

/-! ## Summation node: `d7` -/

section d7proof

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Finset

/-- Polynomial-weighted geometric tail bound over `r ≥ θ` (overlap.md:121). -/
lemma d7_poly_tail {d : ℝ} (hd : 1 < d) (p : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset ℕ) (θ : ℝ), (∀ r ∈ S, θ ≤ (r : ℝ)) →
      ∑ r ∈ S, (1 + (r : ℝ)) ^ p * d ^ (-(η * (r : ℝ))) ≤ M * d ^ (-(η / 2 * θ)) := by
  obtain ⟨Mp, hMp, hp⟩ := poly_le_rpow hd p (η := η / 4) (by positivity)
  have hd0 : 0 < d := by linarith
  set q : ℝ := d ^ (-(η / 4)) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hd0 _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd (by linarith)
  have hq2 : 0 < 1 - q := by linarith
  refine ⟨Mp * (1 - q)⁻¹, by positivity, fun S θ hθ => ?_⟩
  have hterm : ∀ r ∈ S, (1 + (r : ℝ)) ^ p * d ^ (-(η * (r : ℝ))) ≤
      Mp * d ^ (-(η / 2 * θ)) * q ^ r := by
    intro r hr
    have h1 := hp r
    have e1 : d ^ (η / 4 * (r : ℝ)) * d ^ (-(η * (r : ℝ))) =
        d ^ (-(η / 2 * (r : ℝ))) * q ^ r := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0,
        ← Real.rpow_add hd0]
      congr 1; ring
    have h2 : d ^ (-(η / 2 * (r : ℝ))) ≤ d ^ (-(η / 2 * θ)) :=
      Real.rpow_le_rpow_of_exponent_le hd.le
        (neg_le_neg (mul_le_mul_of_nonneg_left (hθ r hr) (by positivity)))
    calc (1 + (r : ℝ)) ^ p * d ^ (-(η * (r : ℝ)))
        ≤ (Mp * d ^ (η / 4 * (r : ℝ))) * d ^ (-(η * (r : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hd0 _).le
      _ = Mp * (d ^ (-(η / 2 * (r : ℝ))) * q ^ r) := by rw [mul_assoc, e1]
      _ ≤ Mp * (d ^ (-(η / 2 * θ)) * q ^ r) := by
          gcongr
      _ = Mp * d ^ (-(η / 2 * θ)) * q ^ r := by ring
  calc ∑ r ∈ S, (1 + (r : ℝ)) ^ p * d ^ (-(η * (r : ℝ)))
      ≤ ∑ r ∈ S, Mp * d ^ (-(η / 2 * θ)) * q ^ r := Finset.sum_le_sum hterm
    _ = Mp * d ^ (-(η / 2 * θ)) * ∑ r ∈ S, q ^ r := by rw [Finset.mul_sum]
    _ ≤ Mp * d ^ (-(η / 2 * θ)) * (1 - q)⁻¹ := by
        gcongr
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum S (fun i _ => pow_nonneg hq0 i)
    _ = Mp * (1 - q)⁻¹ * d ^ (-(η / 2 * θ)) := by ring

/-- Admissibility of tests is monotone in its constants. -/
lemma d7_tstOK_mono {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] {lam : V → ℝ} {c3 C3 Cb c3' C3' Cb' : ℝ}
    {Kt Kt' : ℕ} {t : Tst V d} (h : TstOK G d lam c3 C3 Cb Kt t) (hc : c3' ≤ c3)
    (hC : C3 ≤ C3') (hB : Cb ≤ Cb') (hB0 : 0 ≤ Cb) (hK : Kt ≤ Kt') :
    TstOK G d lam c3' C3' Cb' Kt' t := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (0 : ℝ) ≤ t.sc := Nat.cast_nonneg _
  refine ⟨h.sc_pos, h.cut, ?_, ?_, ?_, h.crit, ?_⟩
  · intro v hv a ha b hb
    exact (h.bal v hv a ha b hb).trans (Nat.mul_le_mul_right _ hK)
  · intro k hk; exact le_trans (mul_le_mul_of_nonneg_right hc hs) (h.dep_lo k hk)
  · intro k hk; exact le_trans (h.dep_hi k hk) (mul_le_mul_of_nonneg_right hC hs)
  · refine h.bias.trans (mul_le_mul hB (Real.rpow_le_rpow_of_exponent_le hd1 ?_)
      (Real.rpow_nonneg (by linarith) _) (hB0.trans hB))
    exact neg_le_neg (mul_le_mul_of_nonneg_right hc hs)

lemma d7_tfail_cases {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (μ : (V → Bool) → ℝ)
    (t : Tst V d) (σ : V → Bool) : tfail μ t σ = 0 ∨ tfail μ t σ = 1 := by
  unfold tfail; split_ifs <;> simp

lemma d7_tfail_nonneg {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (μ : (V → Bool) → ℝ)
    (t : Tst V d) (σ : V → Bool) : 0 ≤ tfail μ t σ := by
  rcases d7_tfail_cases μ t σ with h | h <;> rw [h]
  norm_num

lemma d7_list_nonneg {α : Type*} (L : List α) {f : α → ℝ} (h : ∀ t ∈ L, 0 ≤ f t) :
    0 ≤ (L.map f).sum := by
  rw [← Fin.sum_univ_fun_getElem]
  exact Finset.sum_nonneg fun i _ => h _ (List.getElem_mem _)

/-- Grouping a list sum by scale. -/
lemma d7_list_scale {V : Type} {d : ℕ} (L : List (Tst V d)) (S : Finset ℕ)
    (hS : ∀ t ∈ L, t.sc ∈ S) (g : ℕ → ℝ) :
    (L.map (fun t => g t.sc)).sum =
      ∑ s ∈ S, ((L.filter (fun t => t.sc = s)).length : ℝ) * g s := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun t ht => hS t (List.mem_cons_of_mem _ ht))
    have ha : a.sc ∈ S := hS a List.mem_cons_self
    have e : ∀ s, ((((a :: L).filter (fun t => t.sc = s)).length : ℕ) : ℝ) =
        ((L.filter (fun t => t.sc = s)).length : ℝ) + if a.sc = s then 1 else 0 := by
      intro s
      by_cases h : a.sc = s <;> simp [h]
    have e2 : ∑ s ∈ S, ((((a :: L).filter (fun t => t.sc = s)).length : ℕ) : ℝ) * g s =
        ∑ s ∈ S, (((L.filter (fun t => t.sc = s)).length : ℝ) + if a.sc = s then 1 else 0) * g s :=
      Finset.sum_congr rfl (fun s _ => by rw [e s])
    simp only [List.map_cons, List.sum_cons, ih']
    rw [e2]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq S a.sc g]
    simp [ha, add_comm]

/-- Count of list entries through an indicator. -/
lemma d7_fin_count {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (c : ℝ) :
    ∑ k : Fin L.length, (if p L[k.1] then c else 0) =
      ((L.filter (fun t => decide (p t))).length : ℝ) * c := by
  rw [Fin.sum_univ_fun_getElem L (fun t => if p t then c else 0)]
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a <;> (simp [h, ih]; try ring)

/-- Indicator count with a conjunction: zero unless some entry satisfies both. -/
lemma d7_fin_count_and {α : Type*} (L : List α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] {c : ℝ} (hc : 0 ≤ c) :
    ∑ k : Fin L.length, (if p L[k.1] ∧ q L[k.1] then c else 0) ≤
      if (∃ t ∈ L, p t ∧ q t) then ((L.filter (fun t => decide (p t))).length : ℝ) * c
      else 0 := by
  split_ifs with h
  · rw [← d7_fin_count]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | exact hc | exact absurd h1.1 h2
  · refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
    rw [if_neg]
    exact fun hk => h ⟨_, List.getElem_mem _, hk⟩

/-- Cauchy–Schwarz for the test-bias sum of a list (overlap.md:121). -/
lemma d7_sq_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d) (ε : ℝ)
    (μ : (V → Bool) → ℝ) (A : List (Tst V d)) (σ : V → Bool) :
    ((A.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum) ^ 2 ≤
      (A.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum *
        (A.map (fun t => (d : ℝ) ^ (3 * ε * (t.sc : ℝ)) * tfail μ t σ)).sum := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [← Fin.sum_univ_fun_getElem A, ← Fin.sum_univ_fun_getElem A, ← Fin.sum_univ_fun_getElem A]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => Real.rpow_nonneg hd0.le _)
    (fun i _ => mul_nonneg (Real.rpow_nonneg hd0.le _) (d7_tfail_nonneg _ _ _)) (fun i _ => ?_)
  have e : (d : ℝ) ^ (-(ε * (A[i.1].sc : ℝ))) * (d : ℝ) ^ (3 * ε * (A[i.1].sc : ℝ)) =
      ((d : ℝ) ^ (ε * (A[i.1].sc : ℝ))) ^ 2 := by
    rw [← Real.rpow_add hd0, sq, ← Real.rpow_add hd0]; congr 1; ring
  rcases d7_tfail_cases μ A[i.1] σ with h | h <;> rw [h]
  · simp
  · rw [mul_one, mul_one, e]

lemma d7_bfac_mul {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 1 ≤ d) {ε η : ℝ}
    (hε : 0 < ε) (hη : 3 * ε ≤ η) (μ : (V → Bool) → ℝ) (A B : List (Tst V d)) (σ : V → Bool)
    {KA KB : ℝ} (hKA : (A.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ KA)
    (hKB : (B.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ KB) :
    bfac ε μ A σ * bfac ε μ B σ ≤
      1 + (1 + KA) * (A.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum +
        (1 + KB) * (B.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have key : ∀ L : List (Tst V d), ∀ K : ℝ,
      (L.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ K →
      0 ≤ (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum ∧
      (L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum ≤
        (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum ∧
      ((L.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum) ^ 2 ≤
        K * (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum ∧
      0 ≤ K := by
    intro L K hK
    have hM0 : 0 ≤ (L.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum :=
      d7_list_nonneg L fun t _ => Real.rpow_nonneg hd0.le _
    have h3 : (L.map (fun t => (d : ℝ) ^ (3 * ε * (t.sc : ℝ)) * tfail μ t σ)).sum ≤
        (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum :=
      List.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd1
          (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))) (d7_tfail_nonneg _ _ _)
    have hη0 : 0 ≤ (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum :=
      d7_list_nonneg L fun t _ => mul_nonneg (Real.rpow_nonneg hd0.le _) (d7_tfail_nonneg _ _ _)
    refine ⟨d7_list_nonneg L fun t _ => mul_nonneg (Real.rpow_nonneg hd0.le _)
      (d7_tfail_nonneg _ _ _), List.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hd1
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
        (d7_tfail_nonneg _ _ _), ?_, hM0.trans hK⟩
    calc _ ≤ _ := d7_sq_le hd ε μ L σ
      _ ≤ (L.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum *
          (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum :=
          mul_le_mul_of_nonneg_left h3 hM0
      _ ≤ K * (L.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum :=
          mul_le_mul_of_nonneg_right hK hη0
  obtain ⟨ha0, ha1, ha2, hKA0⟩ := key A KA hKA
  obtain ⟨hb0, hb1, hb2, hKB0⟩ := key B KB hKB
  unfold bfac
  set a := (A.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum
  set b := (B.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum
  set a' := (A.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum
  set b' := (B.map (fun t => (d : ℝ) ^ (η * (t.sc : ℝ)) * tfail μ t σ)).sum
  have h0a' : 0 ≤ a' := ha0.trans ha1
  have h0b' : 0 ≤ b' := hb0.trans hb1
  nlinarith [sq_nonneg (a - b), mul_nonneg hKA0 h0a', mul_nonneg hKB0 h0b']

/-- Exchange of the occurrence sum and the leaf sum (overlap.md:117). -/
lemma d7_swap {ι Ω L Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq Z]
    (rw : Ω → ι) (z : Ω → Z) (Q : ι → Finset L) (lab : ι → L → Z) (F : Ω → L → ℝ) :
    ∑ o, ∑ lf ∈ (Q (rw o)).filter (fun lf => lab (rw o) lf = z o), F o lf =
      ∑ i, ∑ lf ∈ Q i, ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), F o lf := by
  symm
  calc ∑ i, ∑ lf ∈ Q i, ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), F o lf
      = ∑ i, ∑ o, ∑ lf ∈ Q i, (if rw o = i ∧ z o = lab i lf then F o lf else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
    _ = ∑ o, ∑ i, ∑ lf ∈ Q i, (if rw o = i ∧ z o = lab i lf then F o lf else 0) :=
        Finset.sum_comm
    _ = ∑ o, ∑ lf ∈ Q (rw o), (if lab (rw o) lf = z o then F o lf else 0) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_eq_single (rw o)]
        · refine Finset.sum_congr rfl fun lf _ => ?_
          by_cases h : lab (rw o) lf = z o
          · simp [h]
          · simp [h, Ne.symm h]
        · intro i _ hi
          exact Finset.sum_eq_zero fun lf _ => by simp [Ne.symm hi]
        · simp
    _ = _ := by simp only [Finset.sum_filter]


/-- Insertion count summed into the simple-path mass of (D1) (overlap.md:119). -/
lemma d7_ins {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (O : Finset V) {Ω : Type*} [Fintype Ω] (rd : Ω → List V) (ν : Ω → ℝ)
    (hν : ∀ o, 0 ≤ ν o) (sel : Ω → Prop) [DecidablePred sel] (x0 z0 : V) (M : ℕ) (Cc : ℝ)
    (hCc : 0 ≤ Cc)
    (hmem : ∀ o, sel o → rd o ∈ Walks.pfrom G x0 ∧ (∀ y ∈ (rd o).tail, y ∉ O) ∧
      (rd o).length ≤ M)
    (hins : ∀ γ : List V, ∑ o ∈ univ.filter (fun o => sel o ∧ rd o = γ), ν o ≤
      Cc * ((d : ℝ)⁻¹) ^ (γ.length - 1)) :
    ∑ o ∈ univ.filter (fun o => sel o ∧ (rd o).getLastD x0 = z0), ν o ≤
      Cc * ∑ l ∈ range (M + 1), spW G d O x0 z0 l := by
  set Γ := (Walks.pfrom G x0).filter
    (fun γ => γ.length ≤ M ∧ γ.getLastD x0 = z0 ∧ ∀ y ∈ γ.tail, y ∉ O) with hΓ
  have hmaps : ∀ o ∈ univ.filter (fun o => sel o ∧ (rd o).getLastD x0 = z0), rd o ∈ Γ := by
    intro o ho
    obtain ⟨hs, hz⟩ := (mem_filter.1 ho).2
    obtain ⟨h1, h2, h3⟩ := hmem o hs
    exact mem_filter.2 ⟨h1, h3, hz, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  calc ∑ γ ∈ Γ, ∑ o ∈ (univ.filter (fun o => sel o ∧ (rd o).getLastD x0 = z0)).filter
          (fun o => rd o = γ), ν o
      ≤ ∑ γ ∈ Γ, ∑ o ∈ univ.filter (fun o => sel o ∧ rd o = γ), ν o := by
        refine Finset.sum_le_sum fun γ _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun o _ _ => hν o)
        intro o ho
        simp only [mem_filter, mem_univ, true_and] at ho ⊢
        exact ⟨ho.1.1, ho.2⟩
    _ ≤ ∑ γ ∈ Γ, Cc * ((d : ℝ)⁻¹) ^ (γ.length - 1) := Finset.sum_le_sum fun γ _ => hins γ
    _ = Cc * ∑ γ ∈ Γ, ((d : ℝ)⁻¹) ^ (γ.length - 1) := by rw [Finset.mul_sum]
    _ ≤ Cc * ∑ l ∈ range (M + 1), spW G d O x0 z0 l := by
        refine mul_le_mul_of_nonneg_left ?_ hCc
        have hmaps2 : ∀ γ ∈ Γ, γ.length - 1 ∈ range (M + 1) := by
          intro γ hγ
          have := (mem_filter.1 hγ).2.1
          exact mem_range.2 (by omega)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
        refine Finset.sum_le_sum fun l _ => ?_
        unfold spW
        calc ∑ γ ∈ Γ.filter (fun γ => γ.length - 1 = l), ((d : ℝ)⁻¹) ^ (γ.length - 1)
            = ∑ γ ∈ Γ.filter (fun γ => γ.length - 1 = l), ((d : ℝ)⁻¹) ^ l :=
              Finset.sum_congr rfl fun γ hγ => by rw [(mem_filter.1 hγ).2]
          _ ≤ _ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hd0 _)
              intro γ hγ
              rw [mem_filter] at hγ
              obtain ⟨hγ1, hγl⟩ := hγ
              rw [mem_filter] at hγ1
              obtain ⟨hp, -, hz, ht⟩ := hγ1
              have hne : γ ≠ [] := Walks.ne_nil_of_head (Walks.mem_pfrom.1 hp).1
              have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
              exact mem_filter.2 ⟨hp, by omega, hz, ht⟩


lemma d7_fin_sum_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    ∑ k : Fin L.length, c * f L[k.1] = c * (L.map f).sum := by
  rw [← Finset.mul_sum, Fin.sum_univ_fun_getElem]

/-- Reindexing a finite family by `Fin N`. -/
lemma d7_reindex {α : Type*} {τ : Type*} [Fintype τ] (g : τ → α) :
    ∃ (N : ℕ) (g' : Fin N → α), (∀ t, ∃ u, g' t = g u) ∧ ∀ F : α → ℝ, ∑ t, F (g' t) = ∑ u, F (g u) :=
  ⟨Fintype.card τ, g ∘ (Fintype.equivFin τ).symm, fun t => ⟨_, rfl⟩,
    fun F => Equiv.sum_comp (Fintype.equivFin τ).symm (fun u => F (g u))⟩

/-- Splitting a filtered leaf sum along `S ⊆ P`. -/
lemma d7_split {L : Type*} [DecidableEq L] {P S : Finset L} (hS : S ⊆ P) (p : L → Prop)
    [DecidablePred p] (f : L → ℝ) :
    ∑ lf ∈ P.filter p, f lf = ∑ lf ∈ (P \ S).filter p, f lf + ∑ lf ∈ S.filter p, f lf := by
  simp only [Finset.sum_filter]; rw [Finset.sum_sdiff hS]

/-- Grouping a sum by a natural-valued label. -/
lemma d7_group {β : Type*} (F : Finset β) (rr : β → ℕ) (f : β → ℝ) (g : ℕ → ℝ) :
    ∑ o ∈ F, g (rr o) * f o = ∑ r ∈ F.image rr, g r * ∑ o ∈ F.filter (fun o => rr o = r), f o := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun o ho => Finset.mem_image_of_mem rr ho)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun o ho => by rw [(mem_filter.1 ho).2]


/-- Per-root weight of the coefficient-side tests (overlap.md:121). -/
lemma d7_rootA {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {Ω : Type*} [Fintype Ω]
    (tlo : Ω → List (Tst V d)) (wtA ν : Ω → ℝ) (rr : Ω → ℕ) (s : ℕ) (v : V)
    {Cc Ck Cs ε0 MAr MAs : ℝ} {Cpc : ℕ} (hCc : 0 ≤ Cc) (hCk : 0 ≤ Ck) (hCs : 0 ≤ Cs)
    (hMAr : 0 ≤ MAr) (hMAs : 0 < MAs) (hε0Cs : ε0 * Cs ≤ 1 / 8)
    (hMAr' : ∀ (S : Finset ℕ) (θ : ℝ), (∀ r ∈ S, θ ≤ (r : ℝ)) →
      ∑ r ∈ S, (1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (-(3 / 8 * (r : ℝ))) ≤
        MAr * (d : ℝ) ^ (-(3 / 8 / 2 * θ)))
    (hMAs' : ∀ s : ℕ, (1 + (s : ℝ)) ^ Cpc ≤ MAs * (d : ℝ) ^ (3 / (32 * (Cs + 1)) * (s : ℝ)))
    (hwtA0 : ∀ o, 0 ≤ wtA o) (hν0 : ∀ o, 0 ≤ ν o)
    (hcount : ∀ o, ((((tlo o).filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
      Cc * (1 + (s : ℝ)) ^ Cpc)
    (hw : ∀ o, wtA o ≤ (Ck * (d : ℝ) ^ (-((rr o : ℝ) / 2))) * ν o)
    (hsc : ∀ o, ∀ t ∈ tlo o, (t.sc : ℝ) ≤ Cs * ((rr o : ℝ) + 1))
    (hrev : ∀ r : ℕ, ∑ o ∈ univ.filter (fun o => rr o = r ∧ ∃ t ∈ tlo o, t.sc = s ∧ t.hd = v),
      ν o ≤ Cc * (1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1))) :
    ∑ o, ∑ k : Fin (tlo o).length,
        (if ((tlo o)[k.1]'k.2).sc = s ∧ ((tlo o)[k.1]'k.2).hd = v then wtA o else 0) ≤
      (Cc * Ck * Cc * (d : ℝ) ^ ((1 : ℝ) / 8) * MAr * (d : ℝ) ^ ((3 : ℝ) / 16) * MAs) *
        (d : ℝ) ^ (-(3 / (32 * (Cs + 1)) * (s : ℝ))) := by
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hCs'0 : 0 < Cs + 1 := by linarith
  have h1 : ∀ o, ∑ k : Fin (tlo o).length,
      (if ((tlo o)[k.1]'k.2).sc = s ∧ ((tlo o)[k.1]'k.2).hd = v then wtA o else 0) ≤
      if (∃ t ∈ tlo o, t.sc = s ∧ t.hd = v) then Cc * (1 + (s : ℝ)) ^ Cpc * wtA o else 0 := by
    intro o
    refine (d7_fin_count_and (tlo o) (fun t => t.sc = s) (fun t => t.hd = v) (hwtA0 o)).trans ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hcount o) (hwtA0 o)
    · exact le_rfl
  set FA := univ.filter (fun o : Ω => ∃ t ∈ tlo o, t.sc = s ∧ t.hd = v) with hFA
  have h3 : ∑ o ∈ FA, wtA o ≤ Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
      (MAr * (d : ℝ) ^ (-(3 / 8 / 2 * ((s : ℝ) / (Cs + 1) - 1))))) := by
    calc ∑ o ∈ FA, wtA o ≤ ∑ o ∈ FA, (fun r : ℕ => Ck * (d : ℝ) ^ (-((r : ℝ) / 2))) (rr o) * ν o :=
          Finset.sum_le_sum fun o _ => hw o
      _ = ∑ r ∈ FA.image rr, (Ck * (d : ℝ) ^ (-((r : ℝ) / 2))) *
            ∑ o ∈ FA.filter (fun o => rr o = r), ν o :=
          d7_group FA rr ν (fun r : ℕ => Ck * (d : ℝ) ^ (-((r : ℝ) / 2)))
      _ ≤ ∑ r ∈ FA.image rr, (Ck * (d : ℝ) ^ (-((r : ℝ) / 2))) *
            (Cc * (1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hfe : FA.filter (fun o => rr o = r) =
              univ.filter (fun o => rr o = r ∧ ∃ t ∈ tlo o, t.sc = s ∧ t.hd = v) := by
            ext o; simp only [hFA, mem_filter, mem_univ, true_and, and_comm]
          rw [hfe]; exact hrev r
      _ ≤ ∑ r ∈ FA.image rr, Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
            ((1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (-(3 / 8 * (r : ℝ))))) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have hexp : (d : ℝ) ^ (-((r : ℝ) / 2)) * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1)) ≤
              (d : ℝ) ^ ((1 : ℝ) / 8) * (d : ℝ) ^ (-(3 / 8 * (r : ℝ))) := by
            rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
            apply Real.rpow_le_rpow_of_exponent_le hd1'
            have := mul_le_mul_of_nonneg_right hε0Cs (by linarith : (0 : ℝ) ≤ (r : ℝ) + 1)
            nlinarith
          calc Ck * (d : ℝ) ^ (-((r : ℝ) / 2)) *
                (Cc * (1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1))) =
                Ck * Cc * (1 + (r : ℝ)) ^ Cpc * ((d : ℝ) ^ (-((r : ℝ) / 2)) *
                  (d : ℝ) ^ (ε0 * Cs * ((r : ℝ) + 1))) := by ring
            _ ≤ Ck * Cc * (1 + (r : ℝ)) ^ Cpc * ((d : ℝ) ^ ((1 : ℝ) / 8) *
                  (d : ℝ) ^ (-(3 / 8 * (r : ℝ)))) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
                  ((1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (-(3 / 8 * (r : ℝ))))) := by ring
      _ = Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
            ∑ r ∈ FA.image rr, (1 + (r : ℝ)) ^ Cpc * (d : ℝ) ^ (-(3 / 8 * (r : ℝ)))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
            (MAr * (d : ℝ) ^ (-(3 / 8 / 2 * ((s : ℝ) / (Cs + 1) - 1))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMAr' _ _ ?_)
            (by positivity)) hCk
          intro r hr
          obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hr
          obtain ⟨t, ht, hts, -⟩ := (mem_filter.1 ho).2
          have h5 := hsc o t ht
          rw [hts] at h5
          have hr0 : (0 : ℝ) ≤ (rr o : ℝ) := Nat.cast_nonneg _
          rw [div_sub_one hCs'0.ne', div_le_iff₀ hCs'0]
          nlinarith
  have hq1 : (d : ℝ) ^ (-(3 / 8 / 2 * ((s : ℝ) / (Cs + 1) - 1))) =
      (d : ℝ) ^ ((3 : ℝ) / 16) * (d : ℝ) ^ (-(3 / (16 * (Cs + 1)) * (s : ℝ))) := by
    rw [← Real.rpow_add hd0]; congr 1; field_simp; ring
  have hq2 : (d : ℝ) ^ (3 / (32 * (Cs + 1)) * (s : ℝ)) *
      (d : ℝ) ^ (-(3 / (16 * (Cs + 1)) * (s : ℝ))) =
      (d : ℝ) ^ (-(3 / (32 * (Cs + 1)) * (s : ℝ))) := by
    rw [← Real.rpow_add hd0]; congr 1; field_simp; ring
  calc ∑ o, ∑ k : Fin (tlo o).length,
        (if ((tlo o)[k.1]'k.2).sc = s ∧ ((tlo o)[k.1]'k.2).hd = v then wtA o else 0)
      ≤ ∑ o, (if (∃ t ∈ tlo o, t.sc = s ∧ t.hd = v) then
          Cc * (1 + (s : ℝ)) ^ Cpc * wtA o else 0) := Finset.sum_le_sum fun o _ => h1 o
    _ = Cc * (1 + (s : ℝ)) ^ Cpc * ∑ o ∈ FA, wtA o := by
        rw [hFA, Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp
    _ ≤ Cc * (1 + (s : ℝ)) ^ Cpc * (Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
          (MAr * (d : ℝ) ^ (-(3 / 8 / 2 * ((s : ℝ) / (Cs + 1) - 1)))))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ Cc * (MAs * (d : ℝ) ^ (3 / (32 * (Cs + 1)) * (s : ℝ))) *
          (Ck * (Cc * (d : ℝ) ^ ((1 : ℝ) / 8) *
          (MAr * (d : ℝ) ^ (-(3 / 8 / 2 * ((s : ℝ) / (Cs + 1) - 1)))))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMAs' s) hCc) (by positivity)
    _ = (Cc * Ck * Cc * (d : ℝ) ^ ((1 : ℝ) / 8) * MAr * (d : ℝ) ^ ((3 : ℝ) / 16) * MAs) *
          ((d : ℝ) ^ (3 / (32 * (Cs + 1)) * (s : ℝ)) *
          (d : ℝ) ^ (-(3 / (16 * (Cs + 1)) * (s : ℝ)))) := by
        rw [hq1]; ring
    _ = _ := by rw [hq2]

/-- Per-root weight of the cut-side tests (overlap.md:121). -/
lemma d7_rootB {V : Type} [DecidableEq V] {d : ℕ} (hd : 2 ≤ d) {ι : Type*} [Fintype ι]
    {L : Type*} (Q : ι → Finset L) (tlb : ι → L → List (Tst V d)) (wtB : ι → L → ℝ)
    (w : L → ℝ) (rr : ι → ℕ) (len : L → ℕ) (nn : ι → ℕ) (s : ℕ) (v : V)
    {Cc C1 Ck c2 δ MBr : ℝ} {Cpk Ccut : ℕ} (hCc : 0 ≤ Cc) (hC1 : 0 ≤ C1) (hCk : 0 ≤ Ck)
    (hc2 : 0 < c2) (hδ : 0 < δ) (hMBr : 0 ≤ MBr)
    (hMBr' : ∀ (S : Finset ℕ) (θ : ℝ), (∀ r ∈ S, θ ≤ (r : ℝ)) →
      ∑ r ∈ S, (1 + (r : ℝ)) ^ Cpk * (d : ℝ) ^ (-(c2 * (r : ℝ))) ≤
        MBr * (d : ℝ) ^ (-(c2 / 2 * θ)))
    (hwtB0 : ∀ i lf, 0 ≤ wtB i lf) (hw0 : ∀ lf, 0 ≤ w lf)
    (hcount : ∀ i lf, ((tlb i lf).filter (fun t => t.sc = s)).length ≤ Cpk)
    (hwB : ∀ i, ∀ lf ∈ Q i, wtB i lf ≤ w lf * (Cc * C1 * (d : ℝ) ^ (-(c2 * (rr i : ℝ)))))
    (hsc : ∀ i, ∀ lf ∈ Q i, ∀ t ∈ tlb i lf, t.sc ≤ len lf)
    (hlen : ∀ i, ∀ lf ∈ Q i, len lf ≤ nn i + Ccut)
    (hcomp : ∀ i, δ * (nn i : ℝ) ≤ (rr i : ℝ))
    (hrev : ∀ r : ℕ, ∑ i ∈ univ.filter (fun i => rr i = r),
      ∑ lf ∈ (Q i).filter (fun lf => ∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v), w lf ≤
        Ck * (1 + (r : ℝ)) ^ Cpk) :
    ∑ i, ∑ lf ∈ Q i, ∑ k : Fin (tlb i lf).length,
        (if ((tlb i lf)[k.1]'k.2).sc = s ∧ ((tlb i lf)[k.1]'k.2).hd = v then wtB i lf else 0) ≤
      ((Cpk : ℝ) * Cc * C1 * Ck * MBr * (d : ℝ) ^ (c2 / 2 * (δ * Ccut))) *
        (d : ℝ) ^ (-(c2 * δ / 2 * (s : ℝ))) := by
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  set hh : ι → ℝ := fun i =>
    ∑ lf ∈ (Q i).filter (fun lf => ∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v), w lf with hhh
  have hh0 : ∀ i, 0 ≤ hh i := fun i => Finset.sum_nonneg fun lf _ => hw0 lf
  have h1 : ∀ i lf, ∑ k : Fin (tlb i lf).length,
      (if ((tlb i lf)[k.1]'k.2).sc = s ∧ ((tlb i lf)[k.1]'k.2).hd = v then wtB i lf else 0) ≤
      if (∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v) then (Cpk : ℝ) * wtB i lf else 0 := by
    intro i lf
    refine (d7_fin_count_and (tlb i lf) (fun t => t.sc = s) (fun t => t.hd = v)
      (hwtB0 i lf)).trans ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i lf) (hwtB0 i lf)
    · exact le_rfl
  have h2 : ∀ i, ∑ lf ∈ Q i, (if (∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v) then
      (Cpk : ℝ) * wtB i lf else 0) ≤
      (Cpk : ℝ) * (Cc * C1) * ((d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i) := by
    intro i
    rw [← Finset.sum_filter]
    calc ∑ lf ∈ (Q i).filter (fun lf => ∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v), (Cpk : ℝ) * wtB i lf
        ≤ ∑ lf ∈ (Q i).filter (fun lf => ∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v),
            (Cpk : ℝ) * (w lf * (Cc * C1 * (d : ℝ) ^ (-(c2 * (rr i : ℝ))))) :=
          Finset.sum_le_sum fun lf hlf => mul_le_mul_of_nonneg_left
            (hwB i lf (mem_filter.1 hlf).1) (Nat.cast_nonneg _)
      _ = (Cpk : ℝ) * (Cc * C1) * ((d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i) := by
          rw [hhh]; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lf _ => by ring
  set FB := univ.filter (fun i : ι => δ * ((s : ℝ) - Ccut) ≤ (rr i : ℝ)) with hFB
  have h3 : ∑ i, (d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i =
      ∑ i ∈ FB, (fun r : ℕ => (d : ℝ) ^ (-(c2 * (r : ℝ)))) (rr i) * hh i := by
    rw [hFB, Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra hcon
    apply hne
    have : hh i = 0 := by
      refine Finset.sum_eq_zero fun lf hlf => ?_
      exfalso
      obtain ⟨hlfQ, t, ht, hts, -⟩ := mem_filter.1 hlf
      apply hcon
      have e1 := hsc i lf hlfQ t ht
      have e2 := hlen i lf hlfQ
      rw [hts] at e1
      have e3 : (s : ℝ) ≤ (nn i : ℝ) + Ccut := by exact_mod_cast e1.trans e2
      have e4 := hcomp i
      nlinarith
    rw [this, mul_zero]
  have h4 : ∑ i, (d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i ≤
      Ck * (MBr * (d : ℝ) ^ (-(c2 / 2 * (δ * ((s : ℝ) - Ccut))))) := by
    rw [h3, d7_group FB rr hh (fun r : ℕ => (d : ℝ) ^ (-(c2 * (r : ℝ))))]
    calc ∑ r ∈ FB.image rr, (d : ℝ) ^ (-(c2 * (r : ℝ))) * ∑ i ∈ FB.filter (fun i => rr i = r), hh i
        ≤ ∑ r ∈ FB.image rr, (d : ℝ) ^ (-(c2 * (r : ℝ))) * (Ck * (1 + (r : ℝ)) ^ Cpk) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_
            (Real.rpow_nonneg hd0.le _)
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hh0 i)) (hrev r)
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact hi.2
      _ = Ck * ∑ r ∈ FB.image rr, (1 + (r : ℝ)) ^ Cpk * (d : ℝ) ^ (-(c2 * (r : ℝ))) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ Ck * (MBr * (d : ℝ) ^ (-(c2 / 2 * (δ * ((s : ℝ) - Ccut))))) := by
          refine mul_le_mul_of_nonneg_left (hMBr' _ _ ?_) hCk
          intro r hr
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
          exact (mem_filter.1 hi).2
  have hq : (d : ℝ) ^ (-(c2 / 2 * (δ * ((s : ℝ) - Ccut)))) =
      (d : ℝ) ^ (c2 / 2 * (δ * Ccut)) * (d : ℝ) ^ (-(c2 * δ / 2 * (s : ℝ))) := by
    rw [← Real.rpow_add hd0]; congr 1; ring
  calc ∑ i, ∑ lf ∈ Q i, ∑ k : Fin (tlb i lf).length,
        (if ((tlb i lf)[k.1]'k.2).sc = s ∧ ((tlb i lf)[k.1]'k.2).hd = v then wtB i lf else 0)
      ≤ ∑ i, ∑ lf ∈ Q i, (if (∃ t ∈ tlb i lf, t.sc = s ∧ t.hd = v) then
          (Cpk : ℝ) * wtB i lf else 0) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun lf _ => h1 i lf
    _ ≤ ∑ i, (Cpk : ℝ) * (Cc * C1) * ((d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i) :=
        Finset.sum_le_sum fun i _ => h2 i
    _ = (Cpk : ℝ) * (Cc * C1) * ∑ i, (d : ℝ) ^ (-(c2 * (rr i : ℝ))) * hh i := by
        rw [Finset.mul_sum]
    _ ≤ (Cpk : ℝ) * (Cc * C1) * (Ck * (MBr * (d : ℝ) ^ (-(c2 / 2 * (δ * ((s : ℝ) - Ccut)))))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by rw [hq]; ring

/-- The (P13) functional is at most the pair sum `Σ_{(o,λ)} |e_o| Ls_λ` (overlap.md:117). -/
lemma d7_X_le {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (sl : Walks.SlotLabel G d) (P : SCBatches.HBProv d) (lam : V → ℝ)
    (c0 : ℝ) (K R0 : ℕ) (W : V → ℝ) (O : Finset V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (a x : ι → V) (T : ι → SCCutsPre.Cut V d) {N₀ : ℕ} (oc : Fin N₀ → Occ V d)
    (rw : Fin N₀ → ι) (Ls : ι → List (Fin (d + 1)) → (V → Bool) → ℝ) (σ : V → Bool)
    (hc1 : ∀ i, ∀ γ ∈ Walks.pfrom G (x i),
      |SCBatches.rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| ≤
        ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ), |(oc o).e σ|)
    (hpf : ∀ o, (oc o).rd ∈ Walks.pfrom G (x (rw o)))
    (hk2 : ∀ i (z : V),
      |SCCutsPre.flipDiff (SCProb.hcMu G lam)
        (SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i)) z σ| ≤
        ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = z), Ls i lf σ)
    (hLs0 : ∀ i lf, 0 ≤ Ls i lf σ) :
    Xsum G d sl P lam c0 K R0 W O a x T σ ≤
      ∑ o, ∑ lf ∈ (T (rw o)).P.filter (fun lf => (T (rw o)).lab lf = (oc o).rd.getLastD (x (rw o))),
        |(oc o).e σ| * Ls (rw o) lf σ := by
  unfold Xsum
  set H : Fin N₀ → ℝ := fun o => ∑ lf ∈ (T (rw o)).P.filter
    (fun lf => (T (rw o)).lab lf = (oc o).rd.getLastD (x (rw o))), |(oc o).e σ| * Ls (rw o) lf σ
    with hH
  calc ∑ i, ∑ γ ∈ Walks.pfrom G (x i),
        |SCBatches.rowCoef G d sl P lam c0 K R0 W O (a i) (x i) γ σ| *
          |SCCutsPre.flipDiff (SCProb.hcMu G lam)
            (SCCutsPre.Mrow (SCProb.hcMu G lam) (a i) (x i) (T i)) (γ.getLastD (x i)) σ|
      ≤ ∑ i, ∑ γ ∈ Walks.pfrom G (x i),
          ∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ), H o := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun γ hγ => ?_
        have hS0 : 0 ≤ ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = γ.getLastD (x i)),
            Ls i lf σ := Finset.sum_nonneg fun lf _ => hLs0 i lf
        calc _ ≤ (∑ o ∈ univ.filter (fun o => rw o = i ∧ (oc o).rd = γ), |(oc o).e σ|) *
              ∑ lf ∈ (T i).P.filter (fun lf => (T i).lab lf = γ.getLastD (x i)), Ls i lf σ :=
              mul_le_mul (hc1 i γ hγ) (hk2 i _) (abs_nonneg _)
                (Finset.sum_nonneg fun o _ => abs_nonneg _)
          _ = _ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun o ho => ?_
              obtain ⟨h1, h2⟩ := (mem_filter.1 ho).2
              rw [Finset.mul_sum]
              subst h1 h2
              rfl
    _ = ∑ o, H o := by
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_fiberwise univ rw H)
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun o => rw o = i))
          (t := Walks.pfrom G (x i)) (g := fun o => (oc o).rd)]
        · exact Finset.sum_congr rfl fun γ _ => by rw [Finset.filter_filter]
        · intro o ho
          rw [← (mem_filter.1 ho).2]
          exact hpf o

/-- Bound for a tested pair (overlap.md:117–121). -/
lemma d7_pairL_real {d e Ls pr Cc Ck x0 jj ε ε0 bA bB w KA KB aA aB : ℝ} (hd : 1 ≤ d)
    (he : e ≤ pr * Cc * d ^ (x0 + ε * jj) * bA) (he0 : 0 ≤ e) (hL : Ls ≤ Ck * w * bB)
    (hL0 : 0 ≤ Ls) (hpr : 0 ≤ pr) (hCc : 0 ≤ Cc) (hCk : 0 ≤ Ck) (hbA : 1 ≤ bA) (hbB : 1 ≤ bB)
    (hw : 0 ≤ w) (hjj : 0 ≤ jj) (hεε0 : ε ≤ ε0)
    (hprod : bA * bB ≤ 1 + (1 + KA) * aA + (1 + KB) * aB) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (haA : 0 ≤ aA) (haB : 0 ≤ aB) :
    e * Ls ≤ (Cc * Ck * (1 + KA + KB)) * ((pr * d ^ (x0 + ε0 * jj)) * w) * (1 + aA + aB) := by
  have hd0 : 0 < d := by linarith
  have h1 : d ^ (x0 + ε * jj) ≤ d ^ (x0 + ε0 * jj) :=
    Real.rpow_le_rpow_of_exponent_le hd (by nlinarith)
  have hν : 0 ≤ pr * d ^ (x0 + ε0 * jj) := mul_nonneg hpr (Real.rpow_nonneg hd0.le _)
  have he' : e ≤ Cc * (pr * d ^ (x0 + ε0 * jj)) * bA := by
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    calc pr * Cc * d ^ (x0 + ε * jj) = Cc * (pr * d ^ (x0 + ε * jj)) := by ring
      _ ≤ Cc * (pr * d ^ (x0 + ε0 * jj)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpr) hCc
  have hq : 1 + (1 + KA) * aA + (1 + KB) * aB ≤ (1 + KA + KB) * (1 + aA + aB) := by
    nlinarith [mul_nonneg hKB haA, mul_nonneg hKA haB]
  calc e * Ls ≤ (Cc * (pr * d ^ (x0 + ε0 * jj)) * bA) * (Ck * w * bB) :=
        mul_le_mul he' hL hL0 (by positivity)
    _ = Cc * Ck * ((pr * d ^ (x0 + ε0 * jj)) * w) * (bA * bB) := by ring
    _ ≤ Cc * Ck * ((pr * d ^ (x0 + ε0 * jj)) * w) * (1 + (1 + KA) * aA + (1 + KB) * aB) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ Cc * Ck * ((pr * d ^ (x0 + ε0 * jj)) * w) * ((1 + KA + KB) * (1 + aA + aB)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- Bound for an excluded pair (overlap.md:121–123). -/
lemma d7_pairE_real {d e Ls pr Cc Ck n0 k jj ε0 ζ Cs r δ Ccut w : ℝ} (hd : 1 ≤ d)
    (he : e ≤ pr * Cc * d ^ (-(1 - ζ) * n0)) (he0 : 0 ≤ e) (hL : Ls ≤ Ck * d ^ (-(1 - ζ) * k))
    (hL0 : 0 ≤ Ls) (hpr : 0 ≤ pr) (hCc : 0 ≤ Cc) (hCk : 0 ≤ Ck) (hζ : 0 < ζ)
    (hn0 : n0 ≤ Cs * (r + 1)) (hk : k ≤ r / δ + Ccut) (hjj : 0 ≤ ε0 * jj) (hw : w = d ^ (-k)) :
    e * Ls ≤ (pr * d ^ (-n0 + ε0 * jj)) *
      (Cc * Ck * (w * (d ^ (ζ * Cs * (r + 1)) * d ^ (ζ * (r / δ + Ccut))))) := by
  have hd0 : 0 < d := by linarith
  have h1 : d ^ (-(1 - ζ) * n0) ≤ d ^ (-n0 + ε0 * jj) * d ^ (ζ * Cs * (r + 1)) := by
    rw [← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    have := mul_le_mul_of_nonneg_left hn0 hζ.le
    nlinarith
  have h2 : d ^ (-(1 - ζ) * k) ≤ w * d ^ (ζ * (r / δ + Ccut)) := by
    rw [hw, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    have := mul_le_mul_of_nonneg_left hk hζ.le
    nlinarith
  calc e * Ls ≤ (pr * Cc * (d ^ (-n0 + ε0 * jj) * d ^ (ζ * Cs * (r + 1)))) *
        (Ck * (w * d ^ (ζ * (r / δ + Ccut)))) :=
        mul_le_mul (he.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hpr hCc)))
          (hL.trans (mul_le_mul_of_nonneg_left h2 hCk)) hL0
          (mul_nonneg (mul_nonneg hpr hCc) (by positivity))
    _ = _ := by ring

/-- Summation of the pair bounds (overlap.md:121–123). -/
lemma d7_pairs {Ω ι L Z : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [DecidableEq L]
    [DecidableEq Z] (rw : Ω → ι) (z : Ω → Z) (Pset Exc : ι → Finset L) (lab : ι → L → Z)
    (E : Ω → L → ℝ) (ν : Ω → ℝ) (w : L → ℝ) (aA : Ω → ℝ) (aB : ι → L → ℝ) (EE VV : ι → ℝ)
    {CK CcCk CE Cc C1 : ℝ} (hExc : ∀ i, Exc i ⊆ Pset i) (hCK : 0 ≤ CK)
    (pairL : ∀ o, ∀ lf ∈ Pset (rw o) \ Exc (rw o),
      E o lf ≤ CK * (ν o * w lf) * (1 + aA o + aB (rw o) lf))
    (pairE : ∀ o, ∀ lf ∈ Exc (rw o), E o lf ≤ ν o * (CcCk * (w lf * EE (rw o))))
    (hD1b : ∀ i, ∑ lf ∈ Pset i \ Exc i,
      w lf * ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o ≤ Cc * C1 * VV i)
    (hEx : ∀ i, ∑ lf ∈ Exc i, (CcCk * (w lf * EE i)) *
      ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o ≤ CcCk * CE * VV i) :
    ∑ o, ∑ lf ∈ (Pset (rw o)).filter (fun lf => lab (rw o) lf = z o), E o lf ≤
      CK * (Cc * C1) * ∑ i, VV i + CcCk * CE * ∑ i, VV i +
      CK * (∑ o, (∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
          ν o * w lf) * aA o +
        ∑ i, ∑ lf ∈ Pset i \ Exc i,
          (w lf * ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o) * aB i lf) := by
  have hsw : ∀ (R : ι → Finset L) (Gf : ι → L → ℝ),
      ∑ o, ∑ lf ∈ (R (rw o)).filter (fun lf => lab (rw o) lf = z o), ν o * Gf (rw o) lf =
        ∑ i, ∑ lf ∈ R i, Gf i lf * ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o := by
    intro R Gf
    refine Eq.trans (d7_swap rw z R lab (fun o lf => ν o * Gf (rw o) lf)) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lf _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [(mem_filter.1 ho).2.1]; ring
  set wA : Ω → ℝ := fun o => ∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter
    (fun lf => lab (rw o) lf = z o), ν o * w lf with hwA
  have hstep : ∀ o, ∑ lf ∈ (Pset (rw o)).filter (fun lf => lab (rw o) lf = z o), E o lf ≤
      CK * wA o + CK * (wA o * aA o) +
      ∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
        ν o * (CK * (w lf * aB (rw o) lf)) +
      ∑ lf ∈ (Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
        ν o * (CcCk * (w lf * EE (rw o))) := by
    intro o
    rw [d7_split (hExc (rw o))]
    refine add_le_add ?_ (Finset.sum_le_sum fun lf hlf => pairE o lf (mem_filter.1 hlf).1)
    calc ∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter (fun lf => lab (rw o) lf = z o), E o lf
        ≤ ∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
            (CK * (ν o * w lf) + CK * aA o * (ν o * w lf) +
              ν o * (CK * (w lf * aB (rw o) lf))) :=
          Finset.sum_le_sum fun lf hlf => (pairL o lf (mem_filter.1 hlf).1).trans
            (le_of_eq (by ring))
      _ = _ := by
          simp only [hwA, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun lf _ => by ring
  have hWA : ∑ o, wA o = ∑ i, ∑ lf ∈ Pset i \ Exc i,
      w lf * ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o :=
    hsw (fun i => Pset i \ Exc i) (fun i lf => w lf)
  calc ∑ o, ∑ lf ∈ (Pset (rw o)).filter (fun lf => lab (rw o) lf = z o), E o lf
      ≤ ∑ o, (CK * wA o + CK * (wA o * aA o) +
          ∑ lf ∈ (Pset (rw o) \ Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
            ν o * (CK * (w lf * aB (rw o) lf)) +
          ∑ lf ∈ (Exc (rw o)).filter (fun lf => lab (rw o) lf = z o),
            ν o * (CcCk * (w lf * EE (rw o)))) := Finset.sum_le_sum fun o _ => hstep o
    _ = CK * ∑ o, wA o + CK * ∑ o, wA o * aA o +
          ∑ i, ∑ lf ∈ Pset i \ Exc i, (CK * (w lf * aB i lf)) *
            ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o +
          ∑ i, ∑ lf ∈ Exc i, (CcCk * (w lf * EE i)) *
            ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hsw (fun i => Pset i \ Exc i)
            (fun i lf => CK * (w lf * aB i lf)), hsw Exc (fun i lf => CcCk * (w lf * EE i))]
    _ ≤ CK * (Cc * C1 * ∑ i, VV i) + CK * ∑ o, wA o * aA o +
          CK * ∑ i, ∑ lf ∈ Pset i \ Exc i,
            (w lf * ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = lab i lf), ν o) * aB i lf +
          ∑ i, CcCk * CE * VV i := by
        refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (le_of_eq ?_))
          (Finset.sum_le_sum fun i _ => hEx i)
        · refine mul_le_mul_of_nonneg_left ?_ hCK
          rw [hWA, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => hD1b i
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lf _ => by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Test-count constant of the bias product (overlap.md:121). -/
lemma d7_KA {V : Type} {d : ℕ} (L : List (Tst V d)) {ε Cc M : ℝ} {p : ℕ} (hCc : 0 ≤ Cc)
    (hcount : ∀ s : ℕ, ((((L.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤
      Cc * (1 + (s : ℝ)) ^ p))
    (hM : ∀ (S : Finset ℕ) (θ : ℝ), (∀ r ∈ S, θ ≤ (r : ℝ)) →
      ∑ r ∈ S, (1 + (r : ℝ)) ^ p * (d : ℝ) ^ (-(ε * (r : ℝ))) ≤ M * (d : ℝ) ^ (-(ε / 2 * θ)))
    (hd0 : (0 : ℝ) ≤ d) :
    (L.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ Cc * M := by
  set S := (L.map Tst.sc).toFinset with hS
  refine (d7_list_scale L S (fun t ht => List.mem_toFinset.2 (List.mem_map_of_mem ht))
    (fun s => (d : ℝ) ^ (-(ε * (s : ℝ))))).trans_le ?_
  calc ∑ s ∈ S, ((L.filter (fun t => t.sc = s)).length : ℝ) * (d : ℝ) ^ (-(ε * (s : ℝ)))
      ≤ ∑ s ∈ S, Cc * ((1 + (s : ℝ)) ^ p * (d : ℝ) ^ (-(ε * (s : ℝ)))) :=
        Finset.sum_le_sum fun s _ => by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcount s) (Real.rpow_nonneg hd0 _)
    _ = Cc * ∑ s ∈ S, (1 + (s : ℝ)) ^ p * (d : ℝ) ^ (-(ε * (s : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ Cc * (M * (d : ℝ) ^ (-(ε / 2 * 0))) :=
        mul_le_mul_of_nonneg_left (hM S 0 fun r _ => Nat.cast_nonneg r) hCc
    _ = Cc * M := by simp

/-- Excluded-leaf total at one row (overlap.md:121–123). -/
lemma d7_exc {L : Type*} (S : Finset L) (w Ωf : L → ℝ) {d Cc C1 Ck ME c2 κ ζ Cs δ Ccut r VV
    CcCk : ℝ} {Cpk : ℕ} (hd : 1 ≤ d) (hw0 : ∀ lf, 0 ≤ w lf)
    (hΩ : ∀ lf ∈ S, Ωf lf ≤ Cc * C1 * d ^ (-(c2 * r)))
    (hS : ∑ lf ∈ S, w lf ≤ Ck * (1 + r) ^ Cpk * d ^ (7 * κ * r) * VV)
    (hME : (1 + r) ^ Cpk ≤ ME * d ^ (c2 / 2 * r)) (hζκ : ζ * (Cs + 1 / δ) + 7 * κ ≤ c2 / 2)
    (hr : 0 ≤ r) (hCc : 0 ≤ Cc) (hC1 : 0 ≤ C1) (hCk : 0 ≤ Ck) (hCcCk : 0 ≤ CcCk)
    (hVV : 0 ≤ VV) (hME0 : 0 ≤ ME) :
    ∑ lf ∈ S, (CcCk * (w lf * (d ^ (ζ * Cs * (r + 1)) * d ^ (ζ * (r / δ + Ccut))))) * Ωf lf ≤
      CcCk * (Cc * C1 * Ck * ME * d ^ (ζ * (Cs + Ccut))) * VV := by
  have hd0 : 0 < d := by linarith
  set EE := d ^ (ζ * Cs * (r + 1)) * d ^ (ζ * (r / δ + Ccut)) with hEE
  have hEE0 : 0 ≤ EE := by positivity
  have hexp : EE * d ^ (-(c2 * r)) * d ^ (7 * κ * r) * d ^ (c2 / 2 * r) ≤ d ^ (ζ * (Cs + Ccut)) := by
    rw [hEE, ← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le hd
    have h1 := mul_le_mul_of_nonneg_left hζκ hr
    have h2 : r / δ = r * (1 / δ) := by ring
    rw [h2]
    nlinarith
  have hw : 0 ≤ ∑ lf ∈ S, w lf := Finset.sum_nonneg fun lf _ => hw0 lf
  calc ∑ lf ∈ S, (CcCk * (w lf * EE)) * Ωf lf
      ≤ ∑ lf ∈ S, (CcCk * (w lf * EE)) * (Cc * C1 * d ^ (-(c2 * r))) :=
        Finset.sum_le_sum fun lf hlf => mul_le_mul_of_nonneg_left (hΩ lf hlf)
          (mul_nonneg hCcCk (mul_nonneg (hw0 lf) hEE0))
    _ = CcCk * Cc * C1 * EE * d ^ (-(c2 * r)) * ∑ lf ∈ S, w lf := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun lf _ => by ring
    _ ≤ CcCk * Cc * C1 * EE * d ^ (-(c2 * r)) * (Ck * (1 + r) ^ Cpk * d ^ (7 * κ * r) * VV) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ CcCk * Cc * C1 * EE * d ^ (-(c2 * r)) *
          (Ck * (ME * d ^ (c2 / 2 * r)) * d ^ (7 * κ * r) * VV) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hME hCk) (by positivity)) hVV
    _ = CcCk * Cc * C1 * Ck * ME * VV *
          (EE * d ^ (-(c2 * r)) * d ^ (7 * κ * r) * d ^ (c2 / 2 * r)) := by ring
    _ ≤ CcCk * Cc * C1 * Ck * ME * VV * d ^ (ζ * (Cs + Ccut)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = CcCk * (Cc * C1 * Ck * ME * d ^ (ζ * (Cs + Ccut))) * VV := by ring

set_option maxHeartbeats 400000 in
/-- **[D7]** from [D1] and [CUT] (overlap.md:117–123; design report §5.2 row `d7`). -/
theorem d7_of {d : ℕ} (hd : 2 ≤ d) (hD1 : D1Stmt d) (hCut : CutSideStmt d) : D7Stmt d := by
  intro lamLo P hlamLo hCoef Kth Cb δ mult Kb Ccut hKth hCb hδ hKb
  have hd1n : 1 ≤ d := by omega
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd1' : (1 : ℝ) ≤ d := hd1.le
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨c0s, hc0s, hC1⟩ := hCoef Kth Cb mult hKth hCb
  refine ⟨c0s, hc0s, fun c0 hc0 hc0le K => ?_⟩
  obtain ⟨R0s, hR0⟩ := hC1 c0 hc0 hc0le K
  refine ⟨R0s, fun R0 hR0s => ?_⟩
  obtain ⟨Cs, c3a, C3a, Cba, Kta, hCs, hc3a, hCba, hKta, hC2⟩ := hR0 R0 hR0s
  obtain ⟨c2, C1, hc2pos, hC1n, hD1'⟩ := hD1 δ Cs Kb Ccut hδ hCs
  -- exponents: `7κ + ζ(C_s + 1/δ) ≤ c₂/2` (design report §5.2 row `d7`)
  set κ : ℝ := c2 / 28 with hκ
  set ζ : ℝ := c2 / (4 * (Cs + 1 / δ + 1)) with hζ
  have hκ0 : 0 < κ := by positivity
  have hζ0 : 0 < ζ := by positivity
  have hζκ : ζ * (Cs + 1 / δ) + 7 * κ ≤ c2 / 2 := by
    have h1 : 0 < Cs + 1 / δ + 1 := by positivity
    have h0 : 0 ≤ Cs + 1 / δ := by positivity
    have h2 : ζ * (Cs + 1 / δ) ≤ c2 / 4 := by
      rw [hζ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨c3b, C3b, Cbb, Ktb, hc3b, hCbb, hKtb, hCut2⟩ :=
    hCut lamLo Cb δ Kb Ccut hlamLo hCb hδ hKb κ hκ0
  set Cs' : ℝ := Cs + 1 with hCs'
  have hCs'0 : 0 < Cs' := by positivity
  set ωA : ℝ := 3 / (32 * Cs') with hωA
  set ωB : ℝ := c2 * δ / 2 with hωB
  have hωA0 : 0 < ωA := by positivity
  have hωB0 : 0 < ωB := by positivity
  refine ⟨min c3a c3b, max C3a C3b, max Cba Cbb, min ωA ωB, max Kta Ktb, lt_min hc3a hc3b,
    le_max_of_le_left hCba, lt_min hωA0 hωB0, le_max_of_le_left hKta, fun εD hεD => ?_⟩
  set ε0 : ℝ := 1 / (8 * Cs') with hε0
  have hε00 : 0 < ε0 := by positivity
  have hε0Cs : ε0 * Cs ≤ 1 / 8 := by
    rw [hε0, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set ε : ℝ := min ε0 (εD / 3) with hε
  have hεpos : 0 < ε := lt_min hε00 (by positivity)
  have hεε0 : ε ≤ ε0 := min_le_left _ _
  have hεD3 : 3 * ε ≤ εD := by have := min_le_right ε0 (εD / 3); linarith
  obtain ⟨Cc, Cpc, hCc, hC3⟩ := hC2 ε0 ζ ε hε00 hζ0 hεpos hεε0
  obtain ⟨Ck, Cpk, hCk, hCut3⟩ := hCut2 ζ ε mult hζ0 hεpos
  -- analytic constants
  obtain ⟨MA0, hMA0, hMA0'⟩ := d7_poly_tail hd1 Cpc hεpos
  obtain ⟨MB0, hMB0, hMB0'⟩ := d7_poly_tail hd1 0 hεpos
  obtain ⟨ME, hME, hME'⟩ := poly_le_rpow hd1 Cpk (η := c2 / 2) (by positivity)
  obtain ⟨MAr, hMAr, hMAr'⟩ := d7_poly_tail hd1 Cpc (η := 3 / 8) (by norm_num)
  obtain ⟨MAs, hMAs, hMAs'⟩ := poly_le_rpow hd1 Cpc (η := 3 / (32 * Cs')) (by positivity)
  obtain ⟨MBr, hMBr, hMBr'⟩ := d7_poly_tail hd1 Cpk hc2pos
  set KA : ℝ := Cc * MA0 with hKA
  set KB : ℝ := (Cpk : ℝ) * MB0 with hKB
  set K1 : ℝ := 1 + KA + KB with hK1
  have hKA0 : 0 ≤ KA := by positivity
  have hKB0 : 0 ≤ KB := by positivity
  set CE : ℝ := Cc * C1 * Ck * ME * (d : ℝ) ^ (ζ * (Cs + Ccut)) with hCE
  set CwA : ℝ := Cc * Ck * Cc * (d : ℝ) ^ ((1 : ℝ) / 8) * MAr * (d : ℝ) ^ ((3 : ℝ) / 16) * MAs
    with hCwA
  set CwB : ℝ := (Cpk : ℝ) * Cc * C1 * Ck * MBr * (d : ℝ) ^ (c2 / 2 * (δ * Ccut)) with hCwB
  set Cfin : ℝ := Cc * Ck * K1 * (Cc * C1) + Cc * Ck * CE + Cc * Ck * K1 + (Cc + Cpk) * (Cc * C1)
    with hCfin
  have hCE0 : 0 ≤ CE := by positivity
  have hCwA0 : 0 ≤ CwA := by positivity
  have hCwB0 : 0 ≤ CwB := by positivity
  have hK10 : 1 ≤ K1 := by linarith
  refine ⟨Cfin, CwA + CwB, Cpc, by positivity, by positivity, ?_⟩
  intro V _ _ G _ hdeg sl Pth lam O W Gm ι _ _ a x pre n Vi T hBat hH hTR hpre hnone
  obtain ⟨N₀, oc, rw, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ :=
    hC3 V G hdeg sl Pth lam O W ι a x hBat hH
  obtain ⟨Ls, Exc, tl, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9⟩ :=
    hCut3 V G hdeg lam O W Gm ι a x pre n Vi T hBat.row hBat.mult_le hTR hpre hnone
  clear hC3 hCut3 hC2 hCut2 hR0 hC1 hCoef hCut hD1
  set μ := SCProb.hcMu G lam with hμ
  have hW : ∀ z, 0 ≤ W z := hBat.W_nn
  have hVpos : ∀ i, 0 < SCCutsPre.Vc G d W (x i) := fun i =>
    lt_of_lt_of_le (hTR i).vi_pos (hTR i).vi_le
  have hSV : 0 ≤ ∑ i, SCCutsPre.Vc G d W (x i) := Finset.sum_nonneg fun i _ => (hVpos i).le
  have hD1i := fun i => hD1' V G hdeg O W Gm (a i) (x i) (pre i) (n i) (Vi i) (T i) hW (hTR i)
  clear hD1'
  -- leaf depth `k ≤ r/δ + C_cut` (from (P1) depth and `δn ≤ r`)
  have hdep : ∀ i, ∀ lf ∈ (T i).P,
      (lf.length : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) / δ + Ccut := by
    intro i lf hlf
    have h1 : lf.length ≤ n i + Ccut := (hTR i).adm.depth.1 lf hlf
    have h2 : δ * (n i : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) := (hTR i).comp
    have h3 : (n i : ℝ) ≤ (SCCutsPre.rx G d W (x i) : ℝ) / δ := by
      rw [le_div_iff₀ hδ]; linarith
    have h4 : (lf.length : ℝ) ≤ (n i : ℝ) + Ccut := by exact_mod_cast h1
    linarith
  -- occurrence weights `pr d^{-n₀+ε₀j}` and leaf weights `d^{-k}`
  set z : Fin N₀ → V := fun o => (oc o).rd.getLastD (x (rw o)) with hz
  set ν : Fin N₀ → ℝ := fun o =>
    (oc o).pr * (d : ℝ) ^ (-(((oc o).wk.length : ℝ) - 1) + ε0 * (oc o).jj) with hν
  have hν0 : ∀ o, 0 ≤ ν o := fun o => mul_nonneg (hc2 o).2.2.2.2 (Real.rpow_nonneg hd0.le _)
  set w : List (Fin (d + 1)) → ℝ := fun lf => ((d : ℝ)⁻¹) ^ lf.length with hw
  have hw0 : ∀ lf, 0 ≤ w lf := fun lf => pow_nonneg (inv_nonneg.2 hd0.le) _
  have hwr : ∀ lf : List (Fin (d + 1)), w lf = (d : ℝ) ^ (-(lf.length : ℝ)) := fun lf => by
    show ((d : ℝ)⁻¹) ^ lf.length = _
    rw [Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
  set SP : ι → V → ℝ := fun i zz =>
    ∑ l ∈ range (⌊Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1)⌋₊ + 1), spW G d O (x i) zz l with hSP
  set Ωr : ι → List (Fin (d + 1)) → ℝ := fun i lf =>
    ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = (T i).lab lf), ν o with hΩr
  have hΩr0 : ∀ i lf, 0 ≤ Ωr i lf := fun i lf => Finset.sum_nonneg fun o _ => hν0 o
  -- insertion count (overlap.md:119) turned into the simple-path mass of (D1)
  have hins : ∀ i zz, ∑ o ∈ univ.filter (fun o => rw o = i ∧ z o = zz), ν o ≤ Cc * SP i zz := by
    intro i zz
    have hfe : univ.filter (fun o => rw o = i ∧ z o = zz) =
        univ.filter (fun o => rw o = i ∧ (oc o).rd.getLastD (x i) = zz) := by
      refine Finset.filter_congr fun o _ => and_congr_right fun h1 => ?_
      simp only [hz, h1]
    rw [hfe]
    refine d7_ins G d O (fun o => (oc o).rd) ν hν0 (fun o => rw o = i) (x i) zz _ Cc hCc ?_ ?_
    · intro o h1
      obtain ⟨hp, ht, hl, hwk, hpr⟩ := hc2 o
      rw [h1] at hp hwk
      refine ⟨hp, ht, Nat.le_floor ?_⟩
      have : ((oc o).rd.length : ℝ) ≤ (oc o).wk.length := by
        exact_mod_cast (by omega : (oc o).rd.length ≤ (oc o).wk.length)
      linarith
    · intro γ
      exact hc7 i γ
  have hΩD1a : ∀ i, ∀ lf ∈ (T i).P,
      Ωr i lf ≤ Cc * C1 * (d : ℝ) ^ (-(c2 * (SCCutsPre.rx G d W (x i) : ℝ))) := by
    intro i lf hlf
    calc Ωr i lf ≤ Cc * SP i ((T i).lab lf) := hins i _
      _ ≤ Cc * (C1 * (d : ℝ) ^ (-(c2 * (SCCutsPre.rx G d W (x i) : ℝ)))) :=
          mul_le_mul_of_nonneg_left ((hD1i i).1 lf hlf) hCc
      _ = _ := by ring
  have hΩD1b : ∀ i, ∑ lf ∈ (T i).P, w lf * Ωr i lf ≤ Cc * C1 * SCCutsPre.Vc G d W (x i) := by
    intro i
    calc ∑ lf ∈ (T i).P, w lf * Ωr i lf ≤ ∑ lf ∈ (T i).P, w lf * (Cc * SP i ((T i).lab lf)) :=
          Finset.sum_le_sum fun lf _ => mul_le_mul_of_nonneg_left (hins i _) (hw0 lf)
      _ = Cc * ∑ lf ∈ (T i).P, w lf * SP i ((T i).lab lf) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Cc * (C1 * SCCutsPre.Vc G d W (x i)) := mul_le_mul_of_nonneg_left (hD1i i).2 hCc
      _ = _ := by ring
  -- the pair weights summed over occurrences (test weights of the two families)
  set Q : ι → Finset (List (Fin (d + 1))) := fun i => (T i).P \ Exc i with hQ
  set wtA : Fin N₀ → ℝ := fun o =>
    ∑ lf ∈ (Q (rw o)).filter (fun lf => (T (rw o)).lab lf = z o), ν o * w lf with hwtA
  set wtB : ι → List (Fin (d + 1)) → ℝ := fun i lf => w lf * Ωr i lf with hwtB
  have hwtA0 : ∀ o, 0 ≤ wtA o := fun o =>
    Finset.sum_nonneg fun lf _ => mul_nonneg (hν0 o) (hw0 lf)
  have hwtB0 : ∀ i lf, 0 ≤ wtB i lf := fun i lf => mul_nonneg (hw0 lf) (hΩr0 i lf)
  have hswap : ∀ (R : ι → Finset (List (Fin (d + 1)))) (Gf : ι → List (Fin (d + 1)) → ℝ),
      ∑ o, ∑ lf ∈ (R (rw o)).filter (fun lf => (T (rw o)).lab lf = z o), ν o * Gf (rw o) lf =
        ∑ i, ∑ lf ∈ R i, Gf i lf * Ωr i lf := by
    intro R Gf
    refine Eq.trans (d7_swap rw z R (fun i lf => (T i).lab lf)
      (fun o lf => ν o * Gf (rw o) lf)) ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lf _ => ?_
    simp only [hΩr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o ho => ?_
    rw [(mem_filter.1 ho).2.1]; ring
  have hWtot : ∑ o, wtA o = ∑ i, ∑ lf ∈ Q i, wtB i lf := hswap Q (fun i lf => w lf)
  have hWB : ∑ i, ∑ lf ∈ Q i, wtB i lf ≤ Cc * C1 * ∑ i, SCCutsPre.Vc G d W (x i) := by
    calc ∑ i, ∑ lf ∈ Q i, wtB i lf ≤ ∑ i, ∑ lf ∈ (T i).P, wtB i lf :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
            (fun lf _ _ => hwtB0 i lf)
      _ ≤ ∑ i, Cc * C1 * SCCutsPre.Vc G d W (x i) := Finset.sum_le_sum fun i _ => hΩD1b i
      _ = Cc * C1 * ∑ i, SCCutsPre.Vc G d W (x i) := by rw [Finset.mul_sum]
  -- the flattened test family (overlap.md:121: tests of both certificates, pair weights)
  set gA : (Σ o : Fin N₀, Fin (oc o).tl.length) → Tst V d × ℝ :=
    fun p => ((oc p.1).tl[p.2.1]'p.2.2, wtA p.1) with hgA
  set gB : (Σ i : ι, Σ lf : ↥(Q i), Fin (tl i lf.1).length) → Tst V d × ℝ :=
    fun q => ((tl q.1 q.2.1.1)[q.2.2.1]'q.2.2.2, wtB q.1 q.2.1.1) with hgB
  have hdecomp : ∀ F : Tst V d × ℝ → ℝ, ∑ u, F (Sum.elim gA gB u) =
      ∑ o, ∑ k : Fin (oc o).tl.length, F ((oc o).tl[k.1]'k.2, wtA o) +
        ∑ i, ∑ lf ∈ Q i, ∑ k : Fin (tl i lf).length, F ((tl i lf)[k.1]'k.2, wtB i lf) := by
    intro F
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]
    exact Finset.sum_coe_sort (Q i) (fun lf => ∑ k : Fin (tl i lf).length,
      F ((tl i lf)[k.1]'k.2, wtB i lf))
  obtain ⟨N, g', hg'1, hg'2⟩ := d7_reindex (Sum.elim gA gB)
  -- (T2), (T3): weights nonnegative, tests admissible with the merged constants
  have hwt0 : ∀ u, 0 ≤ (Sum.elim gA gB u).2 := by
    rintro (⟨o, k⟩ | ⟨i, lf, k⟩)
    · exact hwtA0 o
    · exact hwtB0 i lf.1
  have htst : ∀ u, TstOK G d lam (min c3a c3b) (max C3a C3b) (max Cba Cbb) (max Kta Ktb)
      (Sum.elim gA gB u).1 := by
    rintro (⟨o, k⟩ | ⟨i, ⟨lf, hlf⟩, k⟩)
    · exact d7_tstOK_mono hd1n ((hc5 o _ (List.getElem_mem _)).1) (min_le_left _ _)
        (le_max_left _ _) (le_max_left _ _) hCba (le_max_left _ _)
    · exact d7_tstOK_mono hd1n ((hk5 i lf hlf _ (List.getElem_mem _)).1) (min_le_right _ _)
        (le_max_right _ _) (le_max_right _ _) hCbb (le_max_right _ _)
  -- (T4): per-scale totals (overlap.md:121, by (D1b))
  have hscale : ∀ s : ℕ, ∑ u, (if (Sum.elim gA gB u).1.sc = s then (Sum.elim gA gB u).2 else 0) ≤
      Cfin * (1 + (s : ℝ)) ^ Cpc * ∑ i, SCCutsPre.Vc G d W (x i) := by
    intro s
    refine (hdecomp (fun p => if p.1.sc = s then p.2 else 0)).trans_le ?_
    have hA : ∀ o, ∑ k : Fin (oc o).tl.length, (if ((oc o).tl[k.1]'k.2).sc = s then wtA o else 0) ≤
        Cc * (1 + (s : ℝ)) ^ Cpc * wtA o := by
      intro o
      rw [d7_fin_count (oc o).tl (fun t => t.sc = s) (wtA o)]
      exact mul_le_mul_of_nonneg_right (hc6 o s) (hwtA0 o)
    have hB : ∀ i lf, ∑ k : Fin (tl i lf).length,
        (if ((tl i lf)[k.1]'k.2).sc = s then wtB i lf else 0) ≤ (Cpk : ℝ) * wtB i lf := by
      intro i lf
      rw [d7_fin_count (tl i lf) (fun t => t.sc = s) (wtB i lf)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk6 i lf s) (hwtB0 i lf)
    have hp1 : (1 : ℝ) ≤ (1 + (s : ℝ)) ^ Cpc :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
    have hCf : (Cc + Cpk) * (Cc * C1) ≤ Cfin := by
      have h1 : 0 ≤ Cc * Ck * K1 * (Cc * C1) := by positivity
      have h2 : 0 ≤ Cc * Ck * CE := by positivity
      have h3 : 0 ≤ Cc * Ck * K1 := by positivity
      rw [hCfin]; linarith
    calc _ ≤ ∑ o, Cc * (1 + (s : ℝ)) ^ Cpc * wtA o + ∑ i, ∑ lf ∈ Q i, (Cpk : ℝ) * wtB i lf :=
          add_le_add (Finset.sum_le_sum fun o _ => hA o)
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun lf _ => hB i lf)
      _ = (Cc * (1 + (s : ℝ)) ^ Cpc + Cpk) * ∑ i, ∑ lf ∈ Q i, wtB i lf := by
          rw [← Finset.mul_sum, hWtot, add_mul]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ (Cc * (1 + (s : ℝ)) ^ Cpc + Cpk) * (Cc * C1 * ∑ i, SCCutsPre.Vc G d W (x i)) :=
          mul_le_mul_of_nonneg_left hWB (by positivity)
      _ ≤ ((Cc + Cpk) * (1 + (s : ℝ)) ^ Cpc) * (Cc * C1 * ∑ i, SCCutsPre.Vc G d W (x i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Cpk : ℝ) ≤ Cpk * (1 + (s : ℝ)) ^ Cpc := le_mul_of_one_le_right (by positivity) hp1
          linarith
      _ = ((Cc + Cpk) * (Cc * C1)) * ((1 + (s : ℝ)) ^ Cpc * ∑ i, SCCutsPre.Vc G d W (x i)) := by
          ring
      _ ≤ Cfin * ((1 + (s : ℝ)) ^ Cpc * ∑ i, SCCutsPre.Vc G d W (x i)) :=
          mul_le_mul_of_nonneg_right hCf (mul_nonneg (by positivity) hSV)
      _ = Cfin * (1 + (s : ℝ)) ^ Cpc * ∑ i, SCCutsPre.Vc G d W (x i) := by ring
  -- (T5): per-root weights (overlap.md:121, the two reversal counts)
  have hroot : ∀ (s : ℕ) (v : V), ∑ u, (if (Sum.elim gA gB u).1.sc = s ∧
      (Sum.elim gA gB u).1.hd = v then (Sum.elim gA gB u).2 else 0) ≤
      (CwA + CwB) * (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) := by
    intro s v
    refine (hdecomp (fun p => if p.1.sc = s ∧ p.1.hd = v then p.2 else 0)).trans_le ?_
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hAside : ∑ o, ∑ k : Fin (oc o).tl.length,
        (if ((oc o).tl[k.1]'k.2).sc = s ∧ ((oc o).tl[k.1]'k.2).hd = v then wtA o else 0) ≤
        CwA * (d : ℝ) ^ (-(ωA * (s : ℝ))) := by
      have h2 : ∀ o, wtA o ≤ (Ck * (d : ℝ) ^ (-((SCCutsPre.rx G d W (x (rw o)) : ℝ) / 2))) *
          ν o := by
        intro o
        calc wtA o = ν o * ∑ lf ∈ (Q (rw o)).filter (fun lf => (T (rw o)).lab lf = z o), w lf := by
              show (∑ lf ∈ _, ν o * w lf) = _
              rw [Finset.mul_sum]
          _ ≤ ν o * ∑ lf ∈ (T (rw o)).P.filter (fun lf => (T (rw o)).lab lf = z o), w lf :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset_filter _ sdiff_subset) (fun lf _ _ => hw0 lf)) (hν0 o)
          _ ≤ ν o * (Ck * (d : ℝ) ^ (-((SCCutsPre.rx G d W (x (rw o)) : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left (hk9 (rw o) (z o)) (hν0 o)
          _ = _ := by ring
      exact d7_rootA hd (fun o => (oc o).tl) wtA ν (fun o => SCCutsPre.rx G d W (x (rw o))) s v
        hCc hCk hCs hMAr hMAs hε0Cs hMAr' hMAs' hwtA0 hν0 (fun o => hc6 o s) h2
        (fun o t ht => (hc5 o t ht).2) (fun r => hc8 v s r)
    have hBside : ∑ i, ∑ lf ∈ Q i, ∑ k : Fin (tl i lf).length,
        (if ((tl i lf)[k.1]'k.2).sc = s ∧ ((tl i lf)[k.1]'k.2).hd = v then wtB i lf else 0) ≤
        CwB * (d : ℝ) ^ (-(ωB * (s : ℝ))) :=
      d7_rootB hd Q tl wtB w (fun i => SCCutsPre.rx G d W (x i)) List.length n s v hCc hC1n hCk
        hc2pos hδ hMBr hMBr' hwtB0 hw0 (fun i lf => hk6 i lf s)
        (fun i lf hlf => mul_le_mul_of_nonneg_left (hΩD1a i lf (sdiff_subset hlf)) (hw0 lf))
        (fun i lf hlf t ht => (hk5 i lf hlf t ht).2)
        (fun i lf hlf => (hTR i).adm.depth.1 lf (sdiff_subset hlf)) (fun i => (hTR i).comp)
        (fun r => hk8 v s r)
    have e1 : (d : ℝ) ^ (-(ωA * (s : ℝ))) ≤ (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hd1'
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hs0))
    have e2 : (d : ℝ) ^ (-(ωB * (s : ℝ))) ≤ (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hd1'
        (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0))
    calc _ ≤ CwA * (d : ℝ) ^ (-(ωA * (s : ℝ))) + CwB * (d : ℝ) ^ (-(ωB * (s : ℝ))) :=
          add_le_add hAside hBside
      _ ≤ CwA * (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) +
          CwB * (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left e1 hCwA0) (mul_le_mul_of_nonneg_left e2 hCwB0)
      _ = (CwA + CwB) * (d : ℝ) ^ (-(min ωA ωB * (s : ℝ))) := by ring
  -- (T6): the domination of `X` (overlap.md:117–123)
  set aA : Fin N₀ → (V → Bool) → ℝ := fun o σ =>
    ((oc o).tl.map (fun t => (d : ℝ) ^ (εD * (t.sc : ℝ)) * tfail μ t σ)).sum with haA
  set aB : ι → List (Fin (d + 1)) → (V → Bool) → ℝ := fun i lf σ =>
    ((tl i lf).map (fun t => (d : ℝ) ^ (εD * (t.sc : ℝ)) * tfail μ t σ)).sum with haB
  have hmain : ∀ σ : V → Bool, 0 < μ σ → Xsum G d sl P lam c0 K R0 W O a x T σ ≤
      Cfin * ∑ i, SCCutsPre.Vc G d W (x i) +
        Cfin * (∑ o, wtA o * aA o σ + ∑ i, ∑ lf ∈ Q i, wtB i lf * aB i lf σ) := by
    intro σ hσ
    have haA0 : ∀ o, 0 ≤ aA o σ := fun o => d7_list_nonneg _ fun t _ =>
      mul_nonneg (Real.rpow_nonneg hd0.le _) (d7_tfail_nonneg _ _ _)
    have haB0 : ∀ i lf, 0 ≤ aB i lf σ := fun i lf => d7_list_nonneg _ fun t _ =>
      mul_nonneg (Real.rpow_nonneg hd0.le _) (d7_tfail_nonneg _ _ _)
    have hKAo : ∀ o, ((oc o).tl.map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ KA :=
      fun o => d7_KA (oc o).tl hCc (fun s => hc6 o s) hMA0' hd0.le
    have hKBl : ∀ i lf, ((tl i lf).map (fun t => (d : ℝ) ^ (-(ε * (t.sc : ℝ))))).sum ≤ KB :=
      fun i lf => d7_KA (tl i lf) (Nat.cast_nonneg Cpk)
        (fun s => by simpa using (show (((tl i lf).filter (fun t => t.sc = s)).length : ℝ) ≤ Cpk
          by exact_mod_cast hk6 i lf s)) hMB0' hd0.le
    set EE : ι → ℝ := fun i => (d : ℝ) ^ (ζ * Cs * ((SCCutsPre.rx G d W (x i) : ℝ) + 1)) *
      (d : ℝ) ^ (ζ * ((SCCutsPre.rx G d W (x i) : ℝ) / δ + Ccut)) with hEE
    have hpL : ∀ o, ∀ lf ∈ (T (rw o)).P \ Exc (rw o), |(oc o).e σ| * Ls (rw o) lf σ ≤
        (Cc * Ck * K1) * (ν o * w lf) * (1 + aA o σ + aB (rw o) lf σ) := by
      intro o lf hlf
      have hprod := d7_bfac_mul hd1n hεpos hεD3 μ (oc o).tl (tl (rw o) lf) σ (hKAo o)
        (hKBl (rw o) lf)
      exact d7_pairL_real hd1' (hc4 o σ hσ) (abs_nonneg _) (hk4 (rw o) lf hlf σ hσ)
        (hk3 (rw o) lf σ hσ).1 (hc2 o).2.2.2.2 hCc hCk (bfac_ge_one _ _ _ _)
        (bfac_ge_one _ _ _ _) (hw0 lf) (Nat.cast_nonneg _) hεε0 hprod hKA0 hKB0 (haA0 o)
        (haB0 _ lf)
    have hpE : ∀ o, ∀ lf ∈ Exc (rw o), |(oc o).e σ| * Ls (rw o) lf σ ≤
        ν o * (Cc * Ck * (w lf * EE (rw o))) := by
      intro o lf hlf
      obtain ⟨-, -, -, hwk, hpr⟩ := hc2 o
      have hn0 : ((oc o).wk.length : ℝ) - 1 ≤ Cs * ((SCCutsPre.rx G d W (x (rw o)) : ℝ) + 1) := by
        linarith
      exact d7_pairE_real hd1' (hc3 o σ hσ) (abs_nonneg _) (hk3 (rw o) lf σ hσ).2
        (hk3 (rw o) lf σ hσ).1 hpr hCc hCk hζ0 hn0 (hdep (rw o) lf (hk1 (rw o) hlf))
        (mul_nonneg hε00.le (Nat.cast_nonneg _)) (hwr lf)
    have hEx : ∀ i, ∑ lf ∈ Exc i, (Cc * Ck * (w lf * EE i)) * Ωr i lf ≤
        Cc * Ck * CE * SCCutsPre.Vc G d W (x i) := fun i =>
      d7_exc (Exc i) w (Ωr i) hd1' hw0 (fun lf hlf => hΩD1a i lf (hk1 i hlf)) (hk7 i)
        (hME' _) hζκ (Nat.cast_nonneg _) hCc hC1n hCk (by positivity) (hVpos i).le hME.le
    have hX := d7_X_le G sl P lam c0 K R0 W O a x T oc rw Ls σ (hc1 σ hσ) (fun o => (hc2 o).1)
      (fun i z => hk2 i σ hσ z) (fun i lf => (hk3 i lf σ hσ).1)
    have hP : ∑ o, ∑ lf ∈ (T (rw o)).P.filter
          (fun lf => (T (rw o)).lab lf = (oc o).rd.getLastD (x (rw o))),
          |(oc o).e σ| * Ls (rw o) lf σ ≤
        Cc * Ck * K1 * (Cc * C1) * ∑ i, SCCutsPre.Vc G d W (x i) +
          Cc * Ck * CE * ∑ i, SCCutsPre.Vc G d W (x i) +
          Cc * Ck * K1 * (∑ o, wtA o * aA o σ + ∑ i, ∑ lf ∈ Q i, wtB i lf * aB i lf σ) :=
      d7_pairs rw z (fun i => (T i).P) Exc (fun i lf => (T i).lab lf)
        (fun o lf => |(oc o).e σ| * Ls (rw o) lf σ) ν w (fun o => aA o σ)
        (fun i lf => aB i lf σ) EE (fun i => SCCutsPre.Vc G d W (x i)) hk1 (by positivity)
        hpL hpE (fun i => (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun lf _ _ => mul_nonneg (hw0 lf) (hΩr0 i lf))).trans (hΩD1b i)) hEx
    have hS0 : 0 ≤ ∑ o, wtA o * aA o σ + ∑ i, ∑ lf ∈ Q i, wtB i lf * aB i lf σ :=
      add_nonneg (Finset.sum_nonneg fun o _ => mul_nonneg (hwtA0 o) (haA0 o))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun lf _ =>
          mul_nonneg (hwtB0 i lf) (haB0 i lf))
    have h1 : Cc * Ck * K1 * (Cc * C1) + Cc * Ck * CE ≤ Cfin := by
      have : 0 ≤ Cc * Ck * K1 := by positivity
      have : 0 ≤ (Cc + Cpk) * (Cc * C1) := by positivity
      rw [hCfin]; linarith
    have h2 : Cc * Ck * K1 ≤ Cfin := by
      have : 0 ≤ Cc * Ck * K1 * (Cc * C1) := by positivity
      have : 0 ≤ Cc * Ck * CE := by positivity
      have : 0 ≤ (Cc + Cpk) * (Cc * C1) := by positivity
      rw [hCfin]; linarith
    have h3 := mul_le_mul_of_nonneg_right h1 hSV
    have h4 := mul_le_mul_of_nonneg_right h2 hS0
    have := hX.trans hP
    linarith
  have hR : ∀ σ : V → Bool, ∑ t : Fin N, (g' t).2 * (d : ℝ) ^ (εD * ((g' t).1.sc : ℝ)) *
      tfail μ (g' t).1 σ = ∑ o, wtA o * aA o σ + ∑ i, ∑ lf ∈ Q i, wtB i lf * aB i lf σ := by
    intro σ
    refine (hg'2 (fun p => p.2 * (d : ℝ) ^ (εD * (p.1.sc : ℝ)) * tfail μ p.1 σ)).trans ?_
    refine (hdecomp (fun p => p.2 * (d : ℝ) ^ (εD * (p.1.sc : ℝ)) * tfail μ p.1 σ)).trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun o _ => ?_
      simp only [mul_assoc]
      exact d7_fin_sum_mul _ _ (fun t => (d : ℝ) ^ (εD * (t.sc : ℝ)) * tfail μ t σ)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun lf _ => ?_
      simp only [mul_assoc]
      exact d7_fin_sum_mul _ _ (fun t => (d : ℝ) ^ (εD * (t.sc : ℝ)) * tfail μ t σ)
  refine ⟨N, fun t => (g' t).1, fun t => (g' t).2, hSV, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨u, hu⟩ := hg'1 t
    show 0 ≤ (g' t).2
    rw [hu]; exact hwt0 u
  · intro t
    obtain ⟨u, hu⟩ := hg'1 t
    show TstOK G d lam (min c3a c3b) (max C3a C3b) (max Cba Cbb) (max Kta Ktb) (g' t).1
    rw [hu]; exact htst u
  · intro s
    show ∑ t ∈ univ.filter (fun t => (g' t).1.sc = s), (g' t).2 ≤ _
    rw [Finset.sum_filter]
    exact le_trans (le_of_eq (hg'2 (fun p => if p.1.sc = s then p.2 else 0))) (hscale s)
  · intro s v
    show ∑ t ∈ (univ.filter (fun t => (g' t).1.sc = s)).filter (fun t => (g' t).1.hd = v),
      (g' t).2 ≤ _
    rw [Finset.filter_filter, Finset.sum_filter]
    exact le_trans (le_of_eq (hg'2 (fun p => if p.1.sc = s ∧ p.1.hd = v then p.2 else 0)))
      (hroot s v)
  · intro σ hσ
    show _ ≤ _ + Cfin * ∑ t : Fin N, (g' t).2 * (d : ℝ) ^ (εD * ((g' t).1.sc : ℝ)) *
      tfail μ (g' t).1 σ
    rw [hR σ]
    exact hmain σ hσ


end d7proof

/-- **[D7]** `overlap.md:117–123`: "Pair each occurrence of (D6) with a real terminal `γ` … give
the pair nominal weight `d^{−k−n₀+ε₀j}`." Inputs: [D1], [CUT]. -/
theorem N.d7 {d : ℕ} (hd : 2 ≤ d) (hD1 : D1Stmt d) (hCut : CutSideStmt d) : D7Stmt d :=
  d7_of hd hD1 hCut

/-- **(P13)** (target). See `P13OvStmt`. -/
theorem p13 {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d) (hP6 : SCCutsPre.P6Stmt d)
    (hP7 : SCCutsPre.P7Stmt d) (hCM : SCCutsPre.CutMarkovStmt d) (hJ5 : SCBatches.J5Stmt d)
    (hJ7 : SCBatches.J7Stmt d) (hJ8 : SCBatches.J8Stmt d) (hJ11 : SCBatches.J11Stmt d)
    (hHB : SCBatches.HbBridgePosStmt d) : P13OvStmt d :=
  p13_of hd (N.coef hd hP4 hP6 hP7 hJ5 hJ7 hJ8 hJ11 hHB) (N.d2 hd hCM)
    (N.d7 hd (N.d1 hd hP4) (N.cut hd hP4 hP6 hP7 hCM))

end CritFPTAS.SCOverlap
