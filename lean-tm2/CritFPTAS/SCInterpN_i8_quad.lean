import CritFPTAS.SCInterpBasic
import CritFPTAS.SCForestFinal
import CritFPTAS.SCProbMart

/-!
# SC-INTERP node `[I8]` (`i8_quad`): quadratic form on `span{1, D, E}`

Proves `CritFPTAS.SCInterp.N.i8_quad_proof : I8Stmt d Qd` (`interpolation.md:157–161`,
`sparse.md:240`) from `SCSparse.SparseS6Stmt d` and `GenStmt d Qd`, matching `SCInterpNodes.lean:147`
verbatim.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCInterp
namespace N

open Finset AH

/-! ## §1. Matrix symmetries, bounds and quadratic expansion -/

section mat

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma exH_degree_le {d : ℕ} (P : DirectedProblem V d) (l : List V) (v : V) :
    (SCForest.exH P l).degree v ≤ d + 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (SCForest.exH P l).neighborFinset v ⊆ P.GS.neighborFinset v := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact hu.1
  exact (Finset.card_le_card hsub).trans (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact P.GS_degree_le v)

private lemma KMat_nonneg (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (m : ℕ) (i j : V) : 0 ≤ SCSparse.KMat H X d par m i j := by
  classical
  unfold SCSparse.KMat
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (SCForest.N.nsum_le_kappa_nonneg d) ?_
    exact Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _

private lemma kStar_nonneg (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (m : ℕ) (i : V) : 0 ≤ SCSparse.kStar H X d par m i :=
  Finset.sum_nonneg fun _ _ => KMat_nonneg H X d par m i _

private lemma KMat_symm (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (m : ℕ) (i j : V) : SCSparse.KMat H X d par m i j = SCSparse.KMat H X d par m j i := by
  classical
  unfold SCSparse.KMat
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    congr 1
    simp only [Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun xy => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap,
      Nat.add_comm (SCForest.depth H X xy.2) (SCForest.depth H X xy.1)]
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h3, h2, h4⟩⟩

private lemma NMat_symm (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (i j : V) : SCForest.NMat H X d par i j = SCForest.NMat H X d par j i := by
  classical
  unfold SCForest.NMat
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    congr 1
    simp only [Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun xy => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Sym2.eq_swap,
      Nat.add_comm (SCForest.depth H X xy.2) (SCForest.depth H X xy.1)]
    congr 1
    exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩⟩

private lemma abs_NMat_le_KMat (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (i j : V) : |SCForest.NMat H X d par i j| ≤ SCSparse.KMat H X d par 0 i j := by
  classical
  unfold SCForest.NMat SCSparse.KMat
  split_ifs with hij
  · simp
  · have hκ : 0 ≤ (((d : ℝ) ^ 2 * (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)))⁻¹) :=
      SCForest.N.nsum_le_kappa_nonneg d
    rw [abs_mul, abs_of_nonneg hκ]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have hfilt : (univ : Finset (V × V)).filter (fun xy =>
        s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
          SCForest.treeRoot H X par xy.1 = i ∧ SCForest.treeRoot H X par xy.2 = j ∧
          0 ≤ SCForest.edgeDepth H X s(xy.1, xy.2)) =
        (univ : Finset (V × V)).filter (fun xy =>
          s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
            SCForest.treeRoot H X par xy.1 = i ∧ SCForest.treeRoot H X par xy.2 = j) := by
      ext xy; simp
    rw [hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xy _ => ?_)
    rw [abs_pow, abs_neg, abs_inv, Nat.abs_cast]

/-- Expanding the real quadratic form on `span{1, D, E}` into the six symmetric basis pairings. -/
private lemma quad_expand (Y : Finset V) (N : V → V → ℝ) (hN : ∀ i j, N i j = N j i)
    (D E : V → ℝ) {B : ℝ}
    (h11 : |∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * 1| ≤ B)
    (hDD : |∑ i ∈ Y, ∑ j ∈ Y, D i * N i j * D j| ≤ B)
    (hEE : |∑ i ∈ Y, ∑ j ∈ Y, E i * N i j * E j| ≤ B)
    (h1D : |∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * D j| ≤ B)
    (h1E : |∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * E j| ≤ B)
    (hDE : |∑ i ∈ Y, ∑ j ∈ Y, D i * N i j * E j| ≤ B)
    {α β γ : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) :
    |∑ i ∈ Y, ∑ j ∈ Y, (α + β * D i + γ * E i) * N i j * (α + β * D j + γ * E j)| ≤ 9 * B := by
  have hsym : ∀ f g : V → ℝ, ∑ i ∈ Y, ∑ j ∈ Y, f i * N i j * g j =
      ∑ i ∈ Y, ∑ j ∈ Y, g i * N i j * f j := fun f g => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hN j i]; ring
  set q11 := ∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * 1
  set qDD := ∑ i ∈ Y, ∑ j ∈ Y, D i * N i j * D j
  set qEE := ∑ i ∈ Y, ∑ j ∈ Y, E i * N i j * E j
  set q1D := ∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * D j
  set q1E := ∑ i ∈ Y, ∑ j ∈ Y, (1 : ℝ) * N i j * E j
  set qDE := ∑ i ∈ Y, ∑ j ∈ Y, D i * N i j * E j
  have hexp : ∑ i ∈ Y, ∑ j ∈ Y, (α + β * D i + γ * E i) * N i j * (α + β * D j + γ * E j) =
      α ^ 2 * q11 + β ^ 2 * qDD + γ ^ 2 * qEE +
        2 * (α * β) * q1D + 2 * (α * γ) * q1E + 2 * (β * γ) * qDE := by
    have hD1 : ∑ i ∈ Y, ∑ j ∈ Y, D i * N i j * 1 = q1D := hsym D (fun _ => 1)
    have hE1 : ∑ i ∈ Y, ∑ j ∈ Y, E i * N i j * 1 = q1E := hsym E (fun _ => 1)
    have hED : ∑ i ∈ Y, ∑ j ∈ Y, E i * N i j * D j = qDE := hsym E D
    have hpt : ∀ i j, (α + β * D i + γ * E i) * N i j * (α + β * D j + γ * E j) =
        α ^ 2 * ((1 : ℝ) * N i j * 1) + β ^ 2 * (D i * N i j * D j) +
        γ ^ 2 * (E i * N i j * E j) + (α * β) * ((1 : ℝ) * N i j * D j) +
        (α * β) * (D i * N i j * 1) + (α * γ) * ((1 : ℝ) * N i j * E j) +
        (α * γ) * (E i * N i j * 1) + (β * γ) * (D i * N i j * E j) +
        (β * γ) * (E i * N i j * D j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hD1, hE1, hED]
    ring
  have hmul1 : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb => by
    rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg b) hb
  have hterm : ∀ c q : ℝ, |c| ≤ 1 → |q| ≤ B → |c * q| ≤ B := fun c q hc hq => by
    rw [abs_mul]
    calc |c| * |q| ≤ 1 * |q| := mul_le_mul_of_nonneg_right hc (abs_nonneg q)
      _ = |q| := one_mul _
      _ ≤ B := hq
  have t1 := hterm (α ^ 2) q11 (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg α) hα) h11
  have t2 := hterm (β ^ 2) qDD (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg β) hβ) hDD
  have t3 := hterm (γ ^ 2) qEE (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg γ) hγ) hEE
  have t4 : |2 * (α * β) * q1D| ≤ 2 * B := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hterm (α * β) q1D (hmul1 α β hα hβ) h1D]
  have t5 : |2 * (α * γ) * q1E| ≤ 2 * B := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hterm (α * γ) q1E (hmul1 α γ hα hγ) h1E]
  have t6 : |2 * (β * γ) * qDE| ≤ 2 * B := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hterm (β * γ) qDE (hmul1 β γ hβ hγ) hDE]
  rw [hexp]
  have htri : ∀ a b c d e f : ℝ, |a + b + c + d + e + f| ≤
      |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f => by
    have h1 := abs_add_le (a + b + c + d + e) f
    have h2 := abs_add_le (a + b + c + d) e
    have h3 := abs_add_le (a + b + c) d
    have h4 := abs_add_le (a + b) c
    have h5 := abs_add_le a b
    linarith
  linarith [htri (α ^ 2 * q11) (β ^ 2 * qDD) (γ ^ 2 * qEE)
    (2 * (α * β) * q1D) (2 * (α * γ) * q1E) (2 * (β * γ) * qDE)]

/-- Passing from an arbitrary subset `Y ⊆ Y₀` to `Y₀` costs at most `2 C_row |X \ Y|`. -/
private lemma bilin_sub_ord (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    {Y Y₀ : Finset V} (hYY₀ : Y ⊆ Y₀) (hY₀X : Y₀ ⊆ X) (r s : V → ℝ)
    (hrs : ∀ i ∈ Y₀, |r i| ≤ 1 ∧ |s i| ≤ 1) {Crow : ℝ} (hCrow : 0 ≤ Crow)
    (hrow : ∀ i ∈ X, SCSparse.kStar H X d par 0 i ≤ Crow) :
    |(∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j) -
      (∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j)| ≤
      2 * Crow * ((X \ Y).card : ℝ) := by
  have hsplit : (∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) -
      (∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j) =
      (∑ i ∈ Y₀ \ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) +
      (∑ j ∈ Y₀ \ Y, ∑ i ∈ Y, r i * SCForest.NMat H X d par i j * s j) := by
    have h1 : ∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j =
        (∑ i ∈ Y₀ \ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) +
        (∑ i ∈ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) :=
      (Finset.sum_sdiff hYY₀).symm
    have h2 : ∑ i ∈ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j =
        (∑ i ∈ Y, ∑ j ∈ Y₀ \ Y, r i * SCForest.NMat H X d par i j * s j) +
        (∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_sdiff hYY₀).symm
    rw [h1, h2, Finset.sum_comm (s := Y) (t := Y₀ \ Y)]
    ring
  have hterm_le : ∀ i ∈ Y₀, ∀ j ∈ Y₀,
      |r i * SCForest.NMat H X d par i j * s j| ≤ SCSparse.KMat H X d par 0 i j := by
    intro i hi j hj
    rw [abs_mul, abs_mul]
    have h1 : |r i| * |SCForest.NMat H X d par i j| ≤ SCSparse.KMat H X d par 0 i j := by
      calc |r i| * |SCForest.NMat H X d par i j|
          ≤ 1 * |SCForest.NMat H X d par i j| :=
            mul_le_mul_of_nonneg_right (hrs i hi).1 (abs_nonneg _)
        _ = |SCForest.NMat H X d par i j| := one_mul _
        _ ≤ SCSparse.KMat H X d par 0 i j := abs_NMat_le_KMat H X d par i j
    calc |r i| * |SCForest.NMat H X d par i j| * |s j|
        ≤ SCSparse.KMat H X d par 0 i j * 1 :=
          mul_le_mul h1 (hrs j hj).2 (abs_nonneg _) (KMat_nonneg H X d par 0 i j)
      _ = SCSparse.KMat H X d par 0 i j := mul_one _
  have hb1 : |∑ i ∈ Y₀ \ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j| ≤
      Crow * ((Y₀ \ Y).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Y₀ \ Y, |∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j|
        ≤ ∑ _i ∈ Y₀ \ Y, Crow := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiY₀ : i ∈ Y₀ := (Finset.mem_sdiff.1 hi).1
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Y₀, |r i * SCForest.NMat H X d par i j * s j|
              ≤ ∑ j ∈ Y₀, SCSparse.KMat H X d par 0 i j :=
                Finset.sum_le_sum fun j hj => hterm_le i hiY₀ j hj
            _ ≤ ∑ j ∈ X, SCSparse.KMat H X d par 0 i j :=
                Finset.sum_le_sum_of_subset_of_nonneg hY₀X fun j _ _ =>
                  KMat_nonneg H X d par 0 i j
            _ ≤ Crow := hrow i (hY₀X hiY₀)
      _ = Crow * ((Y₀ \ Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hb2 : |∑ j ∈ Y₀ \ Y, ∑ i ∈ Y, r i * SCForest.NMat H X d par i j * s j| ≤
      Crow * ((Y₀ \ Y).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Y₀ \ Y, |∑ i ∈ Y, r i * SCForest.NMat H X d par i j * s j|
        ≤ ∑ _j ∈ Y₀ \ Y, Crow := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjY₀ : j ∈ Y₀ := (Finset.mem_sdiff.1 hj).1
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Y, |r i * SCForest.NMat H X d par i j * s j|
              ≤ ∑ i ∈ Y, SCSparse.KMat H X d par 0 j i := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [KMat_symm H X d par 0 j i]
                exact hterm_le i (hYY₀ hi) j hjY₀
            _ ≤ ∑ i ∈ X, SCSparse.KMat H X d par 0 j i :=
                Finset.sum_le_sum_of_subset_of_nonneg (hYY₀.trans hY₀X) fun i _ _ =>
                  KMat_nonneg H X d par 0 j i
            _ ≤ Crow := hrow j (hY₀X hjY₀)
      _ = Crow * ((Y₀ \ Y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : ((Y₀ \ Y).card : ℝ) ≤ ((X \ Y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff hY₀X subset_rfl)
  rw [abs_sub_comm, hsplit]
  calc _ ≤ |∑ i ∈ Y₀ \ Y, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j| +
          |∑ j ∈ Y₀ \ Y, ∑ i ∈ Y, r i * SCForest.NMat H X d par i j * s j| := abs_add_le _ _
    _ ≤ Crow * ((Y₀ \ Y).card : ℝ) + Crow * ((Y₀ \ Y).card : ℝ) := by linarith
    _ = 2 * Crow * ((Y₀ \ Y).card : ℝ) := by ring
    _ ≤ 2 * Crow * ((X \ Y).card : ℝ) := by nlinarith

end mat

/-! ## §2. Forest comparison: any BFS forest vs a canonical BFS forest -/

section forest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical BFS forest of `(H, X)` (depends only on `(H, X)`). -/
private def canonPar (H : SimpleGraph V) (X : Finset V) : V → Option V :=
  (SCForest.exists_bfsForest H X).choose

private lemma canonPar_isBFS (H : SimpleGraph V) (X : Finset V) :
    SCForest.IsBFSForest H X (canonPar H X) :=
  (SCForest.exists_bfsForest H X).choose_spec

private lemma depth_lt_card (H : SimpleGraph V) (X : Finset V) {x : V}
    (hx : SCForest.Rooted H X x) : SCForest.depth H X x < Fintype.card V := by
  obtain ⟨i, hi, p, hp⟩ := SCForest.N.nsum_le_depth_spec H X hx
  have hle : SCForest.depth H X x ≤ p.toPath.1.length :=
    Nat.sInf_le ⟨i, hi, p.toPath.1, rfl⟩
  exact lt_of_le_of_lt hle p.toPath.2.length_lt

open Classical in
/-- Vertices reachable from `a` by a walk of length `k` number at most `D ^ k`. -/
private lemma reach_walk_card_le (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℕ}
    (hdeg : ∀ v, H.degree v ≤ D) (a : V) :
    ∀ k : ℕ, ((univ : Finset V).filter (fun x => ∃ p : H.Walk a x, p.length = k)).card ≤ D ^ k
  | 0 => by
    have hsub : (univ : Finset V).filter (fun x => ∃ p : H.Walk a x, p.length = 0) ⊆ {a} := by
      intro x hx
      obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_singleton]
      exact (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm
    exact (Finset.card_le_card hsub).trans (by simp)
  | k + 1 => by
    have ih := reach_walk_card_le H hdeg a k
    set S := (univ : Finset V).filter (fun u => ∃ p : H.Walk a u, p.length = k)
    have hsub : (univ : Finset V).filter (fun x => ∃ p : H.Walk a x, p.length = k + 1) ⊆
        S.biUnion (fun u => H.neighborFinset u) := by
      intro x hx
      obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hx).2
      have hpr : p.reverse.length = k + 1 := by simp [hp]
      cases hq : p.reverse with
      | nil => simp [hq] at hpr
      | @cons _ u _ hxu q =>
        rw [hq, SimpleGraph.Walk.length_cons] at hpr
        refine Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨q.reverse, by simp; omega⟩⟩, (SimpleGraph.mem_neighborFinset H u x).2 hxu.symm⟩
    calc _ ≤ (S.biUnion (fun u => H.neighborFinset u)).card := Finset.card_le_card hsub
      _ ≤ S.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun u _ => by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
      _ ≤ D ^ k * D := Nat.mul_le_mul_right D ih
      _ = D ^ (k + 1) := (pow_succ D k).symm

/-- Elementary bound `∑_{h=1}^M h q^h ≤ q / (1 - q)^2` for `0 ≤ q < 1`. -/
private lemma sum_Icc_mul_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ h ∈ Finset.Icc 1 M, (h : ℝ) * q ^ h ≤ q / (1 - q) ^ 2 := by
  have hG : ∀ m : ℕ, (1 - q) * (∑ h ∈ Finset.Icc 1 m, q ^ h) = q - q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hmem, mul_add, ih]; ring
  have hS : ∀ m : ℕ, (1 - q) * (∑ h ∈ Finset.Icc 1 m, (h : ℝ) * q ^ h) +
      (m : ℝ) * q ^ (m + 1) = ∑ h ∈ Finset.Icc 1 m, q ^ h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert hmem, Finset.sum_insert hmem]
      push_cast
      linarith [ih, show (1 - q) * (((m : ℝ) + 1) * q ^ (m + 1)) +
        ((m : ℝ) + 1) * q ^ (m + 1 + 1) - (m : ℝ) * q ^ (m + 1) = q ^ (m + 1) by ring]
  have h1q : 0 < 1 - q := by linarith
  have hG_le : (1 - q) * (∑ h ∈ Finset.Icc 1 M, q ^ h) ≤ q := by
    rw [hG M]; linarith [pow_nonneg hq0 (M + 1)]
  have hS_le : (1 - q) * (∑ h ∈ Finset.Icc 1 M, (h : ℝ) * q ^ h) ≤ ∑ h ∈ Finset.Icc 1 M, q ^ h := by
    linarith [hS M, mul_nonneg (Nat.cast_nonneg M) (pow_nonneg hq0 (M + 1))]
  rw [le_div_iff₀ (pow_pos h1q 2)]
  nlinarith

/-- If `x` has different tree roots under two BFS forests, its `par`-arm hits a chord of `par₀`. -/
private lemma bfs_diverge_witness (H : SimpleGraph V) (X : Finset V) {par par₀ : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) (hpar₀ : SCForest.IsBFSForest H X par₀) :
    ∀ (r : ℕ) (x : V), SCForest.depth H X x = r → SCForest.Rooted H X x →
      SCForest.treeRoot H X par x ≠ SCForest.treeRoot H X par₀ x →
      ∃ (k : ℕ) (z y' : V) (p : H.Walk x z),
        k < SCForest.depth H X x ∧ p.length = k ∧
        SCForest.depth H X z + k = SCForest.depth H X x ∧
        par z = some y' ∧ par₀ z ≠ some y' ∧
        s(z, y') ∈ SCForest.chords H X par₀ ∧
        SCForest.edgeDepth H X s(z, y') + 1 = SCForest.depth H X z := by
  intro r
  induction r with
  | zero =>
    intro x h0 _ hne
    exfalso
    apply hne
    simp [SCForest.treeRoot, h0]
  | succ r ih =>
    intro x hdep hx hne
    have hxX : x ∉ X := fun h => by
      rw [SCForest.N.nsum_le_depth_root H X h] at hdep; omega
    obtain ⟨y₁, hy₁, hadj₁, hdy₁⟩ := (hpar x).1 ⟨hx, hxX⟩
    obtain ⟨y₂, hy₂, hadj₂, hdy₂⟩ := (hpar₀ x).1 ⟨hx, hxX⟩
    by_cases heq : y₁ = y₂
    · subst heq
      have hne' : SCForest.treeRoot H X par y₁ ≠ SCForest.treeRoot H X par₀ y₁ := by
        rwa [← SCForest.N.nsum_le_treeRoot_step H par hy₁ hdy₁,
          ← SCForest.N.nsum_le_treeRoot_step H par₀ hy₂ hdy₂]
      obtain ⟨k, z, y', p, hk, hplen, hdz, hpz, hp₀z, hch, hed⟩ :=
        ih y₁ (by omega) (SCForest.N.nsum_le_rooted_of_adj H X hx hadj₁) hne'
      exact ⟨k + 1, z, y', SimpleGraph.Walk.cons hadj₁ p, by omega, by simp [hplen],
        by omega, hpz, hp₀z, hch, hed⟩
    · refine ⟨0, x, y₁, SimpleGraph.Walk.nil, by omega, rfl, by omega, hy₁, ?_, ?_, ?_⟩
      · intro h; rw [hy₂, Option.some.injEq] at h; exact heq h.symm
      · classical
        rw [SCForest.chords, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (SimpleGraph.mem_edgeSet H).2 hadj₁, ?_, ?_⟩
        · intro u hu
          rcases Sym2.mem_iff.1 hu with rfl | rfl
          · exact hx
          · exact SCForest.N.nsum_le_rooted_of_adj H X hx hadj₁
        · rintro ⟨a, b, hab, hp₀a⟩
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hy₂, Option.some.injEq] at hp₀a; exact heq hp₀a.symm
          · by_cases hy₁X : y₁ ∈ X
            · have := (hpar₀ y₁).2 (Or.inl hy₁X); rw [this] at hp₀a; cases hp₀a
            · obtain ⟨w, hw, -, hdw⟩ := (hpar₀ y₁).1
                ⟨SCForest.N.nsum_le_rooted_of_adj H X hx hadj₁, hy₁X⟩
              rw [hp₀a, Option.some.injEq] at hw
              subst hw; omega
      · simp only [SCForest.edgeDepth, Sym2.lift_mk]
        omega

open Classical in
/-- Undirected chord contribution to `∑_{i,j∈Y₀} r_i N_{ij} s_j` (both orientations summed). -/
private def edgeTerm (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (Y₀ : Finset V) (r s : V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y =>
    if SCForest.treeRoot H X par x ≠ SCForest.treeRoot H X par y ∧
        SCForest.treeRoot H X par x ∈ Y₀ ∧ SCForest.treeRoot H X par y ∈ Y₀ then
      (r (SCForest.treeRoot H X par x) * s (SCForest.treeRoot H X par y) +
        r (SCForest.treeRoot H X par y) * s (SCForest.treeRoot H X par x)) *
        SCForest.N.nsum_le_sig H X d (x, y)
    else 0,
    fun x y => by
      have hs : SCForest.N.nsum_le_sig H X d (y, x) = SCForest.N.nsum_le_sig H X d (x, y) :=
        SCForest.N.nsum_le_sig_swap H X d x y
      by_cases h1 : SCForest.treeRoot H X par x = SCForest.treeRoot H X par y <;>
        by_cases h2 : SCForest.treeRoot H X par x ∈ Y₀ <;>
        by_cases h3 : SCForest.treeRoot H X par y ∈ Y₀ <;>
        simp [h1, eq_comm, h2, h3, hs, add_comm]⟩ e

/-- Express `∑_{i,j∈Y₀} r_i N_{ij} s_j` as `κ · ∑_{e ∈ chords} edgeTerm e`. -/
private lemma bilin_eq_sum_chords (H : SimpleGraph V) (X : Finset V) (d : ℕ) (par : V → Option V)
    (Y₀ : Finset V) (r s : V → ℝ) :
    ∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j =
      SCForest.N.nsum_le_kappa d * ∑ e ∈ SCForest.chords H X par, edgeTerm H X d par Y₀ r s e := by
  classical
  have hstep1 : ∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j =
      SCForest.N.nsum_le_kappa d * ∑ xy : V × V,
        if s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
            SCForest.treeRoot H X par xy.1 ≠ SCForest.treeRoot H X par xy.2 ∧
            SCForest.treeRoot H X par xy.1 ∈ Y₀ ∧ SCForest.treeRoot H X par xy.2 ∈ Y₀ then
          r (SCForest.treeRoot H X par xy.1) * s (SCForest.treeRoot H X par xy.2) *
            SCForest.N.nsum_le_sig H X d xy
        else 0 := by
    have hrhs : ∀ i ∈ Y₀, ∀ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j =
        SCForest.N.nsum_le_kappa d * ∑ xy : V × V,
          if s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
              SCForest.treeRoot H X par xy.1 = i ∧ SCForest.treeRoot H X par xy.2 = j ∧ i ≠ j then
            r i * s j * SCForest.N.nsum_le_sig H X d xy
          else 0 := by
      intro i _ j _
      unfold SCForest.NMat SCForest.N.nsum_le_kappa SCForest.N.nsum_le_sig
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, Finset.sum_filter,
          show ∀ (a b c : ℝ), a * (b * c) * s j = b * (a * s j * c) from fun _ _ _ => by ring]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hc : s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
            SCForest.treeRoot H X par xy.1 = i ∧ SCForest.treeRoot H X par xy.2 = j
        · rw [if_pos hc, if_pos ⟨hc.1, hc.2.1, hc.2.2, hij⟩]
        · have hc' : ¬ (s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
              SCForest.treeRoot H X par xy.1 = i ∧ SCForest.treeRoot H X par xy.2 = j ∧ i ≠ j) :=
            fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
          rw [if_neg hc, if_neg hc', mul_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hrhs i hi j hj]
    simp_rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s := Y₀) (t := (univ : Finset (V × V)))]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases h1 : s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
        SCForest.treeRoot H X par xy.1 ≠ SCForest.treeRoot H X par xy.2 ∧
        SCForest.treeRoot H X par xy.1 ∈ Y₀ ∧ SCForest.treeRoot H X par xy.2 ∈ Y₀
    · rw [if_pos h1]
      rw [Finset.sum_eq_single (SCForest.treeRoot H X par xy.1)]
      · rw [Finset.sum_eq_single (SCForest.treeRoot H X par xy.2)]
        · rw [if_pos ⟨h1.1, rfl, rfl, h1.2.1⟩]
        · intro j _ hj; rw [if_neg fun h => hj h.2.2.1.symm]
        · intro h; exact absurd h1.2.2.2 h
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => if_neg fun h => hi h.2.1.symm
      · intro h; exact absurd h1.2.2.1 h
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [if_neg]
      rintro ⟨hc, hri, hrj, hij⟩
      exact h1 ⟨hc, hri.symm ▸ hrj.symm ▸ hij, hri.symm ▸ hi, hrj.symm ▸ hj⟩
  rw [hstep1]
  congr 1
  set F : V × V → ℝ := fun xy =>
    if s(xy.1, xy.2) ∈ SCForest.chords H X par ∧
        SCForest.treeRoot H X par xy.1 ≠ SCForest.treeRoot H X par xy.2 ∧
        SCForest.treeRoot H X par xy.1 ∈ Y₀ ∧ SCForest.treeRoot H X par xy.2 ∈ Y₀ then
      r (SCForest.treeRoot H X par xy.1) * s (SCForest.treeRoot H X par xy.2) *
        SCForest.N.nsum_le_sig H X d xy
    else 0
  have hzero : ∑ xy : V × V, F xy =
      ∑ xy ∈ (univ : Finset (V × V)).filter (fun xy => s(xy.1, xy.2) ∈ SCForest.chords H X par),
        F xy := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hc : s(xy.1, xy.2) ∈ SCForest.chords H X par
    · rw [if_pos hc]
    · rw [if_neg hc]; simp [F, hc]
  rw [hzero, ← Finset.sum_fiberwise_of_maps_to (t := SCForest.chords H X par)
    (g := fun xy : V × V => s(xy.1, xy.2)) (fun xy hxy => (Finset.mem_filter.1 hxy).2)]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab_adj : H.Adj a b := (SCForest.N.nsum_le_chord_facts H X he).1
    have hab_ne : a ≠ b := hab_adj.ne
    have hfib : ((univ : Finset (V × V)).filter
          (fun xy => s(xy.1, xy.2) ∈ SCForest.chords H X par)).filter
          (fun xy => s(xy.1, xy.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]; exact he
    have hpair_ne : (a, b) ≠ (b, a) := fun h => hab_ne (Prod.mk.inj h).1
    rw [hfib, Finset.sum_pair hpair_ne]
    simp only [F, edgeTerm, Sym2.lift_mk, he, true_and, Sym2.eq_swap,
      SCForest.N.nsum_le_sig_swap H X d a b]
    by_cases h1 : SCForest.treeRoot H X par a = SCForest.treeRoot H X par b <;>
      by_cases h2 : SCForest.treeRoot H X par a ∈ Y₀ <;>
      by_cases h3 : SCForest.treeRoot H X par b ∈ Y₀
    · simp [h1]
    · simp [h1]
    · simp [h1]
    · simp [h1]
    · rw [if_pos ⟨h1, h2, h3⟩, if_pos ⟨Ne.symm h1, h3, h2⟩, if_pos ⟨h1, h2, h3⟩]; ring
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]

/-- Forest comparison: changing `par` to `par₀` changes `rᵀ N s` by `O(∑_h ((d+1)/d²)^h W_h(par₀))`. -/
private lemma bilin_forest_diff {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (hdeg : ∀ v, H.degree v ≤ d + 1) {par par₀ : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) (hpar₀ : SCForest.IsBFSForest H X par₀)
    (Y₀ : Finset V) (r s : V → ℝ) (hrs : ∀ i ∈ Y₀, |r i| ≤ 1 ∧ |s i| ≤ 1) :
    |(∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) -
      (∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par₀ i j * s j)| ≤
      SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) *
        ∑ h ∈ Finset.Icc 1 (Fintype.card V),
          (((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h * SCForest.crowdW H X d par₀ h := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdi0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hdi1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd1)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [bilin_eq_sum_chords H X d par Y₀ r s, bilin_eq_sum_chords H X d par₀ Y₀ r s, ← mul_sub,
    abs_mul, abs_of_nonneg (SCForest.N.nsum_le_kappa_nonneg d), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (SCForest.N.nsum_le_kappa_nonneg d)
  set C := SCForest.chords H X par ∩ SCForest.chords H X par₀
  set A := SCForest.chords H X par₀ \ SCForest.chords H X par
  set B := SCForest.chords H X par \ SCForest.chords H X par₀
  have hsplit_par : ∑ e ∈ SCForest.chords H X par, edgeTerm H X d par Y₀ r s e =
      (∑ e ∈ C, edgeTerm H X d par Y₀ r s e) + (∑ e ∈ B, edgeTerm H X d par Y₀ r s e) := by
    have hu : C ∪ B = SCForest.chords H X par := by
      ext e; simp only [C, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint C B := Finset.disjoint_left.2 fun e heC heB =>
      (Finset.mem_sdiff.1 heB).2 (Finset.mem_inter.1 heC).2
    rw [← Finset.sum_union hdisj, hu]
  have hsplit_par₀ : ∑ e ∈ SCForest.chords H X par₀, edgeTerm H X d par₀ Y₀ r s e =
      (∑ e ∈ C, edgeTerm H X d par₀ Y₀ r s e) + (∑ e ∈ A, edgeTerm H X d par₀ Y₀ r s e) := by
    have hu : C ∪ A = SCForest.chords H X par₀ := by
      ext e; simp only [C, A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint C A := Finset.disjoint_left.2 fun e heC heA =>
      (Finset.mem_sdiff.1 heA).2 (Finset.mem_inter.1 heC).1
    rw [← Finset.sum_union hdisj, hu]
  -- Bijection between `A` and `B` indexed by vertices `S` where `par` and `par₀` differ
  set S : Finset V := univ.filter (fun z => SCForest.Rooted H X z ∧ z ∉ X ∧ par z ≠ par₀ z)
  set φA : V → Sym2 V := fun z => s(z, (par z).getD z)
  set φB : V → Sym2 V := fun z => s(z, (par₀ z).getD z)
  have hS_spec : ∀ z ∈ S, ∃ y₁ y₂, par z = some y₁ ∧ par₀ z = some y₂ ∧ y₁ ≠ y₂ ∧
      H.Adj z y₁ ∧ H.Adj z y₂ ∧ SCForest.depth H X y₁ + 1 = SCForest.depth H X z ∧
      SCForest.depth H X y₂ + 1 = SCForest.depth H X z ∧
      φA z = s(z, y₁) ∧ φB z = s(z, y₂) := by
    intro z hz
    obtain ⟨hR, hzX, hne⟩ := (Finset.mem_filter.1 hz).2
    obtain ⟨y₁, hy₁, hadj₁, hdy₁⟩ := (hpar z).1 ⟨hR, hzX⟩
    obtain ⟨y₂, hy₂, hadj₂, hdy₂⟩ := (hpar₀ z).1 ⟨hR, hzX⟩
    refine ⟨y₁, y₂, hy₁, hy₂, fun h => hne (by rw [hy₁, hy₂, h]), hadj₁, hadj₂, hdy₁, hdy₂, ?_, ?_⟩
    · simp [φA, hy₁]
    · simp [φB, hy₂]
  have hφ_img : ∀ (p₁ p₂ : V → Option V), SCForest.IsBFSForest H X p₁ → SCForest.IsBFSForest H X p₂ →
      (univ.filter (fun z => SCForest.Rooted H X z ∧ z ∉ X ∧ p₁ z ≠ p₂ z)).image
          (fun z => s(z, (p₁ z).getD z)) = SCForest.chords H X p₂ \ SCForest.chords H X p₁ ∧
        Set.InjOn (fun z => s(z, (p₁ z).getD z))
          (univ.filter (fun z => SCForest.Rooted H X z ∧ z ∉ X ∧ p₁ z ≠ p₂ z)) := by
    intro p₁ p₂ hp₁ hp₂
    constructor
    · ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro ⟨z, ⟨hR, hzX, hne⟩, rfl⟩
        obtain ⟨y₁, hy₁, hadj₁, hdy₁⟩ := (hp₁ z).1 ⟨hR, hzX⟩
        obtain ⟨y₂, hy₂, -, hdy₂⟩ := (hp₂ z).1 ⟨hR, hzX⟩
        have hfe1 : SCForest.IsForestEdge p₁ s(z, (p₁ z).getD z) :=
          ⟨z, y₁, by simp [hy₁], hy₁⟩
        have hch2 : s(z, (p₁ z).getD z) ∈ SCForest.chords H X p₂ := by
          rw [SCForest.chords, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by simp [hy₁, SimpleGraph.mem_edgeSet, hadj₁], ?_, ?_⟩
          · intro u hu
            simp only [hy₁, Option.getD_some, Sym2.mem_iff] at hu
            rcases hu with rfl | rfl
            · exact hR
            · exact SCForest.N.nsum_le_rooted_of_adj H X hR hadj₁
          · rintro ⟨a, b, hab, hpa⟩
            simp only [hy₁, Option.getD_some, Sym2.eq_iff] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne (hy₁.trans hpa.symm)
            · by_cases hyX : y₁ ∈ X
              · have := (hp₂ y₁).2 (Or.inl hyX); rw [this] at hpa; cases hpa
              · obtain ⟨w, hw, -, hdw⟩ := (hp₂ y₁).1
                  ⟨SCForest.N.nsum_le_rooted_of_adj H X hR hadj₁, hyX⟩
                rw [hpa, Option.some.injEq] at hw; subst hw; omega
        refine ⟨hch2, ?_⟩
        rw [SCForest.chords, Finset.mem_filter]
        exact fun h => h.2.2.2 hfe1
      · rintro ⟨hch2, hnch1⟩
        rw [SCForest.chords, Finset.mem_filter] at hch2 hnch1
        have hfe1 : SCForest.IsForestEdge p₁ e := by
          by_contra h
          exact hnch1 ⟨Finset.mem_univ _, hch2.2.1, hch2.2.2.1, h⟩
        obtain ⟨z, y₁, rfl, hpz⟩ := hfe1
        have hRz : SCForest.Rooted H X z := hch2.2.2.1 z (Sym2.mem_mk_left z y₁)
        have hzX : z ∉ X := fun h => by
          have := (hp₁ z).2 (Or.inl h); rw [this] at hpz; cases hpz
        have hne : p₁ z ≠ p₂ z := fun h => hch2.2.2.2 ⟨z, y₁, rfl, h ▸ hpz⟩
        exact ⟨z, ⟨hRz, hzX, hne⟩, by simp [hpz]⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      obtain ⟨hR₁, hzX₁, -⟩ := (Finset.mem_filter.1 hz₁).2
      obtain ⟨hR₂, hzX₂, -⟩ := (Finset.mem_filter.1 hz₂).2
      obtain ⟨y₁, hy₁, -, hdy₁⟩ := (hp₁ z₁).1 ⟨hR₁, hzX₁⟩
      obtain ⟨y₂, hy₂, -, hdy₂⟩ := (hp₁ z₂).1 ⟨hR₂, hzX₂⟩
      simp only [hy₁, hy₂, Option.getD_some, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · omega
  have hA_img : S.image φA = A ∧ Set.InjOn φA S := hφ_img par par₀ hpar hpar₀
  have hB_img : S.image φB = B ∧ Set.InjOn φB S := by
    have hS_sym : univ.filter (fun z => SCForest.Rooted H X z ∧ z ∉ X ∧ par₀ z ≠ par z) = S := by
      ext z; simp [S, ne_comm]
    have h := hφ_img par₀ par hpar₀ hpar
    rwa [hS_sym] at h
  have hAB : (∑ e ∈ B, edgeTerm H X d par Y₀ r s e) - (∑ e ∈ A, edgeTerm H X d par₀ Y₀ r s e) =
      ∑ z ∈ S, (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)) := by
    rw [← hB_img.1, ← hA_img.1, Finset.sum_image hB_img.2, Finset.sum_image hA_img.2,
      Finset.sum_sub_distrib]
  -- Bound on a single `edgeTerm`
  have hedge_le : ∀ (p : V → Option V) (x y : V),
      |edgeTerm H X d p Y₀ r s s(x, y)| ≤ 2 * |SCForest.N.nsum_le_sig H X d (x, y)| := by
    intro p x y
    simp only [edgeTerm, Sym2.lift_mk]
    split_ifs with h
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := hrs _ h.2.1
      have h2 := hrs _ h.2.2
      have m1 : |r (SCForest.treeRoot H X p x) * s (SCForest.treeRoot H X p y)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h1.1 (abs_nonneg _) h2.2
      have m2 : |r (SCForest.treeRoot H X p y) * s (SCForest.treeRoot H X p x)| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ h2.1 (abs_nonneg _) h1.2
      linarith [abs_add_le (r (SCForest.treeRoot H X p x) * s (SCForest.treeRoot H X p y))
        (r (SCForest.treeRoot H X p y) * s (SCForest.treeRoot H X p x))]
    · simp [abs_nonneg]
  -- Part 1: common chords `e ∈ C`
  have hC_bound : |∑ e ∈ C, (edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e)| ≤
      16 * ((d : ℝ) + 1) * ∑ h ∈ Finset.Icc 1 (Fintype.card V),
        (((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h * SCForest.crowdW H X d par₀ h := by
    set C' := C.filter (fun e => edgeTerm H X d par Y₀ r s e ≠ edgeTerm H X d par₀ Y₀ r s e)
    have hC_eq : ∑ e ∈ C, (edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e) =
        ∑ e ∈ C', (edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : edgeTerm H X d par Y₀ r s e = edgeTerm H X d par₀ Y₀ r s e
      · rw [if_neg (not_not.2 h), h, sub_self]
      · rw [if_pos h]
    rw [hC_eq]
    have hC_wit : ∀ e ∈ C', ∃ hf : ℕ × Sym2 V,
        hf.1 ∈ Finset.Icc 1 (Fintype.card V) ∧
        hf.2 ∈ SCForest.chords H X par₀ ∧ SCForest.Crowded H X par₀ hf.1 hf.2 ∧
        (∃ a ∈ hf.2, ∃ x ∈ e, ∃ p : H.Walk a x, p.length = hf.1 ∨ p.length = 0) ∧
        |edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e| ≤
          4 * ((d : ℝ)⁻¹) ^ (2 * hf.1) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X hf.2) := by
      intro e he
      have heC : e ∈ C := (Finset.mem_filter.1 he).1
      have hneT : edgeTerm H X d par Y₀ r s e ≠ edgeTerm H X d par₀ Y₀ r s e :=
        (Finset.mem_filter.1 he).2
      have he_par : e ∈ SCForest.chords H X par := (Finset.mem_inter.1 heC).1
      have he_par₀ : e ∈ SCForest.chords H X par₀ := (Finset.mem_inter.1 heC).2
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hRa, hRb⟩ := SCForest.N.nsum_le_chord_facts H X he_par
        have hor : SCForest.treeRoot H X par a ≠ SCForest.treeRoot H X par₀ a ∨
            SCForest.treeRoot H X par b ≠ SCForest.treeRoot H X par₀ b := by
          by_contra h
          push Not at h
          apply hneT
          simp only [edgeTerm, Sym2.lift_mk, h.1, h.2]
        have hpick : ∃ x y : V, s(a, b) = s(x, y) ∧ H.Adj x y ∧ SCForest.Rooted H X x ∧
            SCForest.Rooted H X y ∧ SCForest.treeRoot H X par x ≠ SCForest.treeRoot H X par₀ x := by
          rcases hor with ha | hb
          · exact ⟨a, b, rfl, hadj, hRa, hRb, ha⟩
          · exact ⟨b, a, Sym2.eq_swap, hadj.symm, hRb, hRa, hb⟩
        obtain ⟨x, y, hexy, hxy, hRx, hRy, hner⟩ := hpick
        obtain ⟨k, z, y', p, hk, hplen, hdz, hpz, -, hf_ch, hfed⟩ :=
          bfs_diverge_witness H X hpar hpar₀ (SCForest.depth H X x) x rfl hRx hner
        set h := max k 1
        have hxlt : SCForest.depth H X x < Fintype.card V := depth_lt_card H X hRx
        have hhIcc : h ∈ Finset.Icc 1 (Fintype.card V) := by
          rw [Finset.mem_Icc]; exact ⟨le_max_right _ _, max_le (by omega) (by omega)⟩
        have hfe_ne : s(a, b) ≠ s(z, y') := by
          intro heq
          rw [SCForest.chords, Finset.mem_filter] at he_par
          exact he_par.2.2.2 ⟨z, y', heq, hpz⟩
        have hcrowd : SCForest.Crowded H X par₀ h s(z, y') := by
          refine ⟨s(a, b), he_par₀, hfe_ne, z, Sym2.mem_mk_left z y', x,
            hexy ▸ Sym2.mem_mk_left x y, p.reverse, ?_⟩
          simp [hplen, h]
        have hreach : ∃ u ∈ s(z, y'), ∃ v ∈ s(a, b), ∃ q : H.Walk u v,
            q.length = h ∨ q.length = 0 := by
          refine ⟨z, Sym2.mem_mk_left z y', x, hexy ▸ Sym2.mem_mk_left x y, p.reverse, ?_⟩
          simp only [SimpleGraph.Walk.length_reverse, hplen, h]
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact Or.inr rfl
          · exact Or.inl (max_eq_left hkpos).symm
        have hwt : |edgeTerm H X d par Y₀ r s s(a, b) - edgeTerm H X d par₀ Y₀ r s s(a, b)| ≤
            4 * ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z, y')) := by
          rw [hexy]
          have h1 := hedge_le par x y
          have h2 := hedge_le par₀ x y
          have hsig := SCForest.N.nsum_le_abs_sig H X hd1 hxy hRy
          have hexp_ge : 2 * h + 2 * SCForest.edgeDepth H X s(z, y') ≤ 2 * SCForest.depth H X x := by
            have : h ≤ k + 1 := by simp [h]
            omega
          have hpow : ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X x) ≤
              ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z, y')) := by
            rw [← pow_add]
            exact pow_le_pow_of_le_one hdi0 hdi1 hexp_ge
          calc _ ≤ |edgeTerm H X d par Y₀ r s s(x, y)| + |edgeTerm H X d par₀ Y₀ r s s(x, y)| :=
                abs_sub _ _
            _ ≤ 4 * |SCForest.N.nsum_le_sig H X d (x, y)| := by linarith
            _ ≤ 4 * ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X x) := by linarith
            _ ≤ 4 * (((d : ℝ)⁻¹) ^ (2 * h) *
                ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z, y'))) := by linarith
            _ = _ := by ring
        exact ⟨(h, s(z, y')), hhIcc, hf_ch, hcrowd, hreach, hwt⟩
    -- Map each `e ∈ C'` to its chosen witness `(h, f)`
    let g : Sym2 V → ℕ × Sym2 V := fun e =>
      if he : e ∈ C' then (hC_wit e he).choose else (0, e)
    have hmaps : ∀ e ∈ C', g e ∈ (Finset.Icc 1 (Fintype.card V)) ×ˢ SCForest.chords H X par₀ := by
      intro e he
      simp only [g, dif_pos he, Finset.mem_product]
      exact ⟨(hC_wit e he).choose_spec.1, (hC_wit e he).choose_spec.2.1⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    unfold SCForest.crowdW
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    by_cases hcr : SCForest.Crowded H X par₀ h f
    · rw [if_pos hcr]
      set fib := C'.filter (fun e => g e = (h, f))
      have hterm : ∀ e ∈ fib, |edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e| ≤
          4 * ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f) := by
        intro e he
        have heC' : e ∈ C' := (Finset.mem_filter.1 he).1
        have hge : g e = (h, f) := (Finset.mem_filter.1 he).2
        simp only [g, dif_pos heC'] at hge
        have hsp := (hC_wit e heC').choose_spec.2.2.2.2
        rwa [hge] at hsp
      have hcard_fib : fib.card ≤ 4 * (d + 1) * (d + 1) ^ h := by
        induction f using Sym2.ind with
        | _ a₁ a₂ =>
          set R₁ := (univ : Finset V).filter (fun x => ∃ p : H.Walk a₁ x, p.length = h)
          set R₂ := (univ : Finset V).filter (fun x => ∃ p : H.Walk a₂ x, p.length = h)
          set R₀ := ({a₁, a₂} : Finset V)
          set Xset := R₁ ∪ R₂ ∪ R₀
          have hfib_sub : fib ⊆ Xset.biUnion (fun x => (H.neighborFinset x).image (fun y => s(x, y))) := by
            intro e he
            have heC' : e ∈ C' := (Finset.mem_filter.1 he).1
            have hge : g e = (h, s(a₁, a₂)) := (Finset.mem_filter.1 he).2
            simp only [g, dif_pos heC'] at hge
            have hrch := (hC_wit e heC').choose_spec.2.2.2.1
            rw [hge] at hrch
            obtain ⟨a, ha, x, hx, p, hp⟩ := hrch
            have heH : e ∈ H.edgeSet := by
              have := (Finset.mem_inter.1 (Finset.mem_filter.1 heC').1).1
              exact (Finset.mem_filter.1 this).2.1
            obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
            have hxy : H.Adj x y := (SimpleGraph.mem_edgeSet H).1 heH
            have hxX : x ∈ Xset := by
              simp only [Xset, R₁, R₂, R₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, Finset.mem_singleton]
              rcases Sym2.mem_iff.1 ha with rfl | rfl
              · rcases hp with hp | hp
                · exact Or.inl (Or.inl ⟨p, hp⟩)
                · exact Or.inr (Or.inl (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm)
              · rcases hp with hp | hp
                · exact Or.inl (Or.inr ⟨p, hp⟩)
                · exact Or.inr (Or.inr (SimpleGraph.Walk.eq_of_length_eq_zero hp).symm)
            exact Finset.mem_biUnion.2 ⟨x, hxX, Finset.mem_image.2
              ⟨y, (SimpleGraph.mem_neighborFinset H x y).2 hxy, rfl⟩⟩
          have hXcard : Xset.card ≤ 4 * (d + 1) ^ h := by
            have h1 : R₁.card ≤ (d + 1) ^ h := reach_walk_card_le H hdeg a₁ h
            have h2 : R₂.card ≤ (d + 1) ^ h := reach_walk_card_le H hdeg a₂ h
            have h0 : R₀.card ≤ 2 := Finset.card_le_two
            have hp1 : 1 ≤ (d + 1) ^ h := Nat.one_le_pow h (d + 1) (by omega)
            have hu1 : Xset.card ≤ R₁.card + R₂.card + R₀.card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
            omega
          calc fib.card ≤ (Xset.biUnion fun x => (H.neighborFinset x).image (fun y => s(x, y))).card :=
                Finset.card_le_card hfib_sub
            _ ≤ Xset.card * (d + 1) := Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
                (Finset.card_image_le).trans (by
                  rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg x)
            _ ≤ 4 * (d + 1) ^ h * (d + 1) := Nat.mul_le_mul_right _ hXcard
            _ = 4 * (d + 1) * (d + 1) ^ h := by ring
      calc ∑ e ∈ fib, |edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e|
          ≤ ∑ _e ∈ fib, (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := Finset.sum_le_sum hterm
        _ = (fib.card : ℝ) * (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((4 * (d + 1) * (d + 1) ^ h : ℕ) : ℝ) * (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
        _ = 16 * ((d : ℝ) + 1) * ((((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := by
            push_cast
            rw [div_pow, inv_pow, ← pow_mul, mul_comm 2 h, pow_mul, div_eq_mul_inv]
            ring
    · rw [if_neg hcr, mul_zero, mul_zero]
      have hempty : C'.filter (fun e => g e = (h, f)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e heC' hge
        simp only [g, dif_pos heC'] at hge
        have hcr' := (hC_wit e heC').choose_spec.2.2.1
        rw [hge] at hcr'
        exact hcr hcr'
      rw [hempty, Finset.sum_empty]
  -- Part 2: swapped forest/chord edges `z ∈ S`
  have hS_bound : |∑ z ∈ S, (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z))| ≤
      8 * ∑ h ∈ Finset.Icc 1 (Fintype.card V),
        (((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h * SCForest.crowdW H X d par₀ h := by
    set S' := S.filter (fun z => edgeTerm H X d par Y₀ r s (φB z) ≠ edgeTerm H X d par₀ Y₀ r s (φA z))
    have hS_eq : ∑ z ∈ S, (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)) =
        ∑ z ∈ S', (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)) := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : edgeTerm H X d par Y₀ r s (φB z) = edgeTerm H X d par₀ Y₀ r s (φA z)
      · rw [if_neg (not_not.2 h), h, sub_self]
      · rw [if_pos h]
    rw [hS_eq]
    have hS_wit : ∀ z ∈ S', ∃ hf : ℕ × Sym2 V,
        hf.1 ∈ Finset.Icc 1 (Fintype.card V) ∧
        hf.2 ∈ SCForest.chords H X par₀ ∧ SCForest.Crowded H X par₀ hf.1 hf.2 ∧
        (∃ a ∈ hf.2, ∃ p : H.Walk a z, p.length = hf.1) ∧
        |edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)| ≤
          4 * ((d : ℝ)⁻¹) ^ (2 * hf.1) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X hf.2) := by
      intro z hz
      have hzS : z ∈ S := (Finset.mem_filter.1 hz).1
      have hneT : edgeTerm H X d par Y₀ r s (φB z) ≠ edgeTerm H X d par₀ Y₀ r s (φA z) :=
        (Finset.mem_filter.1 hz).2
      have hRz : SCForest.Rooted H X z := (Finset.mem_filter.1 hzS).2.1
      obtain ⟨y₁, y₂, hy₁, hy₂, -, hadj₁, hadj₂, hdy₁, hdy₂, hφA, hφB⟩ := hS_spec z hzS
      have hr_z1 : SCForest.treeRoot H X par z = SCForest.treeRoot H X par y₁ :=
        SCForest.N.nsum_le_treeRoot_step H par hy₁ hdy₁
      have hr_z2 : SCForest.treeRoot H X par₀ z = SCForest.treeRoot H X par₀ y₂ :=
        SCForest.N.nsum_le_treeRoot_step H par₀ hy₂ hdy₂
      have hsig_eq : SCForest.N.nsum_le_sig H X d (z, y₂) = SCForest.N.nsum_le_sig H X d (z, y₁) := by
        unfold SCForest.N.nsum_le_sig; dsimp only; congr 1; omega
      have hor : SCForest.treeRoot H X par y₁ ≠ SCForest.treeRoot H X par₀ y₁ ∨
          SCForest.treeRoot H X par y₂ ≠ SCForest.treeRoot H X par₀ y₂ := by
        by_contra h
        push Not at h
        apply hneT
        rw [hφB, hφA]
        simp only [edgeTerm, Sym2.lift_mk, hr_z1, hr_z2, h.1, h.2, hsig_eq]
        by_cases h1 : SCForest.treeRoot H X par₀ y₁ = SCForest.treeRoot H X par₀ y₂ <;>
          by_cases h2 : SCForest.treeRoot H X par₀ y₁ ∈ Y₀ <;>
          by_cases h3 : SCForest.treeRoot H X par₀ y₂ ∈ Y₀ <;>
          simp [h1, eq_comm, h2, h3, add_comm]
      have hpick : ∃ u : V, H.Adj z u ∧ SCForest.depth H X u + 1 = SCForest.depth H X z ∧
          SCForest.Rooted H X u ∧ SCForest.treeRoot H X par u ≠ SCForest.treeRoot H X par₀ u := by
        rcases hor with h1 | h2
        · exact ⟨y₁, hadj₁, hdy₁, SCForest.N.nsum_le_rooted_of_adj H X hRz hadj₁, h1⟩
        · exact ⟨y₂, hadj₂, hdy₂, SCForest.N.nsum_le_rooted_of_adj H X hRz hadj₂, h2⟩
      obtain ⟨u, hzu, hdu, hRu, hner⟩ := hpick
      obtain ⟨k, z', y', p, hk, hplen, hdz', -, -, hf_ch, hfed⟩ :=
        bfs_diverge_witness H X hpar hpar₀ (SCForest.depth H X u) u rfl hRu hner
      set h := k + 1
      have hzlt : SCForest.depth H X z < Fintype.card V := depth_lt_card H X hRz
      have hhIcc : h ∈ Finset.Icc 1 (Fintype.card V) := by
        rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
      have hφA_ch : φA z ∈ SCForest.chords H X par₀ := by
        have hmemA : φA z ∈ A := by rw [← hA_img.1]; exact Finset.mem_image_of_mem φA hzS
        exact (Finset.mem_sdiff.1 hmemA).1
      have hφA_ed : SCForest.edgeDepth H X (φA z) = SCForest.depth H X y₁ := by
        rw [hφA]; simp only [SCForest.edgeDepth, Sym2.lift_mk]; omega
      have hne_f : φA z ≠ s(z', y') := by
        intro heq
        have := congrArg (SCForest.edgeDepth H X) heq
        omega
      let q : H.Walk z z' := SimpleGraph.Walk.cons hzu p
      have hqlen : q.length = h := by simp [q, hplen, h]
      have hcrowd : SCForest.Crowded H X par₀ h s(z', y') :=
        ⟨φA z, hφA_ch, hne_f, z', Sym2.mem_mk_left z' y', z,
          hφA ▸ Sym2.mem_mk_left z y₁, q.reverse, by simp [hqlen]⟩
      have hwt : |edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)| ≤
          4 * ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z', y')) := by
        rw [hφB, hφA]
        have h1 := hedge_le par z y₂
        have h2 := hedge_le par₀ z y₁
        have hsig1 := SCForest.N.nsum_le_abs_sig H X hd1 hadj₁
          (SCForest.N.nsum_le_rooted_of_adj H X hRz hadj₁)
        have hsig2 := SCForest.N.nsum_le_abs_sig H X hd1 hadj₂
          (SCForest.N.nsum_le_rooted_of_adj H X hRz hadj₂)
        have hexp_ge : 2 * h + 2 * SCForest.edgeDepth H X s(z', y') ≤ 2 * SCForest.depth H X z := by
          omega
        have hpow : ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X z) ≤
            ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z', y')) := by
          rw [← pow_add]; exact pow_le_pow_of_le_one hdi0 hdi1 hexp_ge
        calc _ ≤ |edgeTerm H X d par Y₀ r s s(z, y₂)| + |edgeTerm H X d par₀ Y₀ r s s(z, y₁)| :=
              abs_sub _ _
          _ ≤ 4 * ((d : ℝ)⁻¹) ^ (2 * SCForest.depth H X z) := by linarith
          _ ≤ 4 * (((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X s(z', y'))) := by linarith
          _ = _ := by ring
      exact ⟨(h, s(z', y')), hhIcc, hf_ch, hcrowd,
        ⟨z', Sym2.mem_mk_left z' y', q.reverse, by simp [hqlen]⟩, hwt⟩
    let g : V → ℕ × Sym2 V := fun z =>
      if hz : z ∈ S' then (hS_wit z hz).choose else (0, s(z, z))
    have hmaps : ∀ z ∈ S', g z ∈ (Finset.Icc 1 (Fintype.card V)) ×ˢ SCForest.chords H X par₀ := by
      intro z hz
      simp only [g, dif_pos hz, Finset.mem_product]
      exact ⟨(hS_wit z hz).choose_spec.1, (hS_wit z hz).choose_spec.2.1⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    unfold SCForest.crowdW
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    by_cases hcr : SCForest.Crowded H X par₀ h f
    · rw [if_pos hcr]
      set fib := S'.filter (fun z => g z = (h, f))
      have hterm : ∀ z ∈ fib, |edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)| ≤
          4 * ((d : ℝ)⁻¹) ^ (2 * h) * ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f) := by
        intro z hz
        have hzS' : z ∈ S' := (Finset.mem_filter.1 hz).1
        have hgz : g z = (h, f) := (Finset.mem_filter.1 hz).2
        simp only [g, dif_pos hzS'] at hgz
        have hsp := (hS_wit z hzS').choose_spec.2.2.2.2
        rwa [hgz] at hsp
      have hcard_fib : fib.card ≤ 2 * (d + 1) ^ h := by
        induction f using Sym2.ind with
        | _ a₁ a₂ =>
          set R₁ := (univ : Finset V).filter (fun z => ∃ p : H.Walk a₁ z, p.length = h)
          set R₂ := (univ : Finset V).filter (fun z => ∃ p : H.Walk a₂ z, p.length = h)
          have hsub : fib ⊆ R₁ ∪ R₂ := by
            intro z hz
            have hzS' : z ∈ S' := (Finset.mem_filter.1 hz).1
            have hgz : g z = (h, s(a₁, a₂)) := (Finset.mem_filter.1 hz).2
            simp only [g, dif_pos hzS'] at hgz
            have hrch := (hS_wit z hzS').choose_spec.2.2.2.1
            rw [hgz] at hrch
            obtain ⟨a, ha, p, hp⟩ := hrch
            simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Sym2.mem_iff.1 ha with rfl | rfl
            · exact Or.inl ⟨p, hp⟩
            · exact Or.inr ⟨p, hp⟩
          calc fib.card ≤ (R₁ ∪ R₂).card := Finset.card_le_card hsub
            _ ≤ R₁.card + R₂.card := Finset.card_union_le _ _
            _ ≤ (d + 1) ^ h + (d + 1) ^ h :=
                Nat.add_le_add (reach_walk_card_le H hdeg a₁ h) (reach_walk_card_le H hdeg a₂ h)
            _ = 2 * (d + 1) ^ h := by ring
      calc ∑ z ∈ fib, |edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)|
          ≤ ∑ _z ∈ fib, (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := Finset.sum_le_sum hterm
        _ = (fib.card : ℝ) * (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * (d + 1) ^ h : ℕ) : ℝ) * (4 * ((d : ℝ)⁻¹) ^ (2 * h) *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
        _ = 8 * ((((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h *
              ((d : ℝ)⁻¹) ^ (2 * SCForest.edgeDepth H X f)) := by
            push_cast
            rw [div_pow, inv_pow, ← pow_mul, mul_comm 2 h, pow_mul, div_eq_mul_inv]
            ring
    · rw [if_neg hcr, mul_zero, mul_zero]
      have hempty : S'.filter (fun z => g z = (h, f)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro z hzS' hgz
        simp only [g, dif_pos hzS'] at hgz
        have hcr' := (hS_wit z hzS').choose_spec.2.2.1
        rw [hgz] at hcr'
        exact hcr hcr'
      rw [hempty, Finset.sum_empty]
  -- Combine Parts 1 and 2
  have hcomb : (∑ e ∈ SCForest.chords H X par, edgeTerm H X d par Y₀ r s e) -
      (∑ e ∈ SCForest.chords H X par₀, edgeTerm H X d par₀ Y₀ r s e) =
      (∑ e ∈ C, (edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e)) +
      (∑ z ∈ S, (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z))) := by
    rw [hsplit_par, hsplit_par₀, Finset.sum_sub_distrib]
    linarith [hAB]
  rw [hcomb]
  have htri := abs_add_le
    (∑ e ∈ C, (edgeTerm H X d par Y₀ r s e - edgeTerm H X d par₀ Y₀ r s e))
    (∑ z ∈ S, (edgeTerm H X d par Y₀ r s (φB z) - edgeTerm H X d par₀ Y₀ r s (φA z)))
  linarith

private lemma bilin_forest_diff_Z {d : ℕ} (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj]
    (X : Finset V) (hdeg : ∀ v, H.degree v ≤ d + 1) {par par₀ : V → Option V}
    (hpar : SCForest.IsBFSForest H X par) (hpar₀ : SCForest.IsBFSForest H X par₀)
    (Y₀ : Finset V) (r s : V → ℝ) (hrs : ∀ i ∈ Y₀, |r i| ≤ 1 ∧ |s i| ≤ 1)
    {C₂ Z : ℝ} (hC₂ : 0 ≤ C₂) (hZ : 0 ≤ Z)
    (hW : ∀ h : ℕ, 1 ≤ h → SCForest.crowdW H X d par₀ h ≤ C₂ * h * Z) :
    |(∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par i j * s j) -
      (∑ i ∈ Y₀, ∑ j ∈ Y₀, r i * SCForest.NMat H X d par₀ i j * s j)| ≤
      12 * SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) * C₂ * Z := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_le : ((d : ℝ) + 1) / (d : ℝ) ^ 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq_nn : 0 ≤ ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by positivity
  have hsum : ∑ h ∈ Finset.Icc 1 (Fintype.card V),
      (((d : ℝ) + 1) / (d : ℝ) ^ 2) ^ h * SCForest.crowdW H X d par₀ h ≤
      12 * C₂ * Z := by
    calc _ ≤ ∑ h ∈ Finset.Icc 1 (Fintype.card V), (3 / 4 : ℝ) ^ h * (C₂ * (h : ℝ) * Z) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : 1 ≤ h := (Finset.mem_Icc.1 hh).1
          exact mul_le_mul (pow_le_pow_left₀ hq_nn hq_le h) (hW h hh1)
            (SCForest.crowdW_nonneg H X d par₀ h) (by positivity)
      _ = C₂ * Z * ∑ h ∈ Finset.Icc 1 (Fintype.card V), (h : ℝ) * (3 / 4 : ℝ) ^ h := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ C₂ * Z * ((3 / 4 : ℝ) / (1 - 3 / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_Icc_mul_geom_le (by norm_num) (by norm_num) _)
            (mul_nonneg hC₂ hZ)
      _ = 12 * C₂ * Z := by ring
  have hdiff := bilin_forest_diff hd H X hdeg hpar hpar₀ Y₀ r s hrs
  have hfac_nn : 0 ≤ SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) :=
    mul_nonneg (SCForest.N.nsum_le_kappa_nonneg d) (by positivity)
  calc _ ≤ SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) * (12 * C₂ * Z) :=
        hdiff.trans (mul_le_mul_of_nonneg_left hsum hfac_nn)
    _ = 12 * SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) * C₂ * Z := by ring

end forest

/-! ## §3. Canonical word, ordinary root owner/slot data, and pivot assignment -/

section orddata

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Canonical word with prescribed chosen slots `c`. -/
private def wOfC {t : ℕ} (c : Fin t → Fin d) : Word d t := fun j => (1, c j)

private lemma chosenSeq_wOfC {t : ℕ} (c : Fin t → Fin d) : chosenSeq (wOfC c) = c := by
  funext j; simp [chosenSeq, wOfC]

private lemma slotsTo_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w')
    (k : Fin t) (v : V) : slotsTo P w k v = slotsTo P w' k v := by
  unfold slotsTo
  rw [sideSlots_congr h k]
  exact Finset.filter_congr fun s _ => by rw [slotAt_congr P h k s]

private lemma bareLiveP_congr {t : ℕ} {w w' : Word d t} (h : chosenSeq w = chosenSeq w') :
    P.bareLiveP t w ↔ P.bareLiveP t w' := by
  unfold DirectedProblem.bareLiveP
  rw [bareRun_congr P h]

/-- Every ordinary root has a unique chronological departure and side slot. -/
private lemma unique_owner_slot {t : ℕ} (w : Word d t) {i : V} (hi : i ∈ ordRoots P w) :
    ∃ (k : Fin t) (s : Fin d),
      slotsTo P w k i = {s} ∧ (∀ k' : Fin t, k' ≠ k → slotsTo P w k' i = ∅) := by
  have hsum : ∑ k : Fin t, (slotsTo P w k i).card = 1 := (Finset.mem_filter.1 hi).2.1
  have hne : ∃ k : Fin t, (slotsTo P w k i).card ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun k _ => h k] at hsum
    omega
  obtain ⟨k₀, hk₀⟩ := hne
  have hsplit : ∑ k : Fin t, (slotsTo P w k i).card =
      (slotsTo P w k₀ i).card + ∑ k ∈ univ.erase k₀, (slotsTo P w k i).card :=
    (Finset.add_sum_erase _ _ (mem_univ k₀)).symm
  rw [hsum] at hsplit
  have hk₀_card : (slotsTo P w k₀ i).card = 1 := by omega
  have hrest_zero : ∑ k ∈ univ.erase k₀, (slotsTo P w k i).card = 0 := by omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hk₀_card
  refine ⟨k₀, s, hs, fun k' hk' => ?_⟩
  have hc0 : (slotsTo P w k' i).card = 0 :=
    (Finset.sum_eq_zero_iff.1 hrest_zero) k' (mem_erase.2 ⟨hk', mem_univ k'⟩)
  exact Finset.card_eq_zero.1 hc0

/-- Chronological owner departure `k(i)` of an ordinary root `i` (function of `c = chosenSeq w`). -/
private def ordChrC {t : ℕ} (c : Fin t → Fin d) (i : V) : Option (Fin t) :=
  if h : i ∈ ordRoots P (wOfC c) then some (unique_owner_slot P (wOfC c) h).choose else none

/-- Word-index owner `j(i) = Fin.rev k(i)` of an ordinary root `i` (fallback `0` off `ordRoots`). -/
private def ordWordIdxC {t : ℕ} (c : Fin t → Fin d) (i : V) : Option (Fin t) :=
  (ordChrC P c i).map Fin.rev

/-- Unique side slot `s(i)` of an ordinary root `i` (function of `c = chosenSeq w`). -/
private def ordSlotC {t : ℕ} (c : Fin t → Fin d) (i : V) : Option (Fin d) :=
  if h : i ∈ ordRoots P (wOfC c) then
    some (unique_owner_slot P (wOfC c) h).choose_spec.choose
  else none

private lemma ordData_spec {t : ℕ} {w : Word d t} {i : V} (hi : i ∈ ordRoots P w) :
    ∃ (k : Fin t) (s : Fin d),
      ordChrC P (chosenSeq w) i = some k ∧
      ordWordIdxC P (chosenSeq w) i = some (Fin.rev k) ∧
      ordSlotC P (chosenSeq w) i = some s ∧
      slotsTo P w k i = {s} ∧
      (∀ k' : Fin t, k' ≠ k → slotsTo P w k' i = ∅) ∧
      s ≠ chosenSeq w (Fin.rev k) ∧
      slotAt P w k s = some i := by
  have hcongr : chosenSeq w = chosenSeq (wOfC (chosenSeq w)) := (chosenSeq_wOfC (chosenSeq w)).symm
  have hi0 : i ∈ ordRoots P (wOfC (chosenSeq w)) := by rwa [← ordRoots_congr P hcongr]
  set k := (unique_owner_slot P (wOfC (chosenSeq w)) hi0).choose
  set s := (unique_owner_slot P (wOfC (chosenSeq w)) hi0).choose_spec.choose
  have hsp := (unique_owner_slot P (wOfC (chosenSeq w)) hi0).choose_spec.choose_spec
  have hsl : slotsTo P w k i = {s} := by rw [slotsTo_congr P hcongr k i]; exact hsp.1
  have hsmem : s ∈ slotsTo P w k i := by rw [hsl]; exact mem_singleton_self s
  have hside : s ∈ sideSlots (letterAt w k) := (Finset.mem_filter.1 hsmem).1
  have hslot : slotAt P w k s = some i := (Finset.mem_filter.1 hsmem).2
  have hsne : s ≠ chosenSeq w (Fin.rev k) := (Finset.mem_filter.1 hside).2
  refine ⟨k, s, by simp [ordChrC, hi0, k], by simp [ordWordIdxC, ordChrC, hi0, k],
    by simp [ordSlotC, hi0, s], hsl, fun k' hk' => ?_, hsne, hslot⟩
  rw [slotsTo_congr P hcongr k' i]; exact hsp.2 k' hk'

/-- At each word departure `j`, at most `d` ordinary roots are owned by `j`. -/
private lemma ord_fiber_card_le {t : ℕ} (c : Fin t → Fin d) (j : Fin t) :
    ((ordRoots P (wOfC c)).filter (fun i => ordWordIdxC P c i = some j)).card ≤ d := by
  set F := (ordRoots P (wOfC c)).filter (fun i => ordWordIdxC P c i = some j)
  have hcard_d : (univ : Finset (Fin d)).card = d := by simp
  rw [← hcard_d]
  refine Finset.card_le_card_of_injOn
    (fun i => (ordSlotC P c i).getD ⟨0, by
      have : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        exact Fin.elim0 (c j)
      exact this⟩)
    (fun _ _ => mem_univ _) ?_
  intro i₁ hi₁ i₂ hi₂ heq
  have h1 : i₁ ∈ ordRoots P (wOfC c) := (Finset.mem_filter.1 hi₁).1
  have h2 : i₂ ∈ ordRoots P (wOfC c) := (Finset.mem_filter.1 hi₂).1
  have hj1 : ordWordIdxC P c i₁ = some j := (Finset.mem_filter.1 hi₁).2
  have hj2 : ordWordIdxC P c i₂ = some j := (Finset.mem_filter.1 hi₂).2
  obtain ⟨k₁, s₁, -, hw1, hs1, -, -, -, hsl1⟩ := ordData_spec P h1
  obtain ⟨k₂, s₂, -, hw2, hs2, -, -, -, hsl2⟩ := ordData_spec P h2
  rw [chosenSeq_wOfC] at hw1 hs1 hw2 hs2
  rw [hw1, Option.some.injEq] at hj1
  rw [hw2, Option.some.injEq] at hj2
  have hk : k₁ = k₂ := Fin.rev_injective (hj1.trans hj2.symm)
  simp only [hs1, hs2, Option.getD_some] at heq
  subst hk heq
  rw [hsl1, Option.some.injEq] at hsl2
  exact hsl2

/-- Every chronological departure of a bare-live word has its pivot in `barePath` and in `P.S`. -/
private lemma bareAt_mem_barePath :
    ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w → ∀ k : Fin t,
      ∃ bs : BareState V, bareAt P w k = some bs ∧
        bs.cur ∈ (SCGreen.barePath P w).toFinset ∧ bs.cur ∈ P.S
  | 0, _, _, k => k.elim0
  | t + 1, w, hw, k => by
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
    have hbind : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := hbs
    obtain ⟨bs0, hb0, -⟩ := Option.bind_eq_some_iff.1 hbind
    have htail : P.bareLiveP t (Fin.tail w) := by
      show (P.bareRun (Fin.tail w)).isSome = true; rw [hb0]; rfl
    have hbp : SCGreen.barePath P w = bs.cur :: SCGreen.barePath P (Fin.tail w) := by
      simp only [SCGreen.barePath, hbs]
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · obtain ⟨hcv0, hvS0⟩ := P.bdc_inv (Fin.tail w) bs0 hb0
      obtain ⟨-, -, hhead0, -, -, -⟩ := SCGreen.bare_path_mass_spec P (Fin.tail w) bs0 hb0
      refine ⟨bs0, by rw [AH.bareAt_last, hb0], ?_, hvS0 hcv0⟩
      rw [hbp, List.mem_toFinset]
      exact List.mem_cons_of_mem _ (List.mem_of_head? hhead0)
    · obtain ⟨bsk, hbak, hmem, hS⟩ := bareAt_mem_barePath (Fin.tail w) htail k'
      refine ⟨bsk, by rw [AH.bareAt_castSucc, hbak], ?_, hS⟩
      rw [hbp, List.mem_toFinset]
      exact List.mem_cons_of_mem _ (List.mem_toFinset.1 hmem)

/-- An admissible root-to-pivot assignment that sends every ordinary root to its owner pivot. -/
private lemma exists_ord_assignment {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) :
    ∃ asg : V → V,
      SCForest.IsAssignment P.GS (SCGreen.barePath P w).toFinset
        (SCForest.exX P (SCGreen.barePath P w)) asg ∧
      ∀ i ∈ ordRoots P w, ∀ k : Fin t, ordChrC P (chosenSeq w) i = some k →
        asg i = pivAt P w k := by
  classical
  obtain ⟨asg₀, hasg₀⟩ := SCForest.exists_assignment P (SCGreen.barePath P w).toFinset
  refine ⟨fun i => match ordChrC P (chosenSeq w) i with
      | some k => pivAt P w k
      | none => asg₀ i, ?_, ?_⟩
  · intro i hi
    by_cases hord : i ∈ ordRoots P w
    · obtain ⟨k, s, hk, -, -, -, -, -, hslot⟩ := ordData_spec P hord
      simp only [hk]
      obtain ⟨bs, hba, hbp, hbsS⟩ := bareAt_mem_barePath P w hw k
      have hpiv : pivAt P w k = bs.cur := by unfold pivAt; rw [hba]
      rw [hpiv]
      unfold slotAt at hslot
      rw [hba] at hslot
      have hadjG : P.G.Adj bs.cur i := (P.slot_adj _ _ _ _ hslot).1
      have hiS : i ∈ P.S := by
        obtain ⟨-, v, -, hadj⟩ := (Finset.mem_filter.1 hi).2
        exact hadj.2.2
      exact ⟨hbp, hadjG, hbsS, hiS⟩
    · have hnone : ordChrC P (chosenSeq w) i = none := by
        have hcongr : chosenSeq w = chosenSeq (wOfC (chosenSeq w)) :=
          (chosenSeq_wOfC (chosenSeq w)).symm
        have hord0 : i ∉ ordRoots P (wOfC (chosenSeq w)) := by
          rwa [← ordRoots_congr P hcongr]
        simp [ordChrC, hord0]
      simp only [hnone]
      exact hasg₀ i hi
  · intro i _ k hk
    simp only [hk]

end orddata

/-! ## §4. Conditional product measure, expectations and McDiarmid -/

section prob

/-- One departure's random outcome `(ρ_j, M_j)` given the chosen slot `c_j`. -/
private abbrev StepOut (d m : ℕ) := Fin m × (Fin d → Bool)

/-- Conditional law of `(ρ_j, M_j)` given the chosen slot `c` (`interpolation.md:11`). -/
private def condStepW {d m : ℕ} (Qd : Quadrature d m) (c : Fin d) (a : StepOut d m) : ℝ :=
  Qd.mass a.1 * (if a.2 c then 0 else 1) *
    ∏ s ∈ univ.erase c, (if a.2 s then Qd.node a.1 else 1 - Qd.node a.1)

private lemma genW_eq_inv_mul_condStepW {d m : ℕ} (Qd : Quadrature d m) (c : Fin d)
    (l : Fin m) (M : Fin d → Bool) :
    genW Qd c l M = (d : ℝ)⁻¹ * condStepW Qd c (l, M) := by
  unfold genW condStepW; ring

private lemma condStepW_nonneg {d m : ℕ} (Qd : Quadrature d m) (c : Fin d) (a : StepOut d m) :
    0 ≤ condStepW Qd c a := by
  unfold condStepW
  have hm := (Qd.mass_pos a.1).le
  have hn := Qd.node_mem a.1
  have h1 : (0 : ℝ) ≤ if a.2 c then 0 else 1 := by split_ifs <;> norm_num
  have h2 : 0 ≤ ∏ s ∈ univ.erase c, (if a.2 s then Qd.node a.1 else 1 - Qd.node a.1) :=
    Finset.prod_nonneg fun s _ => by split_ifs <;> linarith
  exact mul_nonneg (mul_nonneg hm h1) h2

private lemma sum_bool_prod {d : ℕ} (f : Fin d → Bool → ℝ) :
    ∑ M : Fin d → Bool, ∏ s : Fin d, f s (M s) = ∏ s : Fin d, (f s false + f s true) := by
  rw [← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool, add_comm]

private lemma sum_mark_weight {d : ℕ} (c : Fin d) (r : ℝ) :
    ∑ M : Fin d → Bool, (if M c then 0 else 1) *
        ∏ s ∈ univ.erase c, (if M s then r else 1 - r) = 1 := by
  have heq : ∀ M : Fin d → Bool, (if M c then 0 else 1) *
        ∏ s ∈ univ.erase c, (if M s then r else 1 - r) =
      ∏ s : Fin d, (if s = c then (if M s then (0 : ℝ) else 1)
        else (if M s then r else 1 - r)) := fun M => by
    rw [← Finset.mul_prod_erase univ _ (mem_univ c)]
    simp only [↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun s hs => by rw [if_neg (Finset.mem_erase.1 hs).1]
  simp_rw [heq]
  rw [sum_bool_prod (fun s b => if s = c then (if b then (0 : ℝ) else 1)
    else (if b then r else 1 - r))]
  refine Finset.prod_eq_one fun s _ => ?_
  by_cases hsc : s = c <;> simp [hsc]

private lemma condStepW_sum {d m : ℕ} (Qd : Quadrature d m) (c : Fin d) :
    ∑ a : StepOut d m, condStepW Qd c a = 1 := by
  rw [Fintype.sum_prod_type]
  have he : ∀ l : Fin m, ∑ M : Fin d → Bool, condStepW Qd c (l, M) = Qd.mass l := fun l => by
    unfold condStepW
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_mark_weight c (Qd.node l), mul_one]
  simp_rw [he]
  have h0 := Qd.exact 0 (Nat.zero_le _)
  simpa using h0

/-- The three basis direction kinds: constant `1`, `D`, and `E`. -/
private inductive DirKind | one | dirD | dirE

private def evalDir {d m : ℕ} (k : DirKind) (Qd : Quadrature d m) (a : StepOut d m)
    (s : Fin d) : ℝ :=
  match k with
  | .one => 1
  | .dirD => Qd.node a.1 - p0 d
  | .dirE => (if a.2 s then 1 else 0) - Qd.node a.1

private def meanDir (k : DirKind) (d : ℕ) : ℝ :=
  match k with
  | .one => 1
  | .dirD => 1 / 2 - p0 d
  | .dirE => 0

private lemma abs_evalDir_le_one {d m : ℕ} (hd : 2 ≤ d) (k : DirKind) (Qd : Quadrature d m)
    (a : StepOut d m) (s : Fin d) : |evalDir k Qd a s| ≤ 1 := by
  have hn := Qd.node_mem a.1
  have hp0_pos : 0 < p0 d := by unfold p0; positivity
  have hp0_lt : p0 d < 1 := by
    unfold p0
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]; linarith
  cases k with
  | one => simp [evalDir]
  | dirD => simp only [evalDir, abs_le]; constructor <;> linarith
  | dirE =>
    simp only [evalDir, abs_le]
    cases a.2 s <;> simp <;> constructor <;> linarith

private lemma abs_meanDir_le_one {d : ℕ} (hd : 2 ≤ d) (k : DirKind) : |meanDir k d| ≤ 1 := by
  have hp0_pos : 0 < p0 d := by unfold p0; positivity
  have hp0_lt : p0 d < 1 := by
    unfold p0
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]; linarith
  cases k with
  | one => simp [meanDir]
  | dirD => simp only [meanDir, abs_le]; constructor <;> linarith
  | dirE => simp [meanDir]

private lemma condStepW_exp_dir {d m : ℕ} (k : DirKind) (Qd : Quadrature d m)
    {c s : Fin d} (hsc : s ≠ c) :
    ∑ a : StepOut d m, condStepW Qd c a * evalDir k Qd a s = meanDir k d := by
  cases k with
  | one =>
    simp only [evalDir, meanDir, mul_one]
    exact condStepW_sum Qd c
  | dirD =>
    simp only [evalDir, meanDir]
    rw [Fintype.sum_prod_type]
    have he : ∀ l : Fin m, ∑ M : Fin d → Bool, condStepW Qd c (l, M) * (Qd.node l - p0 d) =
        Qd.mass l * Qd.node l - p0 d * Qd.mass l := fun l => by
      unfold condStepW
      rw [← Finset.sum_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [sum_mark_weight c (Qd.node l), mul_one]; ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := Qd.exact 1 (by omega)
    have h0 := Qd.exact 0 (Nat.zero_le _)
    simp only [pow_one, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, zero_add] at h1 h0
    rw [h1, h0]; ring
  | dirE =>
    simp only [evalDir, meanDir]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l _ => ?_
    dsimp only
    set r := Qd.node l
    have heq : ∀ M : Fin d → Bool, condStepW Qd c (l, M) * ((if M s then (1 : ℝ) else 0) - r) =
        Qd.mass l * ∏ s' : Fin d,
          (if s' = c then (if M s' then (0 : ℝ) else 1)
          else if s' = s then (if M s' then r * (1 - r) else (1 - r) * (-r))
          else (if M s' then r else 1 - r)) := fun M => by
      unfold condStepW
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase univ _ (mem_univ c)]
      simp only [↓reduceIte]
      congr 1
      have hs_mem : s ∈ univ.erase c := Finset.mem_erase.2 ⟨hsc, mem_univ s⟩
      rw [← Finset.mul_prod_erase (univ.erase c) _ hs_mem,
        ← Finset.mul_prod_erase (univ.erase c) _ hs_mem]
      rw [if_neg hsc, if_pos rfl]
      have hrest : ∏ x ∈ (univ.erase c).erase s, (if M x then r else 1 - r) =
          ∏ x ∈ (univ.erase c).erase s,
            (if x = c then (if M x then (0 : ℝ) else 1)
            else if x = s then (if M x then r * (1 - r) else (1 - r) * (-r))
            else (if M x then r else 1 - r)) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxs : x ≠ s := (Finset.mem_erase.1 hx).1
        have hxc : x ≠ c := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
        rw [if_neg hxc, if_neg hxs]
      rw [← hrest]
      dsimp only [r]
      split_ifs <;> ring
    simp_rw [heq]
    rw [← Finset.mul_sum]
    rw [sum_bool_prod (fun s' b =>
      if s' = c then (if b then (0 : ℝ) else 1)
      else if s' = s then (if b then r * (1 - r) else (1 - r) * (-r))
      else (if b then r else 1 - r))]
    have hpz : ∏ s' : Fin d,
        ((if s' = c then (if false then (0 : ℝ) else 1)
          else if s' = s then (if false then r * (1 - r) else (1 - r) * (-r))
          else (if false then r else 1 - r)) +
         (if s' = c then (if true then (0 : ℝ) else 1)
          else if s' = s then (if true then r * (1 - r) else (1 - r) * (-r))
          else (if true then r else 1 - r))) = 0 := by
      refine Finset.prod_eq_zero (mem_univ s) ?_
      simp [if_neg hsc]; ring
    rw [hpz, mul_zero]

/-- Under a product probability measure, functions of distinct coordinates are independent. -/
private lemma prod_exp_mul_ne {α : Type*} [Fintype α] {t : ℕ} (p : Fin t → α → ℝ)
    (hp1 : ∀ j, ∑ a, p j a = 1) {j₁ j₂ : Fin t} (hne : j₁ ≠ j₂) (f₁ f₂ : α → ℝ) :
    ∑ x : Fin t → α, (∏ j, p j (x j)) * (f₁ (x j₁) * f₂ (x j₂)) =
      (∑ a, p j₁ a * f₁ a) * (∑ a, p j₂ a * f₂ a) := by
  have heq : ∀ x : Fin t → α, (∏ j, p j (x j)) * (f₁ (x j₁) * f₂ (x j₂)) =
      ∏ j : Fin t, (if j = j₁ then p j (x j) * f₁ (x j)
        else if j = j₂ then p j (x j) * f₂ (x j) else p j (x j)) := fun x => by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j₁),
      ← Finset.mul_prod_erase univ _ (mem_univ j₁)]
    have hj₂ : j₂ ∈ univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, mem_univ j₂⟩
    rw [← Finset.mul_prod_erase (univ.erase j₁) _ hj₂,
      ← Finset.mul_prod_erase (univ.erase j₁) _ hj₂]
    simp only [↓reduceIte, if_neg hne.symm]
    have hrest : ∏ j ∈ (univ.erase j₁).erase j₂, p j (x j) =
        ∏ j ∈ (univ.erase j₁).erase j₂,
          (if j = j₁ then p j (x j) * f₁ (x j)
           else if j = j₂ then p j (x j) * f₂ (x j) else p j (x j)) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have h2 : j ≠ j₂ := (Finset.mem_erase.1 hj).1
      have h1 : j ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      rw [if_neg h1, if_neg h2]
    rw [← hrest]; ring
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun j a =>
    if j = j₁ then p j a * f₁ a else if j = j₂ then p j a * f₂ a else p j a)]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j₁)]
  have hj₂ : j₂ ∈ univ.erase j₁ := Finset.mem_erase.2 ⟨hne.symm, mem_univ j₂⟩
  rw [← Finset.mul_prod_erase (univ.erase j₁) _ hj₂]
  simp only [↓reduceIte, if_neg hne.symm]
  have hrest : ∏ j ∈ (univ.erase j₁).erase j₂,
      ∑ a : α, (if j = j₁ then p j a * f₁ a else if j = j₂ then p j a * f₂ a else p j a) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have h2 : j ≠ j₂ := (Finset.mem_erase.1 hj).1
    have h1 : j ≠ j₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    simp only [if_neg h1, if_neg h2]
    exact hp1 j
  rw [hrest, mul_one]

/-- Packing `(ρ, M)` into `Fin t → StepOut d m`. -/
private def packEquiv (d m t : ℕ) :
    (Fin t → Fin m) × (Fin t → Fin d → Bool) ≃ (Fin t → StepOut d m) where
  toFun p j := (p.1 j, p.2 j)
  invFun x := (fun j => (x j).1, fun j => (x j).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `GenStmt` in product-of-`condStepW` form. -/
private lemma gen_sum_condStepW {d m t : ℕ} (Qd : Quadrature d m) (H_gen : GenStmt d Qd)
    (G : (Fin t → Fin d) → (Fin t → StepOut d m) → ℝ) :
    ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
        G (chosenSeq w) (fun j => (ρ j, markSeq w j)) =
      ∑ c : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t *
        ∑ x : Fin t → StepOut d m, (∏ j, condStepW Qd (c j) (x j)) * G c x := by
  rw [H_gen t (fun c ρ M => G c (fun j => (ρ j, M j)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Fintype.sum_prod_type (f := fun p : (Fin t → Fin m) × (Fin t → Fin d → Bool) =>
    (∏ j, genW Qd (c j) (p.1 j) (p.2 j)) * G c (fun j => (p.1 j, p.2 j)))]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (packEquiv d m t) _ _ fun p => ?_
  simp only [packEquiv, Equiv.coe_fn_mk, genW_eq_inv_mul_condStepW, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Pushing a function of `chosenSeq w` to the uniform sum over `c : Fin t → Fin d`. -/
private lemma sum_chosenSeq {d m t : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m)
    (H_gen : GenStmt d Qd) (g : (Fin t → Fin d) → ℝ) :
    ∑ c : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t * g c =
      ∑ w : Word d t, mass d t * g (chosenSeq w) := by
  have h := gen_sum_condStepW Qd H_gen (fun c _ => g c)
  have hlhs : ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * g (chosenSeq w) =
      ∑ w : Word d t, mass d t * g (chosenSeq w) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  have hrhs : ∀ c : Fin t → Fin d,
      ∑ x : Fin t → StepOut d m, (∏ j, condStepW Qd (c j) (x j)) * g c = g c := fun c => by
    rw [← Finset.sum_mul, ← Fintype.prod_sum (fun j a => condStepW Qd (c j) a)]
    simp [condStepW_sum Qd]
  simp_rw [hrhs] at h
  rw [hlhs] at h
  exact h.symm

end prob

/-! ## §5. Parameterized bilinear form on `ordRoots` and McDiarmid charge -/

section quad_charge

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- Evaluate direction `k` on a root `i` using the outcome array `x` (fallback `0` off `ordRoots`). -/
private def evalAtRoot (P : DirectedProblem V d) (Qd : Quadrature d m) (k : DirKind) {t : ℕ}
    (c : Fin t → Fin d) (x : Fin t → StepOut d m) (i : V) : ℝ :=
  match ordWordIdxC P c i, ordSlotC P c i with
  | some j, some s => evalDir k Qd (x j) s
  | _, _ => 0

private lemma evalAtRoot_eq_one (P : DirectedProblem V d) (Qd : Quadrature d m) {t : ℕ}
    {w : Word d t} (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w) :
    evalAtRoot P Qd .one (chosenSeq w) (fun j => (ρ j, markSeq w j)) i = 1 := by
  obtain ⟨k, s, -, hw, hs, -, -, -, -⟩ := ordData_spec P hi
  simp [evalAtRoot, hw, hs, evalDir]

private lemma evalAtRoot_eq_dirD (P : DirectedProblem V d) (Qd : Quadrature d m) {t : ℕ}
    {w : Word d t} (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w) :
    evalAtRoot P Qd .dirD (chosenSeq w) (fun j => (ρ j, markSeq w j)) i = dirD P Qd w ρ i := by
  obtain ⟨k, s, -, hw, hs, hsl, hrest, -, -⟩ := ordData_spec P hi
  simp only [evalAtRoot, hw, hs, evalDir]
  unfold dirD
  rw [Finset.sum_eq_single k]
  · simp [hsl, dirDs]
  · intro k' _ hk'; simp [hrest k' hk']
  · intro h; exact absurd (mem_univ k) h

private lemma evalAtRoot_eq_dirE (P : DirectedProblem V d) (Qd : Quadrature d m) {t : ℕ}
    {w : Word d t} (ρ : Fin t → Fin m) {i : V} (hi : i ∈ ordRoots P w) :
    evalAtRoot P Qd .dirE (chosenSeq w) (fun j => (ρ j, markSeq w j)) i = dirE P Qd w ρ i := by
  obtain ⟨k, s, -, hw, hs, hsl, hrest, -, -⟩ := ordData_spec P hi
  simp only [evalAtRoot, hw, hs, evalDir]
  unfold dirE
  rw [Finset.sum_eq_single k]
  · rw [hsl, Finset.sum_singleton]
    unfold dirEs markOf letterAt markSeq
    simp
  · intro k' _ hk'; simp [hrest k' hk']
  · intro h; exact absurd (mem_univ k) h

private lemma abs_evalAtRoot_le_one (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (k : DirKind) {t : ℕ} (c : Fin t → Fin d) (x : Fin t → StepOut d m) (i : V) :
    |evalAtRoot P Qd k c x i| ≤ 1 := by
  unfold evalAtRoot
  cases ordWordIdxC P c i <;> cases ordSlotC P c i <;> simp
  exact abs_evalDir_le_one hd k Qd _ _

open Classical in
/-- The canonical-forest bilinear form `∑_{i,j ∈ ordRoots} r_i N(par₀)_{ij} s_j` (`0` if dead). -/
private def quadC (P : DirectedProblem V d) (Qd : Quadrature d m) (k₁ k₂ : DirKind) {t : ℕ}
    (c : Fin t → Fin d) (x : Fin t → StepOut d m) : ℝ :=
  if P.bareLiveP t (wOfC c) then
    let w0 := wOfC c
    let l := SCGreen.barePath P w0
    let H := SCForest.exH P l
    let X := SCForest.exX P l
    let par0 := canonPar H X
    let Y0 := ordRoots P w0
    ∑ i ∈ Y0, ∑ j ∈ Y0,
      evalAtRoot P Qd k₁ c x i * SCForest.NMat H X d par0 i j * evalAtRoot P Qd k₂ c x j
  else 0

/-- Conditional expectation of `quadC` given `c`. -/
private def muC (P : DirectedProblem V d) (Qd : Quadrature d m) (k₁ k₂ : DirKind) {t : ℕ}
    (c : Fin t → Fin d) : ℝ :=
  ∑ x : Fin t → StepOut d m, (∏ j, condStepW Qd (c j) (x j)) * quadC P Qd k₁ k₂ c x

open Classical in
/-- Bounded-difference range for departure `j₀` given `c`. -/
private def diffC (P : DirectedProblem V d) {t : ℕ} (c : Fin t → Fin d) (j₀ : Fin t) : ℝ :=
  if P.bareLiveP t (wOfC c) then
    let w0 := wOfC c
    let l := SCGreen.barePath P w0
    let H := SCForest.exH P l
    let X := SCForest.exX P l
    let par0 := canonPar H X
    4 * ∑ i ∈ (ordRoots P w0).filter (fun i => ordWordIdxC P c i = some j₀),
      SCSparse.kStar H X d par0 0 i
  else 0

/-- Mean bound for `quadC` from `(S2)` and the lag-0 part of `(S6)` (`interpolation.md:159`). -/
private lemma abs_muC_le (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (k₁ k₂ : DirKind) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {C2_S2 Z_S2 C2_S6 Z_S6 : ℝ} (_hC2_S2 : 0 ≤ C2_S2) (_hZ_S2 : 0 ≤ Z_S2)
    (hS2 : |∑ i ∈ ordRoots P w, ∑ j ∈ ordRoots P w,
        SCForest.NMat (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) d
          (canonPar (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w))) i j| ≤
      C2_S2 * (Z_S2 + ((SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card : ℝ)))
    (hS6 : ∀ asg : V → V,
      SCForest.IsAssignment P.GS (SCGreen.barePath P w).toFinset
        (SCForest.exX P (SCGreen.barePath P w)) asg →
      ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
        ∑ j ∈ SCForest.exX P (SCGreen.barePath P w),
          (0 : ℝ) ^ SCSparse.lagD (SCGreen.barePath P w) asg i j *
            SCSparse.KMat (SCForest.exH P (SCGreen.barePath P w))
              (SCForest.exX P (SCGreen.barePath P w)) d
              (canonPar (SCForest.exH P (SCGreen.barePath P w))
                (SCForest.exX P (SCGreen.barePath P w))) 0 i j ≤
        C2_S6 * Z_S6) :
    |muC P Qd k₁ k₂ (chosenSeq w)| ≤
      C2_S2 * (Z_S2 + ((SCForest.exX P (SCGreen.barePath P w) \ ordRoots P w).card : ℝ)) +
        2 * C2_S6 * Z_S6 := by
  set c := chosenSeq w
  have hcongr : chosenSeq (wOfC c) = chosenSeq w := chosenSeq_wOfC c
  have hlive0 : P.bareLiveP t (wOfC c) := (bareLiveP_congr P hcongr).2 hw
  have hbp : SCGreen.barePath P (wOfC c) = SCGreen.barePath P w := barePath_congr P hcongr
  have hY0 : ordRoots P (wOfC c) = ordRoots P w := ordRoots_congr P hcongr
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set par0 := canonPar H X
  set Y0 := ordRoots P w
  set p : Fin t → StepOut d m → ℝ := fun j a => condStepW Qd (c j) a
  have hp0 : ∀ j a, 0 ≤ p j a := fun j a => condStepW_nonneg Qd (c j) a
  have hp1 : ∀ j, ∑ a, p j a = 1 := fun j => condStepW_sum Qd (c j)
  have hP1 : ∑ x : Fin t → StepOut d m, ∏ j, p j (x j) = 1 := by
    rw [← Fintype.prod_sum p]; simp [hp1]
  -- Swap expectation inside the double sum over `Y0 × Y0`
  have hmu_eq : muC P Qd k₁ k₂ c =
      ∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j *
        (∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
          (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) := by
    unfold muC quadC
    simp_rw [if_pos hlive0]
    simp only [hbp, hY0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun x _ => by dsimp only [H, X, par0, p]; ring
  set m12 : ℝ := meanDir k₁ d * meanDir k₂ d
  have hm12_le : |m12| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_meanDir_le_one hd k₁) (abs_nonneg _) (abs_meanDir_le_one hd k₂)
  -- For distinct departures, expectation equals `m12`
  have hindep : ∀ i ∈ Y0, ∀ j ∈ Y0, ordWordIdxC P c i ≠ ordWordIdxC P c j →
      ∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
          (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j) = m12 := by
    intro i hi j hj hne
    obtain ⟨ki, si, -, hwi, hsi, -, -, hsni, -⟩ := ordData_spec P hi
    obtain ⟨kj, sj, -, hwj, hsj, -, -, hsnj, -⟩ := ordData_spec P hj
    have hjne : Fin.rev ki ≠ Fin.rev kj := fun h => hne (by rw [hwi, hwj, h])
    have hev : ∀ x : Fin t → StepOut d m,
        evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j =
          evalDir k₁ Qd (x (Fin.rev ki)) si * evalDir k₂ Qd (x (Fin.rev kj)) sj := fun x => by
      simp [evalAtRoot, c, hwi, hsi, hwj, hsj]
    simp_rw [hev]
    rw [prod_exp_mul_ne p hp1 hjne (fun a => evalDir k₁ Qd a si) (fun a => evalDir k₂ Qd a sj)]
    rw [condStepW_exp_dir k₁ Qd hsni, condStepW_exp_dir k₂ Qd hsnj]
  -- Split `muC` into `m12 * ∑ N` and the same-departure correction
  have hsplit : muC P Qd k₁ k₂ c =
      m12 * (∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j) +
      ∑ i ∈ Y0, ∑ j ∈ Y0,
        if ordWordIdxC P c i = ordWordIdxC P c j then
          SCForest.NMat H X d par0 i j *
            ((∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
              (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) - m12)
        else 0 := by
    rw [hmu_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases heq : ordWordIdxC P c i = ordWordIdxC P c j
    · rw [if_pos heq]; ring
    · rw [if_neg heq, hindep i hi j hj heq]; ring
  -- Bound the same-departure correction via `exists_ord_assignment` and `hS6`
  obtain ⟨asg, hasg, hasg_ord⟩ := exists_ord_assignment P w hw
  have hcorr : |∑ i ∈ Y0, ∑ j ∈ Y0,
        if ordWordIdxC P c i = ordWordIdxC P c j then
          SCForest.NMat H X d par0 i j *
            ((∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
              (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) - m12)
        else 0| ≤ 2 * C2_S6 * Z_S6 := by
    have hexp_le : ∀ i ∈ Y0, ∀ j ∈ Y0,
        |∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
          (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)| ≤ 1 := by
      intro i _ j _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ x : Fin t → StepOut d m, |(∏ q, p q (x q)) *
              (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)|
          ≤ ∑ x : Fin t → StepOut d m, ∏ q, p q (x q) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hPnn : 0 ≤ ∏ q, p q (x q) := Finset.prod_nonneg fun q _ => hp0 q (x q)
            rw [abs_mul, abs_of_nonneg hPnn, abs_mul]
            have h12 : |evalAtRoot P Qd k₁ c x i| * |evalAtRoot P Qd k₂ c x j| ≤ 1 :=
              mul_le_one₀ (abs_evalAtRoot_le_one hd P Qd k₁ c x i) (abs_nonneg _)
                (abs_evalAtRoot_le_one hd P Qd k₂ c x j)
            calc (∏ q, p q (x q)) * (|evalAtRoot P Qd k₁ c x i| * |evalAtRoot P Qd k₂ c x j|)
                ≤ (∏ q, p q (x q)) * 1 := mul_le_mul_of_nonneg_left h12 hPnn
              _ = ∏ q, p q (x q) := mul_one _
        _ = 1 := hP1
    have hsum_le : |∑ i ∈ Y0, ∑ j ∈ Y0,
          if ordWordIdxC P c i = ordWordIdxC P c j then
            SCForest.NMat H X d par0 i j *
              ((∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
                (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) - m12)
          else 0| ≤
        2 * ∑ i ∈ X, ∑ j ∈ X,
          (0 : ℝ) ^ SCSparse.lagD l asg i j * SCSparse.KMat H X d par0 0 i j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      have hY0X : Y0 ⊆ X := ordRoots_subset P w
      refine (Finset.sum_le_sum fun i hi => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hY0X fun i _ _ =>
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
            mul_nonneg (pow_nonneg le_rfl _) (KMat_nonneg H X d par0 0 i j)))
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hY0X fun j _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg le_rfl _)
            (KMat_nonneg H X d par0 0 i j)))
      by_cases heq : ordWordIdxC P c i = ordWordIdxC P c j
      · rw [if_pos heq]
        obtain ⟨ki, -, hki, hwi, -, -, -, -, -⟩ := ordData_spec P hi
        obtain ⟨kj, -, hkj, hwj, -, -, -, -, -⟩ := ordData_spec P hj
        rw [hwi, hwj, Option.some.injEq] at heq
        have hkeq : ki = kj := Fin.rev_injective heq
        have hasg_eq : asg i = asg j := by
          rw [hasg_ord i hi ki hki, hasg_ord j hj kj hkj, hkeq]
        have hlag : SCSparse.lagD l asg i j = 0 := by
          unfold SCSparse.lagD; rw [hasg_eq]; omega
        rw [hlag, pow_zero, one_mul, abs_mul]
        have hdiff2 : |(∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
            (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) - m12| ≤ 2 := by
          linarith [abs_sub (∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
            (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) m12, hexp_le i hi j hj]
        calc |SCForest.NMat H X d par0 i j| * _
            ≤ SCSparse.KMat H X d par0 0 i j * 2 :=
              mul_le_mul (abs_NMat_le_KMat H X d par0 i j) hdiff2 (abs_nonneg _)
                (KMat_nonneg H X d par0 0 i j)
          _ = 2 * SCSparse.KMat H X d par0 0 i j := by ring
      · rw [if_neg heq, abs_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg le_rfl _)
          (KMat_nonneg H X d par0 0 i j))
    calc _ ≤ 2 * (C2_S6 * Z_S6) := hsum_le.trans (mul_le_mul_of_nonneg_left (hS6 asg hasg) (by norm_num))
      _ = 2 * C2_S6 * Z_S6 := by ring
  rw [hsplit]
  have h1 : |m12 * ∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j| ≤
      C2_S2 * (Z_S2 + ((X \ Y0).card : ℝ)) := by
    rw [abs_mul]
    calc |m12| * |∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j|
        ≤ 1 * |∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j| :=
          mul_le_mul_of_nonneg_right hm12_le (abs_nonneg _)
      _ = |∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j| := one_mul _
      _ ≤ C2_S2 * (Z_S2 + ((X \ Y0).card : ℝ)) := hS2
  linarith [abs_add_le (m12 * ∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j)
    (∑ i ∈ Y0, ∑ j ∈ Y0,
      if ordWordIdxC P c i = ordWordIdxC P c j then
        SCForest.NMat H X d par0 i j *
          ((∑ x : Fin t → StepOut d m, (∏ q, p q (x q)) *
            (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)) - m12)
      else 0)]

/-- Bounded difference of `quadC` when changing a single departure `j₀` (`interpolation.md:160`). -/
private lemma quadC_lip (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (k₁ k₂ : DirKind) {t : ℕ} (c : Fin t → Fin d) (x : Fin t → StepOut d m) (j₀ : Fin t)
    (a : StepOut d m) :
    |quadC P Qd k₁ k₂ c (Function.update x j₀ a) - quadC P Qd k₁ k₂ c x| ≤ diffC P c j₀ := by
  unfold quadC diffC
  split_ifs with hlive
  · set w0 := wOfC c
    set l := SCGreen.barePath P w0
    set H := SCForest.exH P l
    set X := SCForest.exX P l
    set par0 := canonPar H X
    set Y0 := ordRoots P w0
    set x' := Function.update x j₀ a
    have hY0X : Y0 ⊆ X := ordRoots_subset P w0
    have hunch : ∀ i : V, ordWordIdxC P c i ≠ some j₀ →
        ∀ k : DirKind, evalAtRoot P Qd k c x' i = evalAtRoot P Qd k c x i := by
      intro i hne k
      unfold evalAtRoot
      cases hj : ordWordIdxC P c i with
      | none => rfl
      | some j =>
        have hjj : j ≠ j₀ := fun h => hne (by rw [hj, h])
        cases ordSlotC P c i with
        | none => rfl
        | some s => simp [x', Function.update_of_ne hjj]
    have hdiff_sum : (∑ i ∈ Y0, ∑ j ∈ Y0,
          evalAtRoot P Qd k₁ c x' i * SCForest.NMat H X d par0 i j * evalAtRoot P Qd k₂ c x' j) -
        (∑ i ∈ Y0, ∑ j ∈ Y0,
          evalAtRoot P Qd k₁ c x i * SCForest.NMat H X d par0 i j * evalAtRoot P Qd k₂ c x j) =
        ∑ i ∈ Y0, ∑ j ∈ Y0,
          SCForest.NMat H X d par0 i j *
            (evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j -
              evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff_sum]
    have hterm_le : ∀ i ∈ Y0, ∀ j ∈ Y0,
        |SCForest.NMat H X d par0 i j *
          (evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j -
            evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)| ≤
        (if ordWordIdxC P c i = some j₀ then 2 * SCSparse.KMat H X d par0 0 i j else 0) +
        (if ordWordIdxC P c j = some j₀ then 2 * SCSparse.KMat H X d par0 0 j i else 0) := by
      intro i _ j _
      have hKnn : 0 ≤ SCSparse.KMat H X d par0 0 i j := KMat_nonneg H X d par0 0 i j
      have hKsym : SCSparse.KMat H X d par0 0 j i = SCSparse.KMat H X d par0 0 i j :=
        KMat_symm H X d par0 0 j i
      by_cases h1 : ordWordIdxC P c i = some j₀
      · rw [if_pos h1]
        have h2nn : 0 ≤ if ordWordIdxC P c j = some j₀ then 2 * SCSparse.KMat H X d par0 0 j i else 0 := by
          split_ifs <;> linarith [KMat_nonneg H X d par0 0 j i]
        rw [abs_mul]
        have hb : |evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j -
            evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j| ≤ 2 := by
          have m1 : |evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ (abs_evalAtRoot_le_one hd P Qd k₁ c x' i) (abs_nonneg _)
              (abs_evalAtRoot_le_one hd P Qd k₂ c x' j)
          have m2 : |evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j| ≤ 1 := by
            rw [abs_mul]
            exact mul_le_one₀ (abs_evalAtRoot_le_one hd P Qd k₁ c x i) (abs_nonneg _)
              (abs_evalAtRoot_le_one hd P Qd k₂ c x j)
          linarith [abs_sub (evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j)
            (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)]
        have hprod := mul_le_mul (abs_NMat_le_KMat H X d par0 i j) hb (abs_nonneg _) hKnn
        linarith
      · rw [if_neg h1, zero_add]
        by_cases h2 : ordWordIdxC P c j = some j₀
        · rw [if_pos h2, hKsym, abs_mul]
          have hb : |evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j -
              evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j| ≤ 2 := by
            have m1 : |evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j| ≤ 1 := by
              rw [abs_mul]
              exact mul_le_one₀ (abs_evalAtRoot_le_one hd P Qd k₁ c x' i) (abs_nonneg _)
                (abs_evalAtRoot_le_one hd P Qd k₂ c x' j)
            have m2 : |evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j| ≤ 1 := by
              rw [abs_mul]
              exact mul_le_one₀ (abs_evalAtRoot_le_one hd P Qd k₁ c x i) (abs_nonneg _)
                (abs_evalAtRoot_le_one hd P Qd k₂ c x j)
            linarith [abs_sub (evalAtRoot P Qd k₁ c x' i * evalAtRoot P Qd k₂ c x' j)
              (evalAtRoot P Qd k₁ c x i * evalAtRoot P Qd k₂ c x j)]
          have hprod := mul_le_mul (abs_NMat_le_KMat H X d par0 i j) hb (abs_nonneg _) hKnn
          linarith
        · rw [if_neg h2, hunch i h1 k₁, hunch j h2 k₂, sub_self, mul_zero, abs_zero]
    calc |∑ i ∈ Y0, ∑ j ∈ Y0, _|
        ≤ ∑ i ∈ Y0, ∑ j ∈ Y0,
            ((if ordWordIdxC P c i = some j₀ then 2 * SCSparse.KMat H X d par0 0 i j else 0) +
             (if ordWordIdxC P c j = some j₀ then 2 * SCSparse.KMat H X d par0 0 j i else 0)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => hterm_le i hi j hj))
      _ = (∑ i ∈ Y0, ∑ j ∈ Y0,
            if ordWordIdxC P c i = some j₀ then 2 * SCSparse.KMat H X d par0 0 i j else 0) +
          (∑ j ∈ Y0, ∑ i ∈ Y0,
            if ordWordIdxC P c j = some j₀ then 2 * SCSparse.KMat H X d par0 0 j i else 0) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ = 4 * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
            ∑ j ∈ Y0, SCSparse.KMat H X d par0 0 i j := by
          have hsingle : ∑ i ∈ Y0, ∑ j ∈ Y0,
              (if ordWordIdxC P c i = some j₀ then 2 * SCSparse.KMat H X d par0 0 i j else 0) =
              2 * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
                ∑ j ∈ Y0, SCSparse.KMat H X d par0 0 i j := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : ordWordIdxC P c i = some j₀
            · rw [if_pos hi, Finset.mul_sum]; simp [hi]
            · rw [if_neg hi]; simp [hi]
          rw [hsingle]; ring
      _ ≤ 4 * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
            SCSparse.kStar H X d par0 0 i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hY0X fun j _ _ =>
            KMat_nonneg H X d par0 0 i j
  · simp

open Classical in
/-- Sum of squared bounded differences is bounded by `16 d ∑_{i∈X} (k_i^*)^2`. -/
private lemma sum_diffC_sq_le (P : DirectedProblem V d) {t : ℕ} (c : Fin t → Fin d) :
    ∑ j₀ : Fin t, diffC P c j₀ ^ 2 ≤
      if P.bareLiveP t (wOfC c) then
        16 * (d : ℝ) * ∑ i ∈ SCForest.exX P (SCGreen.barePath P (wOfC c)),
          SCSparse.kStar (SCForest.exH P (SCGreen.barePath P (wOfC c)))
            (SCForest.exX P (SCGreen.barePath P (wOfC c))) d
            (canonPar (SCForest.exH P (SCGreen.barePath P (wOfC c)))
              (SCForest.exX P (SCGreen.barePath P (wOfC c)))) 0 i ^ 2
      else 0 := by
  unfold diffC
  split_ifs with hlive
  · set w0 := wOfC c
    set l := SCGreen.barePath P w0
    set H := SCForest.exH P l
    set X := SCForest.exX P l
    set par0 := canonPar H X
    set Y0 := ordRoots P w0
    have hcs : ∀ j₀ : Fin t,
        (4 * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
            SCSparse.kStar H X d par0 0 i) ^ 2 ≤
        16 * (d : ℝ) * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
            SCSparse.kStar H X d par0 0 i ^ 2 := by
      intro j₀
      set F := Y0.filter (fun i => ordWordIdxC P c i = some j₀)
      have hsq : (∑ i ∈ F, SCSparse.kStar H X d par0 0 i) ^ 2 ≤
          (F.card : ℝ) * ∑ i ∈ F, SCSparse.kStar H X d par0 0 i ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1 : ℝ))
          (fun i => SCSparse.kStar H X d par0 0 i)
        simpa using h
      have hcard : (F.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast ord_fiber_card_le P c j₀
      have hsum_nn : 0 ≤ ∑ i ∈ F, SCSparse.kStar H X d par0 0 i ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [mul_pow]
      have h16 : (4 : ℝ) ^ 2 = 16 := by norm_num
      rw [h16]
      nlinarith
    calc ∑ j₀ : Fin t, (4 * ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
            SCSparse.kStar H X d par0 0 i) ^ 2
        ≤ ∑ j₀ : Fin t, 16 * (d : ℝ) *
            ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
              SCSparse.kStar H X d par0 0 i ^ 2 := Finset.sum_le_sum fun j₀ _ => hcs j₀
      _ = 16 * (d : ℝ) * ∑ j₀ : Fin t,
            ∑ i ∈ Y0.filter (fun i => ordWordIdxC P c i = some j₀),
              SCSparse.kStar H X d par0 0 i ^ 2 := by rw [Finset.mul_sum]
      _ = 16 * (d : ℝ) * ∑ i ∈ Y0, SCSparse.kStar H X d par0 0 i ^ 2 := by
          congr 1
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨k, -, -, hw, -, -, -, -, -⟩ := ordData_spec P hi
          rw [chosenSeq_wOfC] at hw
          rw [Finset.sum_eq_single (Fin.rev k)]
          · simp [hw]
          · intro j _ hj; rw [if_neg (by rw [hw]; simp [hj.symm])]
          · intro h; exact absurd (mem_univ _) h
      _ ≤ 16 * (d : ℝ) * ∑ i ∈ X, SCSparse.kStar H X d par0 0 i ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (ordRoots_subset P w0) fun _ _ _ => sq_nonneg _)
            (by positivity)
  · simp

/-- Centered deviation of `quadC`, shifted by `1` to form an augmented charge. -/
private def devZ (P : DirectedProblem V d) (Qd : Quadrature d m) (k₁ k₂ : DirKind) {t : ℕ}
    (w : Word d t) (ρ : Fin t → Fin m) : ℝ :=
  1 + |quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) - muC P Qd k₁ k₂ (chosenSeq w)|

/-- `devZ` is an `AugCharge` via `GenStmt`, `SCProb.mcdiarmid` (both signs), and `(S6)`. -/
private lemma devZ_augCharge (hd : 2 ≤ d) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (H_gen : GenStmt d Qd) (k₁ k₂ : DirKind) {t n : ℕ} {c_S6 C1_S6 C2_S6 : ℝ}
    (hc_S6 : 0 < c_S6) (hC2_S6 : 0 ≤ C2_S6) {Z_S6 : Word d t → ℝ}
    (hZ_S6 : SCForest.IsCharge d t n c_S6 C1_S6 Z_S6)
    (hS6_sq : ∀ w : Word d t, P.bareLiveP t w →
      ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
        SCSparse.kStar (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) d
          (canonPar (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w))) 0 i ^ 2 ≤
        C2_S6 * Z_S6 w) :
    let lam := min 1 (Real.sqrt (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)))
    AugCharge Qd t n lam (C1_S6 + 3) (devZ P Qd k₁ k₂) := by
  set lam := min 1 (Real.sqrt (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)))
  have hlam_pos : 0 < lam := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have hlam_sq : lam ^ 2 * (16 * (d : ℝ) * C2_S6) / 2 ≤ c_S6 := by
    have hsq : lam ^ 2 ≤ 2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1) := by
      have h1 : lam ≤ Real.sqrt (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)) := min_le_right _ _
      calc lam ^ 2 ≤ Real.sqrt (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)) ^ 2 :=
            pow_le_pow_left₀ hlam_pos.le h1 2
        _ = 2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1) := Real.sq_sqrt (by positivity)
    have hden : (0 : ℝ) < 16 * (d : ℝ) * C2_S6 + 1 := by positivity
    calc lam ^ 2 * (16 * (d : ℝ) * C2_S6) / 2
        ≤ (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)) * (16 * (d : ℝ) * C2_S6) / 2 := by
          gcongr
      _ ≤ (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)) * (16 * (d : ℝ) * C2_S6 + 1) / 2 := by
          gcongr; linarith
      _ = c_S6 := by field_simp
  classical
  refine ⟨fun w ρ => by
      unfold devZ
      linarith [abs_nonneg (quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) -
        muC P Qd k₁ k₂ (chosenSeq w))], ?_⟩
  -- Rewrite the augmented expectation via `GenStmt`
  have hgen := gen_sum_condStepW (t := t) Qd H_gen (fun c x =>
    Real.exp (lam * (1 + |quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c|)))
  dsimp only [devZ]
  rw [hgen]
  -- Apply `SCProb.mcdiarmid` at `+lam` and `-lam` for each `c`
  set Vc : (Fin t → Fin d) → ℝ := fun c =>
    if P.bareLiveP t (wOfC c) then
      16 * (d : ℝ) * ∑ i ∈ SCForest.exX P (SCGreen.barePath P (wOfC c)),
        SCSparse.kStar (SCForest.exH P (SCGreen.barePath P (wOfC c)))
          (SCForest.exX P (SCGreen.barePath P (wOfC c))) d
          (canonPar (SCForest.exH P (SCGreen.barePath P (wOfC c)))
            (SCForest.exX P (SCGreen.barePath P (wOfC c)))) 0 i ^ 2
    else 0
  have hinner : ∀ c : Fin t → Fin d,
      ∑ x : Fin t → StepOut d m, (∏ j, condStepW Qd (c j) (x j)) *
          Real.exp (lam * (1 + |quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c|)) ≤
        2 * Real.exp lam * Real.exp (lam ^ 2 * Vc c / 2) := by
    intro c
    set p : Fin t → StepOut d m → ℝ := fun j a => condStepW Qd (c j) a
    have hp0 : ∀ j a, 0 ≤ p j a := fun j a => condStepW_nonneg Qd (c j) a
    have hp1 : ∀ j, ∑ a, p j a = 1 := fun j => condStepW_sum Qd (c j)
    have hmcd_pos := SCProb.mcdiarmid p hp0 hp1 (quadC P Qd k₁ k₂ c) (diffC P c)
      (fun x j a => quadC_lip hd P Qd k₁ k₂ c x j a) lam
    have hmcd_neg := SCProb.mcdiarmid p hp0 hp1 (quadC P Qd k₁ k₂ c) (diffC P c)
      (fun x j a => quadC_lip hd P Qd k₁ k₂ c x j a) (-lam)
    have hV : ∑ j₀ : Fin t, diffC P c j₀ ^ 2 ≤ Vc c := sum_diffC_sq_le P c
    have hexp_le : Real.exp (lam ^ 2 * (∑ j₀ : Fin t, diffC P c j₀ ^ 2) / 2) ≤
        Real.exp (lam ^ 2 * Vc c / 2) :=
      Real.exp_le_exp.2 (by gcongr)
    have hpt : ∀ x : Fin t → StepOut d m,
        Real.exp (lam * (1 + |quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c|)) ≤
          Real.exp lam *
            (Real.exp (lam * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c)) +
             Real.exp ((-lam) * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c))) := by
      intro x
      rw [mul_add, mul_one, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rcases le_or_gt 0 (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c) with hge | hlt
      · rw [abs_of_nonneg hge]; linarith [Real.exp_pos ((-lam) * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c))]
      · rw [abs_of_neg hlt]
        have : lam * -(quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c) =
            (-lam) * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c) := by ring
        rw [this]
        linarith [Real.exp_pos (lam * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c))]
    calc ∑ x : Fin t → StepOut d m, (∏ j, p j (x j)) *
            Real.exp (lam * (1 + |quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c|))
        ≤ ∑ x : Fin t → StepOut d m, (∏ j, p j (x j)) *
            (Real.exp lam *
              (Real.exp (lam * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c)) +
               Real.exp ((-lam) * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c)))) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt x) (Finset.prod_nonneg fun j _ => hp0 j (x j))
      _ = Real.exp lam *
            ((∑ x : Fin t → StepOut d m, (∏ j, p j (x j)) *
                Real.exp (lam * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c))) +
             (∑ x : Fin t → StepOut d m, (∏ j, p j (x j)) *
                Real.exp ((-lam) * (quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c)))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ Real.exp lam * (Real.exp (lam ^ 2 * Vc c / 2) + Real.exp (lam ^ 2 * Vc c / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hneg' : (-lam) ^ 2 = lam ^ 2 := by ring
          have hmu_def : ∑ y : Fin t → StepOut d m, (∏ i, p i (y i)) * quadC P Qd k₁ k₂ c y =
              muC P Qd k₁ k₂ c := rfl
          rw [hmu_def] at hmcd_pos hmcd_neg
          rw [hneg'] at hmcd_neg
          linarith [hmcd_pos.trans hexp_le, hmcd_neg.trans hexp_le]
      _ = 2 * Real.exp lam * Real.exp (lam ^ 2 * Vc c / 2) := by ring
  -- Bound `Vc (chosenSeq w) ≤ 16 d C2_S6 * Z_S6 w` and transport back to words
  have hVc_le : ∀ w : Word d t, lam ^ 2 * Vc (chosenSeq w) / 2 ≤ c_S6 * Z_S6 w := by
    intro w
    have hcongr : chosenSeq (wOfC (chosenSeq w)) = chosenSeq w := chosenSeq_wOfC _
    unfold Vc
    split_ifs with hlive0
    · have hlive : P.bareLiveP t w := (bareLiveP_congr P hcongr).1 hlive0
      have hbp : SCGreen.barePath P (wOfC (chosenSeq w)) = SCGreen.barePath P w :=
        barePath_congr P hcongr
      have hsq := hS6_sq w hlive
      rw [hbp]
      have hZnn : 0 ≤ Z_S6 w := by linarith [hZ_S6.1 w]
      calc lam ^ 2 * (16 * (d : ℝ) * ∑ i ∈ SCForest.exX P (SCGreen.barePath P w), _) / 2
          ≤ lam ^ 2 * (16 * (d : ℝ) * (C2_S6 * Z_S6 w)) / 2 := by gcongr
        _ = (lam ^ 2 * (16 * (d : ℝ) * C2_S6) / 2) * Z_S6 w := by ring
        _ ≤ c_S6 * Z_S6 w := mul_le_mul_of_nonneg_right hlam_sq hZnn
    · have hZnn : 0 ≤ Z_S6 w := by linarith [hZ_S6.1 w]
      simp only [mul_zero, zero_div]
      exact mul_nonneg hc_S6.le hZnn
  have hb2 : (2 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hb_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by linarith
  have h2e : 2 * Real.exp lam ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) := by
    have he1 : Real.exp lam ≤ Real.exp 1 := Real.exp_le_exp.2 hlam_le1
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow8 : (8 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) := by
      have : (2 * (n : ℝ) + 2) ^ (3 : ℝ) = (2 * (n : ℝ) + 2) ^ (3 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (2 * (n : ℝ) + 2) 3
      rw [this]
      have : (2 : ℝ) ^ (3 : ℕ) ≤ (2 * (n : ℝ) + 2) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb2 3
      norm_num at this
      exact this
    linarith
  calc ∑ c : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t *
          ∑ x : Fin t → StepOut d m, (∏ j, condStepW Qd (c j) (x j)) *
            Real.exp (lam * (1 + |quadC P Qd k₁ k₂ c x - muC P Qd k₁ k₂ c|))
      ≤ ∑ c : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t *
          (2 * Real.exp lam * Real.exp (lam ^ 2 * Vc c / 2)) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hinner c) (by positivity)
    _ = 2 * Real.exp lam * ∑ c : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t *
          Real.exp (lam ^ 2 * Vc c / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    _ = 2 * Real.exp lam * ∑ w : Word d t, mass d t *
          Real.exp (lam ^ 2 * Vc (chosenSeq w) / 2) := by
        rw [sum_chosenSeq hd Qd H_gen (fun c => Real.exp (lam ^ 2 * Vc c / 2))]
    _ ≤ 2 * Real.exp lam * ∑ w : Word d t, mass d t * Real.exp (c_S6 * Z_S6 w) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        have hm0 : 0 ≤ mass d t := by unfold mass; positivity
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hVc_le w)) hm0
    _ ≤ 2 * Real.exp lam * (2 * (n : ℝ) + 2) ^ C1_S6 :=
        mul_le_mul_of_nonneg_left hZ_S6.2 (by positivity)
    _ ≤ (2 * (n : ℝ) + 2) ^ (3 : ℝ) * (2 * (n : ℝ) + 2) ^ C1_S6 :=
        mul_le_mul_of_nonneg_right h2e (Real.rpow_nonneg hb_pos.le _)
    _ = (2 * (n : ℝ) + 2) ^ (C1_S6 + 3) := by
        rw [Real.rpow_add hb_pos, mul_comm]

end quad_charge

/-! ## §6. Augmented charge algebra -/

section augcharge

variable {d m : ℕ}

private lemma augCharge_of_isCharge (hd : 2 ≤ d) (Qd : Quadrature d m) {t n : ℕ} {c C : ℝ}
    {Z : Word d t → ℝ} (hZ : SCForest.IsCharge d t n c C Z) :
    AugCharge Qd t n c C (fun w _ => Z w) := by
  refine ⟨fun w _ => hZ.1 w, ?_⟩
  have he : ∀ w : Word d t,
      mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c * Z w) = mass d t * Real.exp (c * Z w) := by
    intro w
    rw [← Finset.sum_mul, postW_sum Qd hd w, one_mul]
  simp_rw [he]
  exact hZ.2

private lemma augCharge_add (Qd : Quadrature d m) {t n : ℕ} {c₁ c₂ C₁ C₂ : ℝ}
    {Z₁ Z₂ : Word d t → (Fin t → Fin m) → ℝ} (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂)
    (h₁ : AugCharge Qd t n c₁ C₁ Z₁) (h₂ : AugCharge Qd t n c₂ C₂ Z₂) :
    AugCharge Qd t n (min c₁ c₂ / 2) (max C₁ C₂) (fun w ρ => Z₁ w ρ + Z₂ w ρ) := by
  refine ⟨fun w ρ => by linarith [h₁.1 w ρ, h₂.1 w ρ], ?_⟩
  set c := min c₁ c₂
  have hn : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hm : ∀ w : Word d t, 0 ≤ mass d t := fun _ => by unfold mass; positivity
  have key : ∀ w ρ, Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) ≤
      (Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2 := by
    intro w ρ
    have e : Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ)) =
        Real.exp (c / 2 * Z₁ w ρ) * Real.exp (c / 2 * Z₂ w ρ) := by
      rw [← Real.exp_add]; ring_nf
    have a1 : Real.exp (c / 2 * Z₁ w ρ) ^ 2 ≤ Real.exp (c₁ * Z₁ w ρ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have := min_le_left c₁ c₂; have := h₁.1 w ρ; push_cast; nlinarith
    have a2 : Real.exp (c / 2 * Z₂ w ρ) ^ 2 ≤ Real.exp (c₂ * Z₂ w ρ) := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have := min_le_right c₁ c₂; have := h₂.1 w ρ; push_cast; nlinarith
    rw [e]
    nlinarith [sq_nonneg (Real.exp (c / 2 * Z₁ w ρ) - Real.exp (c / 2 * Z₂ w ρ))]
  calc ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c / 2 * (Z₁ w ρ + Z₂ w ρ))
      ≤ ∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ *
          ((Real.exp (c₁ * Z₁ w ρ) + Real.exp (c₂ * Z₂ w ρ)) / 2) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (key w ρ) (postW_nonneg Qd w ρ))
          (hm w)
    _ = ((∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₁ * Z₁ w ρ)) +
          (∑ w : Word d t, mass d t * ∑ ρ, postW Qd w ρ * Real.exp (c₂ * Z₂ w ρ))) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib, mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ ((2 * (n : ℝ) + 2) ^ C₁ + (2 * (n : ℝ) + 2) ^ C₂) / 2 := by linarith [h₁.2, h₂.2]
    _ ≤ (2 * (n : ℝ) + 2) ^ max C₁ C₂ := by
        have a1 := Real.rpow_le_rpow_of_exponent_le hn (le_max_left C₁ C₂)
        have a2 := Real.rpow_le_rpow_of_exponent_le hn (le_max_right C₁ C₂)
        linarith

end augcharge

/-! ## §7. Main theorem `i8_quad_proof` -/

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- **[I8]** (`interpolation.md:157–161`, `sparse.md:240`; frozen statement `SCInterpNodes.lean:147`). -/
theorem i8_quad_proof {m : ℕ} (Qd : Quadrature d m) (H_S6 : SCSparse.SparseS6Stmt d)
    (H_gen : GenStmt d Qd) : I8Stmt d Qd := by
  obtain ⟨⟨Crow, hCrow, Hrow⟩, ⟨c_S6, C1_S6, C2_S6, hc_S6, hC2_S6, HS6⟩⟩ := H_S6
  obtain ⟨c_S2, C1_S2, C2_S2, hc_S2, hC2_S2, HS2⟩ := SCForest.sparse_S2 hd
  set lam : ℝ := min 1 (Real.sqrt (2 * c_S6 / (16 * (d : ℝ) * C2_S6 + 1)))
  have hlam : 0 < lam := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
  -- Combine the 7 charge rates and exponents
  set c_12 := min c_S2 c_S6 / 2
  have hc_12 : 0 < c_12 := by positivity
  set c_a := min lam lam / 2
  have hc_a : 0 < c_a := by positivity
  set c_b := min c_a c_a / 2
  have hc_b : 0 < c_b := by positivity
  set c_dev := min c_b lam / 2
  have hc_dev : 0 < c_dev := by positivity
  set c_tot := min c_12 c_dev / 2
  have hc_tot : 0 < c_tot := by positivity
  set C1_12 := max C1_S2 C1_S6
  set C1_dev := max (max (max (C1_S6 + 3) (C1_S6 + 3)) (max (C1_S6 + 3) (C1_S6 + 3))) (C1_S6 + 3)
  set C1_tot := max C1_12 C1_dev
  set Cpar : ℝ := 12 * SCForest.N.nsum_le_kappa d * (16 * ((d : ℝ) + 1) + 8) * C2_S2
  have hCpar : 0 ≤ Cpar :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (SCForest.N.nsum_le_kappa_nonneg d))
      (by positivity)) hC2_S2
  set Cbase : ℝ := max (2 * Crow + C2_S2) (Cpar + C2_S2 + 2 * C2_S6 + 1)
  have hCbase : 0 ≤ Cbase := le_trans (by positivity) (le_max_left _ _)
  refine ⟨c_tot, C1_tot, 9 * Cbase, hc_tot, by positivity, fun V _ _ P n hn t => ?_⟩
  obtain ⟨Z_S2, hZ_S2, HZ_S2⟩ := HS2 V P n hn t
  obtain ⟨Z_S6, hZ_S6, HZ_S6⟩ := HS6 V P n hn t
  have hS6_sq : ∀ w : Word d t, P.bareLiveP t w →
      ∑ i ∈ SCForest.exX P (SCGreen.barePath P w),
        SCSparse.kStar (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) d
          (canonPar (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w))) 0 i ^ 2 ≤
        C2_S6 * Z_S6 w := by
    intro w hw
    have hspec := (HZ_S6 w t le_rfl (by rwa [wpre_self]) _ (canonPar_isBFS _ _)).1 0
    rw [wpre_self] at hspec
    simpa using hspec
  have hAC_S2 := augCharge_of_isCharge hd Qd hZ_S2
  have hAC_S6 := augCharge_of_isCharge hd Qd hZ_S6
  have hAC_1D := devZ_augCharge hd P Qd H_gen .one .dirD hc_S6 hC2_S6 hZ_S6 hS6_sq
  have hAC_1E := devZ_augCharge hd P Qd H_gen .one .dirE hc_S6 hC2_S6 hZ_S6 hS6_sq
  have hAC_DD := devZ_augCharge hd P Qd H_gen .dirD .dirD hc_S6 hC2_S6 hZ_S6 hS6_sq
  have hAC_DE := devZ_augCharge hd P Qd H_gen .dirD .dirE hc_S6 hC2_S6 hZ_S6 hS6_sq
  have hAC_EE := devZ_augCharge hd P Qd H_gen .dirE .dirE hc_S6 hC2_S6 hZ_S6 hS6_sq
  have hAC_12 := augCharge_add Qd hc_S2 hc_S6 hAC_S2 hAC_S6
  have hAC_a1 := augCharge_add Qd hlam hlam hAC_1D hAC_1E
  have hAC_a2 := augCharge_add Qd hlam hlam hAC_DD hAC_DE
  have hAC_b := augCharge_add Qd hc_a hc_a hAC_a1 hAC_a2
  have hAC_dev := augCharge_add Qd hc_b hlam hAC_b hAC_EE
  have hAC_tot := augCharge_add Qd hc_12 hc_dev hAC_12 hAC_dev
  set Ztot : Word d t → (Fin t → Fin m) → ℝ := fun w ρ =>
    (Z_S2 w + Z_S6 w) +
      (((devZ P Qd .one .dirD w ρ + devZ P Qd .one .dirE w ρ) +
        (devZ P Qd .dirD .dirD w ρ + devZ P Qd .dirD .dirE w ρ)) +
        devZ P Qd .dirE .dirE w ρ)
  refine ⟨Ztot, hAC_tot, fun w hw ρ par hpar Y hY α β γ hα hβ hγ => ?_⟩
  set l := SCGreen.barePath P w
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set par0 := canonPar H X
  set Y0 := ordRoots P w
  have hpar0 : SCForest.IsBFSForest H X par0 := canonPar_isBFS H X
  have hY0X : Y0 ⊆ X := ordRoots_subset P w
  have hdeg : ∀ v, H.degree v ≤ d + 1 := exH_degree_le P l
  have hrow_par : ∀ i ∈ X, SCSparse.kStar H X d par 0 i ≤ Crow := fun i _ => by
    have := Hrow V H X par hdeg hpar 0 i; simpa using this
  have hS2_par0 := HZ_S2 w t le_rfl (by rwa [wpre_self]) par0 (by rwa [wpre_self])
  rw [wpre_self] at hS2_par0
  have hS6_par0 := HZ_S6 w t le_rfl (by rwa [wpre_self]) par0 (by rwa [wpre_self])
  rw [wpre_self] at hS6_par0
  have hZS2_ge : 1 ≤ Z_S2 w := hZ_S2.1 w
  have hZS6_ge : 1 ≤ Z_S6 w := hZ_S6.1 w
  have h1D_ge : 1 ≤ devZ P Qd .one .dirD w ρ := hAC_1D.1 w ρ
  have h1E_ge : 1 ≤ devZ P Qd .one .dirE w ρ := hAC_1E.1 w ρ
  have hDD_ge : 1 ≤ devZ P Qd .dirD .dirD w ρ := hAC_DD.1 w ρ
  have hDE_ge : 1 ≤ devZ P Qd .dirD .dirE w ρ := hAC_DE.1 w ρ
  have hEE_ge : 1 ≤ devZ P Qd .dirE .dirE w ρ := hAC_EE.1 w ρ
  have hZS2_le : Z_S2 w ≤ Ztot w ρ := by dsimp only [Ztot]; linarith
  have hZS6_le : Z_S6 w ≤ Ztot w ρ := by dsimp only [Ztot]; linarith
  have hcard_le : ((X \ Y0).card : ℝ) ≤ ((X \ Y).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl hY)
  have hcard_nn : (0 : ℝ) ≤ ((X \ Y).card : ℝ) := Nat.cast_nonneg _
  have hZtot_nn : 0 ≤ Ztot w ρ := by linarith
  -- Master bound for any pair `(k₁, k₂)` of basis directions
  have hpair : ∀ (k₁ k₂ : DirKind) (r s : V → ℝ),
      (∀ i ∈ Y0, r i = evalAtRoot P Qd k₁ (chosenSeq w) (fun j => (ρ j, markSeq w j)) i) →
      (∀ i ∈ Y0, s i = evalAtRoot P Qd k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) i) →
      devZ P Qd k₁ k₂ w ρ ≤ Ztot w ρ ∨ (k₁ = .one ∧ k₂ = .one) →
      |∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j| ≤
        Cbase * (Ztot w ρ + ((X \ Y).card : ℝ)) := by
    intro k₁ k₂ r s hr hs hdev_or
    have hrs : ∀ i ∈ Y0, |r i| ≤ 1 ∧ |s i| ≤ 1 := fun i hi => by
      rw [hr i hi, hs i hi]
      exact ⟨abs_evalAtRoot_le_one hd P Qd k₁ _ _ i, abs_evalAtRoot_le_one hd P Qd k₂ _ _ i⟩
    have hstep1 := bilin_sub_ord H X d par hY hY0X r s hrs hCrow hrow_par
    have hstep2 := bilin_forest_diff_Z hd H X hdeg hpar hpar0 Y0 r s hrs hC2_S2 (by linarith)
      hS2_par0.1
    have hcongr : chosenSeq (wOfC (chosenSeq w)) = chosenSeq w := chosenSeq_wOfC _
    have hlive0 : P.bareLiveP t (wOfC (chosenSeq w)) := (bareLiveP_congr P hcongr).2 hw
    have hbp : SCGreen.barePath P (wOfC (chosenSeq w)) = l := barePath_congr P hcongr
    have hY0eq : ordRoots P (wOfC (chosenSeq w)) = Y0 := ordRoots_congr P hcongr
    have hqeq : ∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par0 i j * s j =
        quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) := by
      unfold quadC
      rw [if_pos hlive0]
      simp only [hbp, hY0eq]
      exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [hr i hi, hs j hj]
    have hstep3 : |∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par0 i j * s j| ≤
        C2_S2 * (Z_S2 w + ((X \ Y0).card : ℝ)) + 2 * C2_S6 * Z_S6 w + Ztot w ρ := by
      rcases hdev_or with hdev_le | ⟨rfl, rfl⟩
      · have hmu := abs_muC_le hd P Qd k₁ k₂ w hw hC2_S2 (by linarith)
          (hS2_par0.2 Y0 hY0X) (fun asg hasg => by
            have := hS6_par0.2 asg hasg 0 le_rfl zero_lt_one
            simpa using this)
        rw [hqeq]
        have htri := abs_add_le
          (quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) - muC P Qd k₁ k₂ (chosenSeq w))
          (muC P Qd k₁ k₂ (chosenSeq w))
        have hcancel : (quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) -
            muC P Qd k₁ k₂ (chosenSeq w)) + muC P Qd k₁ k₂ (chosenSeq w) =
            quadC P Qd k₁ k₂ (chosenSeq w) (fun j => (ρ j, markSeq w j)) := by ring
        rw [hcancel] at htri
        unfold devZ at hdev_le
        linarith
      · have h11 : ∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par0 i j * s j =
            ∑ i ∈ Y0, ∑ j ∈ Y0, SCForest.NMat H X d par0 i j := by
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [hr i hi, hs j hj, evalAtRoot_eq_one P Qd ρ hi, evalAtRoot_eq_one P Qd ρ hj]
          ring
        rw [h11]
        have hS2_Y0 := hS2_par0.2 Y0 hY0X
        nlinarith [mul_nonneg hC2_S6 (by linarith : (0 : ℝ) ≤ Z_S6 w)]
    have htri1 := abs_sub_abs_le_abs_sub
      (∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j)
      (∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par i j * s j)
    have htri2 := abs_sub_abs_le_abs_sub
      (∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par i j * s j)
      (∑ i ∈ Y0, ∑ j ∈ Y0, r i * SCForest.NMat H X d par0 i j * s j)
    have hcomb : |∑ i ∈ Y, ∑ j ∈ Y, r i * SCForest.NMat H X d par i j * s j| ≤
        (2 * Crow + C2_S2) * ((X \ Y).card : ℝ) +
          (Cpar + C2_S2 + 2 * C2_S6 + 1) * Ztot w ρ := by
      have hm1 : Cpar * Z_S2 w ≤ Cpar * Ztot w ρ := mul_le_mul_of_nonneg_left hZS2_le hCpar
      have hm2 : C2_S2 * Z_S2 w ≤ C2_S2 * Ztot w ρ := mul_le_mul_of_nonneg_left hZS2_le hC2_S2
      have hm3 : C2_S2 * ((X \ Y0).card : ℝ) ≤ C2_S2 * ((X \ Y).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_le hC2_S2
      have hm4 : 2 * C2_S6 * Z_S6 w ≤ 2 * C2_S6 * Ztot w ρ :=
        mul_le_mul_of_nonneg_left hZS6_le (by positivity)
      linarith
    have hb1 : (2 * Crow + C2_S2) * ((X \ Y).card : ℝ) ≤ Cbase * ((X \ Y).card : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hcard_nn
    have hb2 : (Cpar + C2_S2 + 2 * C2_S6 + 1) * Ztot w ρ ≤ Cbase * Ztot w ρ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hZtot_nn
    linarith
  have h1_eq : ∀ i ∈ Y0, (1 : ℝ) = evalAtRoot P Qd .one (chosenSeq w) (fun j => (ρ j, markSeq w j)) i :=
    fun i hi => (evalAtRoot_eq_one P Qd ρ hi).symm
  have hD_eq : ∀ i ∈ Y0, dirD P Qd w ρ i =
      evalAtRoot P Qd .dirD (chosenSeq w) (fun j => (ρ j, markSeq w j)) i :=
    fun i hi => (evalAtRoot_eq_dirD P Qd ρ hi).symm
  have hE_eq : ∀ i ∈ Y0, dirE P Qd w ρ i =
      evalAtRoot P Qd .dirE (chosenSeq w) (fun j => (ρ j, markSeq w j)) i :=
    fun i hi => (evalAtRoot_eq_dirE P Qd ρ hi).symm
  have b11 := hpair .one .one (fun _ => 1) (fun _ => 1) h1_eq h1_eq (Or.inr ⟨rfl, rfl⟩)
  have bDD := hpair .dirD .dirD (dirD P Qd w ρ) (dirD P Qd w ρ) hD_eq hD_eq
    (Or.inl (by dsimp only [Ztot]; linarith))
  have bEE := hpair .dirE .dirE (dirE P Qd w ρ) (dirE P Qd w ρ) hE_eq hE_eq
    (Or.inl (by dsimp only [Ztot]; linarith))
  have b1D := hpair .one .dirD (fun _ => 1) (dirD P Qd w ρ) h1_eq hD_eq
    (Or.inl (by dsimp only [Ztot]; linarith))
  have b1E := hpair .one .dirE (fun _ => 1) (dirE P Qd w ρ) h1_eq hE_eq
    (Or.inl (by dsimp only [Ztot]; linarith))
  have bDE := hpair .dirD .dirE (dirD P Qd w ρ) (dirE P Qd w ρ) hD_eq hE_eq
    (Or.inl (by dsimp only [Ztot]; linarith))
  calc |∑ i ∈ Y, ∑ j ∈ Y, (α + β * dirD P Qd w ρ i + γ * dirE P Qd w ρ i) *
          SCForest.NMat H X d par i j * (α + β * dirD P Qd w ρ j + γ * dirE P Qd w ρ j)|
      ≤ 9 * (Cbase * (Ztot w ρ + ((X \ Y).card : ℝ))) :=
        quad_expand Y (SCForest.NMat H X d par) (NMat_symm H X d par) (dirD P Qd w ρ)
          (dirE P Qd w ρ) b11 bDD bEE b1D b1E bDE hα hβ hγ
    _ = 9 * Cbase * (Ztot w ρ + ((X \ Y).card : ℝ)) := by ring

end N
end SCInterp
end CritFPTAS
