import CritFPTAS.SCClkRowsDefsStmt

/-!
# CLOCKS-ROWS node `rootFailCur_unifRem` ([C4A-CUR])

Obligation `scclkrows`, frozen v1 template `SCClkRowsNodes.lean` line 116; node-file convention of
the design report `formalization/reports/SCCLKROWS-design.md` §11.2 (signature copied from
`frozen/scclkrows/plan/PlanSigs.lean`: the frozen binders and conclusion verbatim, then
`H_costNorm_pot : CostPotStmt d` and `H_bFail_le : BFailStmt d`, the `may_assume` nodes).

Source (clocks.md (C4) first line in the changing exterior; exterior.tex Lemma `rootcost`): "in the
changing exterior take one child `i` of the current pivot and use the cost norm in place of the
sum"; the bound is `‖Σ_{i ∈ curRoots, x} G_{≤w}(i,x) b_h(x)‖_* ≤ C(w+1)(h+1)`.

## Proof

1. **Pointwise domination.** On a bare-live word with current vertex `v = v_t`, the head of the
   bare path is `v` (`rootFailCur_unifRem_head`), so every current root is a `G[S]`-neighbour of
   `v` and `rootFailCur P w h ≤ curVal P f` with `f(v) = Σ_{i ~ v} g(i)`,
   `g(i) = Σ_x G_{≤w}(i,x) b_h(x) ≥ 0` (`rootFailCur_unifRem_le_curVal`). Monotonicity of `remSum`
   on live rows (`s1_remSum_mono`) then reduces the claim to `UnifRem (curVal P f) K`, which is
   `H_costNorm_pot` once `‖f‖_G ≤ K`.
2. **Potential norm of `f`.** For every `a`:
   * neighbour comparison (`SCGreen.nbr_bound` at the horizon `|V|`, `greenLe_of_card_le`,
     `greenFn_symm`): `G(a,y) ≤ C₁ G(a,i)` for `y ~ i`, and each `i` has `≤ d+1` neighbours, so
     `Σ_y G(a,y) f(y) ≤ C₁(d+1) Σ_i G(a,i) g(i)` (`rootFailCur_unifRem_nbrPot`);
   * splice (`SCGreen.splice_bound` with first horizon `|V|`): `Σ_i G(a,i) G_{≤w}(i,x) ≤
     C₂(w+1) G(a,x)`, hence `Σ_i G(a,i) g(i) ≤ C₂(w+1) Σ_x G(a,x) b_h(x)`
     (`rootFailCur_unifRem_splicePot`);
   * `H_bFail_le`: `b_h(x) ≤ C₃ Σ_z G_{≤h}(x,z)(m(z)+D(z))`, then the splice again (`C₂(h+1)`),
     then `SCGreen.green_miss_le` (`Σ_z G(a,z) m(z) ≤ 2`) and `green_cycle_bound`
     (`Σ_z G(a,z) D(z) ≤ C₄`).
   The constant `C = C₁(d+1) C₂ C₃ C₂ (2 + max C₄ 0)` is chosen before the graph.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- At a bare-live word the head of the bare path is the current vertex of the bare state. -/
lemma rootFailCur_unifRem_head (P : DirectedProblem V d) :
    ∀ {t : ℕ} (u : Word d t) (bs : BareState V), P.bareRun u = some bs →
      (SCGreen.barePath P u).head? = some bs.cur
  | 0, u, bs, h => by
    have h0 : P.bareRun u = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0] at h
    cases h
    rfl
  | t + 1, u, bs, h => by
    simp only [SCGreen.barePath, h, List.head?_cons]

/-- **Pointwise domination** on bare-live words: the current roots are `G[S]`-neighbours of the
current vertex, so for `g ≥ 0`, `Σ_{i ∈ curRoots} g(i) ≤ curVal P (Σ_{i ~ ·} g(i))`. -/
lemma rootFailCur_unifRem_le_curVal (P : DirectedProblem V d) (g : V → ℝ) (hg : ∀ i, 0 ≤ g i)
    {t : ℕ} (u : Word d t) (hu : P.bareLiveP t u) :
    ∑ i ∈ curRoots P (SCGreen.barePath P u), g i ≤
      curVal P (fun v => ∑ i ∈ P.GS.neighborFinset v, g i) t u := by
  have hu' : (P.bareRun u).isSome = true := hu
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hu'
  have hhead := rootFailCur_unifRem_head P u bs hbs
  have hcv : curVal P (fun v => ∑ i ∈ P.GS.neighborFinset v, g i) t u =
      ∑ i ∈ P.GS.neighborFinset bs.cur, g i := by
    simp only [curVal, hbs]
  rw [hcv]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => hg i
  intro i hi
  simp only [curRoots, Finset.mem_filter] at hi
  obtain ⟨_, v, hv, hadj⟩ := hi
  rw [hhead] at hv
  have hv' : v = bs.cur := (Option.mem_some_iff.1 hv).symm
  subst hv'
  exact (SimpleGraph.mem_neighborFinset _ _ _).2 hadj

/-- `b_h ≥ 0` (a sum of display probabilities, `Walks.disp_nonneg`). -/
lemma rootFailCur_unifRem_bFail_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) : 0 ≤ bFail G d h x :=
  Finset.sum_nonneg fun _ hl => Walks.disp_nonneg x hd hdeg (Finset.mem_filter.1 hl).1

/-- **Splice against a potential**: from the uniform splice bound,
`Σ_i G(a,i) Σ_x G_{≤w}(i,x) u(x) ≤ C(w+1) Σ_x G(a,x) u(x)` for `u ≥ 0`. -/
lemma rootFailCur_unifRem_splicePot (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℝ}
    (hC : 0 ≤ C)
    (hspl : ∀ (w h : ℕ) (x y : V), ∑ v, SCGreen.greenLe G d w x v * SCGreen.greenLe G d h v y ≤
      C * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe G d (w + h) x y)
    (u : V → ℝ) (hu : ∀ x, 0 ≤ u x) (w : ℕ) (a : V) :
    ∑ i, Walks.greenFn G d a i * ∑ x, SCGreen.greenLe G d w i x * u x ≤
      C * ((w : ℝ) + 1) * ∑ x, Walks.greenFn G d a x * u x := by
  have e : ∑ i, Walks.greenFn G d a i * ∑ x, SCGreen.greenLe G d w i x * u x =
      ∑ x, (∑ i, Walks.greenFn G d a i * SCGreen.greenLe G d w i x) * u x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have hs := hspl (Fintype.card V) w a x
  simp_rw [SCGreen.greenLe_of_card_le G d (le_refl (Fintype.card V))] at hs
  rw [SCGreen.greenLe_of_card_le G d (Nat.le_add_right _ _)] at hs
  have hmin : (((min (Fintype.card V) w : ℕ) : ℝ) + 1) ≤ (w : ℝ) + 1 := by
    have : ((min (Fintype.card V) w : ℕ) : ℝ) ≤ w := by exact_mod_cast min_le_right _ _
    linarith
  have hG0 := Walks.greenFn_nonneg G d a x
  calc (∑ i, Walks.greenFn G d a i * SCGreen.greenLe G d w i x) * u x
      ≤ (C * (((min (Fintype.card V) w : ℕ) : ℝ) + 1) * Walks.greenFn G d a x) * u x :=
        mul_le_mul_of_nonneg_right hs (hu x)
    _ ≤ (C * ((w : ℝ) + 1) * Walks.greenFn G d a x) * u x := by
        apply mul_le_mul_of_nonneg_right _ (hu x)
        apply mul_le_mul_of_nonneg_right _ hG0
        exact mul_le_mul_of_nonneg_left hmin hC
    _ = C * ((w : ℝ) + 1) * (Walks.greenFn G d a x * u x) := by ring

/-- **Neighbour comparison against a potential**: from `G_{≤h}(x,y) ≤ C G_{≤h+1}(x',y)` for
`x ~ x'`, `Σ_y G(a,y) Σ_{i ~ y} g(i) ≤ C(d+1) Σ_i G(a,i) g(i)` for `g ≥ 0` on graphs of maximum
degree `≤ d+1`. -/
lemma rootFailCur_unifRem_nbrPot (G : SimpleGraph V) [DecidableRel G.Adj] {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hnbr : ∀ (x x' : V), G.Adj x x' → ∀ (h : ℕ) (y : V),
      SCGreen.greenLe G d h x y ≤ C * SCGreen.greenLe G d (h + 1) x' y)
    (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) (a : V) :
    ∑ y, Walks.greenFn G d a y * ∑ i ∈ G.neighborFinset y, g i ≤
      C * ((d : ℝ) + 1) * ∑ i, Walks.greenFn G d a i * g i := by
  have hcmp : ∀ y i, G.Adj y i → Walks.greenFn G d a y ≤ C * Walks.greenFn G d a i := by
    intro y i hyi
    have hh := hnbr y i hyi (Fintype.card V) a
    rw [SCGreen.greenLe_of_card_le G d (le_refl _),
      SCGreen.greenLe_of_card_le G d (Nat.le_succ _)] at hh
    rw [Walks.greenFn_symm G d a y, Walks.greenFn_symm G d a i]
    exact hh
  calc ∑ y, Walks.greenFn G d a y * ∑ i ∈ G.neighborFinset y, g i
      = ∑ y, ∑ i ∈ G.neighborFinset y, Walks.greenFn G d a y * g i := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i, ∑ y ∈ G.neighborFinset i, Walks.greenFn G d a y * g i := by
        apply Finset.sum_comm'
        intro y i
        simp only [Finset.mem_univ, true_and, and_true, SimpleGraph.mem_neighborFinset]
        exact G.adj_comm y i
    _ ≤ ∑ i, ∑ y ∈ G.neighborFinset i, C * Walks.greenFn G d a i * g i := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y hy => ?_
        rw [SimpleGraph.mem_neighborFinset] at hy
        exact mul_le_mul_of_nonneg_right (hcmp y i hy.symm) (hg i)
    _ = ∑ i, (G.degree i : ℝ) * (C * Walks.greenFn G d a i * g i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    _ ≤ ∑ i, ((d : ℝ) + 1) * (C * Walks.greenFn G d a i * g i) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ?_
        · exact_mod_cast hdeg i
        · exact mul_nonneg (mul_nonneg hC (Walks.greenFn_nonneg G d a i)) (hg i)
    _ = C * ((d : ℝ) + 1) * ∑ i, Walks.greenFn G d a i * g i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end helpers

/-- **[C4A-CUR]** (clocks.md (C4) first line in the changing exterior: "in the changing exterior take
one child `i` of the current pivot and use the cost norm in place of the sum. For the latter omit
`Z` on the right"; exterior.tex: "the left sides so restricted have the same bounds in `‖·‖_*` …
with `Z` replaced by one"): `‖Σ_{i ∈ curRoots, x} G_{≤w}(i,x) b_h(x)‖_* ≤ C(w+1)(h+1)`.
Proved from the `may_assume` nodes `costNorm_pot` and `bFail_le`. -/
theorem rootFailCur_unifRem {d : ℕ} (hd : 2 ≤ d)
    (H_costNorm_pot : CostPotStmt d)
    (H_bFail_le : BFailStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (w h : ℕ),
      UnifRem P.bareLiveP (rootFailCur P w h) (C * ((w : ℝ) + 1) * ((h : ℝ) + 1)) := by
  obtain ⟨C1, hC1, hnbr⟩ := SCGreen.nbr_bound.{0} hd
  obtain ⟨C2, hC2, hspl⟩ := SCGreen.splice_bound.{0} hd
  obtain ⟨C3, hC3, hb⟩ := H_bFail_le
  obtain ⟨C4, hcyc⟩ := green_cycle_bound hd
  have hC4 : 0 ≤ max C4 0 := le_max_right _ _
  have hd1 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
  refine ⟨C1 * ((d : ℝ) + 1) * C2 * C3 * C2 * (2 + max C4 0), ?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 + max C4 0 := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1 hd1) hC2) hC3) hC2) this
  intro V _ _ P w h
  have hdeg : ∀ v, P.GS.degree v ≤ d + 1 := P.GS_degree_le
  have hspl' := hspl V P.GS hdeg
  -- the failure probabilities and their `G_{≤w}`-smoothing from the roots
  have hbF0 : ∀ x, 0 ≤ bFail P.GS d h x :=
    rootFailCur_unifRem_bFail_nonneg P.GS (by omega) hdeg h
  have hg0 : ∀ i, 0 ≤ ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x := fun i =>
    Finset.sum_nonneg fun x _ => mul_nonneg (SCGreen.greenLe_nonneg _ _ _ _ _) (hbF0 x)
  -- the vertex function `f(v) = Σ_{i ~ v} Σ_x G_{≤w}(i,x) b_h(x)`
  have hf0 : ∀ v, 0 ≤ ∑ i ∈ P.GS.neighborFinset v,
      ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x := fun v =>
    Finset.sum_nonneg fun i _ => hg0 i
  -- `m + D ≥ 0`
  have hmD0 : ∀ z, 0 ≤ SCGreen.missFrac P.GS d z + cycleSum P.GS d z := fun z =>
    add_nonneg (SCGreen.missFrac_nonneg P.GS d hdeg z) (bdc_cycleSum_nonneg P.GS d z)
  -- potential norm of `b_h`: `Σ_x G(a,x) b_h(x) ≤ C₃ C₂ (h+1) (2 + C₄)`
  have hbpot : ∀ a, ∑ x, Walks.greenFn P.GS d a x * bFail P.GS d h x ≤
      C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)) := by
    intro a
    have hmD : ∑ z, Walks.greenFn P.GS d a z *
        (SCGreen.missFrac P.GS d z + cycleSum P.GS d z) ≤ 2 + max C4 0 := by
      have e : ∑ z, Walks.greenFn P.GS d a z *
          (SCGreen.missFrac P.GS d z + cycleSum P.GS d z) =
          ∑ z, Walks.greenFn P.GS d a z * SCGreen.missFrac P.GS d z +
            ∑ z, Walks.greenFn P.GS d a z * cycleSum P.GS d z := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [e]
      have h1 := SCGreen.green_miss_le (G := P.GS) (d := d) (by omega) hdeg a
      have h2 := hcyc V P.GS hdeg a
      have h3 : C4 ≤ max C4 0 := le_max_left _ _
      linarith
    calc ∑ x, Walks.greenFn P.GS d a x * bFail P.GS d h x
        ≤ ∑ x, Walks.greenFn P.GS d a x * (C3 * ∑ z, SCGreen.greenLe P.GS d h x z *
            (SCGreen.missFrac P.GS d z + cycleSum P.GS d z)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb V P.GS hdeg h x)
            (Walks.greenFn_nonneg _ _ _ _)
      _ = C3 * ∑ x, Walks.greenFn P.GS d a x * ∑ z, SCGreen.greenLe P.GS d h x z *
            (SCGreen.missFrac P.GS d z + cycleSum P.GS d z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ C3 * (C2 * ((h : ℝ) + 1) * ∑ z, Walks.greenFn P.GS d a z *
            (SCGreen.missFrac P.GS d z + cycleSum P.GS d z)) :=
          mul_le_mul_of_nonneg_left
            (rootFailCur_unifRem_splicePot P.GS hC2 hspl' _ hmD0 h a) hC3
      _ ≤ C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)) := by
          have hh1 : (0 : ℝ) ≤ (h : ℝ) + 1 := by positivity
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmD (mul_nonneg hC2 hh1)) hC3
  -- `‖f‖_G ≤ C(w+1)(h+1)`
  have hpot : PotLe P.GS d (fun v => ∑ i ∈ P.GS.neighborFinset v,
      ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x)
      (C1 * ((d : ℝ) + 1) * C2 * C3 * C2 * (2 + max C4 0) * ((w : ℝ) + 1) * ((h : ℝ) + 1)) := by
    intro a
    have hw1 : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
    calc ∑ y, Walks.greenFn P.GS d a y * ∑ i ∈ P.GS.neighborFinset y,
          ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x
        ≤ C1 * ((d : ℝ) + 1) * ∑ i, Walks.greenFn P.GS d a i *
            ∑ x, SCGreen.greenLe P.GS d w i x * bFail P.GS d h x :=
          rootFailCur_unifRem_nbrPot P.GS hC1 hdeg (hnbr V P.GS hdeg) _ hg0 a
      _ ≤ C1 * ((d : ℝ) + 1) * (C2 * ((w : ℝ) + 1) *
            ∑ x, Walks.greenFn P.GS d a x * bFail P.GS d h x) :=
          mul_le_mul_of_nonneg_left (rootFailCur_unifRem_splicePot P.GS hC2 hspl' _ hbF0 w a)
            (mul_nonneg hC1 hd1)
      _ ≤ C1 * ((d : ℝ) + 1) * (C2 * ((w : ℝ) + 1) *
            (C3 * (C2 * ((h : ℝ) + 1) * (2 + max C4 0)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbpot a) (mul_nonneg hC2 hw1))
            (mul_nonneg hC1 hd1)
      _ = C1 * ((d : ℝ) + 1) * C2 * C3 * C2 * (2 + max C4 0) * ((w : ℝ) + 1) *
            ((h : ℝ) + 1) := by ring
  -- the cost norm of `curVal f` (COST-POT), then pointwise domination on bare-live rows
  have hcur := H_costNorm_pot P _ hf0 hpot
  intro k t u
  refine le_trans ?_ (hcur k t u)
  refine s1_remSum_mono P.bareLiveP 0 (fun t _ u hu => ?_) k t u (Nat.zero_le _)
  exact rootFailCur_unifRem_le_curVal P _ hg0 u hu

/-- The node under the name used by the workflow task (same type as `rootFailCur_unifRem`). -/
theorem rootFailCur_unifRem_proof {d : ℕ} (hd : 2 ≤ d)
    (H_costNorm_pot : CostPotStmt d)
    (H_bFail_le : BFailStmt d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (w h : ℕ),
      UnifRem P.bareLiveP (rootFailCur P w h) (C * ((w : ℝ) + 1) * ((h : ℝ) + 1)) :=
  rootFailCur_unifRem hd H_costNorm_pot H_bFail_le

end NP
end SCClkRows
end CritFPTAS

