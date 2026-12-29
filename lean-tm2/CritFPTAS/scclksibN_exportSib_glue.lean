import CritFPTAS.SCClkSibBasic
import CritFPTAS.scclkrowsFinal
import CritFPTAS.scclkrowsN_potLe_ball
import CritFPTAS.scclkrowsN_tlim_approx
import CritFPTAS.ScaleLemma1

/-!
# scclksib node `exportSib_glue` ([EXPORT-SIB-GLUE]): proof

Frozen statement: `SCClkSibNodes.lean` v1 (`N.exportSib_glue`, sha256 `4d4ff376…ddc424d0`),
conclusion `ExportSibStmt d` (`SCClkSibDefs.lean` §5, sha256 `a5f540fc…c40b794d`). The theorem
`NP.exportSib_glue` below has the template's signature verbatim (same binders, same order); its
`may_assume` inputs `sib_rest` and `sib_cont` already are hypotheses of the frozen statement
(`H_rest : SibRestNodeStmt d`, `H_cont : SibContStmt d`), so no hypothesis is added.
`NP.exportSib_glue_proof` is the same theorem under the prover-task name.

Source (pathpairs.tex, proof of Lemma `pairmajor`, paragraph "Two large rows": "all terms in which
both main pieces start on large rows cost at most `C((TV')(i)+(TV')(i'))` by (intlarge) … By Lemmas
`blockrows` and `clockmajor` this cost is approximable by cycles, also after summing over neighbors
by (neighbors). The resulting error can be taken arbitrarily small in both norms"; and "We may take
the supremum before applying the two norms and include zero activities by continuity"; clocks.md
(C33)).

## Proof (design report §5.3 / §12.3, adapted to review P4)

Order of constants (P16: all fixed before the graph / problem):
`H_c11 → c`; `H_rest c → α, δ, J`; `c11` at `J → A, M', C₁₁, C_J`; `H_intW → c_I, C_I`;
`C_q = 2·rdCA(d)²·C_I`; `H_c12GT → C_T`; `SCClkRows.NP.rd_c13 → RdC13Stmt d α δ C_q A M' C₁₃` with
`C₁₃ = rdCR(d)²·C₁₁·(16/c)`; `potLe_ball` at radius `1 → C_b`. For `ε > 0`:
`ε' = ε/(C₁₃C_b + 1)`; the rest `SibRestStmt d α δ A M'` at `ε/2 → a₁, C₁`; `C12Approx` at
`f = V'` and `ε' → C_a, R` (uniform in the grid `j`). Output radius `max a₁ (R+1)`, constant
`C₁ + C₁₃·max C_a 0`.

* **Pointwise, one pair** (`exportSib_glue_pair`). At a positive admissible model and children
  `i ≠ i'` of `v`: `N = (N − (Term−SS+LL)) + sibRest_j + LLpp_j`; `|N − (Term−SS+LL)| ≤ C_n/(j+1)`
  (`sib_c9_pair`, for `2|T|ε_{j+1} ≤ 1`, true for `j ≥ ⌈2|T|δ⌉`, `rd_eps_facts`);
  `|LLpp_j| ≤ (X_i + X_{i'})/2` (`sib_large2`); `X_u ≤ C₁₃ TV'_{j+1}(u) + C_u/(j+1)` (RdC13);
  `TV'_{j+1}(u) ≤ C_a Σ_{dist(u,·)≤R} c_G + e_j(u)`; `ballSum_R(i) ≤ ballSum_{R+1}(v)`
  (`exportSib_glue_ballSum_nbr`); `e_j(i) + e_j(i') ≤ ballSum_1(e_j)(v)`
  (`exportSib_glue_pair_le_ball`); `|sibRest_j| ≤ K + η` for large `j`. Passing to the limit
  (`exportSib_glue_lim`: `frequently_lt_of_liminf_lt` and `C_n/(j+1) → 0`) and then `η → 0`:
  `|N| ≤ K + C₁₃ C_a ballSum_{R+1}(v) + (C₁₃/2) liminf_j ballSum_1(e_j)(v)`.
* **The large remainder** (`exportSib_glue_large`): `E_L(v) = (C₁₃/2) liminf_j ballSum_1(e_j)(v)`.
  `‖ballSum_1(e_j)‖_G ≤ C_b ε'` (`SCClkRows.NP.potLe_ball`, radius 1), hence pointwise
  `0 ≤ ballSum_1(e_j) ≤ C_b ε'` (`SCClkRows.NP.tlim_approx_le_of_potLe`, `G(x,x) ≥ 1`), so the
  `liminf` is genuine; `‖E_L‖_G ≤ (C₁₃/2) C_b ε' ≤ ε/2` by Fatou on finite sums
  (`SCClkRows.NP.tlim_approx_potLe_liminf`).
* **Part (i)** (single pivot, `‖·‖_G`): `E = E_rest + E_L` (`SCClkRows.NP.potLe_ball_add`); zero
  activities by `H_cont`; the supremum by `Bsup_le`.
* **Part (ii)** (bare path, `‖·‖_*`): `E = E_rest + curVal E_L`; `UnifRem` of `curVal E_L` by
  `H_cost` (`CostPotStmt`), the sum by `s1_remSum_add`; `sibB`, `ballD`, `curVal` at the current
  vertex `bs.cur`.

Reused (exact names): `SCClkSib.sib_c9_pair`, `SCClkSib.sib_large2`, `SCClkSib.Bsup_le`,
`SCClkSib.sib_ballSum_nonneg`, `SCClkSib.sib_cycleSum_nonneg` (SCClkSibBasic);
`SCClkRows.NP.c6_ballG_mono` (scclkrowsN_c6), `SCClkRows.NP.c11_ball_sub` (scclkrowsN_c11);
`SCClkRows.NP.rd_c13`, `SCClkRows.NP.RdC13Stmt`, `SCClkRows.NP.rd_eps_facts`, `SCClkRows.NP.rdCA`,
`SCClkRows.NP.rdCR` (SCClkRowsRd); `SCClkRows.NP.potLe_ball`, `SCClkRows.NP.potLe_ball_add`
(scclkrowsN_potLe_ball); `SCClkRows.NP.tlim_approx_le_of_potLe`,
`SCClkRows.NP.tlim_approx_liminf_nonneg`, `SCClkRows.NP.tlim_approx_potLe_liminf`
(scclkrowsN_tlim_approx); `s1_remSum_add` (ScaleLemma1); `DirectedProblem.GS_degree_le`. The
constant chain is the reviewer's `Rev.glue_plumbing` (`scratch/scclksibrev/Probe.lean`). Mathlib:
`Filter.frequently_lt_of_liminf_lt`, `Filter.isCoboundedUnder_ge_of_le`,
`tendsto_one_div_add_atTop_nhds_zero_nat`, `Filter.Frequently.and_eventually`,
`Filter.eventually_ge_atTop`, `le_of_forall_pos_le_add`, `Finset.sum_pair`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `abs_add_le`, `Nat.le_ceil`. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph Filter Topology SCClkRows

/-! ## Ball sums -/

section balls

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ball sums of a nonnegative function grow with the radius (from the root
`SCClkRows.NP.c6_ballG_mono`). -/
theorem exportSib_glue_ballSum_mono {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) {r r' : ℕ} (h : r ≤ r')
    (x : V) : ballSum G f r x ≤ ballSum G f r' x :=
  sum_le_sum_of_subset_of_nonneg (SCClkRows.NP.c6_ballG_mono G h) (fun y _ _ => hf y)

/-- The ball of radius `r` around a neighbour `i` of `v` lies in the ball of radius `r+1` around
`v` (exterior.tex (neighbors); from the root `SCClkRows.NP.c11_ball_sub`). -/
theorem exportSib_glue_ballSum_nbr {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) {v i : V} (hvi : G.Adj v i)
    (r : ℕ) : ballSum G f r i ≤ ballSum G f (r + 1) v :=
  sum_le_sum_of_subset_of_nonneg (SCClkRows.NP.c11_ball_sub G hvi r) (fun y _ _ => hf y)

/-- Two distinct neighbours of `v` contribute to the radius-one ball sum at `v`. -/
theorem exportSib_glue_pair_le_ball {f : V → ℝ} (hf : ∀ y, 0 ≤ f y) {v i i' : V} (hne : i ≠ i')
    (hvi : G.Adj v i) (hvi' : G.Adj v i') : f i + f i' ≤ ballSum G f 1 v := by
  unfold ballSum
  rw [← sum_pair hne]
  refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => hf y)
  simp only [ballG, mem_filter, mem_univ, true_and]
  rcases mem_insert.1 hy with h | h
  · subst h
    exact ⟨SimpleGraph.Walk.cons hvi SimpleGraph.Walk.nil, by simp⟩
  · rw [mem_singleton] at h
    subst h
    exact ⟨SimpleGraph.Walk.cons hvi' SimpleGraph.Walk.nil, by simp⟩

end balls

/-! ## Passing to the limit along the grids -/

/-- If eventually `X ≤ B + C_n/(j+1) + C s_j` with `s` bounded above and `C ≥ 0`, then
`X ≤ B + C liminf_j s_j` (the liminf over grids of the source's "for all large grids"). -/
theorem exportSib_glue_lim {X B C Cn S : ℝ} (hC : 0 ≤ C) {s : ℕ → ℝ} (hsS : ∀ j, s j ≤ S)
    (h : ∀ᶠ j : ℕ in atTop, X ≤ B + Cn / ((j : ℝ) + 1) + C * s j) :
    X ≤ B + C * liminf s atTop := by
  refine le_of_forall_pos_le_add fun t ht => ?_
  have hC2 : 0 < C + 2 := by linarith
  set γ : ℝ := t / (C + 2) with hγ
  have hγ0 : 0 < γ := div_pos ht hC2
  have hfreq : ∃ᶠ j in atTop, s j < liminf s atTop + γ :=
    frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hsS) (lt_add_of_pos_right _ hγ0)
  have hlim : Tendsto (fun j : ℕ => Cn / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Cn
    simpa only [mul_zero, mul_one_div] using h0
  have hev : ∀ᶠ j : ℕ in atTop, Cn / ((j : ℝ) + 1) < γ := (tendsto_order.1 hlim).2 γ hγ0
  obtain ⟨j, hs, hX, hc⟩ := (hfreq.and_eventually (h.and hev)).exists
  have h1 : C * s j ≤ C * (liminf s atTop + γ) := mul_le_mul_of_nonneg_left hs.le hC
  have h2 : γ * (C + 2) = t := by rw [hγ]; field_simp
  nlinarith

/-! ## One pair of children -/

/-- **The pointwise bound at one pair** (design report §5.3): at a positive model with activities in
`[0, λ_c]` and two distinct neighbours `i, i' ∈ T` of `v`, if the rest is eventually `≤ K + η` for
every `η > 0`, then
`|N(i,i')| ≤ K + C₁₃ C_a Σ_{dist(v,·) ≤ R+1} c_G + (C₁₃/2) liminf_j Σ_{dist(v,·) ≤ 1} e_j`. -/
theorem exportSib_glue_pair {d : ℕ} {α δ Cq A M' C13 Ca : ℝ} {R : ℕ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hC13 : 0 ≤ C13) (hCa : 0 ≤ Ca)
    (H13 : SCClkRows.NP.RdC13Stmt d α δ Cq A M' C13)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1) (e : ℕ → V → ℝ) (he0 : ∀ j x, 0 ≤ e j x) {S : ℝ}
    (heS : ∀ j x, ballSum G (e j) 1 x ≤ S)
    (hTV : ∀ j x, TV' G d α δ Cq A M' (j + 1) x ≤ Ca * ballSum G (cycleSum G d) R x + e j x)
    {T : Finset V} {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) (hbT : ∀ x ∈ T, 0 < b x)
    {v i i' : V} (hi : i ∈ T) (hi' : i' ∈ T) (hne : i ≠ i') (hvi : G.Adj v i)
    (hvi' : G.Adj v i') {K : ℝ}
    (hrest : ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      |sibRest G T b α δ d A M' j i i'| ≤ K + η) :
    |ncov G b T i i'| ≤ K + C13 * Ca * ballSum G (cycleSum G d) (R + 1) v +
      C13 / 2 * liminf (fun j => ballSum G (e j) 1 v) atTop := by
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  obtain ⟨Cn, hCn, hc9⟩ := sib_c9_pair (G := G) (T := T) (b := b) (d := d) hb0
    (fun x => (hb x).2) hbT hδ0.le hδ1 α hi (Ne.symm hne)
  obtain ⟨Cn1, j1, h1⟩ := H13 V G hdeg T b hb hbT i hi
  obtain ⟨Cn2, j2, h2⟩ := H13 V G hdeg T b hb hbT i' hi'
  have h1' : ∀ j : ℕ, j1 ≤ j → rdLargeSq G T b α δ d A M' j i ≤
      C13 * TV' G d α δ Cq A M' (j + 1) i + Cn1 / ((j : ℝ) + 1) := h1
  have h2' : ∀ j : ℕ, j2 ≤ j → rdLargeSq G T b α δ d A M' j i' ≤
      C13 * TV' G d α δ Cq A M' (j + 1) i' + Cn2 / ((j : ℝ) + 1) := h2
  -- the grid condition of the discrete (C9)
  set j3 : ℕ := ⌈2 * (T.card : ℝ) * δ⌉₊ with hj3
  have hcond : ∀ j : ℕ, j3 ≤ j → 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 1 := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have heps := (SCClkRows.NP.rd_eps_facts hδ0.le j).2.2.1
    have hceil : 2 * (T.card : ℝ) * δ ≤ (j : ℝ) := by
      have h0 := Nat.le_ceil (2 * (T.card : ℝ) * δ)
      have h0' : ((j3 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      rw [← hj3] at h0
      linarith
    have hT0 : (0 : ℝ) ≤ 2 * (T.card : ℝ) := by positivity
    calc 2 * (T.card : ℝ) * epsJ δ (j + 1) ≤ 2 * (T.card : ℝ) * (δ / ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left heps hT0
      _ = 2 * (T.card : ℝ) * δ / ((j : ℝ) + 1) := by ring
      _ ≤ 1 := by rw [div_le_one hjpos]; linarith
  -- the (C9) error in terms of `sibRest + LLpp`
  have hc9' : ∀ j : ℕ, j3 ≤ j → |ncov G b T i i' - (sibRest G T b α δ d A M' j i i' +
      rdLLpp G T b α δ d A M' j i i')| ≤ Cn / ((j : ℝ) + 1) := by
    intro j hj
    have := hc9 j (hcond j hj)
    simpa only [sibRest, sub_add_cancel] using this
  have hcyc0 : ∀ y, 0 ≤ cycleSum G d y := sib_cycleSum_nonneg G d
  have hmain : ∀ η : ℝ, 0 < η → |ncov G b T i i'| ≤ (K + C13 * Ca *
      ballSum G (cycleSum G d) (R + 1) v + C13 / 2 * liminf (fun j => ballSum G (e j) 1 v) atTop)
        + η := by
    intro η hη
    obtain ⟨j₀, hj₀⟩ := hrest η hη
    have hev : ∀ᶠ j : ℕ in atTop, |ncov G b T i i'| ≤
        (K + η + C13 * Ca * ballSum G (cycleSum G d) (R + 1) v) +
          (Cn + |Cn1| + |Cn2|) / ((j : ℝ) + 1) + C13 / 2 * ballSum G (e j) 1 v := by
      filter_upwards [eventually_ge_atTop (max (max j₀ j3) (max j1 j2))] with j hj
      have hj₀' : j₀ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
      have hj3' : j3 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
      have hj1' : j1 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
      have hj2' : j2 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
      have hjpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      set N := ncov G b T i i'
      set Rj := sibRest G T b α δ d A M' j i i'
      set Lj := rdLLpp G T b α δ d A M' j i i'
      have htri : |N| ≤ |N - (Rj + Lj)| + |Rj| + |Lj| := by
        calc |N| = |(N - (Rj + Lj)) + Rj + Lj| := by ring_nf
          _ ≤ |(N - (Rj + Lj)) + Rj| + |Lj| := abs_add_le _ _
          _ ≤ |N - (Rj + Lj)| + |Rj| + |Lj| := by
              gcongr; exact abs_add_le _ _
      have hA := hc9' j hj3'
      have hB := hj₀ j hj₀'
      have hC := sib_large2 (G := G) (T := T) (α := α) hb0 hδ0.le d A M' j i i'
      have hD1 := h1' j hj1'
      have hD2 := h2' j hj2'
      have hE1 := mul_le_mul_of_nonneg_left (hTV j i) hC13
      have hE2 := mul_le_mul_of_nonneg_left (hTV j i') hC13
      have hF1 := mul_le_mul_of_nonneg_left (exportSib_glue_ballSum_nbr G hcyc0 hvi R)
        (mul_nonneg hC13 hCa)
      have hF2 := mul_le_mul_of_nonneg_left (exportSib_glue_ballSum_nbr G hcyc0 hvi' R)
        (mul_nonneg hC13 hCa)
      have hH := mul_le_mul_of_nonneg_left
        (exportSib_glue_pair_le_ball G (he0 j) hne hvi hvi') hC13
      have hq1 : Cn1 / ((j : ℝ) + 1) ≤ |Cn1| / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (le_abs_self _) hjpos.le
      have hq2 : Cn2 / ((j : ℝ) + 1) ≤ |Cn2| / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right (le_abs_self _) hjpos.le
      have hq1' : 0 ≤ |Cn1| / ((j : ℝ) + 1) := div_nonneg (abs_nonneg _) hjpos.le
      have hq2' : 0 ≤ |Cn2| / ((j : ℝ) + 1) := div_nonneg (abs_nonneg _) hjpos.le
      have hsplit : (Cn + |Cn1| + |Cn2|) / ((j : ℝ) + 1) =
          Cn / ((j : ℝ) + 1) + |Cn1| / ((j : ℝ) + 1) + |Cn2| / ((j : ℝ) + 1) := by ring
      rw [hsplit]
      have hE1' : C13 * TV' G d α δ Cq A M' (j + 1) i ≤
          C13 * Ca * ballSum G (cycleSum G d) R i + C13 * e j i := by linarith
      have hE2' : C13 * TV' G d α δ Cq A M' (j + 1) i' ≤
          C13 * Ca * ballSum G (cycleSum G d) R i' + C13 * e j i' := by linarith
      have hH' : C13 * e j i + C13 * e j i' ≤ C13 * ballSum G (e j) 1 v := by linarith
      linarith
    have hlim := exportSib_glue_lim (S := S) (by positivity : (0 : ℝ) ≤ C13 / 2)
      (s := fun j => ballSum G (e j) 1 v) (fun j => heS j v) hev
    linarith
  exact le_of_forall_pos_le_add hmain

/-! ## The large-row remainder on one graph -/

/-- **The large-row remainder** `E_L(v) = (C₁₃/2) liminf_j Σ_{dist(v,·) ≤ 1} e_j` on one graph
(pathpairs.tex: "this cost is approximable by cycles, also after summing over neighbors by
(neighbors). The resulting error can be taken arbitrarily small in both norms"): nonnegative, with
`‖E_L‖_G ≤ (C₁₃/2) C_b ε'`, and the pair bound of `exportSib_glue_pair` holds with it. -/
theorem exportSib_glue_large {d : ℕ} {α δ Cq A M' C13 Ca Cb ε' : ℝ} {R : ℕ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hC13 : 0 ≤ C13) (H13 : SCClkRows.NP.RdC13Stmt d α δ Cq A M' C13)
    (hball : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → ∀ K : ℝ, PotLe G d f K →
        PotLe G d (ballSum G f 1) (Cb * K))
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d + 1)
    (happ : ∀ j : ℕ, ∃ e : V → ℝ, (∀ x, 0 ≤ e x) ∧ PotLe G d e ε' ∧
      ∀ x, TV' G d α δ Cq A M' (j + 1) x ≤ Ca * ∑ y ∈ ballG G x R, cycleSum G d y + e x) :
    ∃ EL : V → ℝ, (∀ v, 0 ≤ EL v) ∧ PotLe G d EL (C13 / 2 * (Cb * ε')) ∧
      ∀ (T : Finset V) (b : V → ℝ), (∀ v, 0 ≤ b v ∧ b v ≤ lamc d) → (∀ x ∈ T, 0 < b x) →
        ∀ v i i' : V, i ∈ T → i' ∈ T → i ≠ i' → G.Adj v i → G.Adj v i' → ∀ K : ℝ,
          (∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
            |sibRest G T b α δ d A M' j i i'| ≤ K + η) →
          |ncov G b T i i'| ≤ K + C13 * max Ca 0 * ballSum G (cycleSum G d) (R + 1) v + EL v := by
  choose e he0 hepot hle using happ
  have hg0 : ∀ j x, 0 ≤ ballSum G (e j) 1 x := fun j x => sib_ballSum_nonneg G (he0 j) 1 x
  have hgpot : ∀ j, PotLe G d (ballSum G (e j) 1) (Cb * ε') := fun j =>
    hball V G hdeg (e j) (he0 j) ε' (hepot j)
  have hgS : ∀ j x, ballSum G (e j) 1 x ≤ Cb * ε' := fun j x =>
    SCClkRows.NP.tlim_approx_le_of_potLe G d (hg0 j) (hgpot j) x
  have hcyc0 : ∀ y, 0 ≤ cycleSum G d y := sib_cycleSum_nonneg G d
  refine ⟨fun v => C13 / 2 * liminf (fun j => ballSum G (e j) 1 v) atTop, fun v => ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity)
      (SCClkRows.NP.tlim_approx_liminf_nonneg _ (fun j => hg0 j v) (fun j => hgS j v))
  · intro x
    have hF := SCClkRows.NP.tlim_approx_potLe_liminf G d (fun j => ballSum G (e j) 1) hg0 hgpot x
    have hF' : ∑ y, Walks.greenFn G d x y * liminf (fun j => ballSum G (e j) 1 y) atTop ≤
        Cb * ε' := hF
    calc ∑ y, Walks.greenFn G d x y * (C13 / 2 * liminf (fun j => ballSum G (e j) 1 y) atTop)
        = C13 / 2 * ∑ y, Walks.greenFn G d x y * liminf (fun j => ballSum G (e j) 1 y) atTop := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
      _ ≤ C13 / 2 * (Cb * ε') := mul_le_mul_of_nonneg_left hF' (by positivity)
  · intro T b hb hbT v i i' hi hi' hne hvi hvi' K hK
    have hTV : ∀ j x, TV' G d α δ Cq A M' (j + 1) x ≤
        max Ca 0 * ballSum G (cycleSum G d) R x + e j x := by
      intro j x
      have h0 := hle j x
      have hs0 : 0 ≤ ∑ y ∈ ballG G x R, cycleSum G d y := sum_nonneg fun y _ => hcyc0 y
      have h1 : Ca * ∑ y ∈ ballG G x R, cycleSum G d y ≤
          max Ca 0 * ∑ y ∈ ballG G x R, cycleSum G d y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      show _ ≤ max Ca 0 * ∑ y ∈ ballG G x R, cycleSum G d y + e j x
      linarith
    exact exportSib_glue_pair hδ0 hδ1 hC13 (le_max_right _ _) H13 G hdeg e he0 hgS hTV hb hbT
      hi hi' hne hvi hvi' hK

/-! ## The node -/

/-- **[EXPORT-SIB-GLUE]** (pathpairs.tex, proof of Lemma `pairmajor`, paragraph "Two large rows":
"all terms in which both main pieces start on large rows cost at most `C((TV')(i)+(TV')(i'))` by
(intlarge) … By Lemmas `blockrows` and `clockmajor` this cost is approximable by cycles, also after
summing over neighbors by (neighbors). The resulting error can be taken arbitrarily small in both
norms"; and "We may take the supremum before applying the two norms and include zero activities by
continuity"; clocks.md (C33)). Signature verbatim from the frozen template `N.exportSib_glue`
(`SCClkSibNodes.lean` v1). -/
theorem exportSib_glue {d : ℕ} (hd : 2 ≤ d) (H_intW : IntWSqStmt d) (H_c11 : C11Stmt d)
    (H_c12GT : C12GTStmt d) (H_c12act : C12ActStmt d) (H_c12approx : C12ApproxStmt d)
    (H_cost : CostPotStmt d) (H_rest : SibRestNodeStmt d) (H_cont : SibContStmt d) :
    ExportSibStmt d := by
  -- the order of constants (pathpairs.tex: `c` → `α, δ` → `J` → the `c11` outputs at `J`)
  obtain ⟨c, hc, h11⟩ := H_c11
  obtain ⟨α, δ, J, hα, hα2, hδ, hδ1, hJ, hrest⟩ := H_rest c hc
  obtain ⟨A, M', C11, CJ, hA, hM', hC11, hCJ, hV, happ, hblk⟩ := h11 J hJ
  obtain ⟨cI, CI, hcI, hCI, hI⟩ := H_intW
  have hCq : (0 : ℝ) ≤ 2 * SCClkRows.NP.rdCA d ^ 2 * CI := by positivity
  obtain ⟨CT, -, hT⟩ := H_c12GT hα hα2 hδ hδ1 hCq
  have H13 := SCClkRows.NP.rd_c13 hd H_c12act hcI hCI hI hc hM' hC11 hblk hα hδ hδ1 hT
  have hSR := hrest A M' C11 CJ hA hM' hC11 hCJ hV happ hblk
  have hC13 : (0 : ℝ) ≤ SCClkRows.NP.rdCR d ^ 2 * C11 * (16 / c) := by positivity
  have hV0 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x : V, 0 ≤ V'fun G d A M' x :=
    fun V _ _ G _ hdeg x => (hV V G hdeg).1 x
  have hTapp := H_c12approx hα hα2 hδ hδ1 hCq
    (fun _V _ _ G _ (_ : Unit) => V'fun G d A M') hV0 happ
  obtain ⟨Cb, hCb, hball⟩ := SCClkRows.NP.potLe_ball hd 1
  intro ε hε
  set C13 := SCClkRows.NP.rdCR d ^ 2 * C11 * (16 / c) with hC13_def
  have hden : 0 < C13 * Cb + 1 := by positivity
  set ε' : ℝ := ε / (C13 * Cb + 1) with hε'
  have hε'0 : 0 < ε' := div_pos hε hden
  have hkey : C13 / 2 * (Cb * ε') ≤ ε / 2 := by
    have e1 : ε' * (C13 * Cb + 1) = ε := by rw [hε']; field_simp
    nlinarith
  obtain ⟨a₁, C₁, hC₁, hpot, hpath⟩ := hSR (ε / 2) (by positivity)
  obtain ⟨Ca, R, hCR⟩ := hTapp ε' hε'0
  have hCa : 0 ≤ max Ca 0 := le_max_right _ _
  refine ⟨max a₁ (R + 1), C₁ + C13 * max Ca 0, by positivity, ?_, ?_⟩
  · -- (i) the single-pivot exterior, potential norm
    intro V _ _ G _ hdeg
    obtain ⟨Er, hEr0, hErpot, hEr⟩ := hpot V G hdeg
    obtain ⟨EL, hEL0, hELpot, hEL⟩ :=
      exportSib_glue_large hδ hδ1 hC13 H13 hball G hdeg (hCR V G hdeg)
    have hcyc0 : ∀ y, 0 ≤ cycleSum G d y := sib_cycleSum_nonneg G d
    refine ⟨fun v => Er v + EL v, fun v => add_nonneg (hEr0 v) (hEL0 v), fun x => ?_, fun v => ?_⟩
    · have := SCClkRows.NP.potLe_ball_add hErpot hELpot x
      linarith
    · have hK0 : 0 ≤ C₁ * ballSum G (cycleSum G d) a₁ v + Er v +
          C13 * max Ca 0 * ballSum G (cycleSum G d) (R + 1) v + EL v := by
        have := sib_ballSum_nonneg G hcyc0 a₁ v
        have := sib_ballSum_nonneg G hcyc0 (R + 1) v
        have := hEr0 v
        have := hEL0 v
        positivity
      have hS : hStar G d v ≤ C₁ * ballSum G (cycleSum G d) a₁ v + Er v +
          C13 * max Ca 0 * ballSum G (cycleSum G d) (R + 1) v + EL v := by
        refine Bsup_le (G := G) (d := d) (T := univ.erase v) (X := univ.filter (G.Adj v))
          (v := v) hK0 fun b hb i hi i' hi' hne hvi hvi' => ?_
        refine H_cont G (univ.erase v) (univ.filter (G.Adj v)) i i' _ hb fun b' hb' hpos => ?_
        exact hEL (univ.erase v) b' hb'.1 hpos v i i' hi hi' hne hvi hvi' _
          (fun η hη => hEr v b' hb' hpos i i' hne hvi hvi' η hη)
      have hm1 := exportSib_glue_ballSum_mono G hcyc0 (le_max_left a₁ (R + 1)) v
      have hm2 := exportSib_glue_ballSum_mono G hcyc0 (le_max_right a₁ (R + 1)) v
      have hm1' := mul_le_mul_of_nonneg_left hm1 hC₁
      have hm2' := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hC13 hCa)
      show hStar G d v ≤ (C₁ + C13 * max Ca 0) * ballSum G (cycleSum G d) (max a₁ (R + 1)) v +
        (Er v + EL v)
      nlinarith
  · -- (ii) the changing exterior along the bare path, cost norm
    intro V _ _ P
    have hdeg : ∀ v, P.GS.degree v ≤ d + 1 := fun v => P.GS_degree_le v
    obtain ⟨Er, hEr0, hEru, hEr⟩ := hpath V P
    obtain ⟨EL, hEL0, hELpot, hEL⟩ :=
      exportSib_glue_large hδ hδ1 hC13 H13 hball P.GS hdeg (hCR V P.GS hdeg)
    have hELu : UnifRem P.bareLiveP (curVal P EL) (C13 / 2 * (Cb * ε')) :=
      H_cost P EL hEL0 hELpot
    have hcyc0 : ∀ y, 0 ≤ cycleSum P.GS d y := sib_cycleSum_nonneg P.GS d
    have hcv0 : ∀ t (w : Word d t), 0 ≤ curVal P EL t w := by
      intro t w
      unfold curVal
      split
      · exact hEL0 _
      · exact le_rfl
    refine ⟨fun t w => Er t w + curVal P EL t w, fun t w => add_nonneg (hEr0 t w) (hcv0 t w),
      fun k t w => ?_, fun t w hw => ?_⟩
    · rw [s1_remSum_add]
      have h1 := hEru k t w
      have h2 := hELu k t w
      linarith
    · obtain ⟨bs, hbs⟩ : ∃ bs, P.bareRun w = some bs := Option.isSome_iff_exists.1 hw
      have hsib : sibB P t w = Bsup P.GS d (extV P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) bs.cur := by
        unfold sibB; rw [hbs]
      have hballD : ∀ r, ballD P r t w = ballSum P.GS (cycleSum P.GS d) r bs.cur := by
        intro r; unfold ballD curVal; rw [hbs]
      have hcur : curVal P EL t w = EL bs.cur := by unfold curVal; rw [hbs]
      have hK0 : 0 ≤ C₁ * ballD P a₁ t w + Er t w +
          C13 * max Ca 0 * ballSum P.GS (cycleSum P.GS d) (R + 1) bs.cur + EL bs.cur := by
        have := ballD_nonneg P a₁ t w
        have := sib_ballSum_nonneg P.GS hcyc0 (R + 1) bs.cur
        have := hEr0 t w
        have := hEL0 bs.cur
        positivity
      have hS : sibB P t w ≤ C₁ * ballD P a₁ t w + Er t w +
          C13 * max Ca 0 * ballSum P.GS (cycleSum P.GS d) (R + 1) bs.cur + EL bs.cur := by
        rw [hsib]
        refine Bsup_le (G := P.GS) (d := d) hK0 fun b hb i hi i' hi' hne hvi hvi' => ?_
        refine H_cont P.GS (extV P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w))
          i i' _ hb fun b' hb' hpos => ?_
        exact hEL (extV P (SCGreen.barePath P w)) b' hb'.1 hpos bs.cur i i' hi hi' hne hvi hvi' _
          (fun η hη => hEr t w bs hbs b' hb' hpos i hi i' hi' hne hvi hvi' η hη)
      have hm1 := exportSib_glue_ballSum_mono P.GS hcyc0 (le_max_left a₁ (R + 1)) bs.cur
      have hm2 := exportSib_glue_ballSum_mono P.GS hcyc0 (le_max_right a₁ (R + 1)) bs.cur
      have hm1' := mul_le_mul_of_nonneg_left hm1 hC₁
      have hm2' := mul_le_mul_of_nonneg_left hm2 (mul_nonneg hC13 hCa)
      rw [hballD a₁] at hS
      show sibB P t w ≤ (C₁ + C13 * max Ca 0) * ballD P (max a₁ (R + 1)) t w +
        (Er t w + curVal P EL t w)
      rw [hballD, hcur]
      nlinarith

/-- The node under the prover-task name (same type as `exportSib_glue`, verbatim the frozen
template `N.exportSib_glue`). -/
theorem exportSib_glue_proof {d : ℕ} (hd : 2 ≤ d) (H_intW : IntWSqStmt d) (H_c11 : C11Stmt d)
    (H_c12GT : C12GTStmt d) (H_c12act : C12ActStmt d) (H_c12approx : C12ApproxStmt d)
    (H_cost : CostPotStmt d) (H_rest : SibRestNodeStmt d) (H_cont : SibContStmt d) :
    ExportSibStmt d :=
  exportSib_glue hd H_intW H_c11 H_c12GT H_c12act H_c12approx H_cost H_rest H_cont

end NP
end SCClkSib
end CritFPTAS
