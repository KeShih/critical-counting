import CritFPTAS.SCClkSibDefs
import CritFPTAS.WalksCycleB
import CritFPTAS.WalksCycleC
import CritFPTAS.sngreenN_splice_le
import CritFPTAS.scclkrowsN_c6

/-!
# CLOCKS-SIB node [ARM-SPLICE] `sib_splice` (obligation `scclksib`, leaf node)

Frozen statement: `lean/CritFPTAS/SCClkSibNodes.lean:93` (`N.sib_splice`, v1, sha256
`4d4ff376…ddc424d0`), conclusion `SibSpliceStmt d` of `SCClkSibDefs.lean:427` (v1, sha256
`a5f540fc…c42c40b794d`). Proved here as `NP.sib_splice_proof` with the verbatim type of
`N.sib_splice` (alias `NP.sib_splice`).

Source (pathpairs.tex (armsplice)): "`Σ_{z,h,h'} G^H_h(i,z)G^H_{h'}(i',z)/(1+h+h') ≤ C G^H(i,i')`.
For (armsplice), splice at the first common vertex along the first path. The two discarded tails to
`z` cost at most `B_*` after summing `z`. For a retained path of length `l` there are `l+1` possible
splice positions, and the denominator is at least `l+1`"; clocks.md (C31).

Proof (the pattern of `Walks.splice_sq` / `SCGreen.splice_le_proof`, with the weight `1/(1+h+h')`).
1. `Σ_{h<|V|} G_h(x,y) f(h) = Σ_{π : x → y} d^{-|π|} f(|π|)` (`sibsp_sum_greenLen`; simple paths
   have fewer than `|V|` edges, `Walks.length_lt_card_of_mem_pl`), and `G_{h'}(i',z) = G_{h'}(z,i')`
   (`SCClkRows.NP.c6_greenLen_symm`): the left side is the sum of
   `Φ(π,σ) = d^{-|π|}d^{-|σ|}/(|π|+|σ|+1)` over pairs of simple paths `π : i → z`, `σ : z → i'`.
2. Given such a pair, let `y` be the first vertex of `π` (along `π`) lying on `σ`:
   `π = A ++ y :: πr` with `A` disjoint from `σ`, `σ = Bl ++ y :: σr`. The retained path
   `ρ = A ++ y :: σr : i → i'` is simple, the splice position is `t = |A| < |ρ|`, the discarded
   tails are `α = y :: πr : y → z` and `β = y :: rev Bl : y → z`. The map
   `(ρ, t, α, β) ↦ (π, σ) = (ρ.take t ++ α, rev β ++ ρ.drop (t+1))` is onto the pairs (copied from
   `Walks.splice_sq`).
3. The weights multiply exactly (`SCGreen.splice_le_weight`), and
   `|π| + |σ| + 1 = |ρ| + |α| + |β| - 1 ≥ (|ρ| - 1) + 1` (lengths in edges; `sibsp_len_le`), so
   `Φ(π,σ) ≤ d^{-|ρ|}d^{-|α|}d^{-|β|}/(|ρ|+1)` (the list length of `ρ` is its edge length plus one).
4. Summing the tails gives `Σ_z G(y,z)² ≤ B` (`Walks.sum_rows_le`), and the `|ρ|+1` positions
   cancel the denominator: the total is `≤ B Σ_ρ d^{-|ρ|} = B G(i,i')`. `C = max B 0` with `B`
   the uniform bubble bound of `Walks.green_square_sum` (fixed before the graph). True also for
   `i = i'`. No hypothesis beyond `hd` (used only by `green_square_sum`).

Reused (exact names): `Walks.green_square_sum` (Walks), `Walks.greenFn_eq_pl`, `Walks.pl`,
`Walks.mem_pl`, `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.dp`,
`Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_surj`, `Walks.first_hit`, `Walks.getLastD_eq_iff`,
`Walks.ne_nil_of_head`, `Walks.sum_path_eq_sum_live` (WalksCycleA, WalksModel);
`Walks.sum_pfrom'`, `Walks.sum_rows_le`, `Walks.head?_append_cons_eq`,
`Walks.getLast?_append_cons_eq`, `Walks.getD_append_cons` (WalksCycleB);
`Walks.length_lt_card_of_mem_pl` (WalksCycleC); `SCGreen.splice_le_weight` (sngreenN_splice_le);
`SCClkRows.NP.c6_greenLen_symm` (scclkrowsN_c6). The surjectivity step is copied from
`Walks.splice_sq` (WalksCycleB:120) with `a ↦ i`, `y ↦ i'`. Helpers are prefixed `sibsp_`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset Walks SimpleGraph

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- `G_h` as a sum over path lists. -/
lemma sibsp_greenLen_eq_pl (h : ℕ) (x y : V) :
    greenLen G d h x y = ∑ l ∈ pl G x y, if l.length - 1 = h then wd d l else 0 := by
  unfold greenLen
  rw [Finset.sum_filter]
  exact sum_path_eq_sum_live G (fun n => if n = h then ((d : ℝ)⁻¹) ^ n else 0) x y

/-- `Σ_{h<|V|} G_h(x,y) f(h) = Σ_{π : x → y} d^{-|π|} f(|π|)`. -/
lemma sibsp_sum_greenLen (f : ℕ → ℝ) (x y : V) :
    ∑ h ∈ range (Fintype.card V), greenLen G d h x y * f h =
      ∑ l ∈ pl G x y, wd d l * f (l.length - 1) := by
  simp_rw [sibsp_greenLen_eq_pl, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l hl => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (range (Fintype.card V)) (l.length - 1) (fun h => wd d l * f h),
    if_pos (mem_range.2 (length_lt_card_of_mem_pl hl))]

omit [Fintype V] [DecidableEq V] in
/-- The denominator: `|π| + |σ| + 1 ≥ |ρ|` (edge lengths of the spliced pair against the list
length of the retained path). -/
lemma sibsp_len_le (ρ α β : List V) (t : ℕ) (ht : t < ρ.length) (hα : α ≠ []) (hβ : β ≠ []) :
    (ρ.length : ℝ) ≤ (((ρ.take t ++ α).length - 1 : ℕ) : ℝ) +
      (((β.reverse ++ ρ.drop (t + 1)).length - 1 : ℕ) : ℝ) + 1 := by
  have hα1 := List.length_pos_iff.2 hα
  have hβ1 := List.length_pos_iff.2 hβ
  rw [List.length_append, List.length_append, List.length_take, List.length_reverse,
    List.length_drop, min_eq_left ht.le]
  have h : ρ.length ≤ (t + α.length - 1) + (β.length + (ρ.length - (t + 1)) - 1) + 1 := by omega
  exact_mod_cast h

/-- The pair weight `Φ(π,σ) = d^{-|π|} d^{-|σ|} / (|π| + |σ| + 1)` (edge lengths). -/
noncomputable def sibspPhi (d : ℕ) (p : List V × List V) : ℝ :=
  wd d p.1 * wd d p.2 * (((p.1.length - 1 : ℕ) : ℝ) + ((p.2.length - 1 : ℕ) : ℝ) + 1)⁻¹

omit [Fintype V] [DecidableEq V] in
lemma sibspPhi_nonneg (d : ℕ) (p : List V × List V) : 0 ≤ sibspPhi d p := by
  unfold sibspPhi
  have h1 := wd_nonneg d p.1
  have h2 := wd_nonneg d p.2
  positivity

/-- Step 1: the left side as a sum of `Φ` over pairs `π : i → z`, `σ : z → i'`. -/
lemma sibsp_lhs_eq (i i' : V) :
    ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
        greenLen G d h i z * greenLen G d h' i' z / ((h : ℝ) + h' + 1) =
      ∑ p ∈ dp (pfrom G i) (fun π => pl G (π.getLastD i) i'), sibspPhi d p := by
  rw [sum_dp, sum_pfrom' i i (fun z π => ∑ σ ∈ pl G z i', sibspPhi d (π, σ))]
  refine sum_congr rfl fun z _ => ?_
  have e1 : ∀ h ∈ range (Fintype.card V),
      ∑ h' ∈ range (Fintype.card V), greenLen G d h i z * greenLen G d h' i' z / ((h : ℝ) + h' + 1) =
        greenLen G d h i z *
          ∑ σ ∈ pl G z i', wd d σ * ((h : ℝ) + ((σ.length - 1 : ℕ) : ℝ) + 1)⁻¹ := by
    intro h _
    calc ∑ h' ∈ range (Fintype.card V),
          greenLen G d h i z * greenLen G d h' i' z / ((h : ℝ) + h' + 1)
        = greenLen G d h i z * ∑ h' ∈ range (Fintype.card V),
            greenLen G d h' z i' * ((h : ℝ) + h' + 1)⁻¹ := by
          rw [mul_sum]
          refine sum_congr rfl fun h' _ => ?_
          rw [SCClkRows.NP.c6_greenLen_symm G d h' i' z, div_eq_mul_inv, mul_assoc]
      _ = greenLen G d h i z *
            ∑ σ ∈ pl G z i', wd d σ * ((h : ℝ) + ((σ.length - 1 : ℕ) : ℝ) + 1)⁻¹ := by
          rw [sibsp_sum_greenLen (fun h' => ((h : ℝ) + h' + 1)⁻¹) z i']
  rw [sum_congr rfl e1,
    sibsp_sum_greenLen
      (fun h => ∑ σ ∈ pl G z i', wd d σ * ((h : ℝ) + ((σ.length - 1 : ℕ) : ℝ) + 1)⁻¹) i z]
  refine sum_congr rfl fun π _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  unfold sibspPhi
  ring

/-- **The splice with the weight `1/(1+h+h')`**, for any bound `B` on the squared Green rows. -/
theorem sibsp_main {B : ℝ} (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (i i' : V) :
    ∑ z, ∑ h ∈ range (Fintype.card V), ∑ h' ∈ range (Fintype.card V),
        greenLen G d h i z * greenLen G d h' i' z / ((h : ℝ) + h' + 1) ≤
      B * greenFn G d i i' := by
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hB i)
  rw [sibsp_lhs_eq]
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp (pl G i i') (fun ρ => range ρ.length))
      (fun q => pfrom G (q.1.getD q.2 i))) (fun q => pl G (q.1.1.getD q.1.2 i) (q.2.getLastD i)) :=
    ⟨_, rfl⟩
  refine (sum_le_of_surj (T := T) (g := fun q => wd d q.1.1.1 * (wd d q.1.2 * wd d q.2) *
      ((q.1.1.1.length : ℝ))⁻¹)
    (fun q => (q.1.1.1.take q.1.1.2 ++ q.1.2, q.2.reverse ++ q.1.1.1.drop (q.1.1.2 + 1)))
    (fun p => sibspPhi_nonneg d p) ?_ ?_).trans ?_
  · -- every pair is a splice (copied from `Walks.splice_sq`)
    intro p hp
    rw [mem_dp] at hp
    obtain ⟨hπ, hσ⟩ := hp
    obtain ⟨π, σ⟩ := p
    simp only at hπ hσ
    rw [mem_pfrom] at hπ
    obtain ⟨hπ1, hπ2, hπ3⟩ := hπ
    obtain ⟨hσ1, hσ2, hσ3, hσ4⟩ := mem_pl.1 hσ
    have hvπ : π.getLastD i ∈ π :=
      List.mem_of_getLast? ((getLastD_eq_iff (ne_nil_of_head hπ1)).1 rfl)
    have hvσ : π.getLastD i ∈ σ := List.mem_of_mem_head? hσ1
    obtain ⟨A, z, πr, hπe, hzσ, hA⟩ := first_hit σ ⟨_, hvπ, hvσ⟩
    obtain ⟨Bl, z', σr, hσe, hz', hBl⟩ := first_hit [z] ⟨z, hzσ, List.mem_singleton_self z⟩
    rw [List.mem_singleton] at hz'
    subst hz' hπe hσe
    have hlast : (A ++ z' :: πr).getLastD i = (z' :: πr).getLastD i := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, getLast?_append_cons_eq]
    refine ⟨(((A ++ z' :: σr, A.length), z' :: πr), z' :: Bl.reverse), ?_, ?_⟩
    · rw [hT, mem_dp, mem_dp, mem_dp]
      simp only
      rw [getD_append_cons]
      have hπnd := hπ2
      rw [List.nodup_append] at hπnd
      have hσnd := hσ3
      rw [List.nodup_append] at hσnd
      refine ⟨⟨⟨?_, by simp⟩, ?_⟩, ?_⟩
      · rw [mem_pl]
        refine ⟨by rw [head?_append_cons_eq A z' σr πr]; exact hπ1, ?_, ?_, ?_⟩
        · rw [getLast?_append_cons_eq, ← getLast?_append_cons_eq Bl]; exact hσ2
        · rw [List.nodup_append]
          refine ⟨hπnd.1, hσnd.2.1, fun b hb c hc => ?_⟩
          rintro rfl
          exact hA b hb (List.mem_append_right _ hc)
        · rw [List.isChain_append] at hπ3 hσ4 ⊢
          refine ⟨hπ3.1, hσ4.2.1, fun b hb c hc => ?_⟩
          exact hπ3.2.2 b hb c (by simpa using hc)
      · rw [mem_pfrom]
        exact ⟨rfl, hπnd.2.1, (List.isChain_append.1 hπ3).2.1⟩
      · rw [mem_pl]
        have hpre : (Bl ++ [z']).Nodup ∧ (Bl ++ [z']).IsChain G.Adj := by
          have e : Bl ++ z' :: σr = (Bl ++ [z']) ++ σr := by simp
          rw [e] at hσ3 hσ4
          exact ⟨hσ3.of_append_left, hσ4.left_of_append⟩
        have e2 : z' :: Bl.reverse = (Bl ++ [z']).reverse := by simp
        refine ⟨rfl, ?_, ?_, ?_⟩
        · rw [e2, List.getLast?_reverse, head?_append_cons_eq Bl z' [] σr, hσ1, hlast]
        · rw [e2]; exact List.nodup_reverse.2 hpre.1
        · rw [e2]; exact List.isChain_reverse.2 (hpre.2.imp fun _ _ h => h.symm)
    · simp only [Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [List.take_left' rfl]
      · rw [show A ++ z' :: σr = (A ++ [z']) ++ σr by simp, List.drop_left' (by simp)]
        simp
  · -- the weights: exact product, denominator `≥ |ρ|`
    intro q hq
    rw [hT, mem_dp, mem_dp, mem_dp] at hq
    obtain ⟨⟨⟨_, ht⟩, hα⟩, hβ⟩ := hq
    rw [mem_range] at ht
    have hαne := ne_nil_of_head (mem_pfrom.1 hα).1
    have hβne := ne_nil_of_head (mem_pl.1 hβ).1
    have hρpos : (0 : ℝ) < (q.1.1.1.length : ℝ) := by
      have : 0 < q.1.1.1.length := by omega
      exact_mod_cast this
    have hw := SCGreen.splice_le_weight (d := d) q.1.1.1 q.1.2 q.2 q.1.1.2 ht hαne hβne
    have hden := sibsp_len_le q.1.1.1 q.1.2 q.2 q.1.1.2 ht hαne hβne
    unfold sibspPhi
    simp only
    rw [hw]
    have hpos : 0 ≤ wd d q.1.1.1 * (wd d q.1.2 * wd d q.2) :=
      mul_nonneg (wd_nonneg d _) (mul_nonneg (wd_nonneg d _) (wd_nonneg d _))
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hρpos hden) hpos
  · -- the sum over splices: `|ρ|` positions cancel the denominator
    rw [hT, sum_dp, sum_dp, sum_dp, greenFn_eq_pl, mul_sum]
    refine sum_le_sum fun ρ hρ => ?_
    have hρne : ρ ≠ [] := ne_nil_of_head (mem_pl.1 hρ).1
    have hL : (ρ.length : ℝ) ≠ 0 := by
      have : 0 < ρ.length := List.length_pos_iff.2 hρne
      exact_mod_cast this.ne'
    calc ∑ t ∈ range ρ.length, ∑ α ∈ pfrom G (ρ.getD t i), ∑ β ∈ pl G (ρ.getD t i) (α.getLastD i),
          wd d ρ * (wd d α * wd d β) * ((ρ.length : ℝ))⁻¹
        ≤ ∑ t ∈ range ρ.length, wd d ρ * ((ρ.length : ℝ))⁻¹ * B := by
          refine sum_le_sum fun t _ => ?_
          have e : ∑ α ∈ pfrom G (ρ.getD t i), ∑ β ∈ pl G (ρ.getD t i) (α.getLastD i),
              wd d ρ * (wd d α * wd d β) * ((ρ.length : ℝ))⁻¹ =
                wd d ρ * ((ρ.length : ℝ))⁻¹ *
                  ∑ α ∈ pfrom G (ρ.getD t i), wd d α * ∑ β ∈ pl G (ρ.getD t i) (α.getLastD i),
                    wd d β := by
            rw [mul_sum]
            refine sum_congr rfl fun α _ => ?_
            rw [mul_sum, mul_sum]
            refine sum_congr rfl fun β _ => ?_
            ring
          rw [e]
          exact mul_le_mul_of_nonneg_left (sum_rows_le hB (ρ.getD t i) i)
            (mul_nonneg (wd_nonneg d ρ) (inv_nonneg.2 (Nat.cast_nonneg _)))
      _ = (ρ.length : ℝ) * (wd d ρ * ((ρ.length : ℝ))⁻¹ * B) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ = B * wd d ρ := by
          field_simp

end

/-- **[ARM-SPLICE]** (pathpairs.tex (armsplice): "`Σ_{z,h,h'} G^H_h(i,z)G^H_{h'}(i',z)/(1+h+h') ≤
C G^H(i,i')`. For (armsplice), splice at the first common vertex along the first path. The two
discarded tails to `z` cost at most `B_*` after summing `z`. For a retained path of length `l` there
are `l+1` possible splice positions, and the denominator is at least `l+1`"; clocks.md (C31)).
Verbatim type of the frozen `N.sib_splice` (`SCClkSibNodes.lean:93`). -/
theorem sib_splice_proof {d : ℕ} (hd : 2 ≤ d) : SibSpliceStmt d := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨max B 0, le_max_right _ _, fun V _ _ G _ hdeg i i' => ?_⟩
  exact sibsp_main (fun x => (hB V G hdeg x).trans (le_max_left _ _)) i i'

/-- Alias under the node name (report §12.1 convention `NP.<node>`). -/
theorem sib_splice {d : ℕ} (hd : 2 ≤ d) : SibSpliceStmt d := sib_splice_proof hd

end NP
end SCClkSib
end CritFPTAS
