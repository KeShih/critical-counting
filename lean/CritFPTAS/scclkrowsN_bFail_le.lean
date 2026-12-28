import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `bFail_le` ([BFAIL])

Frozen statement: `SCClkRowsNodes.lean:105` (`CritFPTAS.SCClkRows.N.bFail_le`, v1, unchanged from
round 0); proposition form `BFailStmt` (`SCClkRowsDefsStmt.lean`). Design report
`formalization/reports/SCCLKROWS-design.md` §4, §11. `may_assume`: none.

Source (clocks.md §1): "a failure is a missing slot or a first return to a visited site, so
`b_h ≤ C G_{≤h}(m+D)` where `m` is the fraction of missing slots"; exterior.tex proof of Lemma
`rootcost`: "`b_l ≤ C Gr_{≤l}(m + c_G)`".

## Proof (constant `C = 2`, for every `d ≥ 1`)

`bFail G d h x = Σ_{live l, |l| ≤ h} Pr(P = l)` (definition). Split the law of the display by the
failure type (`bFail_le_disp_le`): a display `l` with head `v` stops at a missing slot or at a step
back to an earlier neighbour `u ∈ backs l` of `v` (other than its predecessor), so

`Pr(P = l) ≤ d^{-(|l|-1)} m(v) + |backs l| d^{-|l|}`

(at the start `l = [x]` this is the equality `Pr(P = [x]) = m(x)`; for `|l| ≥ 2` use
`deg v ≤ |fresh| + |backs| + 1` and `π(l) = (d+1)^{-1} d^{-(|l|-2)}`).

* *Missing slots* (`bFail_le_live_green`): `Σ_{live l, |l| ≤ h} d^{-(|l|-1)} f(head l) ≤
  Σ_y G_{≤h}(x,y) f(y)` for `f ≥ 0` (live prefixes from `x` with head `y` are the simple paths
  `y → x`, `Walks.pl`; `SCGreen.greenLe_eq_gw`, `greenLe_symm`).
* *Back steps* (`bFail_le_backs`): a pair `(l, u)` with `l = v :: p :: A ++ u :: B` and `u ∈ backs l`
  is the image of the pair (live prefix `τ = u :: B` from `x` with head `u`, oriented cycle
  `s = (v :: p :: A).reverse ∈ OC G u`) under `(τ, s) ↦ (s.reverse ++ τ, head τ)`, with
  `d^{-|l|} = d^{-(|τ|-1)} d^{-(|s|+1)}`. Since `Σ_{s ∈ OC G u} d^{-(|s|+1)} = 2 D(u)`
  (`Walks.cycD_eq`; `cycleSum` and `Walks.cycD` have the same body), the back part is at most
  `Σ_y G_{≤h}(x,y) · 2D(y)` by the missing-slot lemma with `f = 2D`.

Hence `b_h(x) ≤ Σ_y G_{≤h}(x,y) m(y) + 2 Σ_y G_{≤h}(x,y) D(y) ≤ 2 Σ_y G_{≤h}(x,y) (m(y) + D(y))`.

The hint route `bFail_eq_failProb` + `w15bK31a_main` (`b_r ≤ 3 E min(1,W)`) was not used: `Wexp`
sums over nonbacktracking walks **with repeats** (`nbSet`), whose mass is not dominated by the
simple-path `G_{≤h}`; the direct split of the display law gives the simple-path bound.

Reused (`CritFPTAS` root, exact names): `Walks.disp`, `Walks.liveSet`, `Walks.mem_liveSet`,
`Walks.IsLive`, `Walks.live_ne_nil`, `Walks.liveWt`, `Walks.liveWt_cons_cons_cons`,
`Walks.freshNbrs`, `Walks.freshNbrs_single`, `Walks.backs`, `Walks.mem_backs_iff`, `Walks.pl`,
`Walks.wd`, `Walks.wd_nonneg`, `Walks.gw`, `Walks.headD_eq_iff`, `Walks.dp`, `Walks.mem_dp`,
`Walks.sum_dp`, `Walks.sum_le_of_surj`, `Walks.OC`, `Walks.mem_OC`, `Walks.cw`, `Walks.cycD`,
`Walks.cycD_eq`, `Walks.cycD_nonneg`, `SCGreen.greenLe_eq_gw`, `SCGreen.greenLe_symm`,
`SCGreen.greenLe_nonneg`, `SCGreen.missFrac_nonneg`; the case analysis of `Walks.disp_ge_backs`
and `SCGreen.disp_ge_miss` (lower bounds) turned into the upper bound `bFail_le_disp_le`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

section bfail

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- `cycleSum` (`ScaleLocal.lean`) and `Walks.cycD` (`WalksCycleA.lean`) have the same body. -/
theorem bFail_le_cycleSum_eq (x : V) : cycleSum G d x = Walks.cycD G d x := rfl

/-- The arithmetic of the split at a non-initial display. -/
theorem bFail_le_arith {D P fr bk g : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hbk : 0 ≤ bk)
    (hg : g ≤ fr + bk + 1) :
    (D + 1)⁻¹ * P - fr * ((D + 1)⁻¹ * P / D) ≤
      P * D⁻¹ * (1 - g / (D + 1)) + bk * (P * D⁻¹ * D⁻¹) := by
  have hD0 : D ≠ 0 := hD.ne'
  have hD1 : D + 1 ≠ 0 := by linarith
  have key : P * D⁻¹ * (1 - g / (D + 1)) + bk * (P * D⁻¹ * D⁻¹) -
      ((D + 1)⁻¹ * P - fr * ((D + 1)⁻¹ * P / D)) =
      P * ((fr + bk + 1 - g) / (D * (D + 1)) + bk / (D ^ 2 * (D + 1))) := by
    field_simp
    ring
  have h1 : 0 ≤ fr + bk + 1 - g := by linarith
  have hnn : 0 ≤ P * ((fr + bk + 1 - g) / (D * (D + 1)) + bk / (D ^ 2 * (D + 1))) :=
    mul_nonneg hP (add_nonneg (div_nonneg h1 (by positivity)) (div_nonneg hbk (by positivity)))
  linarith

/-- **Split of the display law by failure type** (clocks.md §1: "a failure is a missing slot or a
first return to a visited site"): `Pr(P = l) ≤ d^{-(|l|-1)} m(head l) + |backs l| d^{-|l|}`. -/
theorem bFail_le_disp_le (hd : 1 ≤ d) {a : V} {l : List V} (hl : Walks.IsLive G a l) :
    Walks.disp G d l ≤ Walks.wd d l * SCGreen.missFrac G d (l.headD a) +
      ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  match l, hl with
  | [], hl => exact absurd hl.1 (by simp)
  | [x], _ =>
    have hw : ∀ u : V, Walks.liveWt d [u, x] = ((d : ℝ) + 1)⁻¹ := fun u => by
      simp [Walks.liveWt]
    have hb : Walks.backs G [x] = ∅ := rfl
    have h1 : Walks.liveWt d [x] = 1 := by simp [Walks.liveWt]
    have hfr : Walks.freshNbrs G [x] = G.neighborFinset x := by
      ext u
      simp only [Walks.freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        List.mem_singleton]
      exact ⟨fun hu => hu.1, fun hu => ⟨hu, (G.ne_of_adj hu).symm⟩⟩
    have e : Walks.disp G d [x] = 1 - (G.degree x : ℝ) / ((d : ℝ) + 1) := by
      unfold Walks.disp
      rw [hfr, Finset.sum_congr rfl (fun u _ => hw u), Finset.sum_const,
        nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, h1, div_eq_mul_inv]
    have hwd1 : Walks.wd d [x] = 1 := by simp [Walks.wd]
    rw [e, hb, hwd1, one_mul, List.headD_cons, Finset.card_empty, Nat.cast_zero, zero_mul,
      add_zero]
    unfold SCGreen.missFrac
    exact le_refl _
  | h :: h' :: rest, hl =>
    have hu_ne : ∀ u, G.Adj h u → u ≠ h := fun u hu => (G.ne_of_adj hu).symm
    -- every neighbour of `h` is fresh, the predecessor, or a back neighbour
    have hsub : G.neighborFinset h ⊆
        insert h' (Walks.freshNbrs G (h :: h' :: rest) ∪ Walks.backs G (h :: h' :: rest)) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      rw [Finset.mem_insert, Finset.mem_union]
      by_cases hmem : u ∈ h :: h' :: rest
      · rcases List.mem_cons.1 hmem with h0 | hmem'
        · exact absurd h0 (hu_ne u hu)
        · rcases List.mem_cons.1 hmem' with h0 | hmem''
          · exact Or.inl h0
          · refine Or.inr (Or.inr ?_)
            simp only [Walks.backs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨hu, hmem''⟩
      · refine Or.inr (Or.inl ?_)
        simp only [Walks.freshNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hu, hmem⟩
    have hcard : G.degree h ≤ (Walks.freshNbrs G (h :: h' :: rest)).card +
        (Walks.backs G (h :: h' :: rest)).card + 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_union_le (Walks.freshNbrs G (h :: h' :: rest))
        (Walks.backs G (h :: h' :: rest))
      omega
    have hw : ∀ u, Walks.liveWt d (u :: h :: h' :: rest) =
        Walks.liveWt d (h :: h' :: rest) / d :=
      fun u => Walks.liveWt_cons_cons_cons d u h h' rest
    have hL : Walks.liveWt d (h :: h' :: rest) =
        ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ rest.length := by
      unfold Walks.liveWt
      rw [if_neg (by simp)]
      simp
    have hwd : Walks.wd d (h :: h' :: rest) = ((d : ℝ)⁻¹) ^ rest.length * (d : ℝ)⁻¹ := by
      unfold Walks.wd
      simp [pow_succ]
    have hpw : ((d : ℝ)⁻¹) ^ (h :: h' :: rest).length =
        ((d : ℝ)⁻¹) ^ rest.length * (d : ℝ)⁻¹ * (d : ℝ)⁻¹ := by
      simp [pow_succ]
    have hdeg' : (G.degree h : ℝ) ≤ ((Walks.freshNbrs G (h :: h' :: rest)).card : ℝ) +
        ((Walks.backs G (h :: h' :: rest)).card : ℝ) + 1 := by exact_mod_cast hcard
    unfold Walks.disp
    simp only [hw, Finset.sum_const, nsmul_eq_mul, List.headD_cons]
    rw [hL, hwd, hpw]
    unfold SCGreen.missFrac
    exact bFail_le_arith hd0 (by positivity) (Nat.cast_nonneg _) hdeg'

/-- **Live prefixes against `G_{≤h}`**: `Σ_{live l from x, |l| ≤ h} d^{-(|l|-1)} f(head l) ≤
`Σ_y G_{≤h}(x,y) f(y)` for `f ≥ 0` (the live prefixes from `x` with head `y` are the simple paths
`y → x`). -/
theorem bFail_le_live_green (x : V) (h : ℕ) (f : V → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h), Walks.wd d l * f (l.headD x) ≤
      ∑ y, SCGreen.greenLe G d h x y * f y := by
  rw [← Finset.sum_fiberwise ((Walks.liveSet G x).filter (fun l => l.length ≤ h))
    (fun l => l.headD x) (fun l => Walks.wd d l * f (l.headD x))]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [SCGreen.greenLe_symm, SCGreen.greenLe_eq_gw, Walks.gw, Finset.sum_mul]
  calc ∑ l ∈ ((Walks.liveSet G x).filter (fun l => l.length ≤ h)).filter
          (fun l => l.headD x = y), Walks.wd d l * f (l.headD x)
      = ∑ l ∈ ((Walks.liveSet G x).filter (fun l => l.length ≤ h)).filter
          (fun l => l.headD x = y), Walks.wd d l * f y :=
        Finset.sum_congr rfl fun l hl => by rw [(Finset.mem_filter.1 hl).2]
    _ ≤ ∑ l ∈ (Walks.pl G y x).filter (fun l => l.length - 1 ≤ h), Walks.wd d l * f y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun l _ _ => mul_nonneg (Walks.wd_nonneg d l) (hf y)
        intro l hl
        simp only [Finset.mem_filter] at hl
        obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hl
        have hne := Walks.live_ne_nil ((Walks.mem_liveSet G).1 hl1)
        rw [Finset.mem_filter, Walks.pl, Finset.mem_filter]
        exact ⟨⟨hl1, (Walks.headD_eq_iff hne).1 hl3⟩, by omega⟩

/-- **Back steps close oriented cycles**: `Σ_{live l from x, |l| ≤ h} |backs l| d^{-|l|} ≤
Σ_y G_{≤h}(x,y) · 2D(y)`. -/
theorem bFail_le_backs (x : V) (h : ℕ) :
    ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h),
        ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length ≤
      ∑ y, SCGreen.greenLe G d h x y * (2 * cycleSum G d y) := by
  have e1 : ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h),
        ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length =
      ∑ p ∈ Walks.dp ((Walks.liveSet G x).filter (fun l => l.length ≤ h)) (Walks.backs G),
        ((d : ℝ)⁻¹) ^ p.1.length := by
    rw [Walks.sum_dp]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ τ ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h),
        Walks.wd d τ * (2 * cycleSum G d (τ.headD x)) =
      ∑ q ∈ Walks.dp ((Walks.liveSet G x).filter (fun l => l.length ≤ h))
          (fun τ => Walks.OC G (τ.headD x)), Walks.wd d q.1 * Walks.cw d q.2 := by
    rw [Walks.sum_dp]
    refine Finset.sum_congr rfl fun τ _ => ?_
    dsimp only
    rw [← Finset.mul_sum, bFail_le_cycleSum_eq, Walks.cycD_eq]
    ring
  rw [e1]
  refine le_trans ?_ (bFail_le_live_green x h (fun y => 2 * cycleSum G d y)
    (fun y => mul_nonneg (by norm_num) (Walks.cycD_nonneg d y)))
  rw [e2]
  refine Walks.sum_le_of_surj (fun q => (q.2.reverse ++ q.1, q.1.headD x))
    (fun p => by positivity) ?_ ?_
  · -- every pair `(l, u)` with `u ∈ backs l` comes from a prefix and an oriented cycle
    rintro ⟨l, u⟩ hp
    rw [Walks.mem_dp] at hp
    obtain ⟨hl, hu⟩ := hp
    dsimp only at hl hu
    rw [Finset.mem_filter, Walks.mem_liveSet] at hl
    obtain ⟨hlive, hlen⟩ := hl
    obtain ⟨v, p, r, rfl, hvu, hur⟩ := Walks.mem_backs_iff.1 hu
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hur
    have heq : v :: p :: (A ++ u :: B) = (v :: p :: A) ++ (u :: B) := by simp
    obtain ⟨hlast, hnd, hch⟩ := hlive
    rw [heq] at hlast hnd hch
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
    rw [List.isChain_append] at hch
    obtain ⟨hch1, hch2, hch3⟩ := hch
    have hu1 : u ∉ v :: p :: A := fun hm => hdisj u hm u (by simp) rfl
    refine ⟨(u :: B, (v :: p :: A).reverse), ?_, ?_⟩
    · rw [Walks.mem_dp]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, Walks.mem_liveSet]
        refine ⟨⟨?_, hnd2, hch2⟩, ?_⟩
        · rw [List.getLast?_append] at hlast
          simpa using hlast
        · simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
      · rw [List.headD_cons, Walks.mem_OC]
        refine ⟨by simp, ?_, List.isChain_reverse.2 (hch1.imp fun _ _ h => h.symm), ?_, ?_⟩
        · exact List.nodup_cons.2 ⟨by rwa [List.mem_reverse], List.nodup_reverse.2 hnd1⟩
        · intro c hc
          rw [List.head?_reverse] at hc
          exact (hch3 c hc u (by simp)).symm
        · intro c hc
          rw [List.getLast?_reverse] at hc
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc
          exact hvu
    · simp
  · -- the weights match: `d^{-|l|} = d^{-(|τ|-1)} d^{-(|s|+1)}`
    rintro ⟨τ, s⟩ hq
    rw [Walks.mem_dp] at hq
    obtain ⟨hτ, -⟩ := hq
    dsimp only at hτ ⊢
    rw [Finset.mem_filter, Walks.mem_liveSet] at hτ
    have hne := Walks.live_ne_nil hτ.1
    have h1 : 1 ≤ τ.length := List.length_pos_iff.2 hne
    simp only [Walks.wd, Walks.cw, List.length_append, List.length_reverse]
    rw [← pow_add]
    exact le_of_eq (congrArg _ (by omega))

/-- **[BFAIL]** with the explicit constant `C = 2`, for every `d ≥ 1`. -/
theorem bFail_le_main (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (h : ℕ) (x : V) :
    bFail G d h x ≤
      2 * ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y) := by
  have hm := bFail_le_live_green (G := G) (d := d) x h (SCGreen.missFrac G d)
    (SCGreen.missFrac_nonneg G d hdeg)
  have hb := bFail_le_backs (G := G) (d := d) x h
  have hsplit : bFail G d h x ≤
      ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h),
          Walks.wd d l * SCGreen.missFrac G d (l.headD x) +
        ∑ l ∈ (Walks.liveSet G x).filter (fun l => l.length ≤ h),
          ((Walks.backs G l).card : ℝ) * ((d : ℝ)⁻¹) ^ l.length := by
    unfold bFail
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l hl =>
      bFail_le_disp_le hd ((Walks.mem_liveSet G).1 (Finset.mem_filter.1 hl).1)
  refine hsplit.trans ((add_le_add hm hb).trans ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have hg := SCGreen.greenLe_nonneg G d h x y
  have hmy := SCGreen.missFrac_nonneg G d hdeg y
  nlinarith [mul_nonneg hg hmy]

end bfail

/-- **[BFAIL]** (clocks.md §1: "a failure is a missing slot or a first return to a visited site, so
`b_h ≤ C G_{≤h}(m+D)` where `m` is the fraction of missing slots"; exterior.tex proof of Lemma
`rootcost`: "`b_l ≤ C Gr_{≤l}(m + c_G)`"). Proved form, under the name requested by the prover
task; signature verbatim from the frozen template (`SCClkRowsNodes.lean:105`). `C = 2`. -/
theorem bFail_le_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : ℕ) (x : V),
        bFail G d h x ≤
          C * ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y) :=
  ⟨2, by norm_num, fun _ _ _ _ _ hdeg h x => bFail_le_main (by omega) hdeg h x⟩

/-- **[BFAIL]** (clocks.md §1: "a failure is a missing slot or a first return to a visited site, so
`b_h ≤ C G_{≤h}(m+D)` where `m` is the fraction of missing slots"; exterior.tex proof of Lemma
`rootcost`: "`b_l ≤ C Gr_{≤l}(m + c_G)`"). The node under its plan name (§11.2); signature
verbatim from the frozen template. -/
theorem bFail_le {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : ℕ) (x : V),
        bFail G d h x ≤
          C * ∑ y, SCGreen.greenLe G d h x y * (SCGreen.missFrac G d y + cycleSum G d y) :=
  bFail_le_proof hd

/-- Consumer form: the node discharges the `may_assume` proposition `BFailStmt d`
(`SCClkRowsDefsStmt.lean`) used by `rootFailCur_unifRem`. -/
theorem bFail_le_asStmt {d : ℕ} (hd : 2 ≤ d) : BFailStmt d := bFail_le hd

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.bFail_le_proof
#print axioms CritFPTAS.SCClkRows.NP.bFail_le
#print axioms CritFPTAS.SCClkRows.NP.bFail_le_asStmt
