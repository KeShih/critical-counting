import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic
import CritFPTAS.WalksCycleB

/-!
# SC-OBS (obligation `scobs`): node `obs_O3_sup` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.obs_O3_sup).
Frozen statement: `SCObsNodes.lean:59` (`CritFPTAS.SCObs.obs_O3_sup`), may assume: none.

Source (observations.md §1, (O3) first estimate): "`sup_z R(z)^2 ≤ C e(v)` … each square is bounded
by the sum of weights of pairs of **distinct** paths to the given endpoint … For a distinct pair
keep their common initial segment to its last vertex `u`, say at depth `a`. Follow the first path
from `u` until its first further vertex `w` on the second path. Return from `w` to `u` backwards on
the second path. The resulting route is a first repeat … At a fixed `z` the total cost of the tails
and the choice of cut is bounded by `Σ_w G(w,z)^2 ≤ C`."

Proof, in three steps (constant `C = max B 0`, `B` the bubble constant of (C1)):

1. `obs_O3_sup_rem_sq_le`: `R(z)² ≤ Σ_{c ≠ c'} wd c · wd c'` (ordered pairs of distinct simple paths
   `v → z`). With `s = d^{-dist(v,z)}`: every simple path has `wd ≤ s` and the selected shortest
   path has `wd = s`, so `Σ_c wd(c)² ≤ s G` and `s ≤ G`, whence `(G − s)² ≤ G² − Σ_c wd(c)²`.
2. `obs_O3_sup_pairs_le`: the pair map of the source is `Walks.pair_split` (WalksCycleB, proved for
   the cycle bound (17)): a distinct pair `(c, c')` is `c = π ++ s.take i ++ ρ`,
   `c' = π ++ (s.drop (i+1)).reverse ++ ρ'` with `π` the common prefix (ending at `u`), `s` an oriented
   cycle through `u` (`Walks.OC`), the cut `w = s_i` and the two tails `ρ, ρ' : w → z`; its weight is
   `wd(π)² · cw(s) · wd(ρ) wd(ρ')` (`Walks.pair_weight`). The cycle avoids `π` (both paths are
   simple). Summing the tails gives `Σ_i G(s_i, z)² ≤ Σ_w G(w,z)² ≤ B` (the `s_i` are distinct).
3. `obs_O3_sup_cyc_le`: `(π, s) ↦ (π ++ s, |π| − 1)` injects the (prefix, cycle) pairs into the
   index set of `eRep`, with weight exactly the `eRep` term:
   `d^{-2(|π|-1)} d^{-(|s|+1)} = d^{-(|π ++ s| + |π| − 1)}`.

Main theorem `CritFPTAS.SCObs.N.obs_O3_sup` (§11.2 convention); `N.obs_O3_sup_proof` is the same
theorem under the name requested by the prover task. Both have the frozen type verbatim.

**Reused (exact names):** `Walks.pair_split`, `Walks.pair_weight`, `Walks.OC`, `Walks.mem_OC`,
`Walks.cw`, `Walks.cw_nonneg` (WalksCycleA/B); `Walks.pl`, `Walks.mem_pl`, `Walks.pfrom`,
`Walks.mem_pfrom`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.greenFn_eq_pl`, `Walks.greenFn_symm`,
`Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`, `Walks.sum_le_of_surj`, `Walks.sum_le_of_inj`,
`Walks.ne_nil_of_head`, `Walks.getLastD_eq_iff`, `Walks.getD_of_lt`, `Walks.getD_append_cons`,
`Walks.green_square_sum` (Walks.lean:36); `SCObs.eRep_nonneg` (SCObsBasic); Mathlib
`SimpleGraph.dist_le`, `Reachable.exists_walk_length_eq_dist`, `Walk.bypass_isPath`,
`Walk.length_bypass_le_length`, `Walk.ofSupport`, `Walk.length_ofSupport`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen SCClock

section helpers

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)

/-- A simple path `l ∈ pl H v z` is the support of a walk of length `|l| − 1`. -/
theorem obs_O3_sup_walk {v z : V} {l : List V} (hl : l ∈ pl H v z) :
    ∃ w : H.Walk v z, w.length = l.length - 1 := by
  obtain ⟨h1, h2, -, h4⟩ := mem_pl.1 hl
  have hne : l ≠ [] := ne_nil_of_head h1
  have e1 : l.head hne = v := by
    rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = z := by
    rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  exact ⟨(Walk.ofSupport l hne h4).copy e1 e2, by simp [Walk.length_ofSupport]⟩

/-- Every simple path `v → z` has weight at most `d^{-dist(v,z)}`. -/
theorem obs_O3_sup_wd_le (hd : 1 ≤ d) {v z : V} {l : List V} (hl : l ∈ pl H v z) :
    wd d l ≤ ((d : ℝ)⁻¹) ^ H.dist v z := by
  obtain ⟨w, hw⟩ := obs_O3_sup_walk H hl
  have hdist : H.dist v z ≤ l.length - 1 := hw ▸ SimpleGraph.dist_le w
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold wd
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) hdist

/-- At a reachable endpoint some simple path is shortest (`|l| = dist + 1`). -/
theorem obs_O3_sup_exists_short {v z : V} (h : H.Reachable v z) :
    ∃ l ∈ pl H v z, l.length = H.dist v z + 1 := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hb := p.bypass_isPath
  have hlen : p.bypass.length = H.dist v z :=
    le_antisymm (hp ▸ p.length_bypass_le_length) (SimpleGraph.dist_le _)
  refine ⟨p.bypass.support, ?_, ?_⟩
  · rw [mem_pl]
    refine ⟨?_, ?_, hb.support_nodup, p.bypass.isChain_adj_support⟩
    · rw [List.head?_eq_some_head p.bypass.support_ne_nil, Walk.head_support]
    · rw [List.getLast?_eq_some_getLast p.bypass.support_ne_nil, Walk.getLast_support]
  · rw [Walk.length_support, hlen]

/-- **Step 1.** `R(z)² ≤ Σ_{c ≠ c'} wd c · wd c'` over ordered pairs of distinct simple paths. -/
theorem obs_O3_sup_rem_sq_le (hd : 1 ≤ d) (v z : V) :
    remW H d v z ^ 2 ≤ ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' := by
  have hoff : ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' =
      greenFn H d v z ^ 2 - ∑ c ∈ pl H v z, wd d c ^ 2 := by
    rw [greenFn_eq_pl, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.add_sum_erase _ _ hc]
    ring
  have hoff0 : 0 ≤ ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)
  unfold remW
  by_cases hr : H.Reachable v z
  · rw [if_pos hr]
    set s : ℝ := ((d : ℝ)⁻¹) ^ H.dist v z with hs
    have hs0 : 0 ≤ s := by positivity
    obtain ⟨l0, hl0, hlen⟩ := obs_O3_sup_exists_short H hr
    have hsG : s ≤ greenFn H d v z := by
      rw [greenFn_eq_pl]
      have hw0 : wd d l0 = s := by unfold wd; rw [hlen, Nat.add_sub_cancel]
      rw [← hw0]
      exact single_le_sum (f := fun l => wd d l) (fun l _ => wd_nonneg d l) hl0
    have hsq : ∑ c ∈ pl H v z, wd d c ^ 2 ≤ s * greenFn H d v z := by
      rw [greenFn_eq_pl, mul_sum]
      refine sum_le_sum fun c hc => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (obs_O3_sup_wd_le H d hd hc) (wd_nonneg d c)
    rw [hoff]
    nlinarith
  · rw [if_neg hr]
    have hG : greenFn H d v z = 0 := by
      rw [greenFn_eq_pl]
      refine sum_eq_zero fun l hl => ?_
      obtain ⟨w, -⟩ := obs_O3_sup_walk H hl
      exact absurd ⟨w⟩ hr
    rw [hG]
    calc ((0 : ℝ) - 0) ^ 2 = 0 := by ring
      _ ≤ _ := hoff0

/-- The oriented cycles through the end of `π` that avoid the rest of `π`. -/
def obs_O3_sup_OCd (v : V) (π : List V) : Finset (List V) :=
  (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup)

/-- **Step 2 (the pair map).** The distinct pairs at a fixed endpoint `z` cost at most
`B · Σ_{π} Σ_{s} wd(π)² cw(s)`: common prefix `π`, cycle `s` through its end avoiding `π`, cut
`s_i`, two tails `s_i → z` costing `Σ_i G(s_i,z)² ≤ B`. -/
theorem obs_O3_sup_pairs_le {B : ℝ} (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B) (v z : V) :
    ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' ≤
      B * ∑ π ∈ pfrom H v, ∑ s ∈ obs_O3_sup_OCd H v π, wd d π ^ 2 * cw d s := by
  obtain ⟨T, hT⟩ : ∃ T, T = Walks.dp (Walks.dp (Walks.dp (Walks.dp (pfrom H v)
      (fun π => obs_O3_sup_OCd H v π)) (fun q => range q.2.length))
      (fun q => pl H (q.1.2.getD q.2 v) z)) (fun q => pl H (q.1.1.2.getD q.1.2 v) z) :=
    ⟨_, rfl⟩
  set g : (((List V × List V) × ℕ) × List V) × List V → ℝ := fun q =>
    wd d q.1.1.1.1 ^ 2 * cw d q.1.1.1.2 * (wd d q.1.2 * wd d q.2) with hg
  set R : (((List V × List V) × ℕ) × List V) × List V → List V × List V := fun q =>
    (q.1.1.1.1 ++ q.1.1.1.2.take q.1.1.2 ++ q.1.2,
      q.1.1.1.1 ++ (q.1.1.1.2.drop (q.1.1.2 + 1)).reverse ++ q.2) with hR
  have e : ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' =
      ∑ p ∈ Walks.dp (pl H v z) (fun c => (pl H v z).erase c), wd d p.1 * wd d p.2 := by
    rw [Walks.sum_dp]
  rw [e]
  have step1 : ∑ p ∈ Walks.dp (pl H v z) (fun c => (pl H v z).erase c), wd d p.1 * wd d p.2 ≤
      ∑ q ∈ T, g q := by
    refine Walks.sum_le_of_surj R (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_
    · intro p hp
      rw [Walks.mem_dp] at hp
      obtain ⟨hc, hc'⟩ := hp
      obtain ⟨c, c'⟩ := p
      simp only at hc hc'
      rw [mem_erase] at hc'
      obtain ⟨hne, hc'⟩ := hc'
      obtain ⟨π, s, i, ρ, ρ', hπ, hs, hi, hρ, hρ', hx, rfl, rfl⟩ :=
        pair_split hc hc' (Ne.symm hne)
      refine ⟨((((π, s), i), ρ), ρ'), ?_, ?_⟩
      · rw [hT, Walks.mem_dp, Walks.mem_dp, Walks.mem_dp, Walks.mem_dp]
        simp only
        refine ⟨⟨⟨⟨hπ, ?_⟩, mem_range.2 hi⟩, ?_⟩, ?_⟩
        · -- the cycle avoids the common prefix
          unfold obs_O3_sup_OCd
          rw [mem_filter]
          refine ⟨hs, ?_⟩
          have hcn := (mem_pl.1 hc).2.2.1
          have hcn' := (mem_pl.1 hc').2.2.1
          rw [List.append_assoc, List.nodup_append] at hcn hcn'
          have hsn : s.Nodup := (List.nodup_cons.1 (mem_OC.1 hs).2.1).2
          have hρh := (mem_pfrom.1 hρ).1
          rw [List.nodup_append]
          refine ⟨hcn.1, hsn, fun a ha b hb => ?_⟩
          have hb' : b ∈ s.take i ++ s.drop i := by rw [List.take_append_drop]; exact hb
          rw [List.drop_eq_getElem_cons hi] at hb'
          rcases List.mem_append.1 hb' with hb1 | hb1
          · exact hcn.2.2 a ha b (List.mem_append_left _ hb1)
          · rcases List.mem_cons.1 hb1 with rfl | hb2
            · have hmem : s.getD i v ∈ ρ := List.mem_of_mem_head? hρh
              rw [getD_of_lt hi] at hmem
              exact hcn.2.2 a ha _ (List.mem_append_right _ hmem)
            · exact hcn'.2.2 a ha b (List.mem_append_left _ (List.mem_reverse.2 hb2))
        · obtain ⟨h1, h2, h3⟩ := mem_pfrom.1 hρ
          rw [mem_pl]
          exact ⟨h1, (getLastD_eq_iff (ne_nil_of_head h1)).1 hx, h2, h3⟩
        · rw [hx] at hρ'; exact hρ'
      · simp only [hR]
    · intro q hq
      rw [hT, Walks.mem_dp, Walks.mem_dp, Walks.mem_dp, Walks.mem_dp] at hq
      obtain ⟨⟨⟨⟨hπ, -⟩, hi⟩, hρ⟩, hρ'⟩ := hq
      simp only [hR, hg]
      rw [pair_weight _ _ _ _ _ (mem_range.1 hi) (ne_nil_of_head (mem_pfrom.1 hπ).1)
        (ne_nil_of_head (mem_pl.1 hρ).1) (ne_nil_of_head (mem_pl.1 hρ').1)]
  have step2 : ∑ q ∈ T, g q ≤
      B * ∑ π ∈ pfrom H v, ∑ s ∈ obs_O3_sup_OCd H v π, wd d π ^ 2 * cw d s := by
    rw [hT, Walks.sum_dp, Walks.sum_dp, Walks.sum_dp, Walks.sum_dp, mul_sum]
    refine sum_le_sum fun π _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    simp only [hg]
    have hcoef : 0 ≤ wd d π ^ 2 * cw d s := by
      have := wd_nonneg d π; have := cw_nonneg d s; positivity
    have hsn : s.Nodup := by
      unfold obs_O3_sup_OCd at hs
      exact (List.nodup_cons.1 (mem_OC.1 (mem_filter.1 hs).1).2.1).2
    have hcut : ∑ i ∈ range s.length, greenFn H d (s.getD i v) z ^ 2 ≤ B := by
      refine le_trans (Walks.sum_le_of_inj (T := univ) (g := fun w => greenFn H d w z ^ 2)
        (fun i => s.getD i v) (fun _ _ => sq_nonneg _) (fun _ _ => mem_univ _) ?_
        (fun _ _ => le_rfl)) ?_
      · intro i hi j hj h
        rw [getD_of_lt (mem_range.1 hi), getD_of_lt (mem_range.1 hj)] at h
        exact (List.Nodup.getElem_inj_iff hsn).1 h
      · refine le_trans (le_of_eq ?_) (hB z)
        exact sum_congr rfl fun w _ => by rw [greenFn_symm]
    calc ∑ i ∈ range s.length, ∑ ρ ∈ pl H (s.getD i v) z, ∑ ρ' ∈ pl H (s.getD i v) z,
          wd d π ^ 2 * cw d s * (wd d ρ * wd d ρ')
        = wd d π ^ 2 * cw d s * ∑ i ∈ range s.length, greenFn H d (s.getD i v) z ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [greenFn_eq_pl, sq (∑ l ∈ pl H (s.getD i v) z, wd d l), Finset.sum_mul_sum, mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum]
      _ ≤ wd d π ^ 2 * cw d s * B := mul_le_mul_of_nonneg_left hcut hcoef
      _ = B * (wd d π ^ 2 * cw d s) := by ring
  exact step1.trans step2

/-- **Step 3.** `(π, s) ↦ (π ++ s, |π| − 1)` maps the (prefix, avoiding cycle) pairs injectively
onto first-repeat terms of `e(v)` of exactly the same weight. -/
theorem obs_O3_sup_cyc_le (v : V) :
    ∑ π ∈ pfrom H v, ∑ s ∈ obs_O3_sup_OCd H v π, wd d π ^ 2 * cw d s ≤ eRep H d v := by
  have e1 : ∑ π ∈ pfrom H v, ∑ s ∈ obs_O3_sup_OCd H v π, wd d π ^ 2 * cw d s =
      ∑ p ∈ Walks.dp (pfrom H v) (fun π => obs_O3_sup_OCd H v π), wd d p.1 ^ 2 * cw d p.2 := by
    rw [Walks.sum_dp]
  have e2 : eRep H d v = ∑ p ∈ Walks.dp (pfrom H v) (fun l => range (l.length - 2)),
      (if H.Adj (p.1.getLast?.getD v) (p.1.getD p.2 v) then
        ((d : ℝ)⁻¹) ^ (p.1.length + p.2) else 0) := by
    unfold eRep
    rw [Walks.sum_dp]
  rw [e1, e2]
  refine Walks.sum_le_of_inj (fun p => (p.1 ++ p.2, p.1.length - 1)) ?_ ?_ ?_ ?_
  · intro p _
    split_ifs
    · positivity
    · exact le_rfl
  · intro p hp
    obtain ⟨π, s⟩ := p
    rw [Walks.mem_dp] at hp
    obtain ⟨hπ, hs⟩ := hp
    simp only at hπ hs
    unfold obs_O3_sup_OCd at hs
    rw [mem_filter, mem_OC] at hs
    obtain ⟨⟨hs1, -, hs3, hs4, -⟩, hnd⟩ := hs
    obtain ⟨hπ1, -, hπ3⟩ := mem_pfrom.1 hπ
    have hπne := ne_nil_of_head hπ1
    rw [Walks.mem_dp]
    simp only
    refine ⟨?_, ?_⟩
    · rw [mem_pfrom]
      refine ⟨?_, hnd, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hπne]; exact hπ1
      · rw [List.isChain_append]
        refine ⟨hπ3, hs3, fun a ha b hb => ?_⟩
        have hπl : π.getLast? = some (π.getLastD v) := (getLastD_eq_iff hπne).1 rfl
        rw [hπl] at ha
        simp only [Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hs4 b hb
    · rw [mem_range, List.length_append]
      have := List.length_pos_iff.2 hπne
      omega
  · intro p hp q hq h
    obtain ⟨π, s⟩ := p
    obtain ⟨π', s'⟩ := q
    rw [Walks.mem_dp] at hp hq
    simp only [Prod.mk.injEq] at h hp hq
    obtain ⟨h1, h2⟩ := h
    have l1 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hp.1).1)
    have l2 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hq.1).1)
    have hlen : π.length = π'.length := by omega
    obtain ⟨rfl, rfl⟩ := List.append_inj h1 hlen
    rfl
  · intro p hp
    obtain ⟨π, s⟩ := p
    rw [Walks.mem_dp] at hp
    obtain ⟨hπ, hs⟩ := hp
    simp only at hπ hs ⊢
    unfold obs_O3_sup_OCd at hs
    rw [mem_filter, mem_OC] at hs
    obtain ⟨⟨hs1, -, -, -, hs5⟩, -⟩ := hs
    obtain ⟨hπ1, -, -⟩ := mem_pfrom.1 hπ
    have hπne := ne_nil_of_head hπ1
    have hsne : s ≠ [] := by rintro rfl; simp at hs1
    obtain ⟨m, u, rfl⟩ : ∃ m u, π = m ++ [u] :=
      ⟨π.dropLast, π.getLast hπne, (List.dropLast_append_getLast hπne).symm⟩
    have hu : (m ++ [u]).getLastD v = u := by simp
    rw [hu] at hs5
    have hlast : (m ++ [u] ++ s).getLast?.getD v = s.getLast hsne := by
      rw [List.getLast?_append_of_ne_nil _ hsne, List.getLast?_eq_some_getLast hsne]
      rfl
    have hat : (m ++ [u] ++ s).getD ((m ++ [u]).length - 1) v = u := by
      rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton,
        Nat.add_sub_cancel]
      exact getD_append_cons m u v s
    rw [hlast, hat, if_pos (hs5 _ (List.getLast?_eq_some_getLast hsne))]
    unfold wd cw
    rw [← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    simp only [List.length_append, List.length_singleton]
    omega

end helpers

/-- **(O3), first estimate** (observations.md §1): "`sup_z R(z)^2 ≤ C e(v)` … Indeed each square
is bounded by the sum of weights of pairs of **distinct** paths to the given endpoint … For a
distinct pair keep their common initial segment to its last vertex `u`, say at depth `a`. Follow
the first path from `u` until its first further vertex `w` on the second path. Return from `w` to
`u` backwards on the second path. The resulting route is a first repeat … At a fixed `z` the total
cost of the tails and the choice of cut is bounded by `Σ_w G(w,z)^2 ≤ C`."
May assume: none (root: `Walks.green_square_sum`). -/
theorem obs_O3_sup {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v z : V,
        remW H d v z ^ 2 ≤ C * eRep H d v := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro V _ _ H _ hdeg v z
  have hBV := hB V H hdeg
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun y _ => sq_nonneg _) (hBV v)
  calc remW H d v z ^ 2
      ≤ ∑ c ∈ pl H v z, ∑ c' ∈ (pl H v z).erase c, wd d c * wd d c' :=
        obs_O3_sup_rem_sq_le H d (by omega) v z
    _ ≤ B * ∑ π ∈ pfrom H v, ∑ s ∈ obs_O3_sup_OCd H v π, wd d π ^ 2 * cw d s :=
        obs_O3_sup_pairs_le H d hBV v z
    _ ≤ B * eRep H d v := mul_le_mul_of_nonneg_left (obs_O3_sup_cyc_le H d v) hB0
    _ ≤ max B 0 * eRep H d v :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (eRep_nonneg H d v)

/-- `obs_O3_sup` under the name requested by the prover task (type verbatim the frozen
statement). -/
theorem obs_O3_sup_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ v z : V,
        remW H d v z ^ 2 ≤ C * eRep H d v :=
  obs_O3_sup hd

end CritFPTAS.SCObs.N
