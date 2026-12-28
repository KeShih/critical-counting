import CritFPTAS.SCObsDefs
import CritFPTAS.WalksCycleB
import CritFPTAS.SCGreenSplice

/-!
# SC-OBS (obligation `scobs`): node `obs_O3_sum` (node file)

Frozen statement: `CritFPTAS.SCObs.obs_O3_sum` (`lean/CritFPTAS/SCObsNodes.lean:68`; frozen copy
`frozen/scobs/SCObsNodes.lean:67`); report `formalization/reports/SCOBS-design.md` §11.3 (node
table, hint) and §12.obs_O3_sum. May assume: none.

**Source** (observations.md §1, (O3) second estimate): "`Σ_z R_{≤m}(z)^2 ≤ C m e(v)` (`m ≥ 1`) …
When summing over all `z` and using lengths at most `m`, each of at most `2m` cuts costs at most
`Σ_z G(w,z)^2 ≤ C`."

**Proof.** Write `S_m(z)` for the simple paths `v → z` of length at most `m`
(`greenLe = Σ_{S_m(z)} wd`, `SCGreen.greenLe_eq_gw`).
1. *Square to distinct pairs* (`o3sum_remLe_sq`). If `z` is reachable within `m`, a shortest path
   `s ∈ S_m(z)` has the maximal weight `d^{-dist}` of `S_m(z)`, and
   `(Σ_{S} x − x_s)² ≤ Σ_{c ≠ c'} x_c x_{c'}` (`o3sum_sq_le`: the diagonal `x_c² ≤ x_c x_s`).
   Otherwise `S_m(z) = ∅` and `R_{≤m}(z) = 0`.
2. *Pairs to first-repeat routes* (`Walks.pair_split`, `Walks.pair_weight`, `WalksCycleB`): a pair
   of distinct paths `c, c' ∈ S_m(z)` is `c = π ++ s.take i ++ ρ`, `c' = π ++ (s.drop (i+1)).reverse
   ++ ρ'`, with the common prefix `π`, an oriented cycle `s` through its end, the cut `i` (the first
   further vertex of `c` on `c'`), and two tails `ρ, ρ'` from `s_i` to `z`; the weight factorises
   as `wd π² · cw s · wd ρ · wd ρ'`. The prefix `π` is disjoint from `s` (both `c` and `c'` are
   simple), and `|π| + i ≤ |c| − 1 ≤ m`, so at most `m` cuts occur for each `(π, s)`.
3. *Tails* (`Walks.sum_rows_le`): summing the tails over all `z`, `Σ_ρ wd ρ Σ_ρ' wd ρ' ≤ B`, with
   `B = max_x Σ_y G(x,y)²` (`Walks.green_square_sum`, (C1)).
4. *Routes are first-repeat walks* (`o3sum_routes_le`): `(π, s) ↦ (π ++ s, |π| − 1)` is injective
   into the index set of `e(v)` (`eRep`), with equal weight `wd π² cw s = d^{-(|π ++ s| + |π| − 1)}`.
Together: `Σ_z R_{≤m}(z)² ≤ m · B · e(v)`, so `C = max B 0` works (for every `m`, not only `m ≥ 1`).

Reuse (exact names): `Walks.pair_split`, `Walks.pair_weight`, `Walks.sum_rows_le`,
`Walks.sum_le_of_surj`, `Walks.sum_le_of_inj`, `Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`,
`Walks.pl`, `Walks.mem_pl`, `Walks.pfrom`, `Walks.mem_pfrom`, `Walks.OC`, `Walks.mem_OC`,
`Walks.IsOC`, `Walks.cw`, `Walks.cw_nonneg`, `Walks.wd`, `Walks.wd_nonneg`, `Walks.ne_nil_of_head`,
`Walks.getLastD_eq_iff`, `Walks.getD_of_lt`, `Walks.green_square_sum`,
`SCGreen.greenLe_eq_gw`; Mathlib/core `SimpleGraph.Reachable.exists_path_of_dist`,
`SimpleGraph.dist_le`, `SimpleGraph.Walk.ofSupport`, `Walk.length_ofSupport`, `Walk.copy`,
`Walk.length_support`, `Walk.isChain_adj_support`, `Walk.IsPath.support_nodup`,
`List.append_inj`, `List.isChain_append`, `List.nodup_append`, `List.drop_eq_getElem_cons`,
`List.getD_eq_getElem?_getD`, `List.getElem?_append_left`, `List.getLast?_eq_getElem?`,
`Finset.sum_erase_eq_sub`, `Finset.sum_mul_sum`, `pow_le_pow_of_le_one`,
`inv_le_one_of_one_le₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen

section o3sum

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-! ### Step 1: the square of the remaining weight -/

omit [Fintype V] in
/-- `(Σ_S x − x_s)² ≤ Σ_{c ≠ c'} x_c x_{c'}` when `x_s` is a maximal nonnegative term. -/
lemma o3sum_sq_le {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ)
    (hx : ∀ l ∈ S, 0 ≤ x l) {s : α} (hs : s ∈ S) (hmax : ∀ l ∈ S, x l ≤ x s) :
    (∑ l ∈ S, x l - x s) ^ 2 ≤ ∑ c ∈ S, ∑ c' ∈ S.erase c, x c * x c' := by
  have hRHS : ∑ c ∈ S, ∑ c' ∈ S.erase c, x c * x c' =
      (∑ l ∈ S, x l) ^ 2 - ∑ c ∈ S, x c ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c hc => ?_
    rw [← mul_sum, ← mul_sum, sum_erase_eq_sub hc]
    ring
  have h1 : ∑ c ∈ S, x c ^ 2 ≤ (∑ l ∈ S, x l) * x s := by
    rw [sum_mul]
    exact sum_le_sum fun c hc => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hmax c hc) (hx c hc)
  have h2 : x s ≤ ∑ l ∈ S, x l := single_le_sum hx hs
  have h3 : 0 ≤ x s := hx s hs
  rw [hRHS]
  nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]

/-- A simple path list `v → z` gives a walk of length `|l| − 1`. -/
lemma o3sum_dist_le {v z : V} {l : List V} (hl : l ∈ pl H v z) :
    H.Reachable v z ∧ H.dist v z ≤ l.length - 1 := by
  classical
  obtain ⟨h1, h2, -, h4⟩ := mem_pl.1 hl
  have hne : l ≠ [] := ne_nil_of_head h1
  have e1 : l.head hne = v := by
    rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = z := by
    rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  let w : H.Walk v z := (Walk.ofSupport l hne h4).copy e1 e2
  have hw : w.length = l.length - 1 := by simp [w]
  exact ⟨⟨w⟩, hw ▸ dist_le w⟩

/-- A shortest path `v → z` as a list. -/
lemma o3sum_exists_short {v z : V} (hr : H.Reachable v z) :
    ∃ s ∈ pl H v z, s.length = H.dist v z + 1 := by
  classical
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  refine ⟨p.support, ?_, by rw [Walk.length_support, hlen]⟩
  rw [mem_pl]
  refine ⟨?_, ?_, hp.support_nodup, p.isChain_adj_support⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]

variable (H) in
/-- `S_m(z)`: simple paths `v → z` of length at most `m`, as lists. -/
def o3sumS (m : ℕ) (v z : V) : Finset (List V) := (pl H v z).filter (fun l => l.length - 1 ≤ m)

lemma mem_o3sumS {m : ℕ} {v z : V} {l : List V} :
    l ∈ o3sumS H m v z ↔ l ∈ pl H v z ∧ l.length - 1 ≤ m := mem_filter

lemma o3sum_greenLe (d m : ℕ) (v z : V) :
    greenLe H d m v z = ∑ l ∈ o3sumS H m v z, wd d l := by
  rw [greenLe_eq_gw]; rfl

/-- **Step 1**: `R_{≤m}(z)² ≤ Σ_{c ≠ c' ∈ S_m(z)} wd c · wd c'`. -/
lemma o3sum_remLe_sq {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (v z : V) :
    remLe H d m v z ^ 2 ≤
      ∑ c ∈ o3sumS H m v z, ∑ c' ∈ (o3sumS H m v z).erase c, wd d c * wd d c' := by
  unfold remLe
  rw [o3sum_greenLe]
  split_ifs with hrd
  · obtain ⟨s, hs, hslen⟩ := o3sum_exists_short hrd.1
    have hsS : s ∈ o3sumS H m v z := mem_o3sumS.2 ⟨hs, by omega⟩
    have hws : wd d s = ((d : ℝ)⁻¹) ^ H.dist v z := by
      unfold wd; rw [hslen, Nat.add_sub_cancel]
    rw [← hws]
    refine o3sum_sq_le _ (wd d) (fun l _ => wd_nonneg d l) hsS ?_
    intro l hl
    have hdl := (o3sum_dist_le (mem_o3sumS.1 hl).1).2
    rw [hws]
    unfold wd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) hdl
  · have hS : o3sumS H m v z = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro l hl
      obtain ⟨hlp, hlm⟩ := mem_o3sumS.1 hl
      obtain ⟨hr, hdist⟩ := o3sum_dist_le hlp
      exact hrd ⟨hr, by omega⟩
    rw [hS]
    simp

/-! ### Step 4: routes are first-repeat walks -/

omit [Fintype V] [DecidableEq V] in
lemma o3sum_getD_last {π : List V} (v : V) : π.getD (π.length - 1) v = π.getLastD v := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

omit [Fintype V] [DecidableEq V] in
lemma o3sum_getD_append {π : List V} (s : List V) (v : V) (h : π ≠ []) :
    (π ++ s).getD (π.length - 1) v = π.getLastD v := by
  have hl := List.length_pos_iff.2 h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    ← List.getD_eq_getElem?_getD, o3sum_getD_last]

/-- **Step 4**: `Σ_{π, s} wd π² cw s ≤ e(v)` over prefixes `π` from `v` and oriented cycles `s`
through the end of `π`, disjoint from `π`. -/
lemma o3sum_routes_le (d : ℕ) (v : V) :
    ∑ π ∈ pfrom H v, ∑ s ∈ (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup),
      wd d π ^ 2 * cw d s ≤ eRep H d v := by
  have e1 : ∑ π ∈ pfrom H v, ∑ s ∈ (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup),
      wd d π ^ 2 * cw d s = ∑ p ∈ dp (pfrom H v)
        (fun π => (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup)),
          wd d p.1 ^ 2 * cw d p.2 := by
    rw [sum_dp]
  have e2 : eRep H d v = ∑ y ∈ dp (pfrom H v) (fun l => (range (l.length - 2)).filter
      (fun a => H.Adj (l.getLast?.getD v) (l.getD a v))), ((d : ℝ)⁻¹) ^ (y.1.length + y.2) := by
    rw [sum_dp]
    unfold eRep
    exact sum_congr rfl fun l _ => by rw [sum_filter]
  rw [e1, e2]
  refine sum_le_of_inj (fun p => (p.1 ++ p.2, p.1.length - 1)) (fun _ _ => by positivity)
    ?_ ?_ ?_
  · rintro ⟨π, s⟩ hp
    rw [mem_dp] at hp
    obtain ⟨hπ, hs⟩ := hp
    simp only at hπ hs ⊢
    rw [mem_filter, mem_OC] at hs
    obtain ⟨⟨hs2, -, hsch, hhead, hlast⟩, hnd⟩ := hs
    obtain ⟨hπ1, -, hπch⟩ := mem_pfrom.1 hπ
    have hπne := ne_nil_of_head hπ1
    have hπl := List.length_pos_iff.2 hπne
    have hsne : s ≠ [] := by rintro rfl; simp at hs2
    have hlastπ : π.getLast? = some (π.getLastD v) := (getLastD_eq_iff hπne).1 rfl
    rw [mem_dp]
    refine ⟨?_, ?_⟩
    · show π ++ s ∈ pfrom H v
      rw [mem_pfrom]
      refine ⟨by rw [List.head?_append_of_ne_nil _ hπne]; exact hπ1, hnd, ?_⟩
      rw [List.isChain_append]
      refine ⟨hπch, hsch, fun a ha b hb => ?_⟩
      rw [hlastπ] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact hhead b hb
    · show π.length - 1 ∈ (range ((π ++ s).length - 2)).filter
        (fun a => H.Adj ((π ++ s).getLast?.getD v) ((π ++ s).getD a v))
      rw [mem_filter, mem_range, List.length_append]
      refine ⟨by omega, ?_⟩
      rw [List.getLast?_append_of_ne_nil _ hsne, o3sum_getD_append s v hπne,
        List.getLast?_eq_some_getLast hsne, Option.getD_some]
      exact hlast _ (List.getLast?_eq_some_getLast hsne)
  · rintro ⟨π, s⟩ hp ⟨π', s'⟩ hp' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have l1 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 (mem_dp.1 hp).1).1)
    have l2 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 (mem_dp.1 hp').1).1)
    simp only at l1 l2
    have hlen : π.length = π'.length := by omega
    obtain ⟨rfl, rfl⟩ := List.append_inj h1 hlen
    rfl
  · rintro ⟨π, s⟩ hp
    have l1 := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 (mem_dp.1 hp).1).1)
    simp only at l1 ⊢
    unfold wd cw
    rw [List.length_append, ← pow_mul, ← pow_add]
    apply le_of_eq
    congr 1
    omega

/-! ### Steps 2–3 and the main bound -/

/-- **Main bound**: `Σ_z R_{≤m}(z)² ≤ B · m · e(v)` whenever all squared Green rows are at most
`B`. -/
theorem o3sum_main {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B)
    (hB0 : 0 ≤ B) (v : V) (m : ℕ) :
    ∑ z, remLe H d m v z ^ 2 ≤ B * m * eRep H d v := by
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp (dp (pfrom H v)
      (fun π => (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup)))
      (fun q => (range q.2.length).filter (fun i => q.1.length + i ≤ m)))
      (fun q => pfrom H (q.1.2.getD q.2 v)))
      (fun q => pl H (q.1.1.2.getD q.1.2 v) (q.2.getLastD v)) := ⟨_, rfl⟩
  set g : (((List V × List V) × ℕ) × List V) × List V → ℝ := fun q =>
    wd d q.1.1.1.1 ^ 2 * cw d q.1.1.1.2 * (wd d q.1.2 * wd d q.2) with hg
  set R : (((List V × List V) × ℕ) × List V) × List V → (V × List V) × List V := fun q =>
    ((q.1.2.getLastD v, q.1.1.1.1 ++ q.1.1.1.2.take q.1.1.2 ++ q.1.2),
      q.1.1.1.1 ++ (q.1.1.1.2.drop (q.1.1.2 + 1)).reverse ++ q.2) with hR
  -- Step 1
  have step1 : ∑ z, remLe H d m v z ^ 2 ≤
      ∑ p ∈ dp (dp univ (o3sumS H m v)) (fun p => (o3sumS H m v p.1).erase p.2),
        wd d p.1.2 * wd d p.2 := by
    rw [sum_dp, sum_dp]
    exact sum_le_sum fun z _ => o3sum_remLe_sq hd m v z
  -- Step 2: the pair decomposition
  have step2 : ∑ p ∈ dp (dp univ (o3sumS H m v)) (fun p => (o3sumS H m v p.1).erase p.2),
      wd d p.1.2 * wd d p.2 ≤ ∑ q ∈ T, g q := by
    refine sum_le_of_surj R (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_
    · intro p hp
      rw [mem_dp, mem_dp] at hp
      obtain ⟨⟨-, hc⟩, hc'⟩ := hp
      obtain ⟨⟨z, c⟩, c'⟩ := p
      simp only at hc hc'
      rw [mem_erase] at hc'
      obtain ⟨hne, hc'⟩ := hc'
      obtain ⟨hcp, hcm⟩ := mem_o3sumS.1 hc
      obtain ⟨hcp', -⟩ := mem_o3sumS.1 hc'
      obtain ⟨π, s, i, ρ, ρ', hπ, hs, hi, hρ, hρ', hx, rfl, rfl⟩ :=
        pair_split hcp hcp' (Ne.symm hne)
      have hρne : ρ ≠ [] := ne_nil_of_head (mem_pfrom.1 hρ).1
      have hρl := List.length_pos_iff.2 hρne
      -- the prefix is disjoint from the cycle
      have hnd : (π ++ s).Nodup := by
        have hc3 := (mem_pl.1 hcp).2.2.1
        have hc3' := (mem_pl.1 hcp').2.2.1
        rw [List.append_assoc] at hc3 hc3'
        rw [List.nodup_append]
        refine ⟨(mem_pfrom.1 hπ).2.1, ((mem_OC.1 hs).2.1).of_cons, ?_⟩
        intro a ha b hb
        have hsplit : s = s.take i ++ s[i] :: s.drop (i + 1) := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
        rw [hsplit, List.mem_append, List.mem_cons] at hb
        rcases hb with hb | hb | hb
        · exact (List.nodup_append.1 hc3).2.2 a ha b (List.mem_append_left _ hb)
        · have hmem : s.getD i v ∈ ρ := List.mem_of_mem_head? (mem_pfrom.1 hρ).1
          rw [getD_of_lt hi] at hmem
          rw [hb]
          exact (List.nodup_append.1 hc3).2.2 a ha _ (List.mem_append_right _ hmem)
        · exact (List.nodup_append.1 hc3').2.2 a ha b
            (List.mem_append_left _ (List.mem_reverse.2 hb))
      -- the cut is within the length bound
      have hlen : π.length + i ≤ m := by
        simp only [List.length_append, List.length_take, min_eq_left hi.le] at hcm
        omega
      refine ⟨((((π, s), i), ρ), ρ'), ?_, ?_⟩
      · rw [hT, mem_dp, mem_dp, mem_dp, mem_dp]
        exact ⟨⟨⟨⟨hπ, mem_filter.2 ⟨hs, hnd⟩⟩, mem_filter.2 ⟨mem_range.2 hi, hlen⟩⟩, hρ⟩, hρ'⟩
      · simp only [hR, hx]
    · intro q hq
      rw [hT, mem_dp, mem_dp, mem_dp, mem_dp] at hq
      obtain ⟨⟨⟨⟨hπ, -⟩, hi⟩, hρ⟩, hρ'⟩ := hq
      simp only [hR, hg]
      rw [pair_weight _ _ _ _ _ (mem_range.1 (mem_filter.1 hi).1)
        (ne_nil_of_head (mem_pfrom.1 hπ).1) (ne_nil_of_head (mem_pfrom.1 hρ).1)
        (ne_nil_of_head (mem_pl.1 hρ').1)]
  -- Step 3: the tails and the cuts
  have step3 : ∑ q ∈ T, g q ≤ (m : ℝ) * B * ∑ π ∈ pfrom H v,
      ∑ s ∈ (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup), wd d π ^ 2 * cw d s := by
    rw [hT, sum_dp, sum_dp, sum_dp, sum_dp, mul_sum]
    refine sum_le_sum fun π hπ => ?_
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hπne : π ≠ [] := ne_nil_of_head (mem_pfrom.1 hπ).1
    have hπl := List.length_pos_iff.2 hπne
    have hcoef : 0 ≤ wd d π ^ 2 * cw d s := by
      have := wd_nonneg d π; have := cw_nonneg d s; positivity
    have hcard : ((range s.length).filter (fun i => π.length + i ≤ m)).card ≤ m := by
      calc ((range s.length).filter (fun i => π.length + i ≤ m)).card ≤ (range m).card :=
            card_le_card fun i hi => by
              rw [mem_filter, mem_range] at hi; rw [mem_range]; omega
        _ = m := card_range m
    calc ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ m),
          ∑ ρ ∈ pfrom H (s.getD i v), ∑ ρ' ∈ pl H (s.getD i v) (ρ.getLastD v),
            g ((((π, s), i), ρ), ρ')
        = ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ m),
            wd d π ^ 2 * cw d s * ∑ ρ ∈ pfrom H (s.getD i v),
              wd d ρ * ∑ ρ' ∈ pl H (s.getD i v) (ρ.getLastD v), wd d ρ' := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum, mul_sum]
      _ ≤ ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ m),
            wd d π ^ 2 * cw d s * B :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_rows_le hB _ v) hcoef
      _ = (((range s.length).filter (fun i => π.length + i ≤ m)).card : ℝ) *
            (wd d π ^ 2 * cw d s * B) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (wd d π ^ 2 * cw d s * B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (m : ℝ) * B * (wd d π ^ 2 * cw d s) := by ring
  -- Step 4: first-repeat routes
  have step4 := o3sum_routes_le (H := H) d v
  calc ∑ z, remLe H d m v z ^ 2 ≤ ∑ q ∈ T, g q := step1.trans step2
    _ ≤ (m : ℝ) * B * ∑ π ∈ pfrom H v,
        ∑ s ∈ (OC H (π.getLastD v)).filter (fun s => (π ++ s).Nodup),
          wd d π ^ 2 * cw d s := step3
    _ ≤ (m : ℝ) * B * eRep H d v :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = B * m * eRep H d v := by ring

end o3sum

/-- **(O3), second estimate** (observations.md §1): "`Σ_z R_{≤m}(z)^2 ≤ C m e(v)` (`m ≥ 1`) … When
summing over all `z` and using lengths at most `m`, each of at most `2m` cuts costs at most
`Σ_z G(w,z)^2 ≤ C`." May assume: none (root: `Walks.green_square_sum`). -/
theorem obs_O3_sum {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (v : V) (m : ℕ), 1 ≤ m →
        ∑ z, remLe H d m v z ^ 2 ≤ C * m * eRep H d v := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro V _ _ H _ hdeg v m _
  exact o3sum_main (by omega) (fun x => (hB V H hdeg x).trans (le_max_left _ _))
    (le_max_right _ _) v m

/-- `obs_O3_sum` under the name requested by the prover task (type verbatim the frozen
statement). -/
theorem obs_O3_sum_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (v : V) (m : ℕ), 1 ≤ m →
        ∑ z, remLe H d m v z ^ 2 ≤ C * m * eRep H d v :=
  obs_O3_sum hd

end CritFPTAS.SCObs.N
