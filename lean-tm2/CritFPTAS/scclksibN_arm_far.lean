import CritFPTAS.SCClkSibDefs
import CritFPTAS.SCObsN_obs_O3_sum
import CritFPTAS.SCObsN_obs_O3_sup
import CritFPTAS.WalksPaths

/-!
# CLOCKS-SIB (obligation `scclksib`): node `arm_far` ([ARM-FAR]) — proof

Frozen statement: `CritFPTAS.SCClkSib.N.arm_far` (`SCClkSibNodes.lean:109`, v1, sha256
`4d4ff376…c424d0`), `{d : ℕ} (hd : 2 ≤ d) : ArmFarStmt d`, with `ArmFarStmt` and `armR` from the
sorry-free `SCClkSibDefs.lean` (sha256 `a5f540fc…b794d`). No `may_assume`. Proved here as
`NP.arm_far_proof` (type verbatim) with the plan-name alias `NP.arm_far`. Design report:
`formalization/reports/SCCLKSIB-design.md` §13.arm_far.

Source (pathpairs.tex Lemma `armtests`): "For a vertex `x` passing (armtests) we have
`Gr(x,y) ≤ S^{-A}` if `dist_G(x,y) ≥ R−2` (armfar), `Σ_{π:x→y, π≠π_0} d^{-|π|} ≤ S^{-A}` if `π_0`
is a given simple path of length at most `R+1` (armalt). … For pairs of distinct paths of length at
most `N` from `x` to a common terminal, the sum of product weights over all terminals is at most
`C N b_{2N}(x)`. Use the common prefix, first divergence and first reunion of Lemma `distinct`.
Traversing the prefix once and then following one arm out and the other back gives a bare first
failure by time `2N`. This determines the prefix and oriented cycle, with at most `2N` choices of
split point. The remaining tails have total product weight at most `B_*`, and dropping the second
weight of the common prefix can only increase the bound. For (armfar) identical paths of length at
least `R−2` contribute at most `C d^{-R}` to the square by unrestricted counting. For (armalt) pair
with the specified path of weight at least `d^{-R-1}`. The single-entry tail beyond `N` is at most
`B_*/N` in either estimate … Thus the two bounds follow respectively from
`C(d^{-R}+N S^{-D'})^{1/2}+B_*/N`, `C d^{R+1} N S^{-D'}+B_*/N`, by the stated order of choices."

## Proof

Write `N = S^D`, `R = armR C₁ S`, `B` the bubble constant (`Walks.green_square_sum`, `B₀ = max B 0`)
and `S_N(y)` the simple path lists `x → y` of length `≤ N` (`SCObs.N.o3sumS`).

* **Distinct pairs** (`af_pairs_le`): `Σ_y Σ_{c ≠ c' ∈ S_N(y)} wd c · wd c' ≤ N B ((d+1)/d) b_{2N}(x)`.
  The pair map is `Walks.pair_split`: `c = π ++ s.take i ++ ρ`, `c' = π ++ (s.drop (i+1)).reverse ++ ρ'`
  (common prefix `π`, oriented cycle `s` through its end, cut `i`, tails `ρ, ρ'`), with weight
  `wd π² · cw s · wd ρ · wd ρ'` (`Walks.pair_weight`); `π` is disjoint from `s`, at most `N` cuts
  (`|π| + i ≤ N`), the tails cost `≤ B` (`Walks.sum_rows_le`), and `|π| + |s| ≤ 2N` from the two
  length bounds. This is the proof of `SCObs.N.o3sum_main` (steps 2–3, copied and adapted: the
  extra length filter `|π ++ s| ≤ 2N`).
* **Routes are bare first failures** (`af_routes_le`): `(π, s) ↦ ((π ++ s).reverse, last π)` is
  injective into the pairs `(Q, w)` of a live display `Q` from `x` with `|Q| ≤ 2N` and a repeated
  arrival `w ∈ backs Q` (`Walks.append_cons_cancel`); `wd π² cw s ≤ ((d+1)/d) π(Q)/d`
  (`af_route_weight`; "dropping the second weight of the common prefix"), and
  `π(Q)|backs Q|/d ≤ Pr(P = Q)` (`Walks.disp_ge_backs`), whose sum over `|Q| ≤ 2N` is `b_{2N}(x)`
  (definition of `bFail`).
* **Split** `G = G_{≤N} + G_{[N+1,∞)}` (`af_green_split`); the tail is `≤ B/(N+1)`
  (`Walks.green_tail_le`).
* **(armfar)**: `G_{≤N}² = Σ_c wd c² + (distinct pairs)` (`af_sq_split`); every path to `y` has length
  `≥ R−2` (via `SCObs.N.obs_O3_sup_walk`), so `Σ_c wd c² ≤ d^{-(R-2)} G_{≤N}`; then
  `g² ≤ εg + K` with `4S^Aε ≤ 1`, `8S^{2A}K ≤ 1` gives `g ≤ S^{-A}/2` (`af_far_final`).
* **(armalt)**: `π₀`'s support `c₀ ∈ S_N(y)` (`R+1 ≤ N`); `wd c₀ · Σ_{c ≠ c₀} wd c ≤ K` and
  `2S^A K ≤ d^{-(R+1)} ≤ wd c₀` (`af_alt_final`).
* **Constants** (P16 order, `∀ A, ∃ C₁₀, ∀ C₁ ≥ C₁₀, ∃ D₀, ∀ D ≥ D₀, ∃ D'₀, ∀ D' ≥ D'₀`):
  `2^{k} > 8K₀ + 8B₀ + 8` with `K₀ = B₀(d+1)/d` (fixed before `A`); `C₁₀ = A + 4`;
  `D₀ = A + k + C₁ + 2`; `D'₀ = D + 2A + d(2C₁+1) + k`. Arithmetic: `S^{C₁} ≤ 2^R`
  (`af_pow_R`), `2^{R+1} ≤ S^{2C₁+1}` (`af_two_pow_R_succ`), `d^{R+1} ≤ S^{d(2C₁+1)}` (`af_d_pow`),
  `R + 1 ≤ S^D` (`af_R_succ_le`).

## Reuse (exact names)

`Walks.pair_split`, `Walks.pair_weight`, `Walks.sum_rows_le`, `Walks.sum_le_of_surj`,
`Walks.sum_le_of_inj`, `Walks.dp`, `Walks.mem_dp`, `Walks.sum_dp`, `Walks.pl`, `Walks.mem_pl`,
`Walks.pfrom`, `Walks.mem_pfrom`, `Walks.OC`, `Walks.mem_OC`, `Walks.cw`, `Walks.cw_nonneg`,
`Walks.wd`, `Walks.wd_nonneg`, `Walks.ne_nil_of_head`, `Walks.getLastD_eq_iff`, `Walks.getD_of_lt`,
`Walks.append_cons_cancel` (WalksCycleA/B/C); `Walks.backs`, `Walks.mem_backs_iff`,
`Walks.disp_ge_backs` (WalksPaths/WalksCycleA); `Walks.liveSet`, `Walks.mem_liveSet`,
`Walks.liveWt`, `Walks.liveWt_nonneg` (WalksModel); `Walks.green_square_sum`, `Walks.green_tail_le`
(Walks); `Walks.pow_inv_le_half` (WalksCycleB); `SCObs.N.o3sumS`, `SCObs.N.mem_o3sumS`,
`SCObs.N.o3sum_greenLe` and the proof of `SCObs.N.o3sum_main` (SCObsN_obs_O3_sum);
`SCObs.N.obs_O3_sup_walk` (SCObsN_obs_O3_sup); `SCClkRows.bFail` (SCClkRowsDefs);
`SCGreen.greenLe` (SCGreenDefs). Mathlib: `List.reverse_inj`, `List.dropLast_append_getLast`,
`List.isChain_reverse`, `List.getLast?_reverse`, `List.head?_reverse`, `Nat.lt_two_pow_self`,
`Nat.pow_log_le_self`, `Nat.lt_pow_succ_log_self`, `pow_unbounded_of_one_lt`,
`pow_le_pow_of_le_one`, `Finset.add_sum_erase`, `Finset.sum_mul_sum`,
`Finset.sum_filter_add_sum_filter_not`. AI work, not human-reviewed.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SimpleGraph Walks SCClkRows

section pairs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The weight of a route is at most `(d+1)/d` times the probability of its failed arrival:
`wd π² · cw s ≤ ((d+1)/d) · π((π ++ s).reverse)/d` ("dropping the second weight of the common prefix
can only increase the bound"). -/
lemma af_route_weight (hd : 1 ≤ d) {π s : List V} (hπ : π ≠ []) (hs : 2 ≤ s.length) :
    wd d π ^ 2 * cw d s ≤ ((d : ℝ) + 1) / d * (liveWt d (π ++ s).reverse / d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hπl := List.length_pos_iff.2 hπ
  unfold wd cw liveWt
  rw [List.length_reverse, List.length_append, if_neg (by omega)]
  generalize π.length = n at hπl ⊢
  generalize s.length = k at hs ⊢
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [show n' + 1 + (m + 2) - 2 = n' + m + 1 by omega, show n' + 1 - 1 = n' by omega]
  set q : ℝ := (d : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have eR : ((d : ℝ) + 1) / d * (((d : ℝ) + 1)⁻¹ * q ^ (n' + m + 1) / d) = q ^ (n' + m + 3) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← hq]
    calc ((d : ℝ) + 1) * q * (((d : ℝ) + 1)⁻¹ * q ^ (n' + m + 1) * q)
        = (((d : ℝ) + 1) * ((d : ℝ) + 1)⁻¹) * (q ^ (n' + m + 1) * q * q) := by ring
      _ = q ^ (n' + m + 3) := by rw [mul_inv_cancel₀ hd1, one_mul]; ring
  have eL : (q ^ n') ^ 2 * q ^ (m + 2 + 1) = q ^ (2 * n' + m + 3) := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [eR, eL]
  exact pow_le_pow_of_le_one hq0 hq1 (by omega)

/-- **Routes are bare first failures** (pathpairs.tex proof of Lemma `armtests`: "Traversing the
prefix once and then following one arm out and the other back gives a bare first failure by time
`2N`. This determines the prefix and oriented cycle"): the routes `(π, s)` with `|π ++ s| ≤ M` cost
at most `((d+1)/d) b_M(x)`. -/
theorem af_routes_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) (M : ℕ) :
    ∑ π ∈ pfrom G x, ∑ s ∈ (OC G (π.getLastD x)).filter
        (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ M), wd d π ^ 2 * cw d s ≤
      ((d : ℝ) + 1) / d * bFail G d M x := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set L := (liveSet G x).filter (fun l => l.length ≤ M) with hL
  have e1 : ∑ π ∈ pfrom G x, ∑ s ∈ (OC G (π.getLastD x)).filter
        (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ M), wd d π ^ 2 * cw d s =
      ∑ p ∈ dp (pfrom G x) (fun π => (OC G (π.getLastD x)).filter
        (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ M)), wd d p.1 ^ 2 * cw d p.2 := by
    rw [sum_dp]
  have step : ∑ p ∈ dp (pfrom G x) (fun π => (OC G (π.getLastD x)).filter
        (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ M)), wd d p.1 ^ 2 * cw d p.2 ≤
      ∑ q ∈ dp L (backs G), ((d : ℝ) + 1) / d * (liveWt d q.1 / d) := by
    refine sum_le_of_inj (fun p => ((p.1 ++ p.2).reverse, p.1.getLastD x))
      (fun q _ => by have := liveWt_nonneg d q.1; positivity) ?_ ?_ ?_
    · rintro ⟨π, s⟩ hp
      rw [mem_dp] at hp
      obtain ⟨hπ, hs⟩ := hp
      simp only at hπ hs ⊢
      rw [mem_filter, mem_OC] at hs
      obtain ⟨⟨hs2, -, hsch, hhead, hlast⟩, hnd, hlen⟩ := hs
      obtain ⟨hπ1, -, hπch⟩ := mem_pfrom.1 hπ
      have hπne := ne_nil_of_head hπ1
      have hlastπ : π.getLast? = some (π.getLastD x) := (getLastD_eq_iff hπne).1 rfl
      have hch : (π ++ s).IsChain G.Adj := by
        rw [List.isChain_append]
        refine ⟨hπch, hsch, fun a ha b hb => ?_⟩
        rw [hlastπ] at ha
        simp only [Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact hhead b hb
      rw [mem_dp]
      refine ⟨?_, ?_⟩
      · rw [hL, mem_filter, mem_liveSet]
        refine ⟨⟨?_, List.nodup_reverse.2 hnd, ?_⟩, by rw [List.length_reverse]; exact hlen⟩
        · rw [List.getLast?_reverse, List.head?_append_of_ne_nil _ hπne]; exact hπ1
        · exact List.isChain_reverse.2 (hch.imp fun _ _ h => h.symm)
      · rw [mem_backs_iff]
        have hrev : 2 ≤ s.reverse.length := by rw [List.length_reverse]; exact hs2
        obtain ⟨h, h', t, ht⟩ : ∃ h h' t, s.reverse = h :: h' :: t := by
          rcases hsr : s.reverse with _ | ⟨h, _ | ⟨h', t⟩⟩
          · rw [hsr] at hrev; simp at hrev
          · rw [hsr] at hrev; simp at hrev
          · exact ⟨h, h', t, rfl⟩
        refine ⟨h, h', t ++ π.reverse, by rw [List.reverse_append, ht]; rfl, ?_, ?_⟩
        · apply hlast
          rw [← List.head?_reverse, ht]; rfl
        · exact List.mem_append_right _ (List.mem_reverse.2 (List.mem_of_getLast? hlastπ))
    · rintro ⟨π, s⟩ hp ⟨π', s'⟩ hp' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [List.reverse_inj] at h1
      rw [mem_dp] at hp hp'
      have hπne : π ≠ [] := ne_nil_of_head (mem_pfrom.1 hp.1).1
      have hπne' : π' ≠ [] := ne_nil_of_head (mem_pfrom.1 hp'.1).1
      have hπnd : π.Nodup := (mem_pfrom.1 hp.1).2.1
      have hπnd' : π'.Nodup := (mem_pfrom.1 hp'.1).2.1
      have e : ∀ {ρ : List V}, ρ ≠ [] → ρ.dropLast ++ [ρ.getLastD x] = ρ := fun hρ => by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hρ, Option.getD_some,
          List.dropLast_append_getLast]
      have hA : ∀ {ρ : List V}, ρ ≠ [] → ρ.Nodup → ρ.getLastD x ∉ ρ.dropLast := fun hρ hnd hm => by
        rw [← e hρ] at hnd
        exact (List.nodup_append.1 hnd).2.2 _ hm _ (List.mem_singleton_self _) rfl
      have k1 : π ++ s = π.dropLast ++ π.getLastD x :: s := by
        calc π ++ s = (π.dropLast ++ [π.getLastD x]) ++ s := by rw [e hπne]
          _ = π.dropLast ++ π.getLastD x :: s := by simp
      have k2 : π' ++ s' = π'.dropLast ++ π.getLastD x :: s' := by
        calc π' ++ s' = (π'.dropLast ++ [π'.getLastD x]) ++ s' := by rw [e hπne']
          _ = π'.dropLast ++ π.getLastD x :: s' := by rw [h2]; simp
      rw [k1, k2] at h1
      have hA' : π.getLastD x ∉ π'.dropLast := by rw [h2]; exact hA hπne' hπnd'
      obtain ⟨hAA, hss⟩ := append_cons_cancel (hA hπne hπnd) hA' h1
      have hππ : π = π' := by
        rw [← e hπne, ← e hπne', hAA, h2]
      rw [hππ, hss]
    · rintro ⟨π, s⟩ hp
      rw [mem_dp] at hp
      obtain ⟨hπ, hs⟩ := hp
      rw [mem_filter, mem_OC] at hs
      exact af_route_weight hd (ne_nil_of_head (mem_pfrom.1 hπ).1) hs.1.1
  have e2 : ∑ q ∈ dp L (backs G), ((d : ℝ) + 1) / d * (liveWt d q.1 / d) =
      ((d : ℝ) + 1) / d * ∑ Q ∈ L, liveWt d Q * (backs G Q).card / d := by
    rw [sum_dp, mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    simp only [sum_const, nsmul_eq_mul]; ring
  have e3 : ∑ Q ∈ L, liveWt d Q * (backs G Q).card / d ≤ bFail G d M x := by
    unfold bFail
    refine sum_le_sum fun Q hQ => ?_
    exact disp_ge_backs hd hdeg ((mem_liveSet G).1 (mem_filter.1 hQ).1)
  calc _ = _ := e1
    _ ≤ _ := step
    _ = _ := e2
    _ ≤ ((d : ℝ) + 1) / d * bFail G d M x :=
        mul_le_mul_of_nonneg_left e3 (by positivity)

/-- **Distinct pairs** (pathpairs.tex proof of Lemma `armtests`: "For pairs of distinct paths of
length at most `N` from `x` to a common terminal, the sum of product weights over all terminals is
at most `C N b_{2N}(x)`"), with `C = B (d+1)/d`. Steps 2–3 of `SCObs.N.o3sum_main`, adapted. -/
theorem af_pairs_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {B : ℝ}
    (hB : ∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) (hB0 : 0 ≤ B) (x : V) (N : ℕ) :
    ∑ p ∈ dp (dp univ (SCObs.N.o3sumS G N x)) (fun p => (SCObs.N.o3sumS G N x p.1).erase p.2),
        wd d p.1.2 * wd d p.2 ≤ (N : ℝ) * B * (((d : ℝ) + 1) / d * bFail G d (2 * N) x) := by
  obtain ⟨T, hT⟩ : ∃ T, T = dp (dp (dp (dp (pfrom G x)
      (fun π => (OC G (π.getLastD x)).filter
        (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ 2 * N)))
      (fun q => (range q.2.length).filter (fun i => q.1.length + i ≤ N)))
      (fun q => pfrom G (q.1.2.getD q.2 x)))
      (fun q => pl G (q.1.1.2.getD q.1.2 x) (q.2.getLastD x)) := ⟨_, rfl⟩
  set g : (((List V × List V) × ℕ) × List V) × List V → ℝ := fun q =>
    wd d q.1.1.1.1 ^ 2 * cw d q.1.1.1.2 * (wd d q.1.2 * wd d q.2) with hg
  set R : (((List V × List V) × ℕ) × List V) × List V → (V × List V) × List V := fun q =>
    ((q.1.2.getLastD x, q.1.1.1.1 ++ q.1.1.1.2.take q.1.1.2 ++ q.1.2),
      q.1.1.1.1 ++ (q.1.1.1.2.drop (q.1.1.2 + 1)).reverse ++ q.2) with hR
  -- the pair decomposition
  have step2 : ∑ p ∈ dp (dp univ (SCObs.N.o3sumS G N x))
      (fun p => (SCObs.N.o3sumS G N x p.1).erase p.2), wd d p.1.2 * wd d p.2 ≤
        ∑ q ∈ T, g q := by
    refine sum_le_of_surj R (fun p => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) ?_ ?_
    · intro p hp
      rw [mem_dp, mem_dp] at hp
      obtain ⟨⟨-, hc⟩, hc'⟩ := hp
      obtain ⟨⟨z, c⟩, c'⟩ := p
      simp only at hc hc'
      rw [mem_erase] at hc'
      obtain ⟨hne, hc'⟩ := hc'
      obtain ⟨hcp, hcm⟩ := SCObs.N.mem_o3sumS.1 hc
      obtain ⟨hcp', hcm'⟩ := SCObs.N.mem_o3sumS.1 hc'
      obtain ⟨π, s, i, ρ, ρ', hπ, hs, hi, hρ, hρ', hx, rfl, rfl⟩ :=
        pair_split hcp hcp' (Ne.symm hne)
      have hρne : ρ ≠ [] := ne_nil_of_head (mem_pfrom.1 hρ).1
      have hρl := List.length_pos_iff.2 hρne
      have hρl' := List.length_pos_iff.2 (ne_nil_of_head (mem_pl.1 hρ').1)
      have hπl := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hπ).1)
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
        · have hmem : s.getD i x ∈ ρ := List.mem_of_mem_head? (mem_pfrom.1 hρ).1
          rw [getD_of_lt hi] at hmem
          rw [hb]
          exact (List.nodup_append.1 hc3).2.2 a ha _ (List.mem_append_right _ hmem)
        · exact (List.nodup_append.1 hc3').2.2 a ha b
            (List.mem_append_left _ (List.mem_reverse.2 hb))
      -- the cut and the route are within the length bounds
      simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop,
        min_eq_left hi.le] at hcm hcm'
      have hlen : π.length + i ≤ N := by omega
      have hlen2 : (π ++ s).length ≤ 2 * N := by rw [List.length_append]; omega
      refine ⟨((((π, s), i), ρ), ρ'), ?_, ?_⟩
      · rw [hT, mem_dp, mem_dp, mem_dp, mem_dp]
        exact ⟨⟨⟨⟨hπ, mem_filter.2 ⟨hs, hnd, hlen2⟩⟩, mem_filter.2 ⟨mem_range.2 hi, hlen⟩⟩, hρ⟩,
          hρ'⟩
      · simp only [hR, hx]
    · intro q hq
      rw [hT, mem_dp, mem_dp, mem_dp, mem_dp] at hq
      obtain ⟨⟨⟨⟨hπ, -⟩, hi⟩, hρ⟩, hρ'⟩ := hq
      simp only [hR, hg]
      rw [pair_weight _ _ _ _ _ (mem_range.1 (mem_filter.1 hi).1)
        (ne_nil_of_head (mem_pfrom.1 hπ).1) (ne_nil_of_head (mem_pfrom.1 hρ).1)
        (ne_nil_of_head (mem_pl.1 hρ').1)]
  -- the tails and the cuts
  have step3 : ∑ q ∈ T, g q ≤ (N : ℝ) * B * ∑ π ∈ pfrom G x,
      ∑ s ∈ (OC G (π.getLastD x)).filter (fun s => (π ++ s).Nodup ∧ (π ++ s).length ≤ 2 * N),
        wd d π ^ 2 * cw d s := by
    rw [hT, sum_dp, sum_dp, sum_dp, sum_dp, mul_sum]
    refine sum_le_sum fun π hπ => ?_
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hcoef : 0 ≤ wd d π ^ 2 * cw d s := by
      have := wd_nonneg d π; have := cw_nonneg d s; positivity
    have hcard : ((range s.length).filter (fun i => π.length + i ≤ N)).card ≤ N := by
      calc ((range s.length).filter (fun i => π.length + i ≤ N)).card ≤ (range N).card :=
            card_le_card fun i hi => by
              have hπl := List.length_pos_iff.2 (ne_nil_of_head (mem_pfrom.1 hπ).1)
              rw [mem_filter, mem_range] at hi; rw [mem_range]; omega
        _ = N := card_range N
    calc ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ N),
          ∑ ρ ∈ pfrom G (s.getD i x), ∑ ρ' ∈ pl G (s.getD i x) (ρ.getLastD x),
            g ((((π, s), i), ρ), ρ')
        = ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ N),
            wd d π ^ 2 * cw d s * ∑ ρ ∈ pfrom G (s.getD i x),
              wd d ρ * ∑ ρ' ∈ pl G (s.getD i x) (ρ.getLastD x), wd d ρ' := by
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun ρ _ => ?_
          rw [mul_sum, mul_sum]
      _ ≤ ∑ i ∈ (range s.length).filter (fun i => π.length + i ≤ N),
            wd d π ^ 2 * cw d s * B :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_rows_le hB _ x) hcoef
      _ = (((range s.length).filter (fun i => π.length + i ≤ N)).card : ℝ) *
            (wd d π ^ 2 * cw d s * B) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (wd d π ^ 2 * cw d s * B) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (N : ℝ) * B * (wd d π ^ 2 * cw d s) := by ring
  calc _ ≤ _ := step2
    _ ≤ _ := step3
    _ ≤ (N : ℝ) * B * (((d : ℝ) + 1) / d * bFail G d (2 * N) x) :=
        mul_le_mul_of_nonneg_left (af_routes_le hd hdeg x (2 * N)) (by positivity)

variable (G) in
/-- `G = G_{≤N} + G_{[N+1,∞)}`. -/
lemma af_green_split (d N : ℕ) (x y : V) :
    greenFn G d x y = SCGreen.greenLe G d N x y + greenTail G d (N + 1) x y := by
  unfold greenFn SCGreen.greenLe greenTail
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : G.Path x y => p.1.length ≤ N)]
  congr 1
  exact Finset.sum_congr (Finset.filter_congr fun p _ => ⟨fun h => by omega, fun h => by omega⟩)
    fun _ _ => rfl

end pairs

/-! ### Real and natural arithmetic -/

/-- The square of a sum: diagonal plus ordered distinct pairs. -/
lemma af_sq_split {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) :
    (∑ l ∈ S, x l) ^ 2 = ∑ c ∈ S, x c ^ 2 + ∑ c ∈ S, ∑ c' ∈ S.erase c, x c * x c' := by
  rw [sq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [← add_sum_erase _ _ hc]; ring

/-- The (armfar) arithmetic: `g² ≤ εg + K`, `4aε ≤ 1`, `8a²K ≤ 1` give `2ag ≤ 1`. -/
lemma af_far_final {g t ε K a : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hsq : g ^ 2 ≤ ε * g + K)
    (hε : 4 * a * ε ≤ 1) (hK : 8 * a ^ 2 * K ≤ 1) (ht : 2 * a * t ≤ 1) : g + t ≤ a⁻¹ := by
  have h1 : 2 * a * g ≤ 1 := by
    by_contra hc0
    have hc := not_le.1 hc0
    have hag : 0 ≤ a * g := mul_nonneg ha.le hg
    have h2 : a * g * (4 * a * ε) ≤ a * g * 1 := mul_le_mul_of_nonneg_left hε hag
    have h3 : 4 * a ^ 2 * g ^ 2 ≤ 4 * a ^ 2 * (ε * g + K) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have h4 : 4 * a ^ 2 * g ^ 2 ≤ a * g + 1 / 2 := by nlinarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * a * g - 1) (by linarith : (0 : ℝ) < 2 * a * g)]
  rw [← one_div, le_div_iff₀ ha]
  nlinarith

/-- The (armalt) arithmetic: `w r ≤ K`, `2aK ≤ w` give `2ar ≤ 1`. -/
lemma af_alt_final {r t w K a : ℝ} (ha : 0 < a) (hw : 0 < w) (hr : w * r ≤ K)
    (hK : 2 * a * K ≤ w) (ht : 2 * a * t ≤ 1) : r + t ≤ a⁻¹ := by
  have h0 : w * (2 * a * r) ≤ w * 1 := by nlinarith
  have h1 := le_of_mul_le_mul_left h0 hw
  rw [← one_div, le_div_iff₀ ha]
  nlinarith

/-- `s^m · 2^(n-m) ≤ s^n` for `s ≥ 2`, `m ≤ n`. -/
lemma af_pow_split {s : ℝ} (hs : 2 ≤ s) {m n : ℕ} (h : m ≤ n) : s ^ m * 2 ^ (n - m) ≤ s ^ n := by
  have e : s ^ n = s ^ m * s ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs _)
    (pow_nonneg (by linarith) _)

/-- `S^{C₁} ≤ 2^R` (`S < 2^{⌊log₂ S⌋+1}`). -/
lemma af_pow_R (C₁ S : ℕ) : S ^ C₁ ≤ 2 ^ armR C₁ S := by
  unfold armR
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) S).le C₁

/-- `2^{R+1} ≤ S^{2C₁+1}` (`2^{⌊log₂ S⌋} ≤ S`, `2 ≤ S`). -/
lemma af_two_pow_R_succ (C₁ S : ℕ) (hS : 2 ≤ S) : 2 ^ (armR C₁ S + 1) ≤ S ^ (2 * C₁ + 1) := by
  unfold armR
  have h1 : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by omega)
  have e : 2 ^ (C₁ * (Nat.log 2 S + 1) + 1) = (2 ^ Nat.log 2 S) ^ C₁ * 2 ^ C₁ * 2 := by
    rw [← pow_mul, ← pow_add, ← pow_succ]; congr 1; ring
  rw [e]
  have h2 : 2 ^ C₁ ≤ S ^ C₁ := Nat.pow_le_pow_left hS C₁
  have h3 : (2 ^ Nat.log 2 S) ^ C₁ ≤ S ^ C₁ := Nat.pow_le_pow_left h1 C₁
  calc (2 ^ Nat.log 2 S) ^ C₁ * 2 ^ C₁ * 2 ≤ S ^ C₁ * S ^ C₁ * S :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 h2) hS
    _ = S ^ (2 * C₁ + 1) := by ring

/-- `d^{R+1} ≤ S^{d(2C₁+1)}`. -/
lemma af_d_pow (d C₁ S : ℕ) (hS : 2 ≤ S) : d ^ (armR C₁ S + 1) ≤ S ^ (d * (2 * C₁ + 1)) := by
  have h1 : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  calc d ^ (armR C₁ S + 1) ≤ (2 ^ d) ^ (armR C₁ S + 1) := Nat.pow_le_pow_left h1 _
    _ = (2 ^ (armR C₁ S + 1)) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (S ^ (2 * C₁ + 1)) ^ d := Nat.pow_le_pow_left (af_two_pow_R_succ C₁ S hS) d
    _ = S ^ (d * (2 * C₁ + 1)) := by rw [← pow_mul, mul_comm]

/-- `R + 1 ≤ S^D` once `D ≥ C₁ + 2`. -/
lemma af_R_succ_le (C₁ S D : ℕ) (hS : 2 ≤ S) (hD : C₁ + 2 ≤ D) : armR C₁ S + 1 ≤ S ^ D := by
  unfold armR
  have h0 : Nat.log 2 S < 2 ^ Nat.log 2 S := Nat.lt_two_pow_self
  have h1 : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by omega)
  have h2 : C₁ * (Nat.log 2 S + 1) + 1 ≤ (C₁ + 1) * S := by nlinarith
  have h3 : C₁ + 1 ≤ 2 ^ (D - 1) :=
    (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (D - 1) ≤ S ^ (D - 1) := Nat.pow_le_pow_left hS _
  have e : S ^ D = S ^ (D - 1) * S := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [e]
  calc C₁ * (Nat.log 2 S + 1) + 1 ≤ (C₁ + 1) * S := h2
    _ ≤ S ^ (D - 1) * S := Nat.mul_le_mul_right S (h3.trans h4)

/-! ### The node -/

/-- **[ARM-FAR]** (pathpairs.tex Lemma `armtests`, (armfar) and (armalt); clocks.md (C28)). Type
verbatim the frozen `N.arm_far` (`SCClkSibNodes.lean:109`). -/
theorem arm_far_proof {d : ℕ} (hd : 2 ≤ d) : ArmFarStmt d := by
  obtain ⟨B, hB⟩ := Walks.green_square_sum.{0} d hd
  set B₀ : ℝ := max B 0 with hB₀def
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hd1 : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set K₀ : ℝ := B₀ * (((d : ℝ) + 1) / d) with hK₀def
  have hK₀ : 0 ≤ K₀ := by positivity
  obtain ⟨kK, hkK⟩ := pow_unbounded_of_one_lt (8 * K₀ + 8 * B₀ + 8) (one_lt_two : (1 : ℝ) < 2)
  intro A
  refine ⟨A + 4, fun C₁ hC₁ => ⟨A + kK + C₁ + 2, fun D hD =>
    ⟨D + 2 * A + d * (2 * C₁ + 1) + kK, fun D' hD' => ?_⟩⟩⟩
  intro S hS V _ _ G _ hdeg x hb
  have hBG : ∀ z, ∑ y, greenFn G d z y ^ 2 ≤ B₀ := fun z => (hB V G hdeg z).trans (le_max_left _ _)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  set a : ℝ := (S : ℝ) ^ A with ha
  have ha0 : 0 < a := pow_pos hS0 A
  have hSD0 : (0 : ℝ) < (S : ℝ) ^ D' := pow_pos hS0 D'
  have h2k : ∀ k, kK ≤ k → 8 * K₀ + 8 * B₀ + 8 ≤ (2 : ℝ) ^ k := fun k hk =>
    hkK.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  -- the distinct-pair bound and its constant
  set K : ℝ := ((S ^ D : ℕ) : ℝ) * B₀ * (((d : ℝ) + 1) / d * bFail G d (2 * S ^ D) x) with hKdef
  have hpairs := af_pairs_le hd1 hdeg hBG hB₀ x (S ^ D)
  have hKle : K ≤ ((S : ℝ) ^ D * K₀) * ((S : ℝ) ^ D')⁻¹ := by
    have e : K = ((S : ℝ) ^ D * K₀) * bFail G d (2 * S ^ D) x := by
      rw [hKdef, hK₀def]; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  set PS : V → Finset (List V) := SCObs.N.o3sumS G (S ^ D) x with hPS
  have hoff : ∀ y, ∑ c ∈ PS y, ∑ c' ∈ (PS y).erase c, wd d c * wd d c' ≤ K := fun y => by
    refine le_trans ?_ hpairs
    rw [sum_dp, sum_dp]
    exact single_le_sum (f := fun y => ∑ c ∈ PS y, ∑ c' ∈ (PS y).erase c, wd d c * wd d c')
      (fun y _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) (mem_univ y)
  -- the tail beyond `N`
  have hF2 : 2 * B₀ * a ≤ (S : ℝ) ^ D := by
    have h1 := af_pow_split hS2 (by omega : A ≤ D)
    have h2 : 8 * K₀ + 8 * B₀ + 8 ≤ (2 : ℝ) ^ (D - A) := h2k _ (by omega)
    have h3 : 2 * B₀ ≤ (2 : ℝ) ^ (D - A) := by linarith
    calc 2 * B₀ * a ≤ (2 : ℝ) ^ (D - A) * a := mul_le_mul_of_nonneg_right h3 ha0.le
      _ = a * 2 ^ (D - A) := by ring
      _ ≤ (S : ℝ) ^ D := h1
  have htail : ∀ y, 2 * a * greenTail G d (S ^ D + 1) x y ≤ 1 := fun y => by
    have h1 := green_tail_le G d B₀ hBG (S ^ D + 1) x y
    have h0 := greenTail_nonneg G d (S ^ D + 1) x y
    have hN1 : (0 : ℝ) < ((S ^ D + 1 : ℕ) : ℝ) := by positivity
    have hcast : ((S ^ D + 1 : ℕ) : ℝ) = (S : ℝ) ^ D + 1 := by push_cast; ring
    rw [hcast] at h1 hN1
    have h2 : ((S : ℝ) ^ D + 1) * (2 * a * greenTail G d (S ^ D + 1) x y) ≤
        ((S : ℝ) ^ D + 1) * 1 := by nlinarith
    exact le_of_mul_le_mul_left h2 hN1
  refine ⟨fun y hy => ?_, fun y π₀ hπ₀ => ?_⟩
  · -- (armfar)
    set ε : ℝ := ((d : ℝ)⁻¹) ^ (armR C₁ S - 2) with hε
    set g := SCGreen.greenLe G d (S ^ D) x y with hg
    have hgS : g = ∑ c ∈ PS y, wd d c := SCObs.N.o3sum_greenLe d (S ^ D) x y
    have hg0 : 0 ≤ g := SCGreen.greenLe_nonneg G d _ x y
    have hdiag : ∑ c ∈ PS y, wd d c ^ 2 ≤ ε * g := by
      rw [hgS, mul_sum]
      refine sum_le_sum fun c hc => ?_
      obtain ⟨w, hw⟩ := SCObs.N.obs_O3_sup_walk G (SCObs.N.mem_o3sumS.1 hc).1
      have hlen := hy w
      have hwc : wd d c ≤ ε := by
        unfold wd
        exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hd1))
          (by omega)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hwc (wd_nonneg d c)
    have hsq : g ^ 2 ≤ ε * g + K := by
      rw [hgS, af_sq_split, ← hgS]
      have := hoff y
      linarith
    -- `4 S^A ε ≤ 1`
    have hR4 : A + 4 ≤ armR C₁ S := by
      unfold armR
      have : C₁ ≤ C₁ * (Nat.log 2 S + 1) := Nat.le_mul_of_pos_right C₁ (by omega)
      omega
    have hnat : 4 * S ^ A ≤ 2 ^ (armR C₁ S - 2) := by
      have h1 := af_pow_R C₁ S
      have h2 : S ^ A * 2 ^ (C₁ - A) ≤ S ^ C₁ := by
        have e : S ^ C₁ = S ^ A * S ^ (C₁ - A) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [e]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _)
      have h3 : 16 ≤ 2 ^ (C₁ - A) :=
        (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 2 ^ armR C₁ S = 2 ^ (armR C₁ S - 2) * 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega)]
      have h4 : S ^ A * 16 ≤ S ^ A * 2 ^ (C₁ - A) := Nat.mul_le_mul_left _ h3
      omega
    have hF3 : 4 * a * ε ≤ 1 := by
      have h1 : ε ≤ (1 / 2 : ℝ) ^ (armR C₁ S - 2) := pow_inv_le_half hd _
      have h2 : (4 : ℝ) * a ≤ (2 : ℝ) ^ (armR C₁ S - 2) := by
        rw [ha]; exact_mod_cast hnat
      calc 4 * a * ε ≤ 4 * a * (1 / 2 : ℝ) ^ (armR C₁ S - 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * a / (2 : ℝ) ^ (armR C₁ S - 2) := by rw [one_div_pow]; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    -- `8 S^{2A} K ≤ 1`
    have hF4 : 8 * a ^ 2 * K ≤ 1 := by
      have h1 := af_pow_split hS2 (by omega : 2 * A + D ≤ D')
      have h2 : 8 * K₀ ≤ (2 : ℝ) ^ (D' - (2 * A + D)) := by
        have := h2k (D' - (2 * A + D)) (by omega); linarith
      have h3 : 8 * a ^ 2 * ((S : ℝ) ^ D * K₀) ≤ (S : ℝ) ^ D' := by
        have e : a ^ 2 * (S : ℝ) ^ D = (S : ℝ) ^ (2 * A + D) := by
          rw [ha, ← pow_mul, ← pow_add, mul_comm A 2]
        calc 8 * a ^ 2 * ((S : ℝ) ^ D * K₀) = (S : ℝ) ^ (2 * A + D) * (8 * K₀) := by
              rw [← e]; ring
          _ ≤ (S : ℝ) ^ (2 * A + D) * (2 : ℝ) ^ (D' - (2 * A + D)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (S : ℝ) ^ D' := h1
      calc 8 * a ^ 2 * K ≤ 8 * a ^ 2 * (((S : ℝ) ^ D * K₀) * ((S : ℝ) ^ D')⁻¹) :=
            mul_le_mul_of_nonneg_left hKle (by positivity)
        _ = (8 * a ^ 2 * ((S : ℝ) ^ D * K₀)) / (S : ℝ) ^ D' := by ring
        _ ≤ 1 := by rw [div_le_one hSD0]; exact h3
    have hsplit := af_green_split G d (S ^ D) x y
    rw [hsplit]
    exact af_far_final ha0 hg0 hsq hF3 hF4 (htail y)
  · -- (armalt)
    set c₀ : List V := π₀.1.support with hc₀def
    have hR1 : armR C₁ S + 1 ≤ S ^ D := af_R_succ_le C₁ S D hS (by omega)
    have hc₀pl : c₀ ∈ pl G x y := by
      rw [mem_pl]
      refine ⟨?_, ?_, π₀.2.support_nodup, π₀.1.isChain_adj_support⟩
      · rw [List.head?_eq_some_head π₀.1.support_ne_nil, Walk.head_support]
      · rw [List.getLast?_eq_some_getLast π₀.1.support_ne_nil, Walk.getLast_support]
    have hc₀len : c₀.length - 1 = π₀.1.length := by rw [hc₀def, Walk.length_support]; rfl
    have hc₀ : c₀ ∈ PS y := SCObs.N.mem_o3sumS.2 ⟨hc₀pl, by omega⟩
    have hw : wd d c₀ = ((d : ℝ)⁻¹) ^ π₀.1.length := by unfold wd; rw [hc₀len]
    set r := ∑ c ∈ (PS y).erase c₀, wd d c with hr
    have hgS : SCGreen.greenLe G d (S ^ D) x y = wd d c₀ + r := by
      rw [SCObs.N.o3sum_greenLe d (S ^ D) x y, hr, add_sum_erase _ _ hc₀]
    have hw0 : 0 < wd d c₀ := by unfold wd; positivity
    have hwr : wd d c₀ * r ≤ K := by
      refine le_trans ?_ (hoff y)
      rw [hr, mul_sum]
      exact single_le_sum (f := fun c => ∑ c' ∈ (PS y).erase c, wd d c * wd d c')
        (fun c _ => sum_nonneg fun _ _ => mul_nonneg (wd_nonneg d _) (wd_nonneg d _)) hc₀
    -- `2 S^A K ≤ d^{-(R+1)} ≤ wd c₀`
    have hF5 : 2 * a * K ≤ wd d c₀ := by
      have hdnat := af_d_pow d C₁ S hS
      have hdR : (d : ℝ) ^ (armR C₁ S + 1) ≤ (S : ℝ) ^ (d * (2 * C₁ + 1)) := by
        exact_mod_cast hdnat
      have hdR0 : (0 : ℝ) < (d : ℝ) ^ (armR C₁ S + 1) := pow_pos hdpos _
      have h1 := af_pow_split hS2 (by omega : A + D + d * (2 * C₁ + 1) ≤ D')
      have h2 : 2 * K₀ ≤ (2 : ℝ) ^ (D' - (A + D + d * (2 * C₁ + 1))) := by
        have := h2k (D' - (A + D + d * (2 * C₁ + 1))) (by omega); linarith
      have h3 : 2 * a * ((S : ℝ) ^ D * K₀) * (d : ℝ) ^ (armR C₁ S + 1) ≤ (S : ℝ) ^ D' := by
        have e : a * (S : ℝ) ^ D * (S : ℝ) ^ (d * (2 * C₁ + 1)) =
            (S : ℝ) ^ (A + D + d * (2 * C₁ + 1)) := by rw [ha, ← pow_add, ← pow_add]
        calc 2 * a * ((S : ℝ) ^ D * K₀) * (d : ℝ) ^ (armR C₁ S + 1)
            ≤ 2 * a * ((S : ℝ) ^ D * K₀) * (S : ℝ) ^ (d * (2 * C₁ + 1)) :=
              mul_le_mul_of_nonneg_left hdR (by positivity)
          _ = (S : ℝ) ^ (A + D + d * (2 * C₁ + 1)) * (2 * K₀) := by rw [← e]; ring
          _ ≤ (S : ℝ) ^ (A + D + d * (2 * C₁ + 1)) *
                (2 : ℝ) ^ (D' - (A + D + d * (2 * C₁ + 1))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (S : ℝ) ^ D' := h1
      have h4 : 2 * a * K * (d : ℝ) ^ (armR C₁ S + 1) ≤ 1 := by
        calc 2 * a * K * (d : ℝ) ^ (armR C₁ S + 1)
            ≤ 2 * a * (((S : ℝ) ^ D * K₀) * ((S : ℝ) ^ D')⁻¹) * (d : ℝ) ^ (armR C₁ S + 1) := by
              have := mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ 2 * a)
              exact mul_le_mul_of_nonneg_right this hdR0.le
          _ = (2 * a * ((S : ℝ) ^ D * K₀) * (d : ℝ) ^ (armR C₁ S + 1)) / (S : ℝ) ^ D' := by ring
          _ ≤ 1 := by rw [div_le_one hSD0]; exact h3
      have h5 : 2 * a * K ≤ ((d : ℝ)⁻¹) ^ (armR C₁ S + 1) := by
        rw [inv_pow, ← one_div, le_div_iff₀ hdR0]; exact h4
      rw [hw]
      exact h5.trans (pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast hd1)) hπ₀)
    have hsplit := af_green_split G d (S ^ D) x y
    rw [hsplit, hgS, ← hw]
    have e : wd d c₀ + r + greenTail G d (S ^ D + 1) x y - wd d c₀ =
        r + greenTail G d (S ^ D + 1) x y := by ring
    rw [e]
    exact af_alt_final ha0 hw0 hwr hF5 (htail y)

/-- `arm_far` under its plan name (report §12.1 convention). -/
theorem arm_far {d : ℕ} (hd : 2 ≤ d) : ArmFarStmt d := arm_far_proof hd

end NP
end SCClkSib
end CritFPTAS
