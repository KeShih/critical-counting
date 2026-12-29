import CritFPTAS.SCObsDefsPlan
import CritFPTAS.SCObsBasic
import CritFPTAS.Walks
import CritFPTAS.SCGreenSplice
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-OBS (obligation `scobs`): node `o2_rem` (node file)

Round-1 parallel proving plan (report `formalization/reports/SCOBS-design.md` §11, §12.o2_rem).
Frozen statement: `SCObsNodes.lean:179` (`CritFPTAS.SCObs.o2_rem`), may assume: none (the two
(O3) bounds at `v` are binders of the statement).

Source (observations.md §1, "For the remaining paths …", with repair P-J2). Proof as formalized
here (a mild reorganization of the source; every step is the source's):

* **Blocks.** A remaining path `p` (a simple path `v → z ∈ D` other than the selected shortest
  path, with `D`-visit count in `[k,2k)`) lies in exactly one vertex-count block
  `2^i ≤ |p| < 2^{i+1}` (`o2_rem_blk`); `M^rem_k = Σ_i Σ_{blk i} d^{-len}` (`o2_rem_MkRem_eq`).
* **Cuts.** In block `i ≥ 3` the cut indices are `c ∈ [2^{i-2}, 2^{i-1}]`, with equal weights
  ("Average over every cut at an integer index in `[ℓ/4,ℓ/2]`"); in the finitely many smaller
  blocks the single cut `c = 0` (whose prefix `[v]` is always selected, so "`U` the entire
  remaining block"). `U_i` (prefix to the cut vertex is its selected shortest path) and `V_i`
  (any other prefix) split the block: `U_i + V_i = Σ_{blk i}` (`o2_rem_UV`).
* **`V`.** Splitting at the cut, `|Cs_i| V_i(z) ≤ Σ_w (Σ_{c} R_c(w)) G(w,z) ≤ Σ_w R_{≤m_i}(w) G(w,z)`,
  and Cauchy–Schwarz with (O3) and the bubble estimate (C1) gives `V_i(z) ≤ K₁ √e · 2^{-i/2}`
  ("`V(z) ≤ (C/ℓ)Σ_w R_{≤ℓ}(w)G(w,z) ≤ C√(e(v)/ℓ)`"). "The sum of `V(z)` is at most `Ck`, by
  stopping the walk at each of the designated visit indices": the Kraft identity of the display
  law (`o2_rem_visits`).
* **`U`.** "the single prefix per cut vertex and the bound `Cℓ` on the weight of all tails of length
  at most `2ℓ` into `z` by reversal" (`o2_rem_split_sel`, `o2_rem_level`):
  `max_z U_i ≤ C 2^i d^{-2^{i-2}}` (repair P-J2); `Σ_z U_i² ≤ C 2^i e` and `U_i ≤ √(C 2^i e)` by
  (O3).
* **Norms.** `N_k(V)^{1+b} ≤ C (e/k)^{b/2}`-type bound and `N_k(U_i)` super-geometrically small;
  Minkowski for `N_k` over the blocks, then the dyadic sums.

Only the second (O3) binder (`Σ_z R_{≤m}(z)² ≤ C₃ m e(v)`) is used; the first is not needed.

Main theorem `CritFPTAS.SCObs.N.o2_rem` (§11.2 convention); `N.o2_rem_proof` is the same theorem
under the name requested by the prover task. Both have the frozen type verbatim.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCObs.N

open Finset SimpleGraph Walks SCGreen

/-! ## Combinatorics of simple paths -/

section comb

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **Kraft count for the display law**: if every live display has at most `N` live suffixes
satisfying `F`, then the live prefixes satisfying `F` have total probability at most `N`. -/
theorem o2_rem_kraft {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (a : V)
    (F : List V → Prop) [DecidablePred F] (N : ℕ)
    (hF : ∀ l ∈ liveSet H a, ((liveSet H a).filter (fun τ => τ <:+ l ∧ F τ)).card ≤ N) :
    ∑ τ ∈ (liveSet H a).filter F, liveWt d τ ≤ N := by
  have h := sum_prefix_eq_disp (G := H) (d := d) a (fun τ => if F τ then (1 : ℝ) else 0)
  rw [sum_filter]
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  calc ∑ l ∈ liveSet H a, disp H d l *
        ∑ τ ∈ liveSet H a, (if τ <:+ l then (if F τ then (1 : ℝ) else 0) else 0)
      ≤ ∑ l ∈ liveSet H a, disp H d l * (N : ℝ) := by
        refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (disp_nonneg a hd hdeg hl)
        have : ∑ τ ∈ liveSet H a, (if τ <:+ l then (if F τ then (1 : ℝ) else 0) else 0) =
            (((liveSet H a).filter (fun τ => τ <:+ l ∧ F τ)).card : ℝ) := by
          rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
          refine sum_congr rfl fun τ _ => ?_
          by_cases h1 : τ <:+ l <;> by_cases h2 : F τ <;> simp [h1, h2]
        rw [this]; exact_mod_cast hF l hl
    _ = N := by rw [← sum_mul, sum_disp, one_mul]

/-- `d^{-(|l|-1)} ≤ ((d+1)/d) π(l)`. -/
theorem o2_rem_wd_le {d : ℕ} (hd : 1 ≤ d) (l : List V) :
    wd d l ≤ ((d : ℝ) + 1) / d * liveWt d l := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold wd liveWt
  split_ifs with h
  · rw [show l.length - 1 = 0 by omega, pow_zero, mul_one, le_div_iff₀ hd0]; linarith
  · rw [show l.length - 1 = (l.length - 2) + 1 by omega, pow_succ]
    apply le_of_eq
    field_simp

/-- Live prefixes are nonempty. -/
theorem o2_rem_live_ne {a : V} {τ : List V} (h : τ ∈ liveSet H a) : τ ≠ [] := by
  rw [mem_liveSet] at h
  rintro rfl; simp [IsLive] at h

/-- **Level sums** ("the bound `Cℓ` on the weight of all tails of length at most `2ℓ`"):
the live prefixes from `a` with at most `M` vertices have weight `≤ ((d+1)/d) M`. -/
theorem o2_rem_level {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (a : V) (M : ℕ) :
    ∑ τ ∈ (liveSet H a).filter (fun τ => τ.length ≤ M), wd d τ ≤ ((d : ℝ) + 1) / d * M := by
  have hK := o2_rem_kraft H (d := d) hd hdeg a (fun τ => τ.length ≤ M) M ?_
  · calc _ ≤ ∑ τ ∈ (liveSet H a).filter (fun τ => τ.length ≤ M), ((d : ℝ) + 1) / d * liveWt d τ :=
          sum_le_sum fun τ _ => o2_rem_wd_le hd τ
      _ = ((d : ℝ) + 1) / d * ∑ τ ∈ (liveSet H a).filter (fun τ => τ.length ≤ M), liveWt d τ := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  · intro l _
    calc _ ≤ (Icc 1 M).card := by
          refine card_le_card_of_injOn List.length ?_ ?_
          · intro τ hτ
            rw [mem_coe, mem_filter] at hτ
            have := List.length_pos_iff.2 (o2_rem_live_ne H hτ.1)
            rw [mem_coe, mem_Icc]; exact ⟨this, hτ.2.2⟩
          · intro τ hτ τ' hτ' h
            rw [mem_coe, mem_filter] at hτ hτ'
            exact (List.suffix_of_suffix_length_le hτ.2.1 hτ'.2.1 (le_of_eq h)).eq_of_length h
      _ = M := by simp

omit [Fintype V] in
theorem o2_rem_dVis_reverse (D : Finset V) (l : List V) : dVis D l.reverse = dVis D l := by
  unfold dVis; rw [List.filter_reverse, List.length_reverse]

omit [Fintype V] in
theorem o2_rem_dVis_append (D : Finset V) (e l : List V) :
    dVis D (e ++ l) = dVis D e + dVis D l := by
  unfold dVis; rw [List.filter_append, List.length_append]

omit [Fintype V] in
theorem o2_rem_dVis_le (D : Finset V) (l : List V) : dVis D l ≤ l.length := by
  unfold dVis; exact List.length_filter_le _ _

omit [Fintype V] in
theorem o2_rem_dVis_pos (D : Finset V) {e : List V} (he : e ≠ []) (v : V) (hD : e.headD v ∈ D) :
    1 ≤ dVis D e := by
  cases e with
  | nil => exact absurd rfl he
  | cons x e => simp only [List.headD_cons] at hD; simp [dVis, hD]

/-- **Stopping at the designated visit indices** ("The sum of `V(z)` is at most `Ck`"): the simple
paths from `v` ending in `D` with `D`-visit count in `[k,2k)` have total weight `≤ ((d+1)/d) k`. -/
theorem o2_rem_visits {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (D : Finset V)
    (v : V) (k : ℕ) :
    ∑ z ∈ D, ∑ p ∈ (pl H v z).filter (fun p => k ≤ dVis D p ∧ dVis D p < 2 * k), wd d p ≤
      ((d : ℝ) + 1) / d * k := by
  set P : List V → Prop := fun τ => τ.headD v ∈ D ∧ k ≤ dVis D τ ∧ dVis D τ < 2 * k with hP
  have hrev : ∀ z ∈ D, ∑ p ∈ (pl H v z).filter (fun p => k ≤ dVis D p ∧ dVis D p < 2 * k),
      wd d p = ∑ τ ∈ ((liveSet H v).filter P).filter (fun τ => τ.headD v = z), wd d τ := by
    intro z hz
    refine sum_nbij' List.reverse List.reverse ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_filter] at hp
      have h1 := pl_reverse hp.1
      have hne : p.reverse ≠ [] := ne_nil_of_head (mem_pl.1 h1).1
      have hh : p.reverse.headD v = z := (headD_eq_iff hne).2 (mem_pl.1 h1).1
      unfold pl at h1
      rw [mem_filter] at h1
      rw [mem_filter, mem_filter]
      refine ⟨⟨h1.1, ?_⟩, hh⟩
      show p.reverse.headD v ∈ D ∧ k ≤ dVis D p.reverse ∧ dVis D p.reverse < 2 * k
      rw [o2_rem_dVis_reverse, hh]
      exact ⟨hz, hp.2⟩
    · intro τ hτ
      rw [mem_filter, mem_filter] at hτ
      obtain ⟨⟨hl, -, hk⟩, hh⟩ := hτ
      have hne := o2_rem_live_ne H hl
      have hτz : τ ∈ pl H z v := by
        unfold pl; rw [mem_filter]; exact ⟨hl, (headD_eq_iff hne).1 hh⟩
      rw [mem_filter, o2_rem_dVis_reverse]
      exact ⟨by simpa using pl_reverse hτz, hk⟩
    · intro p _; simp
    · intro τ _; simp
    · intro p _; simp [wd]
  rw [sum_congr rfl hrev, sum_fiberwise_of_maps_to (fun τ hτ => (mem_filter.1 hτ).2.1)]
  have hK := o2_rem_kraft H (d := d) hd hdeg v P k ?_
  · calc _ ≤ ∑ τ ∈ (liveSet H v).filter P, ((d : ℝ) + 1) / d * liveWt d τ :=
          sum_le_sum fun τ _ => o2_rem_wd_le hd τ
      _ = ((d : ℝ) + 1) / d * ∑ τ ∈ (liveSet H v).filter P, liveWt d τ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)
  · intro l _
    calc _ ≤ (Ico k (2 * k)).card := by
          refine card_le_card_of_injOn (dVis D) ?_ ?_
          · intro τ hτ
            rw [mem_coe, mem_filter] at hτ
            rw [mem_coe, mem_Ico]; exact ⟨hτ.2.2.2.1, hτ.2.2.2.2⟩
          · -- two distinct suffixes of `l` with heads in `D` have distinct visit counts
            have key : ∀ τ τ' : List V, τ ∈ liveSet H v → τ' ∈ liveSet H v →
                τ <:+ l → τ' <:+ l → P τ' → τ.length ≤ τ'.length →
                dVis D τ = dVis D τ' → τ = τ' := by
              intro τ τ' _ hτ' hs hs' hP' hle hdv
              obtain ⟨e, he⟩ := List.suffix_of_suffix_length_le hs hs' hle
              by_cases hne : e = []
              · rw [← he, hne, List.nil_append]
              · exfalso
                have hhead : e.headD v ∈ D := by
                  have := hP'.1
                  rw [← he] at this
                  cases e with
                  | nil => exact absurd rfl hne
                  | cons x e => simpa using this
                have h1 := o2_rem_dVis_pos D hne v hhead
                have h2 := o2_rem_dVis_append D e τ
                rw [he] at h2
                omega
            intro τ hτ τ' hτ' h
            rw [mem_coe, mem_filter] at hτ hτ'
            rcases le_total τ.length τ'.length with hle | hle
            · exact key τ τ' hτ.1 hτ'.1 hτ.2.1 hτ'.2.1 hτ'.2.2 hle h
            · exact (key τ' τ hτ'.1 hτ.1 hτ'.2.1 hτ.2.1 hτ.2.2 hle h.symm).symm
      _ = k := by simp; omega

/-! ### The selected route -/

theorem o2_rem_support_mem {v z : V} (p : H.Walk v z) (hp : p.IsPath) : p.support ∈ pl H v z := by
  rw [mem_pl]
  refine ⟨?_, ?_, hp.support_nodup, p.isChain_adj_support⟩
  · rw [List.head?_eq_some_head p.support_ne_nil, Walk.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]

theorem o2_rem_sel_spec {v z : V} (hr : H.Reachable v z) :
    selPath H v z ∈ pl H v z ∧ (selPath H v z).length = H.dist v z + 1 := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  have h : ∃ l ∈ pl H v z, l.length = H.dist v z + 1 :=
    ⟨p.support, o2_rem_support_mem H p hp, by rw [Walk.length_support, hlen]⟩
  unfold selPath
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem o2_rem_reach_of_mem {v z : V} {l : List V} (hl : l ∈ pl H v z) : H.Reachable v z := by
  rw [mem_pl] at hl
  obtain ⟨h1, h2, _, hch⟩ := hl
  have hne : l ≠ [] := ne_nil_of_head h1
  have e1 : l.head hne = v := by rw [List.head?_eq_some_head hne] at h1; simpa using h1
  have e2 : l.getLast hne = z := by rw [List.getLast?_eq_some_getLast hne] at h2; simpa using h2
  exact ⟨(Walk.ofSupport l hne hch).copy e1 e2⟩

theorem o2_rem_len_pos {v z : V} {l : List V} (hl : l ∈ pl H v z) : 1 ≤ l.length :=
  List.length_pos_iff.2 (ne_nil_of_head (mem_pl.1 hl).1)

/-- `R_{≤m}(z)` is the weight of the simple paths `v → z` of length `≤ m` other than the selected
route. -/
theorem o2_rem_remLe_eq (d m : ℕ) (v z : V) :
    remLe H d m v z =
      ∑ p ∈ (pl H v z).filter (fun p => p.length ≤ m + 1 ∧ p ≠ selPath H v z), wd d p := by
  unfold remLe
  rw [greenLe_eq_gw]; unfold gw
  by_cases hr : H.Reachable v z ∧ H.dist v z ≤ m
  · rw [if_pos hr]
    obtain ⟨hs, hsl⟩ := o2_rem_sel_spec H hr.1
    have hmem : selPath H v z ∈ (pl H v z).filter (fun l => l.length - 1 ≤ m) :=
      mem_filter.2 ⟨hs, by omega⟩
    rw [← add_sum_erase _ _ hmem]
    have hw : wd d (selPath H v z) = ((d : ℝ)⁻¹) ^ H.dist v z := by
      unfold wd; rw [hsl, Nat.add_sub_cancel]
    rw [hw, add_sub_cancel_left]
    refine sum_congr ?_ fun _ _ => rfl
    ext p; simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hne, hp, hl⟩; exact ⟨hp, by have := o2_rem_len_pos H hp; omega, hne⟩
    · rintro ⟨hp, hl, hne⟩; exact ⟨hne, hp, by omega⟩
  · rw [if_neg hr, sub_zero]
    refine sum_congr ?_ fun _ _ => rfl
    ext p; simp only [mem_filter]
    constructor
    · rintro ⟨hp, hl⟩
      refine ⟨hp, by have := o2_rem_len_pos H hp; omega, ?_⟩
      intro he
      rw [he] at hp hl
      have hreach := o2_rem_reach_of_mem H hp
      have := (o2_rem_sel_spec H hreach).2
      exact hr ⟨hreach, by omega⟩
    · rintro ⟨hp, hl, -⟩; exact ⟨hp, by omega⟩

/-! ### Cutting a path -/

theorem o2_rem_take_mem {v z : V} {p : List V} (hp : p ∈ pl H v z) {c : ℕ} (hc : c < p.length) :
    p.take (c + 1) ∈ pl H v (p.getD c v) := by
  rw [mem_pl] at hp ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨?_, ?_, h3.sublist (List.take_sublist _ _), h4.take _⟩
  · rw [List.head?_take, if_neg (by omega)]; exact h1
  · rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hc,
      Option.some_or, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]

theorem o2_rem_drop_mem {v z : V} {p : List V} (hp : p ∈ pl H v z) {c : ℕ} (hc : c < p.length) :
    p.drop c ∈ pl H (p.getD c v) z := by
  rw [mem_pl] at hp ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨?_, ?_, h3.sublist (List.drop_sublist _ _), h4.drop _⟩
  · rw [List.head?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  · rw [List.getLast?_drop, if_neg (by omega)]; exact h2

omit [Fintype V] [DecidableEq V] in
theorem o2_rem_wd_split (d : ℕ) {p : List V} {c : ℕ} (hc : c < p.length) :
    wd d p = ((d : ℝ)⁻¹) ^ c * wd d (p.drop c) := by
  unfold wd; rw [List.length_drop, ← pow_add]; congr 1; omega

omit [Fintype V] [DecidableEq V] in
theorem o2_rem_wd_take (d : ℕ) {p : List V} {c : ℕ} (hc : c < p.length) :
    wd d (p.take (c + 1)) = ((d : ℝ)⁻¹) ^ c := by
  unfold wd; rw [List.length_take]; congr 1; omega

omit [Fintype V] [DecidableEq V] in
theorem o2_rem_eq_of_take_drop {p p' : List V} {c : ℕ} (h1 : p.take (c + 1) = p'.take (c + 1))
    (h2 : p.drop c = p'.drop c) : p = p' := by
  rw [← List.take_append_drop c p, ← List.take_append_drop c p', h2]
  congr 1
  have := congrArg (List.take c) h1
  rwa [List.take_take, List.take_take, min_eq_left (Nat.le_succ c)] at this

/-- **Splitting at a cut** (non-selected prefixes): the paths `v → z` cut at index `c` with a prefix
property `Q` have weight at most `Σ_w (prefix weight at w) · G(w,z)`. -/
theorem o2_rem_split_le (d : ℕ) (v z : V) (c : ℕ) (S : Finset (List V))
    (hS : ∀ p ∈ S, p ∈ pl H v z ∧ c < p.length) (Q : V → List V → Prop)
    [∀ w, DecidablePred (Q w)] :
    ∑ p ∈ S.filter (fun p => Q (p.getD c v) (p.take (c + 1))), wd d p ≤
      ∑ w, (∑ q ∈ (pl H v w).filter (fun q => q.length = c + 1 ∧ Q w q), wd d q) *
        greenFn H d w z := by
  rw [← sum_fiberwise (S.filter _) (fun p => p.getD c v)]
  refine sum_le_sum fun w _ => ?_
  rw [greenFn_eq_pl, sum_mul_sum, ← sum_product']
  set T := (S.filter (fun p => Q (p.getD c v) (p.take (c + 1)))).filter (fun p => p.getD c v = w)
  have hinj : Set.InjOn (fun p : List V => (p.take (c + 1), p.drop c)) T := by
    intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact o2_rem_eq_of_take_drop h.1 h.2
  calc ∑ p ∈ T, wd d p = ∑ p ∈ T, wd d (p.take (c + 1)) * wd d (p.drop c) := by
        refine sum_congr rfl fun p hp => ?_
        have hc := (hS p (mem_filter.1 (mem_filter.1 hp).1).1).2
        rw [o2_rem_wd_split d hc, o2_rem_wd_take d hc]
    _ = ∑ x ∈ T.image (fun p => (p.take (c + 1), p.drop c)), wd d x.1 * wd d x.2 := by
        rw [sum_image hinj]
    _ ≤ ∑ x ∈ ((pl H v w).filter (fun q => q.length = c + 1 ∧ Q w q)) ×ˢ pl H w z,
          wd d x.1 * wd d x.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          mul_nonneg (wd_nonneg d _) (wd_nonneg d _)
        intro x hx
        rw [mem_image] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        rw [mem_filter] at hp
        obtain ⟨hp1, hpw⟩ := hp
        rw [mem_filter] at hp1
        obtain ⟨hpS, hQ⟩ := hp1
        obtain ⟨hpl, hc⟩ := hS p hpS
        subst hpw
        rw [mem_product, mem_filter]
        exact ⟨⟨o2_rem_take_mem H hpl hc, by rw [List.length_take]; omega, hQ⟩,
          o2_rem_drop_mem H hpl hc⟩

/-- **Splitting at a cut** (selected prefixes): "the single prefix per cut vertex and the bound on
the weight of all tails … into `z` by reversal". -/
theorem o2_rem_split_sel (d : ℕ) (v z : V) (c M : ℕ) (S : Finset (List V))
    (hS : ∀ p ∈ S, p ∈ pl H v z ∧ c < p.length ∧ p.length ≤ M) :
    ∑ p ∈ S.filter (fun p => p.take (c + 1) = selPath H v (p.getD c v)), wd d p ≤
      ((d : ℝ)⁻¹) ^ c * ∑ τ ∈ (liveSet H z).filter (fun τ => τ.length ≤ M), wd d τ := by
  set T := S.filter (fun p => p.take (c + 1) = selPath H v (p.getD c v))
  have hinj : Set.InjOn (fun p : List V => p.drop c) T := by
    intro p hp p' hp' h
    simp only at h
    have hp := (mem_filter.1 hp); have hp' := (mem_filter.1 hp')
    have hg : p.getD c v = p'.getD c v := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← List.head?_drop,
        ← List.head?_drop, h]
    refine o2_rem_eq_of_take_drop ?_ h
    rw [hp.2, hp'.2, hg]
  calc ∑ p ∈ T, wd d p = ∑ p ∈ T, ((d : ℝ)⁻¹) ^ c * wd d (p.drop c) :=
        sum_congr rfl fun p hp => o2_rem_wd_split d (hS p (mem_filter.1 hp).1).2.1
    _ = ((d : ℝ)⁻¹) ^ c * ∑ τ ∈ T.image (fun p => p.drop c), wd d τ := by
        rw [sum_image hinj, mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_
          fun τ _ _ => wd_nonneg d τ) (by positivity)
        intro τ hτ
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hτ
        obtain ⟨hpl, hc, hM⟩ := hS p (mem_filter.1 hp).1
        have := o2_rem_drop_mem H hpl hc
        unfold pl at this
        rw [mem_filter]
        exact ⟨(mem_filter.1 this).1, by rw [List.length_drop]; omega⟩

end comb

/-! ## Blocks and cuts -/

/-- The cut indices of block `i`: `[2^{i-2}, 2^{i-1}]` for `i ≥ 3` ("every cut at an integer index
in `[ℓ/4,ℓ/2]`"), and the single cut `0` for the finitely many smaller blocks. -/
def o2_rem_Cs (i : ℕ) : Finset ℕ := if i < 3 then {0} else Icc (2 ^ (i - 2)) (2 ^ (i - 1))

/-- The prefix-length cap `m_i ≥ max Cs_i` at which (O3) is used. -/
def o2_rem_m (i : ℕ) : ℕ := if i < 3 then 1 else 2 ^ (i - 1)

theorem o2_rem_Cs_card_pos (i : ℕ) : 0 < (o2_rem_Cs i).card := by
  unfold o2_rem_Cs; split_ifs
  · simp
  · rw [Nat.card_Icc]
    have : 2 ^ (i - 2) ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

theorem o2_rem_Cs_lt (i : ℕ) : ∀ c ∈ o2_rem_Cs i, c + 1 ≤ 2 ^ i := by
  unfold o2_rem_Cs; split_ifs with h
  · intro c hc; rw [mem_singleton] at hc; subst hc; exact Nat.one_le_two_pow
  · intro c hc; rw [mem_Icc] at hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [show 3 + n - 1 = n + 2 by omega] at hc
    have e : 2 ^ (3 + n) = 2 * 2 ^ (n + 2) := by
      rw [show 3 + n = (n + 2) + 1 by omega, pow_succ]; ring
    have h1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    omega

theorem o2_rem_Cs_le_m (i : ℕ) : ∀ c ∈ o2_rem_Cs i, c ≤ o2_rem_m i := by
  unfold o2_rem_Cs o2_rem_m; split_ifs
  · intro c hc; rw [mem_singleton] at hc; omega
  · intro c hc; exact (mem_Icc.1 hc).2

theorem o2_rem_m_pos (i : ℕ) : 1 ≤ o2_rem_m i := by
  unfold o2_rem_m; split_ifs
  · exact le_rfl
  · exact Nat.one_le_two_pow

theorem o2_rem_m_card (i : ℕ) : o2_rem_m i * 2 ^ i ≤ 8 * (o2_rem_Cs i).card ^ 2 := by
  unfold o2_rem_m o2_rem_Cs; split_ifs with h
  · rw [card_singleton]; interval_cases i <;> norm_num
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [Nat.card_Icc, show 3 + n - 1 = n + 2 by omega, show 3 + n - 2 = n + 1 by omega]
    have e1 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    have e2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have e3 : 2 ^ (3 + n) = 8 * 2 ^ n := by rw [pow_add]; ring
    rw [e1, e2, e3, show 4 * 2 ^ n + 1 - 2 * 2 ^ n = 2 * 2 ^ n + 1 by omega]
    nlinarith [Nat.one_le_two_pow (n := n)]

theorem o2_rem_Cs_ge (i : ℕ) : ∀ c ∈ o2_rem_Cs i, 2 ^ (i - 2) ≤ c + 2 := by
  unfold o2_rem_Cs; split_ifs with h
  · intro c _; rw [show i - 2 = 0 by omega]; norm_num
  · intro c hc; have := (mem_Icc.1 hc).1; omega

section blocks

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (d : ℕ) (D : Finset V) (v : V) (k : ℕ)

/-- The remaining paths `v → z` at visit scale `k` with vertex count in `[2^i, 2^{i+1})`. -/
def o2_rem_blk (i : ℕ) (z : V) : Finset (List V) :=
  (pl H v z).filter (fun p => p ≠ selPath H v z ∧ k ≤ dVis D p ∧ dVis D p < 2 * k ∧
    2 ^ i ≤ p.length ∧ p.length < 2 ^ (i + 1))

/-- `U_i(z)`: the average over the cuts of block `i` of the paths whose prefix to the cut vertex
is its selected shortest path. -/
def o2_rem_U (i : ℕ) (z : V) : ℝ :=
  ((o2_rem_Cs i).card : ℝ)⁻¹ * ∑ c ∈ o2_rem_Cs i,
    ∑ p ∈ (o2_rem_blk H D v k i z).filter
      (fun p => p.take (c + 1) = selPath H v (p.getD c v)), wd d p

/-- `V_i(z)`: the same with any other prefix. -/
def o2_rem_V (i : ℕ) (z : V) : ℝ :=
  ((o2_rem_Cs i).card : ℝ)⁻¹ * ∑ c ∈ o2_rem_Cs i,
    ∑ p ∈ (o2_rem_blk H D v k i z).filter
      (fun p => ¬ p.take (c + 1) = selPath H v (p.getD c v)), wd d p

theorem o2_rem_U_nonneg (i : ℕ) (z : V) : 0 ≤ o2_rem_U H d D v k i z :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => wd_nonneg d _)

theorem o2_rem_V_nonneg (i : ℕ) (z : V) : 0 ≤ o2_rem_V H d D v k i z :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => wd_nonneg d _)

theorem o2_rem_UV (i : ℕ) (z : V) :
    o2_rem_U H d D v k i z + o2_rem_V H d D v k i z = ∑ p ∈ o2_rem_blk H D v k i z, wd d p := by
  unfold o2_rem_U o2_rem_V
  rw [← mul_add, ← sum_add_distrib]
  simp_rw [sum_filter_add_sum_filter_not]
  rw [sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (o2_rem_Cs_card_pos i).ne'), one_mul]

theorem o2_rem_MkRem_eq (z : V) (hz : z ∈ D) :
    MkRem H d D v k z =
      ∑ i ∈ range (Fintype.card V + 1), ∑ p ∈ o2_rem_blk H D v k i z, wd d p := by
  unfold MkRem; rw [if_pos hz]
  have hmaps : ∀ p ∈ (pl H v z).filter
      (fun l => l ≠ selPath H v z ∧ k ≤ dVis D l ∧ dVis D l < 2 * k),
      Nat.log 2 p.length ∈ range (Fintype.card V + 1) := by
    intro p hp
    have hpl := (mem_filter.1 hp).1
    have h1 := o2_rem_len_pos H hpl
    have h2 : p.length ≤ Fintype.card V := (mem_pl.1 hpl).2.2.1.length_le_card
    have := Nat.log_lt_self 2 (by omega : p.length ≠ 0)
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun i _ => sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [o2_rem_blk, mem_filter]
  constructor
  · rintro ⟨⟨hp, h1, h2, h3⟩, hlog⟩
    have hpos := o2_rem_len_pos H hp
    exact ⟨hp, h1, h2, h3, (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).1 hlog⟩
  · rintro ⟨hp, h1, h2, h3, h4, h5⟩
    have hpos := o2_rem_len_pos H hp
    exact ⟨⟨hp, h1, h2, h3⟩, (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).2 ⟨h4, h5⟩⟩

/-- `M^rem_k(z)` is at most the weight of all paths `v → z` at visit scale `k`. -/
theorem o2_rem_MkRem_le (z : V) (hz : z ∈ D) :
    MkRem H d D v k z ≤
      ∑ p ∈ (pl H v z).filter (fun p => k ≤ dVis D p ∧ dVis D p < 2 * k), wd d p := by
  unfold MkRem; rw [if_pos hz]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
  intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩

/-- Blocks below the visit scale are empty: a path with `≥ k` visits has `≥ k` vertices. -/
theorem o2_rem_blk_empty {i : ℕ} (hi : 2 ^ (i + 1) ≤ k) (z : V) :
    o2_rem_blk H D v k i z = ∅ := by
  unfold o2_rem_blk
  rw [filter_eq_empty_iff]
  rintro p - ⟨-, h1, -, -, h2⟩
  have := o2_rem_dVis_le D p
  omega

theorem o2_rem_U_zero {i : ℕ} (hi : 2 ^ (i + 1) ≤ k) (z : V) : o2_rem_U H d D v k i z = 0 := by
  unfold o2_rem_U; rw [o2_rem_blk_empty H D v k hi]; simp

theorem o2_rem_V_zero {i : ℕ} (hi : 2 ^ (i + 1) ≤ k) (z : V) : o2_rem_V H d D v k i z = 0 := by
  unfold o2_rem_V; rw [o2_rem_blk_empty H D v k hi]; simp

/-- **`max_z U ≤ C ℓ d^{-ℓ/4}`** (repair P-J2), block form. -/
theorem o2_rem_U_le_sup (hd : 1 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) (i : ℕ) (z : V) :
    o2_rem_U H d D v k i z ≤ ((d : ℝ) + 1) * d * 2 ^ (i + 1) * ((d : ℝ)⁻¹) ^ (2 ^ (i - 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set X := ((d : ℝ) + 1) * d * 2 ^ (i + 1) * ((d : ℝ)⁻¹) ^ (2 ^ (i - 2)) with hX
  have hc : ∀ c ∈ o2_rem_Cs i, ∑ p ∈ (o2_rem_blk H D v k i z).filter
      (fun p => p.take (c + 1) = selPath H v (p.getD c v)), wd d p ≤ X := by
    intro c hcC
    have hS : ∀ p ∈ o2_rem_blk H D v k i z,
        p ∈ pl H v z ∧ c < p.length ∧ p.length ≤ 2 ^ (i + 1) := by
      intro p hp
      simp only [o2_rem_blk, mem_filter] at hp
      have := o2_rem_Cs_lt i c hcC
      exact ⟨hp.1, by omega, by omega⟩
    refine (o2_rem_split_sel H d v z c (2 ^ (i + 1)) _ hS).trans ?_
    have hlev := o2_rem_level H hd hdeg z (2 ^ (i + 1))
    have hpow : ((d : ℝ)⁻¹) ^ c ≤ (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 ^ (i - 2)) := by
      have h1 : ((d : ℝ)⁻¹) ^ (c + 2) ≤ ((d : ℝ)⁻¹) ^ (2 ^ (i - 2)) :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hd))
          (o2_rem_Cs_ge i c hcC)
      have h2 : ((d : ℝ)⁻¹) ^ c = (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (c + 2) := by
        rw [pow_add]; field_simp
      rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ((d : ℝ)⁻¹) ^ c * ∑ τ ∈ (liveSet H z).filter (fun τ => τ.length ≤ 2 ^ (i + 1)), wd d τ
        ≤ ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (2 ^ (i - 2))) *
            (((d : ℝ) + 1) / d * ((2 ^ (i + 1) : ℕ) : ℝ)) :=
          mul_le_mul hpow hlev (sum_nonneg fun _ _ => wd_nonneg d _) (by positivity)
      _ = X := by rw [hX]; push_cast; field_simp
  unfold o2_rem_U
  have hcard : (0 : ℝ) < (o2_rem_Cs i).card := by exact_mod_cast o2_rem_Cs_card_pos i
  calc ((o2_rem_Cs i).card : ℝ)⁻¹ * ∑ c ∈ o2_rem_Cs i, ∑ p ∈ (o2_rem_blk H D v k i z).filter
        (fun p => p.take (c + 1) = selPath H v (p.getD c v)), wd d p
      ≤ ((o2_rem_Cs i).card : ℝ)⁻¹ * ∑ c ∈ o2_rem_Cs i, X :=
        mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity)
    _ = X := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- `U_i(z) ≤ R_{≤ 2^{i+1}}(z)`: every whole path in the block is a remaining path. -/
theorem o2_rem_U_le_remLe (i : ℕ) (z : V) :
    o2_rem_U H d D v k i z ≤ remLe H d (2 ^ (i + 1)) v z := by
  have h := o2_rem_UV H d D v k i z
  have hV := o2_rem_V_nonneg H d D v k i z
  rw [o2_rem_remLe_eq]
  calc o2_rem_U H d D v k i z ≤ ∑ p ∈ o2_rem_blk H D v k i z, wd d p := by linarith
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
      intro p hp
      simp only [o2_rem_blk, mem_filter] at hp ⊢
      exact ⟨hp.1, by omega, hp.2.1⟩

/-- **`V(z) ≤ (C/ℓ) Σ_w R_{≤ℓ}(w) G(w,z) ≤ C √(e(v)/ℓ)`**, block form (squared):
`V_i(z)² ≤ 8 C₃ B e(v) 2^{-i}`, from (O3) and the bubble estimate (C1). -/
theorem o2_rem_V_sq_le {C₃ B : ℝ} (hC₃ : 0 ≤ C₃) (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B)
    (hO3 : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) (i : ℕ) (z : V) :
    o2_rem_V H d D v k i z ^ 2 ≤ 8 * C₃ * B * eRep H d v * (1 / 2 : ℝ) ^ i := by
  set E := eRep H d v with hEdef
  have hE : 0 ≤ E := eRep_nonneg H d v
  have hB0 : 0 ≤ B := le_trans (sum_nonneg fun _ _ => sq_nonneg _) (hB z)
  set Cs := o2_rem_Cs i with hCs
  set m := o2_rem_m i with hm
  set R : ℕ → V → ℝ := fun c w => ∑ q ∈ (pl H v w).filter
    (fun q => q.length = c + 1 ∧ ¬ q = selPath H v w), wd d q with hR
  set X : V → ℝ := fun w => ∑ c ∈ Cs, R c w with hXdef
  have hX0 : ∀ w, 0 ≤ X w := fun w => sum_nonneg fun _ _ => sum_nonneg fun _ _ => wd_nonneg d _
  have hXle : ∀ w, X w ≤ remLe H d m v w := by
    intro w
    rw [o2_rem_remLe_eq]
    have hmaps : ∀ q ∈ (pl H v w).filter (fun q => ¬ q = selPath H v w ∧ q.length - 1 ∈ Cs),
        q.length - 1 ∈ Cs := fun q hq => (mem_filter.1 hq).2.2
    have hX : X w = ∑ q ∈ (pl H v w).filter
        (fun q => ¬ q = selPath H v w ∧ q.length - 1 ∈ Cs), wd d q := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun c hc => sum_congr ?_ fun _ _ => rfl
      ext q; simp only [mem_filter]
      constructor
      · rintro ⟨hq, hl, hne⟩
        exact ⟨⟨hq, hne, by rw [hl, Nat.add_sub_cancel]; exact hc⟩, by omega⟩
      · rintro ⟨⟨hq, hne, _⟩, hl⟩
        have := o2_rem_len_pos H hq
        exact ⟨hq, by omega, hne⟩
    rw [hX]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => wd_nonneg d _
    intro q hq
    simp only [mem_filter] at hq ⊢
    have := o2_rem_Cs_le_m i _ hq.2.2
    have := o2_rem_len_pos H hq.1
    exact ⟨hq.1, by omega, hq.2.1⟩
  have hcard : (0 : ℝ) < Cs.card := by exact_mod_cast o2_rem_Cs_card_pos i
  have hsplit : (Cs.card : ℝ) * o2_rem_V H d D v k i z ≤ ∑ w, X w * greenFn H d w z := by
    unfold o2_rem_V
    rw [← hCs, ← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
    calc ∑ c ∈ Cs, ∑ p ∈ (o2_rem_blk H D v k i z).filter
          (fun p => ¬ p.take (c + 1) = selPath H v (p.getD c v)), wd d p
        ≤ ∑ c ∈ Cs, ∑ w, R c w * greenFn H d w z := by
          refine sum_le_sum fun c hc => ?_
          have hS : ∀ p ∈ o2_rem_blk H D v k i z, p ∈ pl H v z ∧ c < p.length := by
            intro p hp; simp only [o2_rem_blk, mem_filter] at hp
            have := o2_rem_Cs_lt i c hc; exact ⟨hp.1, by omega⟩
          exact o2_rem_split_le H d v z c _ hS (fun w q => ¬ q = selPath H v w)
      _ = ∑ w, X w * greenFn H d w z := by
          rw [sum_comm]; refine sum_congr rfl fun w _ => ?_; rw [hXdef, sum_mul]
  have hCS : (∑ w, X w * greenFn H d w z) ^ 2 ≤ (C₃ * m * E) * B := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    · calc ∑ w, X w ^ 2 ≤ ∑ w, remLe H d m v w ^ 2 :=
            sum_le_sum fun w _ => pow_le_pow_left₀ (hX0 w) (hXle w) 2
        _ ≤ C₃ * m * E := hO3 m (o2_rem_m_pos i)
    · calc ∑ w, greenFn H d w z ^ 2 = ∑ w, greenFn H d z w ^ 2 :=
            sum_congr rfl fun w _ => by rw [greenFn_symm]
        _ ≤ B := hB z
  have hV0 := o2_rem_V_nonneg H d D v k i z
  have h1 : ((Cs.card : ℝ) * o2_rem_V H d D v k i z) ^ 2 ≤ C₃ * m * E * B :=
    (pow_le_pow_left₀ (by positivity) hsplit 2).trans hCS
  have hmc : (m : ℝ) * 2 ^ i ≤ 8 * (Cs.card : ℝ) ^ 2 := by exact_mod_cast o2_rem_m_card i
  have h2pos : (0 : ℝ) < 2 ^ i := by positivity
  rw [mul_pow] at h1
  have key : (o2_rem_V H d D v k i z ^ 2 * 2 ^ i) * (Cs.card : ℝ) ^ 2 ≤
      (8 * C₃ * B * E) * (Cs.card : ℝ) ^ 2 := by
    calc (o2_rem_V H d D v k i z ^ 2 * 2 ^ i) * (Cs.card : ℝ) ^ 2
        = ((Cs.card : ℝ) ^ 2 * o2_rem_V H d D v k i z ^ 2) * 2 ^ i := by ring
      _ ≤ (C₃ * m * E * B) * 2 ^ i := mul_le_mul_of_nonneg_right h1 h2pos.le
      _ = C₃ * E * B * (m * 2 ^ i) := by ring
      _ ≤ C₃ * E * B * (8 * (Cs.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hmc (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right key (by positivity)
  rw [show (1 / 2 : ℝ) ^ i = (2 ^ i)⁻¹ by rw [one_div, inv_pow], ← div_eq_mul_inv,
    le_div_iff₀ h2pos]
  exact h3

end blocks

/-! ## The norms `N_k` and real estimates -/

section nk

variable {V : Type} [Fintype V] [DecidableEq V] (D : Finset V) {b : ℝ}

theorem o2_rem_Nk_congr (k : ℕ) {f g : V → ℝ} (h : ∀ z ∈ D, f z = g z) :
    Nk D b k f = Nk D b k g := by
  unfold Nk; rw [sum_congr rfl fun z hz => by rw [h z hz]]

theorem o2_rem_Nk_zero (hb : 0 < b) (k : ℕ) {f : V → ℝ} (h : ∀ z ∈ D, f z = 0) :
    Nk D b k f = 0 := by
  unfold Nk
  rw [sum_eq_zero fun z hz => by rw [h z hz, abs_zero, Real.zero_rpow (by linarith)], mul_zero,
    Real.zero_rpow (by positivity)]

theorem o2_rem_Nk_eq (k : ℕ) {f : V → ℝ} (hf : ∀ z ∈ D, 0 ≤ f z) :
    Nk D b k f = ((k : ℝ)⁻¹) ^ (1 / (1 + b)) * (∑ z ∈ D, f z ^ (1 + b)) ^ (1 / (1 + b)) := by
  unfold Nk
  rw [Real.mul_rpow (by positivity) (sum_nonneg fun z _ => Real.rpow_nonneg (abs_nonneg _) _)]
  congr 2
  exact sum_congr rfl fun z hz => by rw [abs_of_nonneg (hf z hz)]

/-- Minkowski for `N_k` (two terms). -/
theorem o2_rem_Nk_add (hb : 0 < b) (k : ℕ) {f g : V → ℝ} (hf : ∀ z ∈ D, 0 ≤ f z)
    (hg : ∀ z ∈ D, 0 ≤ g z) : Nk D b k (fun z => f z + g z) ≤ Nk D b k f + Nk D b k g := by
  rw [o2_rem_Nk_eq D k (fun z hz => add_nonneg (hf z hz) (hg z hz)), o2_rem_Nk_eq D k hf,
    o2_rem_Nk_eq D k hg, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le_of_nonneg D (by linarith) hf hg) (by positivity)

/-- Minkowski for `N_k` (finite sums; "Apply the triangle inequality to `N_k`"). -/
theorem o2_rem_Nk_sum (hb : 0 < b) (k : ℕ) {ι : Type} (s : Finset ι) (f : ι → V → ℝ)
    (hf : ∀ i ∈ s, ∀ z ∈ D, 0 ≤ f i z) :
    Nk D b k (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, Nk D b k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [o2_rem_Nk_zero D hb k (fun z _ => rfl)]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    have hf' : ∀ i ∈ s, ∀ z ∈ D, 0 ≤ f i z := fun i hi => hf i (mem_insert_of_mem hi)
    calc Nk D b k (fun z => f a z + ∑ i ∈ s, f i z)
        ≤ Nk D b k (f a) + Nk D b k (fun z => ∑ i ∈ s, f i z) :=
          o2_rem_Nk_add D hb k (hf a (mem_insert_self a s))
            (fun z hz => sum_nonneg fun i hi => hf' i hi z hz)
      _ ≤ _ := by linarith [ih hf']

theorem o2_rem_Nk_le (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) {f : V → ℝ} (hf : ∀ z ∈ D, 0 ≤ f z) :
    Nk D b k f ≤ (∑ z ∈ D, f z ^ (1 + b)) ^ (1 / (1 + b)) := by
  rw [o2_rem_Nk_eq D k hf]
  have hk1 : ((k : ℝ)⁻¹) ^ (1 / (1 + b)) ≤ 1 :=
    Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
      (by positivity)
  have := Real.rpow_nonneg (sum_nonneg fun z hz => Real.rpow_nonneg (hf z hz) (1 + b))
    (1 / (1 + b))
  nlinarith

/-- `Σ f^{1+b} ≤ M^b Σ f` for `0 ≤ f ≤ M`. -/
theorem o2_rem_psum_V (hb : 0 < b) {f : V → ℝ} {M : ℝ} (hf : ∀ z ∈ D, 0 ≤ f z)
    (hM : ∀ z ∈ D, f z ≤ M) : ∑ z ∈ D, f z ^ (1 + b) ≤ M ^ b * ∑ z ∈ D, f z := by
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [Real.rpow_add' (hf z hz) (by linarith), Real.rpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf z hz) (hM z hz) hb.le) (hf z hz)

/-- "use two powers for the squared sum, one for the exponential bound and `b−2` for the other
maximum": `Σ f^{1+b} ≤ (Σ f²) M₁ M₂^{b-2}` for `0 ≤ f ≤ M₁, M₂`. -/
theorem o2_rem_psum_U (hb : 2 < b) {f : V → ℝ} {M₁ M₂ : ℝ} (hf : ∀ z ∈ D, 0 ≤ f z)
    (h1 : ∀ z ∈ D, f z ≤ M₁) (h2 : ∀ z ∈ D, f z ≤ M₂) :
    ∑ z ∈ D, f z ^ (1 + b) ≤ (∑ z ∈ D, f z ^ 2) * (M₁ * M₂ ^ (b - 2)) := by
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hfz := hf z hz
  have e : f z ^ (1 + b) = f z ^ 2 * (f z * f z ^ (b - 2)) := by
    rw [show (1 + b) = (2 : ℝ) + (1 + (b - 2)) by ring, Real.rpow_add' hfz (by linarith),
      Real.rpow_add' hfz (by linarith), Real.rpow_one, Real.rpow_two]
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h1 z hz)
    (Real.rpow_le_rpow hfz (h2 z hz) (by linarith)) (Real.rpow_nonneg hfz _)
    (le_trans hfz (h1 z hz))) (sq_nonneg _)

end nk

/-- Super-geometric decay beats any power: `sup_i (2^i)^a 2^{-2^{i-2}} < ∞`. -/
theorem o2_rem_decay (a : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ((2 : ℝ) ^ i) ^ a * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) ≤ K := by
  set A := ⌈a⌉₊
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one A (r := (1 / 2 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  obtain ⟨K₀, hK₀⟩ := ht.bddAbove_range
  refine ⟨4 ^ A * max K₀ 0, by positivity, fun i => ?_⟩
  have hK : ((2 ^ (i - 2) : ℕ) : ℝ) ^ A * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) ≤ K₀ :=
    hK₀ ⟨2 ^ (i - 2), rfl⟩
  have hx1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have h1 : ((2 : ℝ) ^ i) ^ a ≤ ((2 : ℝ) ^ i) ^ A := by
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)).trans_eq (Real.rpow_natCast _ _)
  have h2 : (2 : ℝ) ^ i ≤ 4 * (2 : ℝ) ^ (i - 2) := by
    rcases lt_or_ge i 2 with h | h
    · rw [show i - 2 = 0 by omega, pow_zero, mul_one]; interval_cases i <;> norm_num
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (i - 2) = i by omega]
  have h3 : ((2 : ℝ) ^ i) ^ A ≤ 4 ^ A * ((2 : ℝ) ^ (i - 2)) ^ A := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 A
  push_cast at hK
  calc ((2 : ℝ) ^ i) ^ a * (1 / 2 : ℝ) ^ (2 ^ (i - 2))
      ≤ 4 ^ A * ((2 : ℝ) ^ (i - 2)) ^ A * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
    _ = 4 ^ A * (((2 : ℝ) ^ (i - 2)) ^ A * (1 / 2 : ℝ) ^ (2 ^ (i - 2))) := by ring
    _ ≤ 4 ^ A * max K₀ 0 :=
        mul_le_mul_of_nonneg_left (hK.trans (le_max_left _ _)) (by positivity)

/-! ## Assembly -/

/-- The constant of the per-scale bound (chosen before the graph). -/
def o2_rem_A (d : ℕ) (b C₃ B Kd : ℝ) : ℝ :=
  2 * (C₃ * 2 * (((d : ℝ) + 1) * d * 2) * (2 * C₃) ^ ((b - 2) / 2) * Kd) ^ (1 / (1 + b)) +
    (((d : ℝ) + 1) / d) ^ (1 / (1 + b)) *
      (Real.sqrt (8 * C₃ * B) / (1 - Real.sqrt (1 / 2))) ^ (b / (1 + b))

theorem o2_rem_s_pos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)

theorem o2_rem_s_lt : Real.sqrt (1 / 2) < 1 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem o2_rem_A_nonneg {d : ℕ} {b C₃ B Kd : ℝ} (hC₃ : 0 ≤ C₃) (hKd0 : 0 ≤ Kd) :
    0 ≤ o2_rem_A d b C₃ B Kd := by
  unfold o2_rem_A
  have h1 : 0 < 1 - Real.sqrt (1 / 2) := by linarith [o2_rem_s_lt]
  have h2 : (0 : ℝ) ≤ C₃ * 2 * (((d : ℝ) + 1) * d * 2) * (2 * C₃) ^ ((b - 2) / 2) * Kd := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₃) ((b - 2) / 2)
    positivity
  have h3 : (0 : ℝ) ≤ Real.sqrt (8 * C₃ * B) / (1 - Real.sqrt (1 / 2)) := by positivity
  have := Real.rpow_nonneg h2 (1 / (1 + b))
  have := Real.rpow_nonneg h3 (b / (1 + b))
  have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) / d) (1 / (1 + b))
  positivity

section assembly

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- **The `U` blocks**: `N_k(U_i) ≤ K_U e(v)^{b/(2(1+b))} 2^{-i}` ("`N_k(U)^{1+b} ≤
C(ℓ/k)e(v)^{b/2}d^{-ℓ/4}`", with the repaired `max_z U ≤ Cℓd^{-ℓ/4}`; the super-geometric factor
absorbs every power of `ℓ = 2^i`). -/
theorem o2_rem_U_Nk {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b C₃ Kd : ℝ}
    (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hKd0 : 0 ≤ Kd)
    (hKd : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ (2 + 3 * b / 2) * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) ≤ Kd)
    (D : Finset V) (v : V)
    (hO3 : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v)
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    Nk D b k (o2_rem_U H d D v k i) ≤
      (C₃ * 2 * (((d : ℝ) + 1) * d * 2) * (2 * C₃) ^ ((b - 2) / 2) * Kd) ^ (1 / (1 + b)) *
        eRep H d v ^ (b / (2 * (1 + b))) * (1 / 2 : ℝ) ^ i := by
  set E := eRep H d v with hEdef
  have hE : 0 ≤ E := eRep_nonneg H d v
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set f := o2_rem_U H d D v k i with hfdef
  set x : ℝ := 2 ^ i with hx
  have hx0 : 0 < x := by positivity
  set n := 2 ^ (i - 2) with hn
  set K0 := C₃ * 2 * (((d : ℝ) + 1) * d * 2) * (2 * C₃) ^ ((b - 2) / 2) with hK0def
  have hK0 : 0 ≤ K0 := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₃) ((b - 2) / 2)
    positivity
  have hf0 : ∀ z ∈ D, 0 ≤ f z := fun z _ => o2_rem_U_nonneg H d D v k i z
  have hO3' : ∑ z, remLe H d (2 ^ (i + 1)) v z ^ 2 ≤ C₃ * (2 * x) * E := by
    have := hO3 (2 ^ (i + 1)) Nat.one_le_two_pow
    have e : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * x := by rw [hx]; push_cast; ring
    rw [e] at this; exact this
  have hS2 : ∑ z ∈ D, f z ^ 2 ≤ C₃ * (2 * x) * E := by
    calc ∑ z ∈ D, f z ^ 2 ≤ ∑ z, f z ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ ≤ ∑ z, remLe H d (2 ^ (i + 1)) v z ^ 2 := sum_le_sum fun z _ =>
          pow_le_pow_left₀ (o2_rem_U_nonneg H d D v k i z) (o2_rem_U_le_remLe H d D v k i z) 2
      _ ≤ _ := hO3'
  set M₁ := ((d : ℝ) + 1) * d * (2 * x) * ((d : ℝ)⁻¹) ^ n with hM₁
  have h1 : ∀ z ∈ D, f z ≤ M₁ := by
    intro z _
    have := o2_rem_U_le_sup H d D v k hd1 hdeg i z
    rw [pow_succ] at this
    rw [hM₁, hx]; linarith
  set M₂ := Real.sqrt (C₃ * (2 * x) * E) with hM₂
  have h2 : ∀ z ∈ D, f z ≤ M₂ := by
    intro z _
    apply Real.le_sqrt_of_sq_le
    calc f z ^ 2 ≤ remLe H d (2 ^ (i + 1)) v z ^ 2 :=
          pow_le_pow_left₀ (o2_rem_U_nonneg H d D v k i z) (o2_rem_U_le_remLe H d D v k i z) 2
      _ ≤ ∑ z, remLe H d (2 ^ (i + 1)) v z ^ 2 :=
          single_le_sum (f := fun z => remLe H d (2 ^ (i + 1)) v z ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ z)
      _ ≤ _ := hO3'
  have hP := o2_rem_psum_U D hb hf0 h1 h2
  have hM₂p : M₂ ^ (b - 2) =
      (2 * C₃) ^ ((b - 2) / 2) * x ^ ((b - 2) / 2) * E ^ ((b - 2) / 2) := by
    rw [hM₂, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (b - 2) = (b - 2) / 2 by ring,
      show C₃ * (2 * x) * E = (2 * C₃) * x * E by ring, Real.mul_rpow (by positivity) hE,
      Real.mul_rpow (by positivity) hx0.le]
  have hdec : x ^ ((b + 2) / 2) * ((d : ℝ)⁻¹) ^ n ≤ Kd / x ^ (1 + b) := by
    rw [le_div_iff₀ (by positivity)]
    have hdn : ((d : ℝ)⁻¹) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hd)
    calc x ^ ((b + 2) / 2) * ((d : ℝ)⁻¹) ^ n * x ^ (1 + b)
        = x ^ (2 + 3 * b / 2) * ((d : ℝ)⁻¹) ^ n := by
          rw [mul_right_comm, ← Real.rpow_add hx0]; congr 2; ring
      _ ≤ x ^ (2 + 3 * b / 2) * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hdn (by positivity)
      _ ≤ Kd := hKd i
  have hEE : E * E ^ ((b - 2) / 2) = E ^ (b / 2) := by
    rw [show b / 2 = 1 + (b - 2) / 2 by ring,
      Real.rpow_add' hE (by linarith : (0 : ℝ) < 1 + (b - 2) / 2).ne', Real.rpow_one]
  have hxx : x ^ ((b + 2) / 2) = x * x * x ^ ((b - 2) / 2) := by
    rw [show (b + 2) / 2 = 1 + 1 + (b - 2) / 2 by ring, Real.rpow_add hx0, Real.rpow_add hx0,
      Real.rpow_one]
  have hP2 : ∑ z ∈ D, f z ^ (1 + b) ≤ (K0 * Kd) * (E ^ (b / 2) / x ^ (1 + b)) := by
    refine hP.trans ?_
    have hM0 : 0 ≤ M₁ * M₂ ^ (b - 2) := by
      have := Real.rpow_nonneg (Real.sqrt_nonneg (C₃ * (2 * x) * E)) (b - 2)
      positivity
    calc (∑ z ∈ D, f z ^ 2) * (M₁ * M₂ ^ (b - 2))
        ≤ (C₃ * (2 * x) * E) * (M₁ * M₂ ^ (b - 2)) := mul_le_mul_of_nonneg_right hS2 hM0
      _ = K0 * (x ^ ((b + 2) / 2) * ((d : ℝ)⁻¹) ^ n) * (E * E ^ ((b - 2) / 2)) := by
          rw [hM₂p, hM₁, hxx, hK0def]; ring
      _ ≤ K0 * (Kd / x ^ (1 + b)) * (E * E ^ ((b - 2) / 2)) := by
          have := Real.rpow_nonneg hE ((b - 2) / 2)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hK0) (by positivity)
      _ = _ := by rw [hEE]; ring
  have e1 : (E ^ (b / 2)) ^ (1 / (1 + b)) = E ^ (b / (2 * (1 + b))) := by
    rw [← Real.rpow_mul hE]; congr 1; field_simp
  have e2 : (x ^ (1 + b)) ^ (1 / (1 + b)) = x := by
    rw [← Real.rpow_mul hx0.le, mul_one_div_cancel (by linarith : (1 : ℝ) + b ≠ 0),
      Real.rpow_one]
  have hEb := Real.rpow_nonneg hE (b / 2)
  have hxb := Real.rpow_nonneg hx0.le (1 + b)
  calc Nk D b k f ≤ (∑ z ∈ D, f z ^ (1 + b)) ^ (1 / (1 + b)) :=
        o2_rem_Nk_le D (by linarith) hk hf0
    _ ≤ ((K0 * Kd) * (E ^ (b / 2) / x ^ (1 + b))) ^ (1 / (1 + b)) :=
        Real.rpow_le_rpow (sum_nonneg fun z hz => Real.rpow_nonneg (hf0 z hz) _) hP2
          (by have : (0 : ℝ) < 1 + b := by linarith
              positivity)
    _ = (K0 * Kd) ^ (1 / (1 + b)) * E ^ (b / (2 * (1 + b))) * (1 / 2 : ℝ) ^ i := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hEb hxb, e1, e2, hx,
          one_div_pow]
        ring

/-- `V_i(z) ≤ √(8 C₃ B e(v)) s^i`, `s = √(1/2)`. -/
theorem o2_rem_V_le {d : ℕ} {C₃ B : ℝ} (hC₃ : 0 ≤ C₃) (hB0 : 0 ≤ B)
    (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B) (D : Finset V) (v : V) (k : ℕ)
    (hO3 : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) (i : ℕ) (z : V) :
    o2_rem_V H d D v k i z ≤
      Real.sqrt (8 * C₃ * B) * Real.sqrt (eRep H d v) * Real.sqrt (1 / 2) ^ i := by
  have hE := eRep_nonneg H d v
  have hsq := o2_rem_V_sq_le H d D v k hC₃ hB hO3 i z
  have hR : 0 ≤ Real.sqrt (8 * C₃ * B) * Real.sqrt (eRep H d v) * Real.sqrt (1 / 2) ^ i := by
    have := o2_rem_s_pos; positivity
  refine (pow_le_pow_iff_left₀ (o2_rem_V_nonneg H d D v k i z) hR two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE, ← pow_mul, mul_comm i 2,
    pow_mul, Real.sq_sqrt (by norm_num)]
  exact hsq

/-- Geometric tail over the blocks at or above the visit scale `2^j`. -/
theorem o2_rem_tail {N j : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {g : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hg : ∀ i ∈ range N, g i ≤ if j ≤ i then K * r ^ i else 0) :
    ∑ i ∈ range N, g i ≤ K * (r ^ j / (1 - r)) := by
  calc ∑ i ∈ range N, g i ≤ ∑ i ∈ range N, (if j ≤ i then K * r ^ i else 0) := sum_le_sum hg
    _ = ∑ i ∈ (range N).filter (fun i => j ≤ i), K * r ^ i := by rw [sum_filter]
    _ ≤ ∑ i ∈ Ico j N, K * r ^ i := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro i hi; simp only [mem_filter, mem_range] at hi; rw [mem_Ico]; omega
    _ = K * ∑ i ∈ Ico j N, r ^ i := by rw [mul_sum]
    _ ≤ K * (r ^ j / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) hK

/-- **One visit scale**: `N_{2^j}(M^rem_{2^j}) ≤ A (√e(v) s^j)^{b/(1+b)}` ("The resulting norm for
the remaining paths is at most `C(e(v)/k)^{b/(2+2b)}`"). -/
theorem o2_rem_term {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b C₃ B Kd : ℝ}
    (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hB0 : 0 ≤ B) (hKd0 : 0 ≤ Kd)
    (hKd : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ (2 + 3 * b / 2) * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) ≤ Kd)
    (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B) (D : Finset V) (v : V)
    (hO3 : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) (j : ℕ) :
    Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ≤
      o2_rem_A d b C₃ B Kd *
        (Real.sqrt (eRep H d v) * Real.sqrt (1 / 2) ^ j) ^ (b / (1 + b)) := by
  set k := 2 ^ j with hkdef
  have hk : 1 ≤ k := Nat.one_le_two_pow
  set E := eRep H d v with hEdef
  have hE : 0 ≤ E := eRep_nonneg H d v
  have hb0 : 0 < b := by linarith
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set s := Real.sqrt (1 / 2) with hsdef
  have hs0 : 0 < s := o2_rem_s_pos
  have hs1 : s < 1 := o2_rem_s_lt
  set q := b / (1 + b) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 2 := by
    rw [hqdef, div_le_iff₀ (by linarith)]; linarith
  set N := Fintype.card V + 1 with hN
  set KU := (C₃ * 2 * (((d : ℝ) + 1) * d * 2) * (2 * C₃) ^ ((b - 2) / 2) * Kd) ^ (1 / (1 + b))
    with hKU
  have hKU0 : 0 ≤ KU := Real.rpow_nonneg (by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * C₃) ((b - 2) / 2)
    positivity) _
  set K₁ := Real.sqrt (8 * C₃ * B) with hK₁
  set r := Real.sqrt E with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg E
  set Uf : V → ℝ := fun z => ∑ i ∈ range N, o2_rem_U H d D v k i z with hUf
  set Vf : V → ℝ := fun z => ∑ i ∈ range N, o2_rem_V H d D v k i z with hVf
  have hU0 : ∀ z ∈ D, 0 ≤ Uf z := fun z _ => sum_nonneg fun i _ => o2_rem_U_nonneg H d D v k i z
  have hV0 : ∀ z ∈ D, 0 ≤ Vf z := fun z _ => sum_nonneg fun i _ => o2_rem_V_nonneg H d D v k i z
  have hsplit : ∀ z ∈ D, MkRem H d D v k z = Uf z + Vf z := by
    intro z hz
    rw [o2_rem_MkRem_eq H d D v k z hz, hUf, hVf, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (o2_rem_UV H d D v k i z).symm
  have hlow : ∀ i, ¬ j ≤ i → 2 ^ (i + 1) ≤ k := by
    intro i hi; rw [hkdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the `U` part
  have hUpart : Nk D b k Uf ≤ KU * E ^ (b / (2 * (1 + b))) * ((1 / 2 : ℝ) ^ j / (1 - 1 / 2)) := by
    refine (o2_rem_Nk_sum D hb0 k (range N) (fun i => o2_rem_U H d D v k i)
      (fun i _ z _ => o2_rem_U_nonneg H d D v k i z)).trans ?_
    refine o2_rem_tail (by norm_num) (by norm_num)
      (by have := Real.rpow_nonneg hE (b / (2 * (1 + b))); positivity) fun i _ => ?_
    split_ifs with hji
    · exact o2_rem_U_Nk H hd hdeg hb hC₃ hKd0 hKd D v hO3 hk i
    · exact le_of_eq (o2_rem_Nk_zero D hb0 k fun z _ => o2_rem_U_zero H d D v k (hlow i hji) z)
  -- the `V` part: sup bound
  set Mv := K₁ * r * (s ^ j / (1 - s)) with hMv
  have hMv0 : 0 ≤ Mv := by
    have : 0 < 1 - s := by linarith
    positivity
  have hVsup : ∀ z ∈ D, Vf z ≤ Mv := by
    intro z _
    refine o2_rem_tail hs0.le hs1 (by positivity) fun i _ => ?_
    split_ifs with hji
    · exact o2_rem_V_le H hC₃ hB0 hB D v k hO3 i z
    · exact le_of_eq (o2_rem_V_zero H d D v k (hlow i hji) z)
  -- the `V` part: `ℓ¹` bound by stopping at the visit indices
  have hVsum : ∑ z ∈ D, Vf z ≤ ((d : ℝ) + 1) / d * k := by
    calc ∑ z ∈ D, Vf z ≤ ∑ z ∈ D, MkRem H d D v k z := by
          refine sum_le_sum fun z hz => ?_
          rw [hsplit z hz]; linarith [hU0 z hz]
      _ ≤ ∑ z ∈ D, ∑ p ∈ (pl H v z).filter (fun p => k ≤ dVis D p ∧ dVis D p < 2 * k),
            wd d p := sum_le_sum fun z hz => o2_rem_MkRem_le H d D v k z hz
      _ ≤ _ := o2_rem_visits H hd1 hdeg D v k
  have hVpart : Nk D b k Vf ≤ (((d : ℝ) + 1) / d) ^ (1 / (1 + b)) * Mv ^ q := by
    have hP := o2_rem_psum_V D hb0 hV0 hVsup
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hP' : ∑ z ∈ D, Vf z ^ (1 + b) ≤ Mv ^ b * (((d : ℝ) + 1) / d * k) :=
      hP.trans (mul_le_mul_of_nonneg_left hVsum (Real.rpow_nonneg hMv0 b))
    rw [o2_rem_Nk_eq D k hV0]
    have hS0 : 0 ≤ ∑ z ∈ D, Vf z ^ (1 + b) :=
      sum_nonneg fun z hz => Real.rpow_nonneg (hV0 z hz) _
    have hMb := Real.rpow_nonneg hMv0 b
    calc ((k : ℝ)⁻¹) ^ (1 / (1 + b)) * (∑ z ∈ D, Vf z ^ (1 + b)) ^ (1 / (1 + b))
        ≤ ((k : ℝ)⁻¹) ^ (1 / (1 + b)) * (Mv ^ b * (((d : ℝ) + 1) / d * k)) ^ (1 / (1 + b)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS0 hP'
            (by have : (0 : ℝ) < 1 + b := by linarith
                positivity)) (by positivity)
      _ = ((k : ℝ)⁻¹ * (Mv ^ b * (((d : ℝ) + 1) / d * k))) ^ (1 / (1 + b)) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = (Mv ^ b * (((d : ℝ) + 1) / d)) ^ (1 / (1 + b)) := by
          congr 1; field_simp
      _ = (((d : ℝ) + 1) / d) ^ (1 / (1 + b)) * Mv ^ q := by
          rw [Real.mul_rpow hMb (by positivity), ← Real.rpow_mul hMv0, mul_comm]
          congr 2; rw [hqdef]; ring
  -- combine
  have hb1 : (1 : ℝ) + b ≠ 0 := (by linarith : (0 : ℝ) < 1 + b).ne'
  have hEq : E ^ (b / (2 * (1 + b))) = r ^ q := by
    rw [hr, Real.sqrt_eq_rpow, ← Real.rpow_mul hE]; congr 1; rw [hqdef]; field_simp
  have hsj : (1 / 2 : ℝ) ^ j ≤ (s ^ j) ^ q := by
    have h1 : (1 / 2 : ℝ) ^ j = (s ^ j) ^ (2 : ℝ) := by
      rw [Real.rpow_two, ← pow_mul, mul_comm j 2, pow_mul, hsdef, Real.sq_sqrt (by norm_num)]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ hs0.le hs1.le) hq2
  have hrs : (r * s ^ j) ^ q = r ^ q * (s ^ j) ^ q := Real.mul_rpow hr0 (by positivity)
  have hs1' : 0 < 1 - s := by linarith
  have hK₁s : 0 ≤ K₁ / (1 - s) := by positivity
  have hMvq : Mv ^ q = (K₁ / (1 - s)) ^ q * (r * s ^ j) ^ q := by
    rw [← Real.mul_rpow hK₁s (by positivity)]
    congr 1; rw [hMv]; ring
  calc Nk D b k (MkRem H d D v k) = Nk D b k (fun z => Uf z + Vf z) := o2_rem_Nk_congr D k hsplit
    _ ≤ Nk D b k Uf + Nk D b k Vf := o2_rem_Nk_add D hb0 k hU0 hV0
    _ ≤ KU * E ^ (b / (2 * (1 + b))) * ((1 / 2 : ℝ) ^ j / (1 - 1 / 2)) +
          (((d : ℝ) + 1) / d) ^ (1 / (1 + b)) * Mv ^ q := add_le_add hUpart hVpart
    _ ≤ 2 * KU * (r * s ^ j) ^ q +
          (((d : ℝ) + 1) / d) ^ (1 / (1 + b)) * ((K₁ / (1 - s)) ^ q * (r * s ^ j) ^ q) := by
        rw [hEq, hMvq, hrs]
        have := Real.rpow_nonneg hr0 q
        have h3 : KU * r ^ q * ((1 / 2 : ℝ) ^ j / (1 - 1 / 2)) ≤ 2 * KU * (r ^ q * (s ^ j) ^ q) :=
          calc KU * r ^ q * ((1 / 2 : ℝ) ^ j / (1 - 1 / 2)) = 2 * KU * r ^ q * (1 / 2 : ℝ) ^ j := by
                ring
            _ ≤ 2 * KU * r ^ q * (s ^ j) ^ q := mul_le_mul_of_nonneg_left hsj (by positivity)
            _ = 2 * KU * (r ^ q * (s ^ j) ^ q) := by ring
        exact add_le_add h3 le_rfl
    _ = o2_rem_A d b C₃ B Kd * (Real.sqrt E * s ^ j) ^ q := by
        unfold o2_rem_A; rw [← hKU, ← hK₁, ← hsdef, ← hqdef, ← hr]; ring

/-- **(O2), remaining paths, per graph**: `K^rem_v ≤ (A^{1+1/b}/(1-s)) √e(v)`. -/
theorem o2_rem_KRem_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, H.degree v ≤ d + 1) {b C₃ B Kd : ℝ}
    (hb : 2 < b) (hC₃ : 0 ≤ C₃) (hB0 : 0 ≤ B) (hKd0 : 0 ≤ Kd)
    (hKd : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ (2 + 3 * b / 2) * (1 / 2 : ℝ) ^ (2 ^ (i - 2)) ≤ Kd)
    (hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ B) (D : Finset V) (v : V)
    (hO3 : ∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) :
    KRem H d D b v ≤
      o2_rem_A d b C₃ B Kd ^ (1 + 1 / b) / (1 - Real.sqrt (1 / 2)) * Real.sqrt (eRep H d v) := by
  set A := o2_rem_A d b C₃ B Kd with hA
  have hA0 : 0 ≤ A := o2_rem_A_nonneg hC₃ hKd0
  set s := Real.sqrt (1 / 2) with hsdef
  have hs0 : 0 < s := o2_rem_s_pos
  have hs1 : s < 1 := o2_rem_s_lt
  set r := Real.sqrt (eRep H d v) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hb0 : 0 < b := by linarith
  have hb1 : (1 : ℝ) + b ≠ 0 := (by linarith : (0 : ℝ) < 1 + b).ne'
  have hqp : b / (1 + b) * (1 + 1 / b) = 1 := by field_simp; ring
  have hterm : ∀ j : ℕ, Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ^ (1 + 1 / b) ≤
      A ^ (1 + 1 / b) * (r * s ^ j) := by
    intro j
    have h := o2_rem_term H hd hdeg hb hC₃ hB0 hKd0 hKd hB D v hO3 j
    have hy : 0 ≤ r * s ^ j := by positivity
    have hy' := Real.rpow_nonneg hy (b / (1 + b))
    calc Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ^ (1 + 1 / b)
        ≤ (A * (r * s ^ j) ^ (b / (1 + b))) ^ (1 + 1 / b) :=
          Real.rpow_le_rpow (Nk_nonneg _ _ _ _) h (by positivity)
      _ = A ^ (1 + 1 / b) * (r * s ^ j) := by
          rw [Real.mul_rpow hA0 hy', ← Real.rpow_mul hy, hqp, Real.rpow_one]
  unfold KRem
  calc ∑ j ∈ range (Fintype.card V + 1), Nk D b (2 ^ j) (MkRem H d D v (2 ^ j)) ^ (1 + 1 / b)
      ≤ ∑ j ∈ range (Fintype.card V + 1), A ^ (1 + 1 / b) * r * s ^ j :=
        sum_le_sum fun j _ => by rw [mul_assoc]; exact hterm j
    _ = A ^ (1 + 1 / b) * r * ∑ j ∈ range (Fintype.card V + 1), s ^ j := by rw [mul_sum]
    _ ≤ A ^ (1 + 1 / b) * r * (s ^ 0 / (1 - s)) := by
        rw [range_eq_Ico]
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hs0.le hs1)
          (mul_nonneg (Real.rpow_nonneg hA0 _) hr0)
    _ = A ^ (1 + 1 / b) / (1 - s) * r := by ring

end assembly

/-! ## The node -/

/-- **(O2), remaining paths** (frozen statement `SCObsNodes.lean:179`, verbatim). -/
theorem o2_rem {d : ℕ} (hd : 2 ≤ d) {b C₃ : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) →
        (∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) →
        KRem H d D b v ^ 2 ≤ C * eRep H d v := by
  obtain ⟨B₀, hB₀⟩ := green_square_sum.{0} d hd
  obtain ⟨Kd, hKd0, hKd⟩ := o2_rem_decay (2 + 3 * b / 2)
  refine ⟨(o2_rem_A d b C₃ (max B₀ 0) Kd ^ (1 + 1 / b) / (1 - Real.sqrt (1 / 2))) ^ 2,
    sq_nonneg _, ?_⟩
  intro V _ _ H _ hdeg D v _ hO3
  have hB : ∀ x, ∑ y, greenFn H d x y ^ 2 ≤ max B₀ 0 :=
    fun x => (hB₀ V H hdeg x).trans (le_max_left _ _)
  have h := o2_rem_KRem_le H hd hdeg hb hC₃ (le_max_right _ _) hKd0 hKd hB D v hO3
  have h0 := KRem_nonneg H d D b v
  calc KRem H d D b v ^ 2
      ≤ (o2_rem_A d b C₃ (max B₀ 0) Kd ^ (1 + 1 / b) / (1 - Real.sqrt (1 / 2)) *
          Real.sqrt (eRep H d v)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (eRep_nonneg H d v)]

/-- The same theorem under the name requested by the prover task (`o2_rem_proof`). -/
theorem o2_rem_proof {d : ℕ} (hd : 2 ≤ d) {b C₃ : ℝ} (hb : 2 < b) (hC₃ : 0 ≤ C₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      [DecidableRel H.Adj], (∀ v, H.degree v ≤ d + 1) → ∀ (D : Finset V) (v : V),
        (∀ z, remW H d v z ^ 2 ≤ C₃ * eRep H d v) →
        (∀ m : ℕ, 1 ≤ m → ∑ z, remLe H d m v z ^ 2 ≤ C₃ * m * eRep H d v) →
        KRem H d D b v ^ 2 ≤ C * eRep H d v :=
  o2_rem hd hb hC₃

end CritFPTAS.SCObs.N
