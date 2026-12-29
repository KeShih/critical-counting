import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `weak_pt` — proof (node file)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan; node-file
convention §11.2). This file proves the frozen statement `CritFPTAS.SCHeat.weak_pt` of
`SCHeatNodes.lean` (restated verbatim below as `CritFPTAS.SCHeat.N.weak_pt`, and again as
`CritFPTAS.SCHeat.weak_pt_proof`) from three of its `may_assume` entries, taken as explicit
hypotheses copied verbatim from the frozen statements: `h2r` (`H_h2r`), `block_inv`
(`H_block_inv`) and `reroot` (`H_reroot`, at `α : Type`). The other two entries, `tree_rec` and
`cfg_split`, are not needed. It does **not** import `SCHeatNodes`.

## Proof (heat.md §3, first paragraph; C-3 Lemma E)

Strong induction on a depth bound `n` (`∀ v ∈ S, |v| < n`), with every constant fixed before the
induction: `ρ, h₀, C_R, K` from `h2r` at `b`, `L₀` with `C_R ≤ d^{εL}` for `L ≥ L₀` and `L₀ ≥ 1`,
the block constant `C_B(L)` of `block_inv`, and `C = d^L B₀ + (d+1)^L (d^L B₀)^b` with
`B₀ = C_B 2^{Σ_{k<L}(d+1)^k} (2 + 4(1+C_R)(d+1)^L)` (`weak_pt_C`).

* **Block 0.** Apply `h2r` to `S` itself at observation level `L`: one family `a` with the (H2)
  identity `E[σ_o−p_o | B_L] = Σ_s a_s E[Y_s | B_L]`, the loss-free `ℓ^b` bound and Corollary R.
  The residual `R = (σ_o−p_o) − E[σ_o−p_o|B_L] − Σ_s a_s (Y_s − E[Y_s|B_L])` (`weak_pt_R`) depends
  only on the levels `≤ L`. Given `B_L = β`, the levels `< L` follow the hard-core law of
  `truncPin S L β` with the same activities (`weak_pt_condLev_trunc`: the configurations with
  `B_L = β` factor as (levels `< L`) × `β` × (levels `> L`), `weak_pt_cfg_factor`). Hence
  `R(· ∪ β)` is centred on `truncPin S L β`, a heat tree of depth `< L`, and `block_inv` writes it
  as `Σ_z c_z D_z` with `|c_z| ≤ C_B Σ|R|` (`weak_pt_block0`). The heat-bath residuals of the
  truncated configuration are those of the full one (`weak_pt_hD_trunc`), and the sites of level
  `< L` outside `truncPin` have `D_z = 0` (`weak_pt_hD_trunc_out`). No marginalization of
  activities is needed (the plan's `λ'` route): the conditional law given `B_L` already has the
  original activities.
* **Recursion.** `Y_s = (1−σ_{par s})(σ_s − p_s)` (`weak_pt_Ysh_eq`); on the subtree of `s`,
  re-rooted (`reroot`), `σ_s − p_s` is the root observable of the heat tree `shiftS S s` of depth
  `< n − L`, so the induction hypothesis applies (`weak_pt_rec`). The coefficient of `D_z` below
  level `L` is `a_s(B_L∖s)·(1−σ_{par s})·c^{(s)}_{z'}` (`weak_pt_cf`).
* **`ℓ^b`.** Per full block `Σ_s d^{−L}|d^L a_s|^b ≤ C_R ≤ d^{bεL}` (`weak_pt_lb`).
* **Pointwise.** Corollary R for the block coefficient and the induction hypothesis below; the
  defects of the re-rooted tree are at most those of `S` at the shifted level
  (`weak_pt_thetaInf_shift`, via `truncPin (shiftS S s) l' β' = shiftS (truncPin S (|s|+l') β) s`,
  `weak_pt_truncPin_shift`), and `C_R d^{−L} ≤ d^{−(1−ε)L}` (`weak_pt_pw`).

Reused: `SCAn.Poisson.mem_indepSets_iff`, `hcD`; `SCHeatDefs`: `occMsg_nil`, `sum_level_le`;
adapted copies of `N.reroot_adj`, `N.reroot_mem_shiftS` (`SCHeatN_reroot.lean`, kept local so that
this file does not depend on another node file) and of `N.cfg_split_adj_parent`
(`SCHeatN_cfg_split.lean`); the `Finset.sum_nbij'` factorization pattern of `N.cfg_split`.
Mathlib: `Finset.sum_nbij'`, `Finset.sum_fiberwise_of_maps_to`, `Finset.sum_image`,
`Finset.sum_range_add`, `Finset.sum_subset`, `Finset.card_eq_sum_card_fiberwise`,
`Finset.prod_union`, `Real.mul_rpow`, `Real.rpow_add`, `Real.self_le_rpow_of_one_le`,
`Real.add_one_le_exp`, `Nat.div_eq_sub_div`, `List.take_length_add_append`, `List.take_take`,
`List.prefix_iff_eq_append`, `List.prefix_iff_eq_take`, `List.prefix_concat_iff`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Words and adjacency -/

lemma weak_pt_adj_iff {x y : List α} :
    (treeG α).Adj x y ↔ (∃ i, y = x ++ [i]) ∨ (∃ i, x = y ++ [i]) := Iff.rfl

/-- A nonempty word is adjacent to its parent (as `N.cfg_split_adj_parent`). -/
lemma weak_pt_adj_parent {v : List α} (hv : v ≠ []) : (treeG α).Adj v.dropLast v :=
  Or.inl ⟨v.getLast hv, (List.dropLast_concat_getLast hv).symm⟩

/-- Tree adjacency is invariant under prefixing (as `N.reroot_adj`). -/
lemma weak_pt_adj_prefix (v x y : List α) :
    (treeG α).Adj (v ++ x) (v ++ y) ↔ (treeG α).Adj x y := by
  show treeAdj (v ++ x) (v ++ y) ↔ treeAdj x y
  unfold treeAdj
  simp only [List.append_assoc, List.append_cancel_left_eq]

/-- Membership in the re-rooted tree (as `N.reroot_mem_shiftS`). -/
lemma weak_pt_mem_shiftS {S : Finset (List α)} {v x : List α} :
    x ∈ shiftS S v ↔ v ++ x ∈ S := by
  unfold shiftS subtree
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγS, hvγ⟩, rfl⟩
    rwa [List.prefix_iff_eq_append.1 hvγ]
  · intro h
    exact ⟨v ++ x, ⟨h, List.prefix_append v x⟩, List.drop_left⟩

lemma weak_pt_prefix_eq {s z : List α} (h : s <+: z) : s ++ z.drop s.length = z :=
  List.prefix_iff_eq_append.1 h

lemma weak_pt_mem_truncPin {S β : Finset (List α)} {l : ℕ} {x : List α} :
    x ∈ truncPin S l β ↔ (x ∈ S ∧ x.length < l) ∧ ∀ s ∈ β, s.dropLast ≠ x := by
  unfold truncPin; simp only [mem_filter]

lemma weak_pt_truncPin_subset (S β : Finset (List α)) (l : ℕ) : truncPin S l β ⊆ S :=
  fun _ hx => (weak_pt_mem_truncPin.1 hx).1.1

/-- A sum over the re-rooted tree is a sum over the subtree. -/
lemma weak_pt_sum_shiftS (S : Finset (List α)) (s : List α) (G : List α → ℝ) :
    ∑ z' ∈ shiftS S s, G z' = ∑ z ∈ subtree S s, G (z.drop s.length) := by
  unfold shiftS
  refine Finset.sum_image fun x hx y hy hxy => ?_
  have hx' : s <+: x := (mem_filter.1 hx).2
  have hy' : s <+: y := (mem_filter.1 hy).2
  calc x = s ++ x.drop s.length := (weak_pt_prefix_eq hx').symm
    _ = s ++ y.drop s.length := congrArg (s ++ ·) hxy
    _ = y := weak_pt_prefix_eq hy'

/-! ### Gibbs averages -/

lemma weak_pt_empty_mem (S : Finset (List α)) : (∅ : Finset (List α)) ∈ indepSets (treeG α) S :=
  (mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩

lemma weak_pt_wt_nonneg {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (I : Cfg S) : 0 ≤ wt S lam I :=
  prod_nonneg fun v hv => hlam v (((mem_indepSets_iff (treeG α)).1 I.2).1 hv)

lemma weak_pt_Z_pos {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v) :
    0 < hcZ S lam := by
  unfold hcZ
  have h1 : wt S lam ⟨∅, weak_pt_empty_mem S⟩ = 1 := by simp [wt, hcWt]
  calc (0 : ℝ) < 1 := one_pos
    _ = wt S lam ⟨∅, weak_pt_empty_mem S⟩ := h1.symm
    _ ≤ ∑ I : Cfg S, wt S lam I :=
      single_le_sum (fun I _ => weak_pt_wt_nonneg hlam I) (mem_univ _)

lemma weak_pt_ind_mem (x : List α) (J : Finset (List α)) : 0 ≤ ind x J ∧ ind x J ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma weak_pt_marg_mem {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (x : List α) : 0 ≤ marg S lam x ∧ marg S lam x ≤ 1 := by
  have hZ := weak_pt_Z_pos hlam
  unfold marg hcE
  constructor
  · exact div_nonneg (sum_nonneg fun I _ =>
      mul_nonneg (weak_pt_wt_nonneg hlam I) (weak_pt_ind_mem x _).1) hZ.le
  · rw [div_le_one hZ]
    unfold hcZ
    exact sum_le_sum fun I _ =>
      mul_le_of_le_one_right (weak_pt_wt_nonneg hlam I) (weak_pt_ind_mem x _).2

lemma weak_pt_occ_mem {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (v : List α) : 0 ≤ occMsg S lam v ∧ occMsg S lam v ≤ 1 :=
  weak_pt_marg_mem (fun u hu => hlam u (mem_filter.1 hu).1) v

lemma weak_pt_abs_condLev_le {S : Finset (List α)} {lam : List α → ℝ}
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (f : Finset (List α) → ℝ) (β : Finset (List α)) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ J, |f J| ≤ M) : |condLev S lam l f β| ≤ M := by
  unfold condLev
  have hD : 0 ≤ ∑ I : Cfg S, (if lev l I.1 = β then wt S lam I else 0) :=
    sum_nonneg fun I _ => by
      split_ifs
      · exact weak_pt_wt_nonneg hlam I
      · exact le_rfl
  have hN : |∑ I : Cfg S, (if lev l I.1 = β then wt S lam I * f I.1 else 0)| ≤
      M * ∑ I : Cfg S, (if lev l I.1 = β then wt S lam I else 0) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun I _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (weak_pt_wt_nonneg hlam I), mul_comm]
      exact mul_le_mul_of_nonneg_right (hf _) (weak_pt_wt_nonneg hlam I)
    · simp
  rcases hD.eq_or_lt with h | h
  · rw [← h, div_zero, abs_zero]; exact hM
  · rw [abs_div, abs_of_pos h, div_le_iff₀ h]; exact hN

lemma weak_pt_abs_Ysh_le {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (s : List α) (J : Finset (List α)) : |Ysh S lam s J| ≤ 2 := by
  obtain ⟨h0, h1⟩ := weak_pt_occ_mem hlam s
  unfold Ysh ind parInd
  split_ifs <;> (rw [abs_le]; constructor <;> nlinarith)

lemma weak_pt_abs3 (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| :=
  (abs_sub _ _).trans (by linarith [abs_sub x y])

lemma weak_pt_abs_g_le {S : Finset (List α)} {lam : List α → ℝ} (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (J : Finset (List α)) : |ind [] J - marg S lam []| ≤ 1 := by
  obtain ⟨h0, h1⟩ := weak_pt_marg_mem hlam []
  obtain ⟨i0, i1⟩ := weak_pt_ind_mem [] J
  rw [abs_le]; constructor <;> linarith

/-! ### Heat-bath residuals -/

lemma weak_pt_hD_congr (lam : List α → ℝ) {z : List α} {J₁ J₂ : Finset (List α)}
    (hz : z ∈ J₁ ↔ z ∈ J₂) (hw : ∀ w, (treeG α).Adj z w → (w ∈ J₁ ↔ w ∈ J₂)) :
    hD lam z J₁ = hD lam z J₂ := by
  unfold hD hcD
  have e : (∀ w ∈ J₁, ¬ (treeG α).Adj z w) ↔ (∀ w ∈ J₂, ¬ (treeG α).Adj z w) :=
    ⟨fun h w hw2 hadj => h w ((hw w hadj).2 hw2) hadj,
      fun h w hw1 hadj => h w ((hw w hadj).1 hw1) hadj⟩
  rw [if_congr hz rfl rfl, if_congr e rfl rfl]

lemma weak_pt_hD_zero (lam : List α → ℝ) {z : List α} {J : Finset (List α)} (hz : z ∉ J)
    {w : List α} (hw : w ∈ J) (hadj : (treeG α).Adj z w) : hD lam z J = 0 := by
  unfold hD hcD
  rw [if_neg hz, if_neg (fun h => h w hw hadj)]; ring

/-- `Y_s = (1 − σ_{par s})(σ_s − p_s)` on independent sets (heat §3: "Continue each last-level
innovation on its descendant tree with the incoming parent vacant, multiplying the expansion by the
vacancy indicator of that parent"). -/
lemma weak_pt_Ysh_eq (S : Finset (List α)) (lam : List α → ℝ) {s : List α} (hs : s ≠ [])
    {J : Finset (List α)} (hJ : IsIndep (treeG α) J) :
    Ysh S lam s J = (1 - parInd s J) * (ind s J - occMsg S lam s) := by
  unfold Ysh parInd
  by_cases h : s.dropLast ∈ J
  · have hsJ : s ∉ J := fun hsJ => hJ _ h _ hsJ (weak_pt_adj_parent hs)
    rw [if_pos ⟨hs, h⟩]
    unfold ind
    rw [if_neg hsJ]; ring
  · rw [if_neg (fun h' => h h'.2)]; ring

/-! ### Locality in the levels `≤ L` -/

lemma weak_pt_ind_filter_le (x : List α) (J : Finset (List α)) {L : ℕ} (hx : x.length ≤ L) :
    ind x (J.filter (fun γ => γ.length ≤ L)) = ind x J := by
  unfold ind; exact if_congr (by simp [hx]) rfl rfl

lemma weak_pt_parInd_filter_le (s : List α) (J : Finset (List α)) {L : ℕ}
    (hs : s.length ≤ L + 1) :
    parInd s (J.filter (fun γ => γ.length ≤ L)) = parInd s J := by
  unfold parInd
  refine if_congr ?_ rfl rfl
  have : s.dropLast.length ≤ L := by rw [List.length_dropLast]; omega
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, this⟩⟩

lemma weak_pt_lev_filter_le (L : ℕ) (J : Finset (List α)) :
    lev L (J.filter (fun γ => γ.length ≤ L)) = lev L J := by
  unfold lev; ext x; simp only [mem_filter]
  constructor
  · rintro ⟨⟨h, -⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨⟨h, h2.le⟩, h2⟩

lemma weak_pt_lev_union {L : ℕ} {J β : Finset (List α)} (hJ : ∀ x ∈ J, x.length < L)
    (hβ : ∀ x ∈ β, x.length = L) : lev L (J ∪ β) = β := by
  ext x; simp only [lev, mem_filter, mem_union]
  constructor
  · rintro ⟨hx | hx, hxL⟩
    · exact absurd hxL (hJ x hx).ne
    · exact hx
  · intro hx; exact ⟨Or.inr hx, hβ x hx⟩

lemma weak_pt_lev_sub {S I : Finset (List α)} (hIS : I ⊆ S) (L : ℕ) : lev L I ⊆ level S L :=
  fun _ hx => mem_filter.2 ⟨hIS (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩

/-! ### Truncation at level `L` -/

lemma weak_pt_trunc_mem {S : Finset (List α)} {L : ℕ} {I : Finset (List α)}
    (hI : I ∈ indepSets (treeG α) S) :
    I.filter (fun γ => γ.length < L) ∈ indepSets (treeG α) (truncPin S L (lev L I)) := by
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
  refine (mem_indepSets_iff (treeG α)).2 ⟨fun x hx => ?_,
    fun x hx y hy => hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
  obtain ⟨hxI, hxL⟩ := mem_filter.1 hx
  refine weak_pt_mem_truncPin.2 ⟨⟨hIS hxI, hxL⟩, fun s hs hsx => ?_⟩
  obtain ⟨hsI, hsL⟩ := mem_filter.1 hs
  have hs0 : s ≠ [] := by
    intro h; rw [h] at hsL; simp at hsL; omega
  have hadj := weak_pt_adj_parent hs0
  rw [hsx] at hadj
  exact hII x hxI s hsI hadj

lemma weak_pt_hD_trunc (lam : List α → ℝ) {S : Finset (List α)} {L : ℕ} {I : Finset (List α)}
    {z : List α} (hz : z ∈ truncPin S L (lev L I)) :
    hD lam z (I.filter (fun γ => γ.length < L)) = hD lam z I := by
  obtain ⟨⟨-, hzL⟩, hzc⟩ := weak_pt_mem_truncPin.1 hz
  refine weak_pt_hD_congr lam (by simp [hzL]) fun w hadj => ?_
  simp only [mem_filter, and_iff_left_iff_imp]
  intro hw
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := weak_pt_adj_iff.1 hadj
  · have hl : (z ++ [i]).length = z.length + 1 := by simp
    rw [hl]
    by_contra h
    exact hzc (z ++ [i]) (mem_filter.2 ⟨hw, by omega⟩) List.dropLast_concat
  · simp at hzL; omega

lemma weak_pt_hD_trunc_out (lam : List α → ℝ) {S : Finset (List α)} {L : ℕ}
    {I : Finset (List α)} (hI : I ∈ indepSets (treeG α) S) {z : List α} (hzS : z ∈ S)
    (hzL : z.length < L) (hz : z ∉ truncPin S L (lev L I)) : hD lam z I = 0 := by
  obtain ⟨-, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
  have : ∃ s ∈ lev L I, s.dropLast = z := by
    by_contra h
    exact hz (weak_pt_mem_truncPin.2 ⟨⟨hzS, hzL⟩, fun s hs hsz => h ⟨s, hs, hsz⟩⟩)
  obtain ⟨s, hs, rfl⟩ := this
  obtain ⟨hsI, hsL⟩ := mem_filter.1 hs
  have hs0 : s ≠ [] := by
    intro h; rw [h] at hsL hzL; simp at hsL hzL; omega
  have hadj := weak_pt_adj_parent hs0
  exact weak_pt_hD_zero lam (fun h => hII _ h _ hsI hadj) hsI hadj

/-! ### Subtree configurations -/

lemma weak_pt_sub_mem {S : Finset (List α)} {I : Finset (List α)}
    (hI : I ∈ indepSets (treeG α) S) (s : List α) :
    (I ∩ subtree S s).image (fun γ => γ.drop s.length) ∈ indepSets (treeG α) (shiftS S s) := by
  obtain ⟨-, hII⟩ := (mem_indepSets_iff (treeG α)).1 hI
  refine (mem_indepSets_iff (treeG α)).2 ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    unfold shiftS
    exact mem_image_of_mem _ (mem_inter.1 hy).2
  · intro x hx x' hx' hadj
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hx'
    have h1 := weak_pt_prefix_eq (mem_filter.1 (mem_inter.1 hy).2).2
    have h2 := weak_pt_prefix_eq (mem_filter.1 (mem_inter.1 hy').2).2
    have := (weak_pt_adj_prefix s _ _).2 hadj
    rw [h1, h2] at this
    exact hII y (mem_inter.1 hy).1 y' (mem_inter.1 hy').1 this

lemma weak_pt_sub_erase {S : Finset (List α)} (I : Finset (List α)) {s z : List α}
    (hz : z ∈ subtree S s) :
    ((I.erase z) ∩ subtree S s).image (fun γ => γ.drop s.length) =
      ((I ∩ subtree S s).image (fun γ => γ.drop s.length)).erase (z.drop s.length) := by
  have hzs : s <+: z := (mem_filter.1 hz).2
  ext x
  simp only [mem_image, mem_inter, mem_erase]
  constructor
  · rintro ⟨y, ⟨⟨hyz, hyI⟩, hyS⟩, rfl⟩
    refine ⟨fun h => hyz ?_, y, ⟨hyI, hyS⟩, rfl⟩
    calc y = s ++ y.drop s.length := (weak_pt_prefix_eq (mem_filter.1 hyS).2).symm
      _ = s ++ z.drop s.length := by rw [h]
      _ = z := weak_pt_prefix_eq hzs
  · rintro ⟨hx, y, ⟨hyI, hyS⟩, rfl⟩
    exact ⟨y, ⟨⟨fun h => hx (by rw [h]), hyI⟩, hyS⟩, rfl⟩

lemma weak_pt_ind_sub {S : Finset (List α)} {I : Finset (List α)} (hIS : I ⊆ S) (s : List α) :
    ind [] ((I ∩ subtree S s).image (fun γ => γ.drop s.length)) = ind s I := by
  unfold ind
  refine if_congr ?_ rfl rfl
  simp only [mem_image, mem_inter]
  constructor
  · rintro ⟨y, ⟨hyI, hyS⟩, hy⟩
    have hsy : s <+: y := (mem_filter.1 hyS).2
    have : s = y := hsy.eq_of_length (le_antisymm hsy.length_le (List.drop_eq_nil_iff.1 hy))
    rwa [this]
  · intro hs
    exact ⟨s, ⟨hs, mem_filter.2 ⟨hIS hs, List.prefix_refl s⟩⟩, by simp⟩

lemma weak_pt_hD_sub (lam : List α → ℝ) {S : Finset (List α)} {I : Finset (List α)}
    (hI : I ∈ indepSets (treeG α) S) {s z : List α} (hz : z ∈ subtree S s)
    (hpar : ¬ (s ≠ [] ∧ s.dropLast ∈ I)) : hD lam z I = hD lam z (I ∩ subtree S s) := by
  obtain ⟨hIS, -⟩ := (mem_indepSets_iff (treeG α)).1 hI
  have hzs : s <+: z := (mem_filter.1 hz).2
  refine weak_pt_hD_congr lam (by simp [hz]) fun w hadj => ?_
  simp only [mem_inter]
  refine ⟨fun hw => ⟨hw, mem_filter.2 ⟨hIS hw, ?_⟩⟩, fun h => h.1⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := weak_pt_adj_iff.1 hadj
  · exact hzs.trans (List.prefix_append z [i])
  · rcases List.prefix_concat_iff.1 hzs with h | h
    · exfalso
      apply hpar
      subst h
      exact ⟨by simp, by rw [List.dropLast_concat]; exact hw⟩
    · exact h

/-! ### Fibres over the level-`L` ancestor -/

lemma weak_pt_sum_fiber (S X : Finset (List α)) (L : ℕ) (hX : ∀ z ∈ X, L ≤ z.length)
    (F : List α → ℝ) :
    ∑ z ∈ X, (if z.take L ∈ S then F z else 0) =
      ∑ s ∈ level S L, ∑ z ∈ X.filter (fun z => s <+: z), F z := by
  rw [← sum_filter]
  have hmaps : ∀ z ∈ X.filter (fun z => z.take L ∈ S), (fun z => z.take L) z ∈ level S L := by
    intro z hz
    obtain ⟨hzX, hzS⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hzS, by rw [List.length_take]; exact min_eq_left (hX z hzX)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s hs => sum_congr ?_ fun _ _ => rfl
  obtain ⟨hsS, hsL⟩ := mem_filter.1 hs
  ext z
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hzX, -⟩, rfl⟩
    exact ⟨hzX, List.take_prefix _ _⟩
  · rintro ⟨hzX, hsz⟩
    have h1 := List.prefix_iff_eq_take.1 hsz
    rw [hsL] at h1
    exact ⟨⟨hzX, by rw [← h1]; exact hsS⟩, h1.symm⟩

lemma weak_pt_sum_level_shift (S : Finset (List α)) {s : List α} {L k : ℕ} (hsL : s.length = L)
    (hk : L ≤ k) (H : List α → ℝ) :
    ∑ z' ∈ level (shiftS S s) (k - L), H z' =
      ∑ z ∈ (level S k).filter (fun z => s <+: z), H (z.drop L) := by
  have e : (level S k).filter (fun z => s <+: z) =
      (subtree S s).filter (fun z => z.length = k) := by
    ext z; simp only [level, subtree, mem_filter]; tauto
  rw [e]
  unfold level
  rw [sum_filter, sum_filter, weak_pt_sum_shiftS, hsL]
  refine sum_congr rfl fun z hz => ?_
  have hzL : L ≤ z.length := hsL ▸ (mem_filter.1 hz).2.length_le
  refine if_congr ?_ rfl rfl
  rw [List.length_drop]; omega

/-! ### Defects under re-rooting -/

lemma weak_pt_truncPin_shift (S : Finset (List α)) (s : List α) (l' : ℕ)
    (β' : Finset (List α)) (hβ' : ∀ x ∈ β', x.length = l') :
    truncPin (shiftS S s) l' β' =
      shiftS (truncPin S (s.length + l') (β'.image (fun x => s ++ x))) s := by
  have key : ∀ x ∈ β', ∀ γ : List α, γ.length < l' →
      ((s ++ x).dropLast = s ++ γ ↔ x.dropLast = γ) := by
    intro x hx γ hγ
    have hx0 : x ≠ [] := by
      intro h; rw [h] at hx; have := hβ' [] hx; simp at this; omega
    rw [List.dropLast_append_of_ne_nil hx0, List.append_cancel_left_eq]
  ext γ
  rw [weak_pt_mem_shiftS, weak_pt_mem_truncPin, weak_pt_mem_truncPin, weak_pt_mem_shiftS,
    List.length_append]
  constructor
  · rintro ⟨⟨hγ, hl⟩, hc⟩
    refine ⟨⟨hγ, by omega⟩, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [Ne, key x hx γ hl]; exact hc x hx
  · rintro ⟨⟨hγ, hl⟩, hc⟩
    have hl' : γ.length < l' := by omega
    refine ⟨⟨hγ, hl'⟩, fun x hx => ?_⟩
    have := hc (s ++ x) (mem_image_of_mem _ hx)
    rwa [Ne, key x hx γ hl'] at this

/-- The defects of the re-rooted tree are at most those of `S` at the shifted level. -/
lemma weak_pt_thetaInf_shift (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (s : List α)
    (l' : ℕ) (v' : List α)
    (hocc : ∀ (T : Finset (List α)) (γ : List α),
      occMsg T lam (s ++ γ) = occMsg (shiftS T s) (shiftL lam s) γ) :
    thetaInf d (shiftS S s) (shiftL lam s) l' v' ≤ thetaInf d S lam (s.length + l') (s ++ v') := by
  unfold thetaInf
  refine sup'_le _ _ fun u' hu' => ?_
  have hu : s ++ u' ∈ insert (s ++ v') (kids S (s ++ v')) := by
    rcases mem_insert.1 hu' with rfl | hk
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem ?_
      unfold kids at hk ⊢
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      refine mem_image.2 ⟨i, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [weak_pt_mem_shiftS] at hi
      simpa [List.append_assoc] using hi
  refine le_trans ?_ (le_sup' _ hu)
  refine max_le_max (le_of_eq (by rw [hocc S u'])) ?_
  refine sup'_le _ _ fun β' hβ' => ?_
  have hβ'l : ∀ x ∈ β', x.length = l' := fun x hx => (mem_filter.1 (mem_powerset.1 hβ' hx)).2
  have hβ : β'.image (fun x => s ++ x) ∈ (level S (s.length + l')).powerset := by
    refine mem_powerset.2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have hx' := mem_filter.1 (mem_powerset.1 hβ' hx)
    exact mem_filter.2 ⟨weak_pt_mem_shiftS.1 hx'.1, by simp [hx'.2]⟩
  refine le_trans (le_of_eq ?_) (le_sup' _ hβ)
  have hpost : postMsg (shiftS S s) (shiftL lam s) l' β' u' =
      postMsg S lam (s.length + l') (β'.image (fun x => s ++ x)) (s ++ u') := by
    unfold postMsg
    by_cases h : u'.length = l'
    · rw [if_pos h, if_pos (by rw [List.length_append, h])]
      unfold ind
      exact if_congr (Function.Injective.mem_finset_image (List.append_right_injective s)).symm
        rfl rfl
    · rw [if_neg h, if_neg (by rw [List.length_append]; omega),
        hocc (truncPin S (s.length + l') (β'.image fun x => s ++ x)) u',
        weak_pt_truncPin_shift S s l' β' hβ'l]
  rw [hpost]


/-! ### Counting -/

lemma weak_pt_card_level {d : ℕ} (hα : Fintype.card α ≤ d + 1) (S : Finset (List α)) (k : ℕ) :
    ((level S k).card : ℝ) ≤ ((d : ℝ) + 1) ^ k := by
  have h := sum_level_le (level S k) k (fun γ hγ => (mem_filter.1 hγ).2) (fun _ => (1 : ℝ))
    (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun, Fintype.card_fin]
    at h
  refine h.trans ?_
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hα) k

lemma weak_pt_card_level_nat {d : ℕ} (hα : Fintype.card α ≤ d + 1) (S : Finset (List α))
    (k : ℕ) : (level S k).card ≤ (d + 1) ^ k := by
  have := weak_pt_card_level hα S k
  exact_mod_cast this

lemma weak_pt_card_trunc {d : ℕ} (hα : Fintype.card α ≤ d + 1) (S : Finset (List α)) (L : ℕ)
    (β : Finset (List α)) : (truncPin S L β).card ≤ ∑ k ∈ range L, (d + 1) ^ k := by
  calc (truncPin S L β).card ≤ (S.filter (fun γ => γ.length < L)).card :=
        card_le_card (filter_subset _ _)
    _ = ∑ k ∈ range L, ((S.filter (fun γ => γ.length < L)).filter
          (fun γ => γ.length = k)).card :=
        card_eq_sum_card_fiberwise (fun γ hγ => mem_range.2 (mem_filter.1 hγ).2)
    _ ≤ ∑ k ∈ range L, (d + 1) ^ k := sum_le_sum fun k _ =>
        (card_le_card fun γ hγ => by
          simp only [mem_filter] at hγ
          exact mem_filter.2 ⟨hγ.1.1, hγ.2⟩).trans (weak_pt_card_level_nat hα S k)

lemma weak_pt_heat_sub {d : ℕ} {lamLo : ℝ} {S T : Finset (List α)} {lam : List α → ℝ}
    (hT : HeatTree d lamLo S lam) (hTS : T ⊆ S) : HeatTree d lamLo T lam where
  card_le := hT.card_le
  branch v hv := le_trans (card_le_card fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hTS hi) (hT.branch v hv)
  lam_lo v hv := hT.lam_lo v (hTS hv)
  lam_hi v hv := hT.lam_hi v (hTS hv)

/-! ### The law of the levels `< L` given the level-`L` spins -/

lemma weak_pt_split3 (L : ℕ) (I : Finset (List α)) :
    I.filter (fun γ => γ.length < L) ∪ lev L I ∪ I.filter (fun γ => L < γ.length) = I := by
  ext x; simp only [mem_union, mem_filter, lev]
  constructor
  · rintro ((⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩) <;> exact h
  · intro h
    rcases lt_trichotomy x.length L with h1 | h1 | h1
    · exact Or.inl (Or.inl ⟨h, h1⟩)
    · exact Or.inl (Or.inr ⟨h, h1⟩)
    · exact Or.inr ⟨h, h1⟩

lemma weak_pt_filter_le_union (L : ℕ) (I : Finset (List α)) :
    (I.filter (fun γ => γ.length < L) ∪ lev L I).filter (fun γ => γ.length ≤ L) =
      I.filter (fun γ => γ.length ≤ L) := by
  ext x; simp only [mem_union, mem_filter, lev]
  constructor
  · rintro ⟨⟨h, -⟩ | ⟨h, -⟩, h2⟩ <;> exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩
    refine ⟨?_, h2⟩
    rcases h2.lt_or_eq with h3 | h3
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr ⟨h, h3⟩

/-- **Markov property at level `L`.** The configurations with level-`L` spins `β` are, uniquely,
`J ∪ β ∪ K` with `J` a configuration of `truncPin S L β` (levels `< L`) and `K` one of the levels
`> L` not below an occupied level-`L` site; the weight factorizes. -/
lemma weak_pt_cfg_factor (S : Finset (List α)) (lam : List α → ℝ) (L : ℕ)
    (β : Finset (List α)) (hβS : β ⊆ S) (hβL : ∀ x ∈ β, x.length = L)
    (F : Finset (List α) → ℝ)
    (hF : ∀ J, F (J.filter (fun γ => γ.length ≤ L)) = F J) :
    (∑ I : Cfg S, if lev L I.1 = β then wt S lam I * F I.1 else 0) =
      (∏ x ∈ β, lam x) *
        (∑ K ∈ indepSets (treeG α) (S.filter (fun v => L < v.length ∧ v.dropLast ∉ β)),
          ∏ x ∈ K, lam x) *
        ∑ J ∈ indepSets (treeG α) (truncPin S L β), (∏ x ∈ J, lam x) * F (J ∪ β) := by
  have hR : ∑ p ∈ indepSets (treeG α) (truncPin S L β) ×ˢ
        indepSets (treeG α) (S.filter (fun v => L < v.length ∧ v.dropLast ∉ β)),
        (∏ x ∈ β, lam x) * ((∏ x ∈ p.2, lam x) * ((∏ x ∈ p.1, lam x) * F (p.1 ∪ β))) =
      (∏ x ∈ β, lam x) *
        (∑ K ∈ indepSets (treeG α) (S.filter (fun v => L < v.length ∧ v.dropLast ∉ β)),
          ∏ x ∈ K, lam x) *
        ∑ J ∈ indepSets (treeG α) (truncPin S L β), (∏ x ∈ J, lam x) * F (J ∪ β) := by
    rw [sum_product, mul_assoc, mul_sum, mul_sum]
    refine sum_congr rfl fun J _ => ?_
    simp only [sum_mul, mul_sum]
  rw [← hR]
  have hL : (∑ I : Cfg S, if lev L I.1 = β then wt S lam I * F I.1 else 0) =
      ∑ I ∈ (indepSets (treeG α) S).filter (fun I => lev L I = β), (∏ x ∈ I, lam x) * F I := by
    rw [sum_filter]
    exact sum_coe_sort (indepSets (treeG α) S)
      (fun I => if lev L I = β then (∏ x ∈ I, lam x) * F I else 0)
  rw [hL]
  refine sum_nbij' (fun I => (I.filter (fun γ => γ.length < L), I.filter (fun γ => L < γ.length)))
    (fun p => p.1 ∪ β ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · -- the split of a configuration is a compatible pair
    intro I hI
    obtain ⟨hIind, hIβ⟩ := mem_filter.1 hI
    obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 hIind
    refine mem_product.2 ⟨?_, ?_⟩
    · have := weak_pt_trunc_mem (L := L) hIind
      rwa [hIβ] at this
    · refine (mem_indepSets_iff (treeG α)).2 ⟨fun x hx => ?_,
        fun x hx y hy => hII x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
      obtain ⟨hxI, hxL⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨hIS hxI, hxL, fun hpar => ?_⟩
      have hx0 : x ≠ [] := by intro h; rw [h] at hxL; simp at hxL
      rw [← hIβ] at hpar
      exact hII _ (mem_filter.1 hpar).1 _ hxI (weak_pt_adj_parent hx0)
  · -- the union of a compatible pair is a configuration with level-`L` spins `β`
    rintro ⟨J, K⟩ hp
    obtain ⟨hJ, hK⟩ := mem_product.1 hp
    obtain ⟨hJT, hJI⟩ := (mem_indepSets_iff (treeG α)).1 hJ
    obtain ⟨hKU, hKI⟩ := (mem_indepSets_iff (treeG α)).1 hK
    have hJl : ∀ x ∈ J, x.length < L := fun x hx => (weak_pt_mem_truncPin.1 (hJT hx)).1.2
    have hKl : ∀ x ∈ K, L < x.length := fun x hx => (mem_filter.1 (hKU hx)).2.1
    have hno : ∀ x ∈ J ∪ β ∪ K, ∀ y ∈ J ∪ β ∪ K, ∀ i, y = x ++ [i] → False := by
      intro x hx y hy i hxy
      have hlen : y.length = x.length + 1 := by rw [hxy]; simp
      have hpar : y.dropLast = x := by rw [hxy, List.dropLast_concat]
      have hadj : (treeG α).Adj x y := Or.inl ⟨i, hxy⟩
      simp only [mem_union] at hx hy
      rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
      · exact hJI x hx y hy hadj
      · exact (weak_pt_mem_truncPin.1 (hJT hx)).2 y hy hpar
      · have := hJl x hx; have := hKl y hy; omega
      · have := hβL x hx; have := hJl y hy; omega
      · have := hβL x hx; have := hβL y hy; omega
      · exact (mem_filter.1 (hKU hy)).2.2 (by rw [hpar]; exact hx)
      · have := hKl x hx; have := hJl y hy; omega
      · have := hKl x hx; have := hβL y hy; omega
      · exact hKI x hx y hy hadj
    refine mem_filter.2 ⟨(mem_indepSets_iff (treeG α)).2 ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact weak_pt_truncPin_subset S β L (hJT hx)
      · exact hβS hx
      · exact (mem_filter.1 (hKU hx)).1
    · intro x hx y hy hadj
      obtain ⟨i, h⟩ | ⟨i, h⟩ := weak_pt_adj_iff.1 hadj
      · exact hno x hx y hy i h
      · exact hno y hy x hx i h
    · ext x
      simp only [lev, mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxL⟩
        · exact absurd hxL (hJl x hx).ne
        · exact hx
        · exact absurd hxL (hKl x hx).ne'
      · intro hx; exact ⟨Or.inl (Or.inr hx), hβL x hx⟩
  · -- left inverse
    intro I hI
    obtain ⟨-, hIβ⟩ := mem_filter.1 hI
    have := weak_pt_split3 L I
    rw [hIβ] at this
    exact this
  · -- right inverse
    rintro ⟨J, K⟩ hp
    obtain ⟨hJ, hK⟩ := mem_product.1 hp
    have hJl : ∀ x ∈ J, x.length < L := fun x hx =>
      (weak_pt_mem_truncPin.1 (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)).1.2
    have hKl : ∀ x ∈ K, L < x.length := fun x hx =>
      (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hK).1 hx)).2.1
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxL⟩
        · exact hx
        · have := hβL x hx; omega
        · have := hKl x hx; omega
      · intro hx; exact ⟨Or.inl (Or.inl hx), hJl x hx⟩
    · ext x
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨(hx | hx) | hx, hxL⟩
        · have := hJl x hx; omega
        · have := hβL x hx; omega
        · exact hx
      · intro hx; exact ⟨Or.inr hx, hKl x hx⟩
  · -- the weight factorizes
    intro I hI
    obtain ⟨-, hIβ⟩ := mem_filter.1 hI
    have hsplit := weak_pt_split3 L I
    rw [hIβ] at hsplit
    have hF' : F I = F (I.filter (fun γ => γ.length < L) ∪ β) := by
      rw [← hIβ, ← hF (I.filter (fun γ => γ.length < L) ∪ lev L I), weak_pt_filter_le_union, hF]
    have hd1 : Disjoint (I.filter (fun γ => γ.length < L)) β := disjoint_left.2 fun x hx hxβ => by
      have := (mem_filter.1 hx).2; have := hβL x hxβ; omega
    have hd2 : Disjoint (I.filter (fun γ => γ.length < L) ∪ β)
        (I.filter (fun γ => L < γ.length)) := disjoint_left.2 fun x hx hxK => by
      have h2 := (mem_filter.1 hxK).2
      rcases mem_union.1 hx with hx | hx
      · have := (mem_filter.1 hx).2; omega
      · have := hβL x hx; omega
    have hprod : ∏ x ∈ I, lam x = (∏ x ∈ I.filter (fun γ => γ.length < L), lam x) *
        (∏ x ∈ β, lam x) * ∏ x ∈ I.filter (fun γ => L < γ.length), lam x := by
      conv_lhs => rw [← hsplit]
      rw [prod_union hd2, prod_union hd1]
    show (∏ x ∈ I, lam x) * F I = (∏ x ∈ β, lam x) *
      ((∏ x ∈ I.filter (fun γ => L < γ.length), lam x) *
        ((∏ x ∈ I.filter (fun γ => γ.length < L), lam x) *
          F (I.filter (fun γ => γ.length < L) ∪ β)))
    rw [hprod, hF']
    ring

/-- **The conditional law given `B_L`** (heat §3: "the residual is centered given the last level";
(H9): "By the Markov property"): given the level-`L` spins `β` of a configuration, the levels
`< L` follow the hard-core law of `truncPin S L β` with the same activities. -/
lemma weak_pt_condLev_trunc (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v) (L : ℕ) (I₀ : Cfg S) (f : Finset (List α) → ℝ)
    (hf : ∀ J, f (J.filter (fun γ => γ.length ≤ L)) = f J) :
    condLev S lam L f (lev L I₀.1) =
      hcE (truncPin S L (lev L I₀.1)) lam (fun J => f (J ∪ lev L I₀.1)) := by
  obtain ⟨hI₀S, -⟩ := (mem_indepSets_iff (treeG α)).1 I₀.2
  have hβS : lev L I₀.1 ⊆ S := fun x hx => hI₀S (mem_filter.1 hx).1
  have hβL : ∀ x ∈ lev L I₀.1, x.length = L := fun x hx => (mem_filter.1 hx).2
  have h1 := weak_pt_cfg_factor S lam L _ hβS hβL f hf
  have h2 := weak_pt_cfg_factor S lam L _ hβS hβL (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at h2
  have hP : 0 < ∏ x ∈ lev L I₀.1, lam x := prod_pos fun x hx => hlam x (hβS hx)
  have hZU : 0 < ∑ K ∈ indepSets (treeG α)
      (S.filter (fun v => L < v.length ∧ v.dropLast ∉ lev L I₀.1)), ∏ x ∈ K, lam x := by
    refine lt_of_lt_of_le (by simp : (0 : ℝ) < ∏ x ∈ (∅ : Finset (List α)), lam x)
      (single_le_sum (f := fun K => ∏ x ∈ K, lam x) (fun K hK => prod_nonneg fun x hx =>
        (hlam x (mem_filter.1 (((mem_indepSets_iff (treeG α)).1 hK).1 hx)).1).le)
        (weak_pt_empty_mem _))
  unfold condLev hcE hcZ
  rw [h1, h2, mul_div_mul_left _ _ (mul_pos hP hZU).ne']
  congr 1
  · exact (sum_coe_sort (indepSets (treeG α) (truncPin S L (lev L I₀.1)))
      (fun J => (∏ x ∈ J, lam x) * f (J ∪ lev L I₀.1))).symm
  · exact (sum_coe_sort (indepSets (treeG α) (truncPin S L (lev L I₀.1)))
      (fun J => ∏ x ∈ J, lam x)).symm

/-! ### Block 0: the residual and the finite block right inverse -/

/-- The residual of block 0: `(σ_o − p_o) − E[σ_o − p_o | B_L] − Σ_s a_s (Y_s − E[Y_s | B_L])`
(heat §3: "After subtracting the linear combination of innovations in (H2), the residual is
centered given the last level"). -/
def weak_pt_R (S : Finset (List α)) (lam : List α → ℝ) (L : ℕ)
    (a : List α → Finset (List α) → ℝ) (J : Finset (List α)) : ℝ :=
  (ind [] J - marg S lam []) - condLev S lam L (fun J => ind [] J - marg S lam []) (lev L J) -
    ∑ s ∈ level S L, a s ((lev L J).erase s) *
      (Ysh S lam s J - condLev S lam L (Ysh S lam s) (lev L J))

lemma weak_pt_Ysh_filter (S : Finset (List α)) (lam : List α → ℝ) {L : ℕ} {s : List α}
    (hs : s.length = L) (J : Finset (List α)) :
    Ysh S lam s (J.filter (fun γ => γ.length ≤ L)) = Ysh S lam s J := by
  unfold Ysh
  rw [weak_pt_ind_filter_le s J hs.le, weak_pt_parInd_filter_le s J (by omega)]

lemma weak_pt_R_filter (S : Finset (List α)) (lam : List α → ℝ) (L : ℕ)
    (a : List α → Finset (List α) → ℝ) (J : Finset (List α)) :
    weak_pt_R S lam L a (J.filter (fun γ => γ.length ≤ L)) = weak_pt_R S lam L a J := by
  unfold weak_pt_R
  rw [weak_pt_lev_filter_le, weak_pt_ind_filter_le [] J (Nat.zero_le L),
    sum_congr rfl fun s hs => by rw [weak_pt_Ysh_filter S lam (mem_filter.1 hs).2 J]]

lemma weak_pt_N_lin {T : Finset (List α)} (lam : List α → ℝ) {ι : Type*} (X : Finset ι)
    (f : Cfg T → ℝ) (c : ℝ) (x : ι → ℝ) (g : ι → Cfg T → ℝ) (y : ι → ℝ) :
    ∑ J : Cfg T, wt T lam J * (f J - c - ∑ s ∈ X, x s * (g s J - y s)) =
      (∑ J : Cfg T, wt T lam J * f J) - c * hcZ T lam -
        ∑ s ∈ X, x s * ((∑ J : Cfg T, wt T lam J * g s J) - y s * hcZ T lam) := by
  unfold hcZ
  have e1 : ∀ J : Cfg T, wt T lam J * (f J - c - ∑ s ∈ X, x s * (g s J - y s)) =
      wt T lam J * f J - c * wt T lam J -
        ∑ s ∈ X, x s * (wt T lam J * g s J - y s * wt T lam J) := by
    intro J
    rw [mul_sub, mul_sub, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun s _ => by ring
  rw [sum_congr rfl fun J _ => e1 J, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_sum, sum_sub_distrib, ← mul_sum]

/-- The residual is centred on the truncated tree (heat §3). -/
lemma weak_pt_center (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v)
    (L : ℕ) (a : List α → Finset (List α) → ℝ) (I₀ : Cfg S) :
    hcE (truncPin S L (lev L I₀.1)) lam (fun J => weak_pt_R S lam L a (J ∪ lev L I₀.1)) = 0 := by
  have hβL : ∀ x ∈ lev L I₀.1, x.length = L := fun x hx => (mem_filter.1 hx).2
  have hlamT : ∀ v ∈ truncPin S L (lev L I₀.1), 0 ≤ lam v := fun v hv =>
    (hlam v (weak_pt_truncPin_subset S _ L hv)).le
  have hZ : hcZ (truncPin S L (lev L I₀.1)) lam ≠ 0 := (weak_pt_Z_pos hlamT).ne'
  have hg : ∑ J : Cfg (truncPin S L (lev L I₀.1)), wt (truncPin S L (lev L I₀.1)) lam J *
      (ind [] (J.1 ∪ lev L I₀.1) - marg S lam []) =
      condLev S lam L (fun J => ind [] J - marg S lam []) (lev L I₀.1) *
        hcZ (truncPin S L (lev L I₀.1)) lam := by
    have := (weak_pt_condLev_trunc S lam hlam L I₀ (fun J => ind [] J - marg S lam [])
      (fun J => by simp only [weak_pt_ind_filter_le [] J (Nat.zero_le L)])).symm
    unfold hcE at this
    exact (div_eq_iff hZ).1 this
  have hY : ∀ s ∈ level S L, ∑ J : Cfg (truncPin S L (lev L I₀.1)),
      wt (truncPin S L (lev L I₀.1)) lam J * Ysh S lam s (J.1 ∪ lev L I₀.1) =
      condLev S lam L (Ysh S lam s) (lev L I₀.1) * hcZ (truncPin S L (lev L I₀.1)) lam := by
    intro s hs
    have := (weak_pt_condLev_trunc S lam hlam L I₀ (Ysh S lam s)
      (weak_pt_Ysh_filter S lam (mem_filter.1 hs).2)).symm
    unfold hcE at this
    exact (div_eq_iff hZ).1 this
  have hW : ∀ J : Cfg (truncPin S L (lev L I₀.1)), wt (truncPin S L (lev L I₀.1)) lam J *
      weak_pt_R S lam L a (J.1 ∪ lev L I₀.1) = wt (truncPin S L (lev L I₀.1)) lam J *
        ((ind [] (J.1 ∪ lev L I₀.1) - marg S lam []) -
          condLev S lam L (fun J => ind [] J - marg S lam []) (lev L I₀.1) -
          ∑ s ∈ level S L, a s ((lev L I₀.1).erase s) *
            (Ysh S lam s (J.1 ∪ lev L I₀.1) - condLev S lam L (Ysh S lam s) (lev L I₀.1))) := by
    intro J
    unfold weak_pt_R
    rw [weak_pt_lev_union (fun x hx => (weak_pt_mem_truncPin.1
      (((mem_indepSets_iff (treeG α)).1 J.2).1 hx)).1.2) hβL]
  unfold hcE
  rw [div_eq_zero_iff]
  left
  rw [sum_congr rfl fun J _ => hW J, weak_pt_N_lin, hg,
    sum_eq_zero fun s hs => by rw [hY s hs, sub_self, mul_zero]]
  ring

lemma weak_pt_lev_trunc_union {S I : Finset (List α)} {L : ℕ} {J : Finset (List α)}
    (hJ : J ∈ indepSets (treeG α) (truncPin S L (lev L I))) :
    lev L (J ∪ lev L I) = lev L I :=
  weak_pt_lev_union (fun _ hx => (weak_pt_mem_truncPin.1
    (((mem_indepSets_iff (treeG α)).1 hJ).1 hx)).1.2) (fun _ hx => (mem_filter.1 hx).2)

/-- **Block 0** (heat §3: "Work in blocks of `L` levels … After subtracting the linear combination
of innovations in (H2), the residual is centered given the last level. On fixing that level, every
such function of the strict interior is a sum of single-site heat-bath differences with
coefficients omitting their own spin"). -/
lemma weak_pt_block0 {d : ℕ} {lamLo : ℝ} (hlo : 0 < lamLo) (S : Finset (List α))
    (lam : List α → ℝ) (hT : HeatTree d lamLo S lam) (L : ℕ)
    (a : List α → Finset (List α) → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (ha_id : ∀ β ⊆ level S L, condLev S lam L (fun J => ind [] J - occMsg S lam []) β =
      ∑ s ∈ level S L, a s (β.erase s) * condLev S lam L (Ysh S lam s) β)
    (ha_bd : ∀ β ⊆ level S L, ∀ s ∈ level S L, |a s (β.erase s)| ≤ A)
    {CB : ℝ} (hCB : 0 ≤ CB)
    (HB : ∀ T : Finset (List α), HeatTree d lamLo T lam → (∀ v ∈ T, v.length ≤ L) →
      ∀ W : Finset (List α) → ℝ, hcE T lam W = 0 →
        ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg T, W I.1 = ∑ z ∈ T, c z (I.1.erase z) * hD lam z I.1) ∧
          ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ CB * ∑ I : Cfg T, |W I.1|) :
    ∃ c0 : List α → Finset (List α) → ℝ,
      (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
        ∑ s ∈ level S L, a s ((lev L I.1).erase s) * Ysh S lam s I.1 +
          ∑ z ∈ S.filter (fun z => z.length < L), c0 z (I.1.erase z) * hD lam z I.1) ∧
      ∀ (z : List α) (J : Finset (List α)),
        |c0 z J| ≤ CB * ((2 : ℝ) ^ (∑ k ∈ range L, (d + 1) ^ k) *
          (2 + 4 * A * ((d : ℝ) + 1) ^ L)) := by
  have hlam : ∀ v ∈ S, 0 < lam v := fun v hv => hlo.trans_le (hT.lam_lo v hv)
  have hlam0 : ∀ v ∈ S, 0 ≤ lam v := fun v hv => (hlam v hv).le
  have hMW : 0 ≤ 2 + 4 * A * ((d : ℝ) + 1) ^ L := by positivity
  -- the residual is bounded
  have hRbd : ∀ J : Finset (List α), lev L J ⊆ level S L →
      |weak_pt_R S lam L a J| ≤ 2 + 4 * A * ((d : ℝ) + 1) ^ L := by
    intro J hJ
    unfold weak_pt_R
    have h1 := weak_pt_abs_g_le hlam0 J
    have h2 := weak_pt_abs_condLev_le hlam0 L (fun J => ind [] J - marg S lam []) (lev L J)
      zero_le_one (weak_pt_abs_g_le hlam0)
    have h3 : |∑ s ∈ level S L, a s ((lev L J).erase s) *
        (Ysh S lam s J - condLev S lam L (Ysh S lam s) (lev L J))| ≤
        ∑ s ∈ level S L, A * 4 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs => ?_)
      rw [abs_mul]
      refine mul_le_mul (ha_bd _ hJ s hs) ?_ (abs_nonneg _) hA
      have h4 := weak_pt_abs_Ysh_le hlam0 s J
      have h5 := weak_pt_abs_condLev_le hlam0 L (Ysh S lam s) (lev L J)
        (by norm_num : (0 : ℝ) ≤ 2) (weak_pt_abs_Ysh_le hlam0 s)
      exact (abs_sub _ _).trans (by linarith)
    rw [sum_const, nsmul_eq_mul] at h3
    have hc := weak_pt_card_level hT.card_le S L
    have h4 : ((level S L).card : ℝ) * (A * 4) ≤ ((d : ℝ) + 1) ^ L * (A * 4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    refine (weak_pt_abs3 _ _ _).trans ?_
    nlinarith
  -- for each level-`L` assignment, a block-inverse coefficient family
  have hex : ∀ β : Finset (List α), ∃ cβ : List α → Finset (List α) → ℝ,
      (∀ I : Cfg S, lev L I.1 = β →
        weak_pt_R S lam L a (I.1.filter (fun γ => γ.length < L) ∪ β) =
          ∑ z ∈ truncPin S L β, cβ z ((I.1.filter (fun γ => γ.length < L)).erase z) *
            hD lam z (I.1.filter (fun γ => γ.length < L))) ∧
      ∀ (z : List α) (J : Finset (List α)), |cβ z J| ≤ CB * ((2 : ℝ) ^
        (∑ k ∈ range L, (d + 1) ^ k) * (2 + 4 * A * ((d : ℝ) + 1) ^ L)) := by
    intro β
    by_cases hβ : ∃ I₀ : Cfg S, lev L I₀.1 = β
    · obtain ⟨I₀, rfl⟩ := hβ
      have hTT : HeatTree d lamLo (truncPin S L (lev L I₀.1)) lam :=
        weak_pt_heat_sub hT (weak_pt_truncPin_subset S _ L)
      have hTd : ∀ v ∈ truncPin S L (lev L I₀.1), v.length ≤ L := fun v hv =>
        (weak_pt_mem_truncPin.1 hv).1.2.le
      obtain ⟨c, hc_id, hc_bd⟩ := HB _ hTT hTd _ (weak_pt_center S lam hlam L a I₀)
      refine ⟨c, fun I hI => ?_, fun z J => (hc_bd z J).trans
        (mul_le_mul_of_nonneg_left ?_ hCB)⟩
      · have hmem := weak_pt_trunc_mem (L := L) I.2
        rw [hI] at hmem
        exact hc_id ⟨_, hmem⟩
      · have hW : ∀ J' : Cfg (truncPin S L (lev L I₀.1)),
            |weak_pt_R S lam L a (J'.1 ∪ lev L I₀.1)| ≤ 2 + 4 * A * ((d : ℝ) + 1) ^ L := by
          intro J'
          refine hRbd _ ?_
          rw [weak_pt_lev_trunc_union J'.2]
          exact weak_pt_lev_sub (((mem_indepSets_iff (treeG α)).1 I₀.2).1) L
        have hcard : ((indepSets (treeG α) (truncPin S L (lev L I₀.1))).card : ℝ) ≤
            (2 : ℝ) ^ (∑ k ∈ range L, (d + 1) ^ k) := by
          have h1 : (indepSets (treeG α) (truncPin S L (lev L I₀.1))).card ≤
              2 ^ (∑ k ∈ range L, (d + 1) ^ k) := by
            calc (indepSets (treeG α) (truncPin S L (lev L I₀.1))).card ≤
                  (truncPin S L (lev L I₀.1)).powerset.card := card_le_card (filter_subset _ _)
              _ = 2 ^ (truncPin S L (lev L I₀.1)).card := card_powerset _
              _ ≤ 2 ^ (∑ k ∈ range L, (d + 1) ^ k) :=
                Nat.pow_le_pow_right (by norm_num) (weak_pt_card_trunc hT.card_le S L _)
          exact_mod_cast h1
        calc ∑ I : Cfg (truncPin S L (lev L I₀.1)),
              |(fun J => weak_pt_R S lam L a (J ∪ lev L I₀.1)) I.1| ≤
              ∑ I : Cfg (truncPin S L (lev L I₀.1)), (2 + 4 * A * ((d : ℝ) + 1) ^ L) :=
              sum_le_sum fun I _ => hW I
          _ = ∑ J ∈ indepSets (treeG α) (truncPin S L (lev L I₀.1)),
              (2 + 4 * A * ((d : ℝ) + 1) ^ L) :=
              sum_coe_sort (indepSets (treeG α) (truncPin S L (lev L I₀.1)))
                (fun _ => (2 + 4 * A * ((d : ℝ) + 1) ^ L))
          _ = ((indepSets (treeG α) (truncPin S L (lev L I₀.1))).card : ℝ) *
              (2 + 4 * A * ((d : ℝ) + 1) ^ L) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcard hMW
    · refine ⟨fun _ _ => 0, fun I hI => absurd ⟨I, hI⟩ hβ, fun z J => ?_⟩
      simp only [abs_zero]
      positivity
  choose cβ hcβ using hex
  refine ⟨fun z J => cβ (lev L J) z (J.filter (fun γ => γ.length < L)), fun I => ?_,
    fun z J => (hcβ _).2 z _⟩
  obtain ⟨hIS, -⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  have hβ := weak_pt_lev_sub hIS L
  -- the (H2) identity at the actual level data
  have hid := ha_id _ hβ
  rw [occMsg_nil] at hid
  have hR : ind [] I.1 - marg S lam [] = weak_pt_R S lam L a I.1 +
      ∑ s ∈ level S L, a s ((lev L I.1).erase s) * Ysh S lam s I.1 := by
    unfold weak_pt_R
    rw [hid]
    have : ∑ s ∈ level S L, a s ((lev L I.1).erase s) *
        (Ysh S lam s I.1 - condLev S lam L (Ysh S lam s) (lev L I.1)) =
        ∑ s ∈ level S L, a s ((lev L I.1).erase s) * Ysh S lam s I.1 -
          ∑ s ∈ level S L, a s ((lev L I.1).erase s) * condLev S lam L (Ysh S lam s) (lev L I.1) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => mul_sub _ _ _
    rw [this]; ring
  have hRI : weak_pt_R S lam L a I.1 =
      weak_pt_R S lam L a (I.1.filter (fun γ => γ.length < L) ∪ lev L I.1) := by
    rw [← weak_pt_R_filter S lam L a I.1, ← weak_pt_R_filter S lam L a
      (I.1.filter (fun γ => γ.length < L) ∪ lev L I.1), weak_pt_filter_le_union]
  rw [hR, hRI, (hcβ _).1 I rfl, add_comm]
  congr 1
  refine (sum_congr rfl fun z hz => ?_).trans (sum_subset (fun z hz => mem_filter.2
    ⟨weak_pt_truncPin_subset S _ L hz, (weak_pt_mem_truncPin.1 hz).1.2⟩) fun z hz hzT => ?_)
  · have hzL : z.length < L := (weak_pt_mem_truncPin.1 hz).1.2
    have hlev : lev L (I.1.erase z) = lev L I.1 := by
      unfold lev
      rw [filter_erase]
      exact erase_eq_of_notMem fun h => absurd (mem_filter.1 h).2 hzL.ne
    show _ = cβ (lev L (I.1.erase z)) z ((I.1.erase z).filter (fun γ => γ.length < L)) *
      hD lam z I.1
    rw [hlev, filter_erase, weak_pt_hD_trunc lam hz]
  · rw [weak_pt_hD_trunc_out lam I.2 (mem_filter.1 hz).1 (mem_filter.1 hz).2 hzT, mul_zero]


/-! ### The recursion below level `L` -/

/-- **Continuation of a last-level innovation** (heat §3: "Continue each last-level innovation on
its descendant tree with the incoming parent vacant, multiplying the expansion by the vacancy
indicator of that parent"): given a representation of the root observable of the re-rooted tree
`shiftS S s`, `Y_s` is `(1 − σ_{par s})` times its transport. -/
lemma weak_pt_rec (S : Finset (List α)) (lam : List α → ℝ) {s : List α} (hs0 : s ≠ [])
    (c' : List α → Finset (List α) → ℝ)
    (hid' : ∀ I' : Cfg (shiftS S s), ind [] I'.1 - marg (shiftS S s) (shiftL lam s) [] =
      ∑ z' ∈ shiftS S s, c' z' (I'.1.erase z') * hD (shiftL lam s) z' I'.1)
    (hocc : occMsg S lam s = marg (shiftS S s) (shiftL lam s) [])
    (hDtr : ∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S s →
      hD lam (s ++ γ) J = hD (shiftL lam s) γ (J.image (fun δ => δ.drop s.length)))
    (I : Cfg S) :
    Ysh S lam s I.1 = ∑ z ∈ subtree S s, (1 - parInd s I.1) *
      c' (z.drop s.length) (((I.1 ∩ subtree S s).image (fun γ => γ.drop s.length)).erase
        (z.drop s.length)) * hD lam z I.1 := by
  obtain ⟨hIS, hII⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  rw [weak_pt_Ysh_eq S lam hs0 hII]
  by_cases hp : s ≠ [] ∧ s.dropLast ∈ I.1
  · have h1 : parInd s I.1 = 1 := if_pos hp
    simp only [h1, sub_self, zero_mul, sum_const_zero]
  · have h0 : parInd s I.1 = 0 := if_neg hp
    simp only [h0, sub_zero, one_mul]
    have h := hid' ⟨_, weak_pt_sub_mem I.2 s⟩
    simp only at h
    rw [weak_pt_ind_sub hIS s] at h
    rw [hocc, h, weak_pt_sum_shiftS]
    refine sum_congr rfl fun z hz => ?_
    congr 1
    rw [← hDtr (z.drop s.length) (I.1 ∩ subtree S s) inter_subset_right,
      weak_pt_prefix_eq (mem_filter.1 hz).2, ← weak_pt_hD_sub lam I.2 hz hp]

/-! ### The coefficient family -/

/-- The coefficient of `D_z` in the block construction (C-3 Lemma E: "a product along the route of
the (H2) block coefficients for the complete blocks above `z`, times the vacancy indicators, times
the right-inverse coefficient of the last block"): block 0 below level `L`, and below level `L` the
(H2) coefficient of the level-`L` ancestor `s = z.take L`, the vacancy indicator of its parent and
the coefficient of the re-rooted tree. -/
def weak_pt_cf (L : ℕ) (S : Finset (List α)) (a c0 : List α → Finset (List α) → ℝ)
    (c' : List α → List α → Finset (List α) → ℝ) (z : List α) (J : Finset (List α)) : ℝ :=
  if z.length < L then c0 z J
  else if z.take L ∈ S then
    a (z.take L) ((lev L J).erase (z.take L)) * ((1 - parInd (z.take L) J) *
      c' (z.take L) (z.drop L) ((J ∩ subtree S (z.take L)).image (fun γ => γ.drop L)))
  else 0

lemma weak_pt_cf_lt {L : ℕ} {S : Finset (List α)} {a c0 : List α → Finset (List α) → ℝ}
    {c' : List α → List α → Finset (List α) → ℝ} {z : List α} {J : Finset (List α)}
    (h : z.length < L) : weak_pt_cf L S a c0 c' z J = c0 z J := if_pos h

lemma weak_pt_cf_out {L : ℕ} {S : Finset (List α)} {a c0 : List α → Finset (List α) → ℝ}
    {c' : List α → List α → Finset (List α) → ℝ} {z : List α} {J : Finset (List α)}
    (h : ¬ z.length < L) (h' : z.take L ∉ S) : weak_pt_cf L S a c0 c' z J = 0 := by
  unfold weak_pt_cf; rw [if_neg h, if_neg h']

/-- Omission: the coefficient of `D_z` evaluated at `I ∖ z` (C-3 Lemma E: "coefficients from
earlier blocks omit the whole new subtree"). -/
lemma weak_pt_cf_eq {L : ℕ} (hL : 1 ≤ L) (S : Finset (List α))
    (a c0 : List α → Finset (List α) → ℝ) (c' : List α → List α → Finset (List α) → ℝ)
    (I : Finset (List α)) {z : List α} (hz : z ∈ S) (h : ¬ z.length < L) (h' : z.take L ∈ S) :
    weak_pt_cf L S a c0 c' z (I.erase z) = a (z.take L) ((lev L I).erase (z.take L)) *
      ((1 - parInd (z.take L) I) * c' (z.take L) (z.drop L)
        (((I ∩ subtree S (z.take L)).image (fun γ => γ.drop L)).erase (z.drop L))) := by
  have hzL : L ≤ z.length := not_lt.1 h
  have hsL : (z.take L).length = L := by rw [List.length_take]; exact min_eq_left hzL
  have hzs : z ∈ subtree S (z.take L) := mem_filter.2 ⟨hz, List.take_prefix _ _⟩
  unfold weak_pt_cf
  rw [if_neg h, if_pos h']
  have e1 : (lev L (I.erase z)).erase (z.take L) = (lev L I).erase (z.take L) := by
    unfold lev
    rw [filter_erase, erase_right_comm]
    refine erase_eq_of_notMem fun hm => ?_
    obtain ⟨hne, hm'⟩ := mem_erase.1 hm
    exact hne (List.take_of_length_le (mem_filter.1 hm').2.le).symm
  have e2 : parInd (z.take L) (I.erase z) = parInd (z.take L) I := by
    unfold parInd
    refine if_congr ?_ rfl rfl
    rw [mem_erase]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun he => ?_, h2⟩
      have := congrArg List.length he
      rw [List.length_dropLast, hsL] at this; omega
  have e3 := weak_pt_sub_erase (S := S) I hzs
  rw [hsL] at e3
  rw [e1, e2, e3]

/-! ### The identity -/

lemma weak_pt_ident (S : Finset (List α)) (lam : List α → ℝ) {L : ℕ} (hL : 1 ≤ L)
    (a c0 : List α → Finset (List α) → ℝ) (c' : List α → List α → Finset (List α) → ℝ)
    (h0 : ∀ I : Cfg S, ind [] I.1 - marg S lam [] =
      ∑ s ∈ level S L, a s ((lev L I.1).erase s) * Ysh S lam s I.1 +
        ∑ z ∈ S.filter (fun z => z.length < L), c0 z (I.1.erase z) * hD lam z I.1)
    (hrec : ∀ s ∈ level S L, ∀ I : Cfg S, Ysh S lam s I.1 = ∑ z ∈ subtree S s,
      (1 - parInd s I.1) * c' s (z.drop L)
        (((I.1 ∩ subtree S s).image (fun γ => γ.drop L)).erase (z.drop L)) * hD lam z I.1)
    (I : Cfg S) :
    ind [] I.1 - marg S lam [] = ∑ z ∈ S, weak_pt_cf L S a c0 c' z (I.1.erase z) * hD lam z I.1 := by
  rw [h0 I, ← sum_filter_add_sum_filter_not S (fun z => z.length < L), add_comm]
  congr 1
  · exact sum_congr rfl fun z hz => by rw [weak_pt_cf_lt (mem_filter.1 hz).2]
  · have e : ∀ z ∈ S.filter (fun z => ¬ z.length < L),
        weak_pt_cf L S a c0 c' z (I.1.erase z) * hD lam z I.1 =
          if z.take L ∈ S then a (z.take L) ((lev L I.1).erase (z.take L)) *
            ((1 - parInd (z.take L) I.1) * c' (z.take L) (z.drop L)
              (((I.1 ∩ subtree S (z.take L)).image (fun γ => γ.drop L)).erase (z.drop L))) *
            hD lam z I.1 else 0 := by
      intro z hz
      obtain ⟨hzS, hzL⟩ := mem_filter.1 hz
      split_ifs with h
      · rw [weak_pt_cf_eq hL S a c0 c' I.1 hzS hzL h]
      · rw [weak_pt_cf_out hzL h, zero_mul]
    rw [sum_congr rfl e, weak_pt_sum_fiber S _ L (fun z hz => not_lt.1 (mem_filter.1 hz).2)]
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨hsS, hsL⟩ := mem_filter.1 hs
    have hfib : (S.filter (fun z => ¬ z.length < L)).filter (fun z => s <+: z) =
        subtree S s := by
      ext z; simp only [subtree, mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by have := h2.length_le; omega⟩, h2⟩
    rw [hrec s hs I, mul_sum, hfib]
    refine sum_congr rfl fun z hz => ?_
    have htake : z.take L = s := by
      have := List.prefix_iff_eq_take.1 (mem_filter.1 hz).2
      rw [hsL] at this; exact this.symm
    rw [htake]; ring

/-! ### The `ℓ^b` level estimate -/

lemma weak_pt_term_le {d : ℝ} (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) {L k : ℕ} (hk : L ≤ k)
    (A P X : ℝ) (hP : |P| ≤ 1) :
    (d⁻¹) ^ k * |d ^ k * (A * (P * X))| ^ b ≤
      (d⁻¹) ^ L * |d ^ L * A| ^ b * ((d⁻¹) ^ (k - L) * |d ^ (k - L) * X| ^ b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left, pow_add, pow_add]
  have e : |d ^ L * d ^ m * (A * (P * X))| = |d ^ L * A| * (|P| * |d ^ m * X|) := by
    rw [← abs_mul, ← abs_mul]; congr 1; ring
  rw [e, Real.mul_rpow (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hPb : |P| ^ b ≤ 1 := Real.rpow_le_one (abs_nonneg _) hP hb
  have h1 : 0 ≤ |d ^ L * A| ^ b := Real.rpow_nonneg (abs_nonneg _) _
  have h2 : 0 ≤ |d ^ m * X| ^ b := Real.rpow_nonneg (abs_nonneg _) _
  have h3 : 0 ≤ (d⁻¹) ^ L * (d⁻¹) ^ m := by positivity
  calc (d⁻¹) ^ L * (d⁻¹) ^ m * (|d ^ L * A| ^ b * (|P| ^ b * |d ^ m * X| ^ b)) ≤
        (d⁻¹) ^ L * (d⁻¹) ^ m * (|d ^ L * A| ^ b * (1 * |d ^ m * X| ^ b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPb h2) h1) h3
    _ = _ := by ring

lemma weak_pt_lb {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb2 : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) {L : ℕ}
    (hL : 1 ≤ L) {CR C B₀ : ℝ} (hCRL : CR ≤ (d : ℝ) ^ (ε * L)) (hB₀ : 0 ≤ B₀)
    (hC : (d : ℝ) ^ L * B₀ + ((d : ℝ) + 1) ^ L * ((d : ℝ) ^ L * B₀) ^ b ≤ C)
    (hα : Fintype.card α ≤ d + 1) (S : Finset (List α)) (a c0 : List α → Finset (List α) → ℝ)
    (c' : List α → List α → Finset (List α) → ℝ)
    (hc0 : ∀ z J, |c0 z J| ≤ B₀)
    (ha_lb : ∀ β ⊆ level S L, ∑ s ∈ level S L,
      ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s (β.erase s)| ^ b ≤ CR)
    (hc'_lb : ∀ s ∈ level S L, ∀ (I' : Cfg (shiftS S s)) (k : ℕ), ∑ z ∈ level (shiftS S s) k,
      ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c' s z (I'.1.erase z)| ^ b ≤ C * (d : ℝ) ^ (b * ε * k))
    (I : Cfg S) (k : ℕ) :
    ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * weak_pt_cf L S a c0 c' z (I.1.erase z)| ^ b ≤
      C * (d : ℝ) ^ (b * ε * k) := by
  have hd0 : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                               linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hb0 : 0 ≤ b := by linarith
  have hB₁ : 0 ≤ (d : ℝ) ^ L * B₀ := by positivity
  have hC0 : 0 ≤ C := le_trans (by positivity) hC
  obtain ⟨hIS, -⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  by_cases hk : k < L
  · have hterm : ∀ z ∈ level S k, ((d : ℝ)⁻¹) ^ k *
        |(d : ℝ) ^ k * weak_pt_cf L S a c0 c' z (I.1.erase z)| ^ b ≤ ((d : ℝ) ^ L * B₀) ^ b := by
      intro z hz
      have hzk : z.length = k := (mem_filter.1 hz).2
      rw [weak_pt_cf_lt (by omega)]
      have h1 : |(d : ℝ) ^ k * c0 z (I.1.erase z)| ≤ (d : ℝ) ^ L * B₀ := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul (pow_le_pow_right₀ hd1 hk.le) (hc0 _ _) (abs_nonneg _) (by positivity)
      have h2 : ((d : ℝ)⁻¹) ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd1)
      calc ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c0 z (I.1.erase z)| ^ b ≤
            1 * ((d : ℝ) ^ L * B₀) ^ b :=
            mul_le_mul h2 (Real.rpow_le_rpow (abs_nonneg _) h1 hb0) (by positivity) zero_le_one
        _ = _ := one_mul _
    calc _ ≤ ∑ z ∈ level S k, ((d : ℝ) ^ L * B₀) ^ b := sum_le_sum hterm
      _ = ((level S k).card : ℝ) * ((d : ℝ) ^ L * B₀) ^ b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) + 1) ^ L * ((d : ℝ) ^ L * B₀) ^ b := by
          refine mul_le_mul_of_nonneg_right ((weak_pt_card_level hα S k).trans ?_)
            (by positivity)
          exact pow_le_pow_right₀ (by linarith) hk.le
      _ ≤ C := by linarith
      _ ≤ C * (d : ℝ) ^ (b * ε * k) :=
          le_mul_of_one_le_right hC0 (Real.one_le_rpow hd1 (by positivity))
  · have hkL : L ≤ k := not_lt.1 hk
    have hterm : ∀ z ∈ level S k, ((d : ℝ)⁻¹) ^ k *
        |(d : ℝ) ^ k * weak_pt_cf L S a c0 c' z (I.1.erase z)| ^ b =
        if z.take L ∈ S then ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k *
          (a (z.take L) ((lev L I.1).erase (z.take L)) * ((1 - parInd (z.take L) I.1) *
            c' (z.take L) (z.drop L) (((I.1 ∩ subtree S (z.take L)).image
              (fun γ => γ.drop L)).erase (z.drop L))))| ^ b else 0 := by
      intro z hz
      obtain ⟨hzS, hzk⟩ := mem_filter.1 hz
      have hzL : ¬ z.length < L := by omega
      split_ifs with h
      · rw [weak_pt_cf_eq hL S a c0 c' I.1 hzS hzL h]
      · rw [weak_pt_cf_out hzL h, mul_zero, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [sum_congr rfl hterm, weak_pt_sum_fiber S (level S k) L
      (fun z hz => by rw [(mem_filter.1 hz).2]; exact hkL)]
    have hper : ∀ s ∈ level S L, ∑ z ∈ (level S k).filter (fun z => s <+: z),
        ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * (a (z.take L) ((lev L I.1).erase (z.take L)) *
          ((1 - parInd (z.take L) I.1) * c' (z.take L) (z.drop L)
            (((I.1 ∩ subtree S (z.take L)).image (fun γ => γ.drop L)).erase (z.drop L))))| ^ b ≤
        ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s ((lev L I.1).erase s)| ^ b *
          (C * (d : ℝ) ^ (b * ε * ((k - L : ℕ) : ℝ))) := by
      intro s hs
      have hsL : s.length = L := (mem_filter.1 hs).2
      have hmem : (I.1 ∩ subtree S s).image (fun γ => γ.drop L) ∈
          indepSets (treeG α) (shiftS S s) := by
        have := weak_pt_sub_mem I.2 s; rwa [hsL] at this
      have hπ : |1 - parInd s I.1| ≤ 1 := by unfold parInd; split_ifs <;> norm_num
      calc _ = ∑ z ∈ (level S k).filter (fun z => s <+: z), ((d : ℝ)⁻¹) ^ k *
            |(d : ℝ) ^ k * (a s ((lev L I.1).erase s) * ((1 - parInd s I.1) *
              c' s (z.drop L) (((I.1 ∩ subtree S s).image (fun γ => γ.drop L)).erase
                (z.drop L))))| ^ b := by
            refine sum_congr rfl fun z hz => ?_
            have htake : z.take L = s := by
              have := List.prefix_iff_eq_take.1 (mem_filter.1 hz).2
              rw [hsL] at this; exact this.symm
            rw [htake]
        _ ≤ ∑ z ∈ (level S k).filter (fun z => s <+: z),
            ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s ((lev L I.1).erase s)| ^ b *
              (((d : ℝ)⁻¹) ^ (k - L) * |(d : ℝ) ^ (k - L) * c' s (z.drop L)
                (((I.1 ∩ subtree S s).image (fun γ => γ.drop L)).erase (z.drop L))| ^ b) :=
            sum_le_sum fun z _ => weak_pt_term_le hd0 hb0 hkL _ _ _ hπ
        _ = ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s ((lev L I.1).erase s)| ^ b *
            ∑ z' ∈ level (shiftS S s) (k - L), ((d : ℝ)⁻¹) ^ (k - L) *
              |(d : ℝ) ^ (k - L) * c' s z'
                (((I.1 ∩ subtree S s).image (fun γ => γ.drop L)).erase z')| ^ b := by
            rw [← mul_sum, weak_pt_sum_level_shift S hsL hkL]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hc'_lb s hs ⟨_, hmem⟩ (k - L)) (by positivity)
    calc _ ≤ ∑ s ∈ level S L, ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s ((lev L I.1).erase s)| ^ b *
          (C * (d : ℝ) ^ (b * ε * ((k - L : ℕ) : ℝ))) := sum_le_sum hper
      _ = (∑ s ∈ level S L, ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s ((lev L I.1).erase s)| ^ b) *
          (C * (d : ℝ) ^ (b * ε * ((k - L : ℕ) : ℝ))) := (sum_mul _ _ _).symm
      _ ≤ CR * (C * (d : ℝ) ^ (b * ε * ((k - L : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (ha_lb _ (weak_pt_lev_sub hIS L)) (by positivity)
      _ ≤ (d : ℝ) ^ (b * ε * L) * (C * (d : ℝ) ^ (b * ε * ((k - L : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (hCRL.trans ?_) (by positivity)
          refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
          have : 0 ≤ ε * (L : ℝ) := by positivity
          nlinarith
      _ = C * (d : ℝ) ^ (b * ε * k) := by
          rw [mul_left_comm, ← Real.rpow_add hd0]
          congr 2
          push_cast [hkL]
          ring

/-! ### The pointwise estimate -/

lemma weak_pt_theta_split (f : ℕ → List α → ℝ) {L : ℕ} (hL : 0 < L) (z : List α)
    (hz : L ≤ z.length) :
    ∑ t ∈ range (L * (z.length / L)), f (L * (t / L + 1)) (z.take t) =
      ∑ t ∈ range L, f L ((z.take L).take t) +
        ∑ t ∈ range (L * ((z.drop L).length / L)),
          f (L + L * (t / L + 1)) (z.take L ++ (z.drop L).take t) := by
  rw [List.length_drop, Nat.div_eq_sub_div hL hz, mul_add, mul_one, add_comm (L * _) L,
    sum_range_add]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have htL := mem_range.1 ht
    rw [Nat.div_eq_of_lt htL, zero_add, mul_one, List.take_take, min_eq_left htL.le]
  · refine sum_congr rfl fun t _ => ?_
    have h1 : (L + t) / L = t / L + 1 := by rw [add_comm]; exact Nat.add_div_right t hL
    have hlen : (z.take L).length = L := by rw [List.length_take]; exact min_eq_left hz
    have h2 : z.take (L + t) = z.take L ++ (z.drop L).take t := by
      have := List.take_length_add_append (l₁ := z.take L) (l₂ := z.drop L) t
      rwa [List.take_append_drop, hlen] at this
    rw [h1, h2]
    congr 1
    ring

lemma weak_pt_pw_combine {d : ℝ} (hd1 : 1 < d) {ε CR C K A B B' : ℝ} {L m : ℕ}
    (hCR : CR ≤ d ^ (ε * L)) (hC : 0 ≤ C) (hK : 0 ≤ K) (hB : B' ≤ B) {x y P : ℝ}
    (hx : |x| ≤ CR * (d⁻¹) ^ L * Real.exp (K * A))
    (hy : |y| ≤ C * d ^ (-(1 - ε) * (m : ℝ)) * Real.exp (K * B')) (hP : |P| ≤ 1) :
    |x * (P * y)| ≤ C * d ^ (-(1 - ε) * ((L + m : ℕ) : ℝ)) * Real.exp (K * (A + B)) := by
  have hd0 : 0 < d := by linarith
  rw [abs_mul, abs_mul]
  have hy0 : 0 ≤ |y| := abs_nonneg _
  have hxy : |x| * (|P| * |y|) ≤ |x| * |y| :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hy0 hP) (abs_nonneg _)
  refine hxy.trans ?_
  have hexpB : Real.exp (K * B') ≤ Real.exp (K * B) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hB hK)
  have hy' : |y| ≤ C * d ^ (-(1 - ε) * (m : ℝ)) * Real.exp (K * B) :=
    hy.trans (mul_le_mul_of_nonneg_left hexpB (by positivity))
  have hx' : |x| ≤ d ^ (ε * L) * (d⁻¹) ^ L * Real.exp (K * A) :=
    hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR (by positivity))
      (by positivity))
  calc |x| * |y| ≤ (d ^ (ε * L) * (d⁻¹) ^ L * Real.exp (K * A)) *
        (C * d ^ (-(1 - ε) * (m : ℝ)) * Real.exp (K * B)) :=
        mul_le_mul hx' hy' hy0 (by positivity)
    _ = C * (d ^ (ε * L) * (d⁻¹) ^ L * d ^ (-(1 - ε) * (m : ℝ))) *
        (Real.exp (K * A) * Real.exp (K * B)) := by ring
    _ = C * d ^ (-(1 - ε) * ((L + m : ℕ) : ℝ)) * Real.exp (K * (A + B)) := by
        congr 1
        · congr 1
          rw [inv_pow, ← Real.rpow_natCast d L, ← Real.rpow_neg hd0.le, ← Real.rpow_add hd0,
            ← Real.rpow_add hd0]
          congr 1; push_cast; ring
        · rw [← Real.exp_add, mul_add]

lemma weak_pt_pw {d : ℕ} (hd : 2 ≤ d) {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) {L : ℕ} (hL : 1 ≤ L)
    {CR C B₀ : ℝ} (hCRL : CR ≤ (d : ℝ) ^ (ε * L))
    (hC : (d : ℝ) ^ L * B₀ ≤ C) (hC0 : 0 ≤ C)
    (S : Finset (List α)) (lam : List α → ℝ) (a c0 : List α → Finset (List α) → ℝ)
    (c' : List α → List α → Finset (List α) → ℝ)
    (hc0 : ∀ z J, |c0 z J| ≤ B₀)
    (ha_rough : ∀ β ⊆ level S L, ∀ s ∈ level S L, |a s (β.erase s)| ≤ CR * ((d : ℝ)⁻¹) ^ L *
      Real.exp (K * ∑ t ∈ range L, thetaInf d S lam L (s.take t)))
    (hc'_pw : ∀ s ∈ level S L, ∀ (I' : Cfg (shiftS S s)), ∀ z ∈ shiftS S s,
      |c' s z (I'.1.erase z)| ≤ C * (d : ℝ) ^ (-(1 - ε) * z.length) *
        Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
          thetaInf d (shiftS S s) (shiftL lam s) (L * (t / L + 1)) (z.take t)))
    (hθ : ∀ s ∈ level S L, ∀ (l' : ℕ) (v' : List α),
      thetaInf d (shiftS S s) (shiftL lam s) l' v' ≤ thetaInf d S lam (L + l') (s ++ v'))
    (I : Cfg S) (z : List α) (hz : z ∈ S) :
    |weak_pt_cf L S a c0 c' z (I.1.erase z)| ≤ C * (d : ℝ) ^ (-(1 - ε) * z.length) *
      Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
        thetaInf d S lam (L * (t / L + 1)) (z.take t)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  obtain ⟨hIS, -⟩ := (mem_indepSets_iff (treeG α)).1 I.2
  by_cases hzL : z.length < L
  · rw [weak_pt_cf_lt hzL, Nat.div_eq_of_lt hzL, mul_zero, sum_range_zero, mul_zero,
      Real.exp_zero, mul_one]
    have hexp : (d : ℝ) ^ (-(L : ℝ)) ≤ (d : ℝ) ^ (-(1 - ε) * z.length) := by
      refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
      have h1 : (z.length : ℝ) < L := by exact_mod_cast hzL
      have h2 : (0 : ℝ) ≤ z.length := Nat.cast_nonneg _
      nlinarith
    have hBe : B₀ = (d : ℝ) ^ L * B₀ * (d : ℝ) ^ (-(L : ℝ)) := by
      rw [Real.rpow_neg hd0.le, Real.rpow_natCast]
      field_simp
    calc |c0 z (I.1.erase z)| ≤ B₀ := hc0 _ _
      _ = (d : ℝ) ^ L * B₀ * (d : ℝ) ^ (-(L : ℝ)) := hBe
      _ ≤ C * (d : ℝ) ^ (-(1 - ε) * z.length) :=
          mul_le_mul hC hexp (by positivity) hC0
  · by_cases hts : z.take L ∈ S
    · rw [weak_pt_cf_eq hL S a c0 c' I.1 hz hzL hts]
      have hzL' : L ≤ z.length := not_lt.1 hzL
      have hsL : (z.take L).length = L := by rw [List.length_take]; exact min_eq_left hzL'
      have hs : z.take L ∈ level S L := mem_filter.2 ⟨hts, hsL⟩
      have hmem : (I.1 ∩ subtree S (z.take L)).image (fun γ => γ.drop L) ∈
          indepSets (treeG α) (shiftS S (z.take L)) := by
        have := weak_pt_sub_mem I.2 (z.take L); rwa [hsL] at this
      have hz' : z.drop L ∈ shiftS S (z.take L) :=
        weak_pt_mem_shiftS.2 (by rw [List.take_append_drop]; exact hz)
      have hx := ha_rough _ (weak_pt_lev_sub hIS L) _ hs
      have hy := hc'_pw _ hs ⟨_, hmem⟩ _ hz'
      have hπ : |1 - parInd (z.take L) I.1| ≤ 1 := by unfold parInd; split_ifs <;> norm_num
      have hB : ∑ t ∈ range (L * ((z.drop L).length / L)),
          thetaInf d (shiftS S (z.take L)) (shiftL lam (z.take L)) (L * (t / L + 1))
            ((z.drop L).take t) ≤
          ∑ t ∈ range (L * ((z.drop L).length / L)),
            thetaInf d S lam (L + L * (t / L + 1)) (z.take L ++ (z.drop L).take t) :=
        sum_le_sum fun t _ => hθ _ hs _ _
      have hzlen : z.length = L + (z.drop L).length := by rw [List.length_drop]; omega
      rw [weak_pt_theta_split (fun l v => thetaInf d S lam l v) (by omega) z hzL', hzlen]
      exact weak_pt_pw_combine (by linarith) hCRL hC0 hK hB hx hy hπ
    · rw [weak_pt_cf_out hzL hts, abs_zero]
      positivity

/-! ### Constants and the induction -/

lemma weak_pt_choose_L {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (CR : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → CR ≤ (d : ℝ) ^ (ε * L) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  obtain ⟨N, hN⟩ := exists_nat_gt (CR / (ε * Real.log d))
  refine ⟨N + 1, by omega, fun L hL => ?_⟩
  rw [Real.rpow_def_of_pos (by linarith)]
  have hLN : (N : ℝ) + 1 ≤ L := by exact_mod_cast hL
  have hεl : 0 < ε * Real.log d := mul_pos hε hlog
  rw [div_lt_iff₀ hεl] at hN
  have h1 : CR ≤ Real.log d * (ε * L) := by nlinarith
  linarith [Real.add_one_le_exp (Real.log d * (ε * L))]

lemma weak_pt_coef_bd {d : ℝ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 ≤ b) {L : ℕ} {x CR : ℝ}
    (h : (d⁻¹) ^ L * |d ^ L * x| ^ b ≤ CR) : |x| ≤ 1 + CR := by
  have hd0 : 0 < d := by linarith
  have hdL : 0 < d ^ L := by positivity
  have hxy : |x| = (d⁻¹) ^ L * |d ^ L * x| := by
    rw [abs_mul, abs_of_pos hdL, inv_pow, ← mul_assoc, inv_mul_cancel₀ hdL.ne', one_mul]
  have hCR : 0 ≤ CR := le_trans (by positivity) h
  have hdi : 0 ≤ (d⁻¹) ^ L := by positivity
  have hdi1 : (d⁻¹) ^ L ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd)
  rcases le_or_gt |d ^ L * x| 1 with h1 | h1
  · rw [hxy]
    have := mul_le_mul hdi1 h1 (abs_nonneg _) zero_le_one
    linarith
  · have h2 : |d ^ L * x| ≤ |d ^ L * x| ^ b := Real.self_le_rpow_of_one_le h1.le hb
    rw [hxy]
    have := mul_le_mul_of_nonneg_left h2 hdi
    linarith

/-- The constant of block 0 (`C_B` times the number of configurations of a block times the bound
of the residual). -/
def weak_pt_B0 (d L : ℕ) (CB CR : ℝ) : ℝ :=
  CB * ((2 : ℝ) ^ (∑ k ∈ range L, (d + 1) ^ k) * (2 + 4 * (1 + CR) * ((d : ℝ) + 1) ^ L))

/-- The constant `C` of `weak_pt` (chosen after `L`). -/
def weak_pt_C (d L : ℕ) (b CB CR : ℝ) : ℝ :=
  (d : ℝ) ^ L * weak_pt_B0 d L CB CR + ((d : ℝ) + 1) ^ L * ((d : ℝ) ^ L * weak_pt_B0 d L CB CR) ^ b

lemma weak_pt_B0_nonneg {d L : ℕ} {CB CR : ℝ} (hCB : 0 ≤ CB) (hCR : 0 ≤ CR) :
    0 ≤ weak_pt_B0 d L CB CR := by
  unfold weak_pt_B0; positivity

lemma weak_pt_C_nonneg {d L : ℕ} {b CB CR : ℝ} (hCB : 0 ≤ CB) (hCR : 0 ≤ CR) :
    0 ≤ weak_pt_C d L b CB CR := by
  have := weak_pt_B0_nonneg (d := d) (L := L) hCB hCR
  unfold weak_pt_C; positivity

/-- The three conclusions of `weak_pt` for one coefficient family (verbatim the conjuncts of the
frozen statement). -/
def weak_pt_Spec (d : ℕ) (b ε K C : ℝ) (L : ℕ) (S : Finset (List α)) (lam : List α → ℝ)
    (c : List α → Finset (List α) → ℝ) : Prop :=
  (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
    ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
  (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
    ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
      C * (d : ℝ) ^ (b * ε * k)) ∧
  (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
    C * (d : ℝ) ^ (-(1 - ε) * z.length) *
      Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
        thetaInf d S lam (L * (t / L + 1)) (z.take t)))

/-- **The induction on the depth.** All constants are fixed before the induction. -/
lemma weak_pt_main {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) {b : ℝ} (hb2 : 2 ≤ b)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) {L : ℕ} (hL1 : 1 ≤ L) {CR : ℝ} (hCR : 0 ≤ CR)
    (hCRL : CR ≤ (d : ℝ) ^ (ε * L)) {CB : ℝ} (hCB : 0 ≤ CB)
    (HR : ∀ (S : Finset (List α)) (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ l : ℕ,
      ∃ a : List α → Finset (List α) → ℝ,
        (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
          ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
        (∀ β ⊆ level S l, ∑ s ∈ level S l,
          ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ CR) ∧
        (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ CR * ((d : ℝ)⁻¹) ^ l *
          Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))))
    (HB : ∀ (S : Finset (List α)) (lam : List α → ℝ), HeatTree d lamLo S lam →
      (∀ v ∈ S, v.length ≤ L) → ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
        ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ CB * ∑ I : Cfg S, |W I.1|)
    (Hrr : ∀ (S : Finset (List α)) (lam : List α → ℝ) (v : List α),
      (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
        HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
      (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
      (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
        hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))))
    (n : ℕ) : ∀ (S : Finset (List α)) (lam : List α → ℝ), HeatTree d lamLo S lam →
      (∀ v ∈ S, v.length < n) → ∃ c, weak_pt_Spec d b ε K (weak_pt_C d L b CB CR) L S lam c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S lam hT hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hB₀ := weak_pt_B0_nonneg (d := d) (L := L) hCB hCR
  have hC0 := weak_pt_C_nonneg (d := d) (L := L) (b := b) hCB hCR
  obtain ⟨a, ha_id, ha_lb, ha_rough⟩ := HR S lam hT L
  have ha_bd : ∀ β ⊆ level S L, ∀ s ∈ level S L, |a s (β.erase s)| ≤ 1 + CR :=
    fun β hβ s hs => weak_pt_coef_bd hd1 hb1 ((single_le_sum
      (f := fun s => ((d : ℝ)⁻¹) ^ L * |(d : ℝ) ^ L * a s (β.erase s)| ^ b)
      (fun s _ => by positivity) hs).trans (ha_lb β hβ))
  obtain ⟨c0, hc0_id, hc0_bd⟩ := weak_pt_block0 hlo S lam hT L a
    (by linarith : (0 : ℝ) ≤ 1 + CR) ha_id ha_bd hCB (fun T hTT hTd W hW => HB T lam hTT hTd W hW)
  have hc0 : ∀ z J, |c0 z J| ≤ weak_pt_B0 d L CB CR := hc0_bd
  -- the induction hypothesis on the re-rooted subtrees of the level-`L` sites
  have hex : ∀ s : List α, ∃ c' : List α → Finset (List α) → ℝ, s ∈ level S L →
      weak_pt_Spec d b ε K (weak_pt_C d L b CB CR) L (shiftS S s) (shiftL lam s) c' := by
    intro s
    by_cases hs : s ∈ level S L
    · have hsL : s.length = L := (mem_filter.1 hs).2
      have hsn : L < n := hsL ▸ hn s (mem_filter.1 hs).1
      obtain ⟨c', hc'⟩ := ih (n - L) (by omega) (shiftS S s) (shiftL lam s)
        ((Hrr S lam s).1 d lamLo hT) (fun v hv => by
          have := hn _ (weak_pt_mem_shiftS.1 hv)
          rw [List.length_append, hsL] at this; omega)
      exact ⟨c', fun _ => hc'⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hs⟩
  choose c' hc' using hex
  have hsL : ∀ s ∈ level S L, s.length = L := fun s hs => (mem_filter.1 hs).2
  have hrec : ∀ s ∈ level S L, ∀ I : Cfg S, Ysh S lam s I.1 = ∑ z ∈ subtree S s,
      (1 - parInd s I.1) * c' s (z.drop L)
        (((I.1 ∩ subtree S s).image (fun γ => γ.drop L)).erase (z.drop L)) * hD lam z I.1 := by
    intro s hs I
    have hs0 : s ≠ [] := by
      intro h; have := hsL s hs; rw [h] at this; simp at this; omega
    have hocc : occMsg S lam s = marg (shiftS S s) (shiftL lam s) [] := by
      have := (Hrr S lam s).2.1 []
      rw [List.append_nil] at this
      rw [this, occMsg_nil]
    have := weak_pt_rec S lam hs0 (c' s) (hc' s hs).1 hocc (Hrr S lam s).2.2 I
    rw [hsL s hs] at this
    exact this
  have hθ : ∀ s ∈ level S L, ∀ (l' : ℕ) (v' : List α),
      thetaInf d (shiftS S s) (shiftL lam s) l' v' ≤ thetaInf d S lam (L + l') (s ++ v') := by
    intro s hs l' v'
    have := weak_pt_thetaInf_shift d S lam s l' v' (fun T γ => (Hrr T lam s).2.1 γ)
    rwa [hsL s hs] at this
  have hCle : (d : ℝ) ^ L * weak_pt_B0 d L CB CR ≤ weak_pt_C d L b CB CR := by
    unfold weak_pt_C
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨weak_pt_cf L S a c0 c', ?_, ?_, ?_⟩
  · exact weak_pt_ident S lam hL1 a c0 c' hc0_id hrec
  · exact weak_pt_lb hd hb2 hε hL1 hCRL hB₀ le_rfl hT.card_le S a c0 c' hc0 ha_lb
      (fun s hs => (hc' s hs).2.1)
  · exact weak_pt_pw hd hε hK hL1 hCRL hCle hC0 S lam a c0 c' hc0 ha_rough
      (fun s hs => (hc' s hs).2.2) hθ

end Helpers

/-- **The weak descent with its pointwise bound** (node `weak_pt`; v2; verbatim restatement of the
frozen statement), from the frozen statements `h2r` (`H_h2r`), `block_inv` (`H_block_inv`) and
`reroot` (`H_reroot`, at `α : Type`). heat.md §3: "Work in blocks of `L` levels, first
marginalizing all descendants of the last level. After subtracting the linear combination of
innovations in (H2), the residual is centered given the last level … Continue each last-level
innovation on its descendant tree with the incoming parent vacant, multiplying the expansion by
the vacancy indicator of that parent … Choose `L` large enough to absorb this constant in
`d^{εL}`"; C-3 Lemma E: "The coefficient of `D_z` is a product along the route of the (H2) block
coefficients for the complete blocks above `z`, times the vacancy indicators (each at most 1),
times the right-inverse coefficient `C(L)` of the last block. Each block coefficient is at most …,
by Corollary R in the block tree. Its observation level is the block's last level." -/
theorem weak_pt
    (H_h2r : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))))
    (H_block_inv : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → (∀ v ∈ S, v.length ≤ L) →
          ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
            ∃ c : List α → Finset (List α) → ℝ,
              (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
              ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ C * ∑ I : Cfg S, |W I.1|)
    (H_reroot : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α),
      (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
        HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
      (∀ f : Finset (List α) → ℝ,
        hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
          hcE (shiftS S v) (shiftL lam v) f) ∧
      (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
      (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
        hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)) ∧
            (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
              C * (d : ℝ) ^ (-(1 - ε) * z.length) *
                Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
                  thetaInf d S lam (L * (t / L + 1)) (z.take t))) := by
  obtain ⟨ρ, hρ, Hh2r⟩ := H_h2r hd hlo
  refine ⟨ρ, hρ, fun b hb2 hbρ => ?_⟩
  obtain ⟨h₀, CR, K, hCR, hK, HR⟩ := Hh2r b hb2 hbρ
  refine ⟨K, hK, fun ε hε => ?_⟩
  obtain ⟨L₀, hL₀1, hL₀⟩ := weak_pt_choose_L hd hε CR
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨CB, hCB, HB⟩ := H_block_inv hd hlo L
  refine ⟨weak_pt_C d L b CB CR, weak_pt_C_nonneg hCB hCR, fun α _ _ S lam hT => ?_⟩
  exact weak_pt_main hd hlo hb2 hK hε (hL₀1.trans hL) hCR (hL₀ L hL) hCB
    (fun S lam hT l => by
      obtain ⟨a, h1, h2, -, h4⟩ := HR α S lam hT l
      exact ⟨a, h1, h2, h4⟩)
    (fun S lam hT hdep W hW => HB α S lam hT hdep W hW)
    (fun S lam v => ⟨(H_reroot S lam v).1, (H_reroot S lam v).2.2.1, (H_reroot S lam v).2.2.2⟩)
    (S.sup List.length + 1) S lam hT
    (fun v hv => Nat.lt_succ_of_le (le_sup (f := List.length) hv))

end CritFPTAS.SCHeat.N

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **The weak descent with its pointwise bound** (node `weak_pt`), under the name requested by the
prover task: the implication from the frozen statements `h2r`, `block_inv`, `reroot` (explicit
hypotheses, verbatim) to the frozen statement of `CritFPTAS.SCHeat.weak_pt`; proof
`CritFPTAS.SCHeat.N.weak_pt`. heat.md §3 and C-3 Lemma E (see `N.weak_pt`). -/
theorem weak_pt_proof
    (H_h2r : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
              ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
            (∀ β ⊆ level S l, ∑ s ∈ level S l,
              ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
                Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                  K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
            (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
              Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))))
    (H_block_inv : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
        (lam : List α → ℝ), HeatTree d lamLo S lam → (∀ v ∈ S, v.length ≤ L) →
          ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
            ∃ c : List α → Finset (List α) → ℝ,
              (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
              ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ C * ∑ I : Cfg S, |W I.1|)
    (H_reroot : ∀ {α : Type} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α),
      (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
        HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
      (∀ f : Finset (List α) → ℝ,
        hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
          hcE (shiftS S v) (shiftL lam v) f) ∧
      (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
      (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
        hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)) ∧
            (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
              C * (d : ℝ) ^ (-(1 - ε) * z.length) *
                Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
                  thetaInf d S lam (L * (t / L + 1)) (z.take t))) :=
  N.weak_pt H_h2r H_block_inv H_reroot hd hlo

end CritFPTAS.SCHeat
