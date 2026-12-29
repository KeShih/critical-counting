import CritFPTAS.SCCubeDefsPlace

/-!
# SNCUBE round 1, node B20-REDUCE: `PlacementSys.b20_of_small`

Workstream `sncube`; design log `reports/SCCUBE-design.md` §10 (node 10, `may_assume`:
`partSum_split`).  Frozen statement: `SCCubePlace.lean:86`
(`CritFPTAS.SCCube.PlacementSys.b20_of_small`).

Source (`proof/placement.md:21–22, 27–31`): "Put in a set `𝓑` all items meeting a site with
`q_i > δ`, so `Σ_{C∈𝓑} v_C ≤ Q/δ`. … Fix the selected items in `𝓑`. The remaining items are
deleted only by `X` and the supports of these selected items. The lost linear terms therefore cost
at most `Q/δ + δ|X| + δ Σ_selected |S_C|` relative to the full linear sum. The last term is paid by
using `v_C` for the selected items, whose set sum is bounded by `exp(Q/δ)`."

Proof.  `𝓑 = heavy = {C : ∃ i ∈ S_C, q_i > δ}` (`q` the loads of the whole list).  The split
`h_split` with `L = univ ∖ Del`, `B = 𝓑` writes `Z = Σ_{B'} (∏_{B'} a) Z(A(B'))`.  Every item of
`A(B')` avoids `𝓑`, so its loads are `≤ δ` at every site (`load_le_of_light`) and `hsmall` applies.
The linear terms lost from `Re Σ_C a_C` (`re_sum_le`) are the items of `𝓑` (`Σ v ≤ Q/δ`,
`heavy_sum_le`), the deleted light items (each meets `X` at a light site: `≤ δ|X|`) and the light
items conflicting with some `C' ∈ B'` (each meets `S_{C'}` at a light site: `≤ δ Σ_{B'} |S_C|`)
(`lost_le`).  `Q(A(B')) ≤ Q(univ)` (`Qsum_le_univ`).  The factor `e^{δ|S_C|} w_C ≤ v_C` (`δ ≤ η`),
and `Σ_{B' ⊆ 𝓑} ∏_{B'} v = ∏_{𝓑} (1 + v) ≤ exp(Σ_𝓑 v) ≤ exp(Q/δ)` (`Finset.prod_one_add`,
`Real.prod_one_add_le_exp_sum`, as in `TieData.m2_class1`).  Total `(4 + 2/δ) Q + δ|X|`.

Contents: `PlacementSys.b20_of_small_node` (template signature of
`plan/SCCubeNodeTemplates.lean`: frozen binders, then `h_split` = `partSum_split` at the same
weights) and `PlacementSys.b20_of_small_proof` (the implication from the frozen statement of
`partSum_split`, as an explicit hypothesis quantified over all weights, to the frozen statement of
`b20_of_small`).  Imports only the sorry-free `SCCubeDefsPlace`.  Helpers live in
`CritFPTAS.SCCube.N_b20_of_small`.
-/

namespace CritFPTAS.SCCube

open Finset

namespace N_b20_of_small

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

/-! ### Elementary facts on `v_C`, loads and `Q` -/

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
theorem vw_nonneg {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (C : Item) :
    0 ≤ S.vw η w C :=
  mul_nonneg (Real.exp_pos _).le (hw0 C)

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
theorem le_vw {η : ℝ} (hη : 0 ≤ η) {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (C : Item) :
    w C ≤ S.vw η w C := by
  unfold PlacementSys.vw
  have : 1 ≤ Real.exp (η * (S.supp C).card) := Real.one_le_exp (by positivity)
  nlinarith [hw0 C]

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
/-- The load as a sum over the whole sublist with an indicator. -/
theorem load_eq (η : ℝ) (w : Item → ℝ) (L : Finset Item) (i : Site) :
    S.load η w L i = ∑ C ∈ L, if i ∈ S.supp C then S.vw η w C else 0 := by
  unfold PlacementSys.load
  rw [Finset.sum_filter]

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
theorem ite_vw_nonneg {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (i : Site) (C : Item) :
    0 ≤ if i ∈ S.supp C then S.vw η w C else 0 := by
  split_ifs
  · exact vw_nonneg S hw0 C
  · exact le_rfl

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
theorem load_nonneg {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (L : Finset Item) (i : Site) :
    0 ≤ S.load η w L i := by
  rw [load_eq]
  exact Finset.sum_nonneg fun C _ => ite_vw_nonneg S hw0 i C

omit [Fintype Site] [DecidableEq Item] in
/-- Loads are monotone in the sublist. -/
theorem load_le_univ {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (L : Finset Item) (i : Site) :
    S.load η w L i ≤ S.load η w Finset.univ i := by
  rw [load_eq, load_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ =>
    ite_vw_nonneg S hw0 i C

omit [DecidableEq Item] in
/-- `Q(L) ≤ Q(univ)`. -/
theorem Qsum_le_univ {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (L : Finset Item) :
    S.Qsum η w L ≤ S.Qsum η w Finset.univ := by
  unfold PlacementSys.Qsum
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (load_nonneg S hw0 L i) (load_le_univ S hw0 L i) 2

/-! ### The heavy items `𝓑` and the light part of the loads -/

open Classical in
/-- The heavy items `𝓑 = {C : ∃ i ∈ S_C, q_i > δ}`, `q_i` the load of the whole list. -/
noncomputable def heavy (η δ : ℝ) (w : Item → ℝ) : Finset Item :=
  Finset.univ.filter (fun C => ∃ i ∈ S.supp C, δ < S.load η w Finset.univ i)

omit [Fintype Site] [DecidableEq Item] in
theorem mem_heavy {η δ : ℝ} {w : Item → ℝ} {C : Item} :
    C ∈ heavy S η δ w ↔ ∃ i ∈ S.supp C, δ < S.load η w Finset.univ i := by
  unfold heavy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The light part of the load at site `i`, item by item: `v_C` if `C ∉ 𝓑` and `i ∈ S_C`. -/
noncomputable def lightW (η δ : ℝ) (w : Item → ℝ) (i : Site) (C : Item) : ℝ :=
  if C ∉ heavy S η δ w ∧ i ∈ S.supp C then S.vw η w C else 0

omit [Fintype Site] in
theorem lightW_nonneg {η δ : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (i : Site) (C : Item) :
    0 ≤ lightW S η δ w i C := by
  unfold lightW
  split_ifs
  · exact vw_nonneg S hw0 C
  · exact le_rfl

omit [Fintype Site] in
theorem lightW_of_mem {η δ : ℝ} {w : Item → ℝ} {i : Site} {C : Item} (hC : C ∉ heavy S η δ w)
    (hi : i ∈ S.supp C) : lightW S η δ w i C = S.vw η w C := by
  unfold lightW
  rw [if_pos ⟨hC, hi⟩]

omit [Fintype Site] in
/-- **Light sites.** At every site the items outside `𝓑` carry a total `v`-weight `≤ δ`: at a
light site it is at most `q_i ≤ δ`, and a heavy site meets no item outside `𝓑`. -/
theorem lightW_sum_le {η δ : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (hδ0 : 0 ≤ δ) (i : Site) :
    ∑ C, lightW S η δ w i C ≤ δ := by
  by_cases hi : δ < S.load η w Finset.univ i
  · have h0 : ∀ C, lightW S η δ w i C = 0 := by
      intro C
      unfold lightW
      rw [if_neg]
      rintro ⟨hC, hiC⟩
      exact hC ((mem_heavy S).2 ⟨i, hiC, hi⟩)
    simp only [h0, Finset.sum_const_zero]
    exact hδ0
  · refine le_trans ?_ (not_lt.1 hi)
    rw [load_eq]
    refine Finset.sum_le_sum fun C _ => ?_
    unfold lightW
    by_cases hiC : i ∈ S.supp C
    · rw [if_pos hiC]
      split_ifs
      · exact le_rfl
      · exact vw_nonneg S hw0 C
    · rw [if_neg hiC, if_neg fun h => hiC h.2]

omit [Fintype Site] in
/-- A sublist avoiding `𝓑` has loads `≤ δ` at every site. -/
theorem load_le_of_light {η δ : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (hδ0 : 0 ≤ δ)
    (A : Finset Item) (hA : ∀ C ∈ A, C ∉ heavy S η δ w) (i : Site) : S.load η w A i ≤ δ := by
  refine le_trans ?_ (lightW_sum_le S (η := η) hw0 hδ0 i)
  rw [load_eq]
  calc ∑ C ∈ A, (if i ∈ S.supp C then S.vw η w C else 0) = ∑ C ∈ A, lightW S η δ w i C :=
        Finset.sum_congr rfl fun C hC => by
          by_cases hiC : i ∈ S.supp C
          · rw [if_pos hiC, lightW_of_mem S (hA C hC) hiC]
          · unfold lightW
            rw [if_neg hiC, if_neg fun h => hiC h.2]
    _ ≤ ∑ C, lightW S η δ w i C :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ =>
          lightW_nonneg S hw0 i C

omit [DecidableEq Item] in
/-- **`Σ_{C∈𝓑} v_C ≤ Q/δ`** (`placement.md:21`): each heavy item meets a heavy site, so
`Σ_𝓑 v ≤ Σ_{q_i > δ} q_i ≤ Σ_i q_i²/δ`. -/
theorem heavy_sum_le {η δ : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (hδ0 : 0 < δ) :
    ∑ C ∈ heavy S η δ w, S.vw η w C ≤ S.Qsum η w Finset.univ / δ := by
  classical
  have h1 : ∀ C ∈ heavy S η δ w, S.vw η w C ≤
      ∑ i, (if i ∈ S.supp C ∧ δ < S.load η w Finset.univ i then S.vw η w C else 0) := by
    intro C hC
    obtain ⟨i, hi, hqi⟩ := (mem_heavy S).1 hC
    have h := Finset.single_le_sum
      (f := fun j => if j ∈ S.supp C ∧ δ < S.load η w Finset.univ j then S.vw η w C else 0)
      (fun j _ => by
        split_ifs
        · exact vw_nonneg S hw0 C
        · exact le_rfl)
      (Finset.mem_univ i)
    simpa only [if_pos (And.intro hi hqi)] using h
  have h2 : ∑ C ∈ heavy S η δ w,
      ∑ i, (if i ∈ S.supp C ∧ δ < S.load η w Finset.univ i then S.vw η w C else 0) ≤
      ∑ i, (if δ < S.load η w Finset.univ i then S.load η w Finset.univ i else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hqi : δ < S.load η w Finset.univ i
    · rw [if_pos hqi]
      calc ∑ C ∈ heavy S η δ w,
            (if i ∈ S.supp C ∧ δ < S.load η w Finset.univ i then S.vw η w C else 0)
          ≤ ∑ C ∈ heavy S η δ w, (if i ∈ S.supp C then S.vw η w C else 0) :=
            Finset.sum_le_sum fun C _ => by
              by_cases hiC : i ∈ S.supp C
              · rw [if_pos hiC, if_pos ⟨hiC, hqi⟩]
              · rw [if_neg hiC, if_neg fun h => hiC h.1]
        _ ≤ ∑ C, (if i ∈ S.supp C then S.vw η w C else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ =>
              ite_vw_nonneg S hw0 i C
        _ = S.load η w Finset.univ i := (load_eq S η w Finset.univ i).symm
    · rw [if_neg hqi]
      exact le_of_eq (Finset.sum_eq_zero fun C _ => if_neg fun h => hqi h.2)
  have h3 : ∑ i, (if δ < S.load η w Finset.univ i then S.load η w Finset.univ i else 0) ≤
      ∑ i, S.load η w Finset.univ i ^ 2 / δ := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [le_div_iff₀ hδ0]
      nlinarith
    · exact div_nonneg (sq_nonneg _) hδ0.le
  calc ∑ C ∈ heavy S η δ w, S.vw η w C ≤ _ := Finset.sum_le_sum h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ = S.Qsum η w Finset.univ / δ := by rw [← Finset.sum_div]; rfl

/-! ### The lost linear terms -/

omit [Fintype Site] [DecidableEq Site] in
/-- `Re Σ_{C∈A} a_C ≤ Re Σ_C a_C + Σ_{C ∉ A} w_C`. -/
theorem re_sum_le (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (A : Finset Item) :
    (∑ C ∈ A, a C).re ≤ (∑ C, a C).re + ∑ C ∈ Finset.univ \ A, w C := by
  have h := Finset.sum_sdiff (f := a) (Finset.subset_univ A)
  have h1 : -(∑ C ∈ Finset.univ \ A, a C).re ≤ ∑ C ∈ Finset.univ \ A, w C := by
    rw [← Complex.neg_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => hw C)
  rw [← h, Complex.add_re]
  linarith

omit [Fintype Site] in
/-- **The lost linear terms** (`placement.md:29–30`): if every light item outside `A` is deleted
(meets `X`) or conflicts with a member of `B'`, then
`Σ_{C ∉ A} w_C ≤ Σ_𝓑 v + δ|X| + δ Σ_{C∈B'} |S_C|`. -/
theorem lost_le {η δ : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (hη : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty)
    (B' A : Finset Item)
    (hA : ∀ C, C ∉ A → C ∉ heavy S η δ w → C ∈ Del ∨ ∃ C' ∈ B', S.conflict C C') :
    ∑ C ∈ Finset.univ \ A, w C ≤ ∑ C ∈ heavy S η δ w, S.vw η w C + δ * X.card +
      δ * ∑ C ∈ B', ((S.supp C).card : ℝ) := by
  have hX0 : ∀ C, 0 ≤ ∑ x ∈ X, lightW S η δ w x C := fun C =>
    Finset.sum_nonneg fun x _ => lightW_nonneg S hw0 x C
  have hB0 : ∀ C, 0 ≤ ∑ C' ∈ B', ∑ i ∈ S.supp C', lightW S η δ w i C := fun C =>
    Finset.sum_nonneg fun C' _ => Finset.sum_nonneg fun i _ => lightW_nonneg S hw0 i C
  have hH0 : ∀ C, 0 ≤ if C ∈ heavy S η δ w then S.vw η w C else 0 := fun C => by
    split_ifs
    · exact vw_nonneg S hw0 C
    · exact le_rfl
  have hpt : ∀ C ∈ Finset.univ \ A, w C ≤ (if C ∈ heavy S η δ w then S.vw η w C else 0) +
      ∑ x ∈ X, lightW S η δ w x C + ∑ C' ∈ B', ∑ i ∈ S.supp C', lightW S η δ w i C := by
    intro C hC
    have hCA : C ∉ A := (Finset.mem_sdiff.1 hC).2
    have hv := le_vw S hη hw0 C
    have hX := hX0 C
    have hB := hB0 C
    by_cases hCB : C ∈ heavy S η δ w
    · rw [if_pos hCB]
      linarith
    · rw [if_neg hCB]
      rcases hA C hCA hCB with hD | ⟨C', hC', hconf⟩
      · obtain ⟨x, hx⟩ := hDel C hD
        rw [Finset.mem_inter] at hx
        have h1 : lightW S η δ w x C ≤ ∑ x ∈ X, lightW S η δ w x C :=
          Finset.single_le_sum (fun y _ => lightW_nonneg S hw0 y C) hx.2
        rw [lightW_of_mem S hCB hx.1] at h1
        linarith
      · obtain ⟨i, hi⟩ := S.conflict_meet C C' hconf
        rw [Finset.mem_inter] at hi
        have h1 : lightW S η δ w i C ≤ ∑ j ∈ S.supp C', lightW S η δ w j C :=
          Finset.single_le_sum (fun j _ => lightW_nonneg S hw0 j C) hi.2
        have h2 : ∑ j ∈ S.supp C', lightW S η δ w j C ≤
            ∑ C'' ∈ B', ∑ j ∈ S.supp C'', lightW S η δ w j C :=
          Finset.single_le_sum (f := fun C'' => ∑ j ∈ S.supp C'', lightW S η δ w j C)
            (fun C'' _ => Finset.sum_nonneg fun j _ => lightW_nonneg S hw0 j C) hC'
        rw [lightW_of_mem S hCB hi.1] at h1
        linarith
  have hswap1 : ∑ C, ∑ x ∈ X, lightW S η δ w x C = ∑ x ∈ X, ∑ C, lightW S η δ w x C :=
    Finset.sum_comm
  have hswap2 : ∑ C, ∑ C' ∈ B', ∑ i ∈ S.supp C', lightW S η δ w i C =
      ∑ C' ∈ B', ∑ i ∈ S.supp C', ∑ C, lightW S η δ w i C := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun C' _ => Finset.sum_comm
  have hXle : ∑ x ∈ X, ∑ C, lightW S η δ w x C ≤ δ * X.card := by
    calc ∑ x ∈ X, ∑ C, lightW S η δ w x C ≤ ∑ x ∈ X, δ :=
          Finset.sum_le_sum fun x _ => lightW_sum_le S hw0 hδ0 x
      _ = δ * X.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hBle : ∑ C' ∈ B', ∑ i ∈ S.supp C', ∑ C, lightW S η δ w i C ≤
      δ * ∑ C ∈ B', ((S.supp C).card : ℝ) := by
    calc ∑ C' ∈ B', ∑ i ∈ S.supp C', ∑ C, lightW S η δ w i C ≤ ∑ C' ∈ B', ∑ i ∈ S.supp C', δ :=
          Finset.sum_le_sum fun C' _ => Finset.sum_le_sum fun i _ => lightW_sum_le S hw0 hδ0 i
      _ = δ * ∑ C ∈ B', ((S.supp C).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun C' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hHeq : ∑ C, (if C ∈ heavy S η δ w then S.vw η w C else 0) =
      ∑ C ∈ heavy S η δ w, S.vw η w C := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ C ∈ Finset.univ \ A, w C
      ≤ ∑ C ∈ Finset.univ \ A, ((if C ∈ heavy S η δ w then S.vw η w C else 0) +
          ∑ x ∈ X, lightW S η δ w x C + ∑ C' ∈ B', ∑ i ∈ S.supp C', lightW S η δ w i C) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ C, ((if C ∈ heavy S η δ w then S.vw η w C else 0) +
          ∑ x ∈ X, lightW S η δ w x C + ∑ C' ∈ B', ∑ i ∈ S.supp C', lightW S η δ w i C) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun C _ _ => by
          have := hH0 C
          have := hX0 C
          have := hB0 C
          linarith
    _ = ∑ C ∈ heavy S η δ w, S.vw η w C + ∑ x ∈ X, ∑ C, lightW S η δ w x C +
          ∑ C' ∈ B', ∑ i ∈ S.supp C', ∑ C, lightW S η δ w i C := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hHeq, hswap1, hswap2]
    _ ≤ ∑ C ∈ heavy S η δ w, S.vw η w C + δ * X.card +
          δ * ∑ C ∈ B', ((S.supp C).card : ℝ) := by
        linarith

omit [Fintype Site] [Fintype Item] [DecidableEq Item] in
/-- **The selected items.** `Σ_{B' ∈ P} ∏_{B'} v ≤ exp(Σ_𝓑 v)` for any family `P` of subsets of
`𝓑` (`Finset.prod_one_add`, `Real.prod_one_add_le_exp_sum`). -/
theorem sum_prod_le_exp {η : ℝ} {w : Item → ℝ} (hw0 : ∀ C, 0 ≤ w C) (Bb : Finset Item)
    (P : Finset (Finset Item)) (hP : P ⊆ Bb.powerset) :
    ∑ B' ∈ P, ∏ C ∈ B', S.vw η w C ≤ Real.exp (∑ C ∈ Bb, S.vw η w C) := by
  calc ∑ B' ∈ P, ∏ C ∈ B', S.vw η w C ≤ ∑ B' ∈ Bb.powerset, ∏ C ∈ B', S.vw η w C :=
        Finset.sum_le_sum_of_subset_of_nonneg hP fun B' _ _ =>
          Finset.prod_nonneg fun C _ => vw_nonneg S hw0 C
    _ = ∏ C ∈ Bb, (1 + S.vw η w C) := (Finset.prod_one_add Bb).symm
    _ ≤ Real.exp (∑ C ∈ Bb, S.vw η w C) :=
        Real.prod_one_add_le_exp_sum Bb fun C => vw_nonneg S hw0 C

end N_b20_of_small

namespace PlacementSys

variable {Site Item : Type*} [Fintype Site] [DecidableEq Site] [Fintype Item] [DecidableEq Item]
variable (S : PlacementSys Site Item)

-- `hδ : δ ≤ 1/8` belongs to the frozen signature; the reduction does not use it.
set_option linter.unusedVariables false in
open Classical in
/-- **Node B20-REDUCE** (`placement.md:21–22, 27–31`; frozen statement `SCCubePlace.lean:86`),
template signature: the frozen binders, then `h_split` (= `partSum_split` at the same weights). -/
theorem b20_of_small_node (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 4 * δ ≤ η)
    (hsmall : ∀ L : Finset Item, (∀ i, S.load η w L i ≤ δ) →
      ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L))
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty)
    -- may_assume: partSum_split (same weights `a`)
    (h_split : ∀ L' B : Finset Item, S.partSum a L' = ∑ B' ∈ (L' ∩ B).powerset.filter S.Allowed,
      (∏ C ∈ B', a C) *
        S.partSum a ((L' \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))) :
    ‖S.partSum a (Finset.univ \ Del)‖ ≤
      Real.exp ((∑ C, a C).re + (4 + 2 / δ) * S.Qsum η w Finset.univ + δ * X.card) := by
  have hw0 : ∀ C, 0 ≤ w C := fun C => (norm_nonneg _).trans (hw C)
  have hη : 0 ≤ η := by linarith
  have hδη' : δ ≤ η := by linarith
  set E := (∑ C, a C).re + 4 * S.Qsum η w Finset.univ + S.Qsum η w Finset.univ / δ +
    δ * X.card with hE
  -- the bound on each remaining list `A(B')`
  have hterm : ∀ B' : Finset Item,
      ‖S.partSum a (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
        (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))‖ ≤
        Real.exp (E + δ * ∑ C ∈ B', ((S.supp C).card : ℝ)) := by
    intro B'
    have hAl : ∀ C ∈ ((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
        (fun C => ∀ C' ∈ B', ¬ S.conflict C C'), C ∉ N_b20_of_small.heavy S η δ w :=
      fun C hC => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hC).1).2
    have hload := N_b20_of_small.load_le_of_light S hw0 hδ0.le _ hAl
    refine (hsmall _ hload).trans (Real.exp_le_exp.2 ?_)
    have hQA := N_b20_of_small.Qsum_le_univ S (η := η) hw0
      (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
        (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))
    have hre := N_b20_of_small.re_sum_le a w hw
      (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
        (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))
    have hlost := N_b20_of_small.lost_le S hw0 hη hδ0.le X Del hDel B'
      (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
        (fun C => ∀ C' ∈ B', ¬ S.conflict C C')) (by
        intro C hCA hCB
        by_contra hcon
        rw [not_or, not_exists] at hcon
        exact hCA (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hcon.1⟩, hCB⟩,
            fun C' hC' hc => hcon.2 C' ⟨hC', hc⟩⟩))
    have hheavy := N_b20_of_small.heavy_sum_le S (η := η) hw0 hδ0
    rw [hE]
    linarith
  -- each summand of the split
  have hsum : ∀ B' ∈ ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter
      S.Allowed, ‖(∏ C ∈ B', a C) * S.partSum a
        (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
          (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))‖ ≤
        Real.exp E * ∏ C ∈ B', S.vw η w C := by
    intro B' _
    rw [norm_mul, Complex.norm_prod]
    have h1 : ∏ C ∈ B', ‖a C‖ ≤ ∏ C ∈ B', w C :=
      Finset.prod_le_prod₀ (fun C _ => norm_nonneg _) fun C _ => hw C
    have h3 : (∏ C ∈ B', w C) * Real.exp (E + δ * ∑ C ∈ B', ((S.supp C).card : ℝ)) ≤
        Real.exp E * ∏ C ∈ B', S.vw η w C := by
      rw [Real.exp_add, Finset.mul_sum, Real.exp_sum, mul_left_comm, ← Finset.prod_mul_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun C _ => ?_) fun C _ => ?_)
        (Real.exp_pos _).le
      · exact mul_nonneg (hw0 C) (Real.exp_pos _).le
      · unfold PlacementSys.vw
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδη' (Nat.cast_nonneg _))) (hw0 C)
    calc (∏ C ∈ B', ‖a C‖) * ‖S.partSum a
          (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
            (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))‖
        ≤ (∏ C ∈ B', w C) * Real.exp (E + δ * ∑ C ∈ B', ((S.supp C).card : ℝ)) :=
          mul_le_mul h1 (hterm B') (norm_nonneg _) (Finset.prod_nonneg fun C _ => hw0 C)
      _ ≤ Real.exp E * ∏ C ∈ B', S.vw η w C := h3
  have hP : ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter S.Allowed ⊆
      (N_b20_of_small.heavy S η δ w).powerset := fun B' hB' =>
    Finset.mem_powerset.2 ((Finset.mem_powerset.1 (Finset.mem_filter.1 hB').1).trans
      Finset.inter_subset_right)
  have hheavy := N_b20_of_small.heavy_sum_le S (η := η) hw0 hδ0
  rw [h_split (Finset.univ \ Del) (N_b20_of_small.heavy S η δ w)]
  calc ‖∑ B' ∈ ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter S.Allowed,
        (∏ C ∈ B', a C) * S.partSum a
          (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
            (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))‖
      ≤ ∑ B' ∈ ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter S.Allowed,
          ‖(∏ C ∈ B', a C) * S.partSum a
            (((Finset.univ \ Del) \ N_b20_of_small.heavy S η δ w).filter
              (fun C => ∀ C' ∈ B', ¬ S.conflict C C'))‖ := norm_sum_le _ _
    _ ≤ ∑ B' ∈ ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter S.Allowed,
          Real.exp E * ∏ C ∈ B', S.vw η w C := Finset.sum_le_sum hsum
    _ = Real.exp E * ∑ B' ∈ ((Finset.univ \ Del) ∩ N_b20_of_small.heavy S η δ w).powerset.filter
          S.Allowed, ∏ C ∈ B', S.vw η w C := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp E * Real.exp (∑ C ∈ N_b20_of_small.heavy S η δ w, S.vw η w C) :=
        mul_le_mul_of_nonneg_left (N_b20_of_small.sum_prod_le_exp S hw0 _ _ hP)
          (Real.exp_pos _).le
    _ ≤ Real.exp E * Real.exp (S.Qsum η w Finset.univ / δ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hheavy) (Real.exp_pos _).le
    _ = Real.exp ((∑ C, a C).re + (4 + 2 / δ) * S.Qsum η w Finset.univ + δ * X.card) := by
        rw [← Real.exp_add, hE]
        congr 1
        ring

open Classical in
/-- **Node B20-REDUCE** (`placement.md:21–22, 27–31`): the implication from the frozen statement of
`PlacementSys.partSum_split` (node PS-SPLIT, `may_assume`, as an explicit hypothesis, verbatim up
to the explicit quantification over the weights) to the frozen statement of
`PlacementSys.b20_of_small`. -/
theorem b20_of_small_proof
    (h_split : ∀ (a : Item → ℂ) (L B : Finset Item),
      S.partSum a L = ∑ B' ∈ (L ∩ B).powerset.filter S.Allowed,
        (∏ C ∈ B', a C) *
          S.partSum a ((L \ B).filter (fun C => ∀ C' ∈ B', ¬ S.conflict C C')))
    (a : Item → ℂ) (w : Item → ℝ) (hw : ∀ C, ‖a C‖ ≤ w C) (η δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) (hδη : 4 * δ ≤ η)
    (hsmall : ∀ L : Finset Item, (∀ i, S.load η w L i ≤ δ) →
      ‖S.partSum a L‖ ≤ Real.exp ((∑ C ∈ L, a C).re + 4 * S.Qsum η w L))
    (X : Finset Site) (Del : Finset Item) (hDel : ∀ C ∈ Del, (S.supp C ∩ X).Nonempty) :
    ‖S.partSum a (Finset.univ \ Del)‖ ≤
      Real.exp ((∑ C, a C).re + (4 + 2 / δ) * S.Qsum η w Finset.univ + δ * X.card) :=
  S.b20_of_small_node a w hw η δ hδ0 hδ hδη hsmall X Del hDel (h_split a)

end PlacementSys

end CritFPTAS.SCCube
