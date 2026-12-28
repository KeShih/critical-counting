import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `mrow_sq_le` ([FIXED-ACTION])

Frozen statement: `SCClkRowsNodes.lean:244` (`CritFPTAS.SCClkRows.N.mrow_sq_le`, v1, unchanged from
round 0); proposition form `MrowSqStmt` (`SCClkRowsDefsStmt.lean`). Design report
`formalization/reports/SCCLKROWS-design.md` §4, §11. `may_assume`: none.

Source (clocks.md §2): "A fixed-length transition `M_l` using these products satisfies
`|M_l f|² ≤ C G_l(f²)` … This follows by Cauchy–Schwarz and bounded column sums of `G_l`. A
different mixture of starting histories at each row is allowed"; exterior.tex (fixedaction).

## Proof (constant `C = (d+1)·d·e^{2h}`, `h = SCAng.scH d`)

Fix a valid configuration `κ` at `x`; write `b' = b e^{-τ}`, `θ = h min(τ,1)`, `p(q)` the occupancy
`occf G b' q.1 q.2` of a descent node `q`, and for a descent path `Γ` of length `l` from `(T,x)`
`Ŵ(Γ) = e^{θl} ∏ d√(p_{h−1}p_h)`, so `M_l(x,z) = d^{-l} Σ_{Γ ∈ A_z} Ŵ(Γ)` with
`A_z` the descent paths of length `l` ending at `z`.

1. **Cauchy–Schwarz per endpoint** (`mrow_sq_le_list_cs`): `M_l(x,z)² ≤ S₂(z) N(z)` with
   `S₂(z) = d^{-l} Σ_{A_z} Ŵ²` and `N(z) = d^{-l} |A_z|`; then over `z`
   (`sum_sq_le_sum_mul_sum_of_sq_le_mul`): `(Σ_z M_l f)² ≤ (Σ_z S₂)(Σ_z N f²)`.
2. **Injectivity into simple paths** (`mrow_sq_le_walk`, `mrow_sq_le_nodup`, `mrow_sq_le_count`):
   a descent path is the vertex sequence of a simple path of `G` from `x` to `z` of the same
   length (every step deletes the current vertex), distinct descent paths have distinct vertex
   sequences (slot lists are duplicate-free), so `N(z) ≤ G_l(x,z)`.
3. **Second moment** (`mrow_sq_le_mom_*`): `Σ_z S₂(z)` is the moment `mrowSqMom` of the
   descent from `(T, x)`; one step multiplies by the row sum `Σ_{kids} d^{-1}(e^θ d√(p p'))²`
   (`mrow_sq_le_mom_succ`). Below the root every node has at most `d` slots (the parent is deleted;
   `mrow_sq_le_kid_props`), its occupancy is `parentOcc(b_v e^{-τ}, children)` by the ordered
   recursion (`mrow_sq_le_occ_parent`, from `SCGen.vacf_kids_prod`), and the row sum is at most
   `rowMean 2 (infW …) ≤ 1` by `SCAng.c5_global_b` at exponent `2` (`e^θ ≤ e^{hτ}`;
   `mrow_sq_le_row_le_one`). The root row has at most `d+1` children, each term at most
   `d e^{2h}` (`mrow_sq_le_row_root`). Hence `Σ_z S₂ ≤ (d+1) d e^{2h}` (`mrow_sq_le_mom_root`).

Reused (exact names): `SCGen.opathsN`, `SCGen.opaths`, `SCGen.kids`, `SCGen.mem_kids`,
`SCGen.kids_root_mem`, `SCGen.length_kids`, `SCGen.IsSlotOrder`, `SCGen.occf`, `SCGen.vacf`,
`SCGen.Zf`, `SCGen.occf_self`, `SCGen.occf_of_notMem`, `SCGen.Zf_delete`, `SCGen.one_le_Zf`,
`SCGen.vacf_bounds`, `SCGen.vacf_kids_prod`, `SCGen.sdiff_ord_eq_delN`, `SCGen.prod_fin_pad`,
`SCGen.sum_map_flatMap` (ORDERED-PATH, `SCGenOrdPath`); the degree argument of
`SCGen.opState_len_le` (copied for a child node); `SCAng.c5_global_b`, `SCAng.rowMean`,
`SCAng.infW`, `SCAng.angW`, `SCAng.scH`, `CritFPTAS.parentOcc` (C5T, root); `Walks.greenLen`
(root); `Mrow`, `angProd`, `bDisc`, `DescCfg` (`SCClkRowsDefs`); Mathlib
`sum_sq_le_sum_mul_sum_of_sq_le_mul`, `Finset.sum_mul_sq_le_sq_mul_sq`, `Fin.sum_univ_fun_getElem`,
`List.nodup_flatMap`, `List.map_flatMap`, `List.pairwise_map`, `List.toFinset_card_of_nodup`,
`SimpleGraph.Walk.cons_isPath_iff`, `Walk.length_support`, `Walk.support_cons`. Pattern of
`CriticalCounting.Walks.HardCore.Sample.sum_fin_map_list` for `mrow_sq_le_sum_comm`, of
`SCGen.prod_fin_pad` for `mrow_sq_le_sum_fin_pad`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph

/-! ### List helpers -/

/-- Cauchy–Schwarz for a list: `(Σ a)² ≤ |L| Σ a²`. -/
theorem mrow_sq_le_list_cs {α : Type*} (L : List α) (a : α → ℝ) :
    (L.map a).sum ^ 2 ≤ L.length * (L.map (fun x => a x ^ 2)).sum := by
  rw [← Fin.sum_univ_fun_getElem L a, ← Fin.sum_univ_fun_getElem L (fun x => a x ^ 2)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L.length))
    (fun _ => (1 : ℝ)) (fun i => a L[(i : ℕ)])
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h

/-- A filtered list sum as a sum of `if`s. -/
theorem mrow_sq_le_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (F : α → ℝ) :
    ((L.filter (fun a => decide (P a))).map F).sum = (L.map (fun a => if P a then F a else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : P a <;> simp [h, ih]

/-- Exchanging a finset sum and a list sum. -/
theorem mrow_sq_le_sum_comm {α ι : Type*} (L : List α) (s : Finset ι) (g : α → ι → ℝ) :
    ∑ z ∈ s, (L.map (fun p => g p z)).sum = (L.map (fun p => ∑ z ∈ s, g p z)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Finset.sum_add_distrib, ih]

/-- Padding a short list by zeros (the additive form of `SCGen.prod_fin_pad`). -/
theorem mrow_sq_le_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
    ∑ i : Fin k, ((L[(i : ℕ)]?).map g).getD 0 = (L.map g).sum := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ,
      List.map_cons, List.sum_cons]
    rw [ih (by simp at hk; omega)]
    rfl

section desc

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ord : Finset V → V → List V}

/-- The second components of the children are the slot list. -/
theorem mrow_sq_le_kids_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-! ### Descent paths are simple paths of `G` -/

/-- Every ordered path from `(R, v)` to `z` is the vertex sequence of a simple path of `G` from
`v` to `z` inside `R`. -/
theorem mrow_sq_le_walk (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V) (Γ : List (Finset V × V)), v ∈ R →
      Γ ∈ SCGen.opathsN ord n R v z →
      ∃ π : G.Walk v z, π.IsPath ∧ π.support = v :: Γ.map Prod.snd ∧ ∀ u ∈ π.support, u ∈ R := by
  intro n
  induction n with
  | zero => intro R v Γ _ h; simp [SCGen.opathsN] at h
  | succ n ih =>
    intro R v Γ hv h
    rw [SCGen.opathsN] at h
    split_ifs at h with hvz
    · subst hvz
      simp only [List.mem_singleton] at h
      subst h
      exact ⟨Walk.nil, Walk.IsPath.nil, by simp, by simp [hv]⟩
    · obtain ⟨p, hp, hΓ⟩ := List.mem_flatMap.1 h
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hΓ
      have hk := SCGen.mem_kids hp
      have hpo := ((hord R v).2 p.2).1 hk.2
      have hroot : p.2 ∈ p.1 := SCGen.kids_root_mem (fun y hy => by
          have := ((hord R v).2 y).1 hy; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord R v).1 hp
      obtain ⟨π', hπ', hs, hR⟩ := ih p.1 p.2 γ hroot hγ
      refine ⟨Walk.cons hpo.2.2 π', ?_, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        refine ⟨hπ', fun hmem => ?_⟩
        have := hk.1 (hR v hmem)
        simp at this
      · simp [hs]
      · intro u hu
        rw [Walk.support_cons] at hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact hv
        · exact (erase_subset _ _) (hk.1 (hR u hu))

/-- Distinct ordered paths have distinct vertex sequences (and there are no repetitions). -/
theorem mrow_sq_le_nodup (hord : SCGen.IsSlotOrder G ord) (z : V) :
    ∀ (n : ℕ) (R : Finset V) (v : V),
      ((SCGen.opathsN ord n R v z).map (fun Γ => Γ.map Prod.snd)).Nodup := by
  intro n
  induction n with
  | zero => intro R v; simp [SCGen.opathsN]
  | succ n ih =>
    intro R v
    rw [SCGen.opathsN]
    split_ifs with hvz
    · simp
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun p _ => ?_, ?_⟩
      · rw [List.map_map]
        have e : ((fun Γ : List (Finset V × V) => Γ.map Prod.snd) ∘ fun γ => p :: γ) =
            (fun w => p.2 :: w) ∘ (fun Γ : List (Finset V × V) => Γ.map Prod.snd) := by
          funext γ; simp
        rw [e, ← List.map_map]
        exact (ih p.1 p.2).map List.cons_injective
      · have hnd : ((SCGen.kids (R.erase v) (ord R v)).map Prod.snd).Nodup := by
          rw [mrow_sq_le_kids_snd]; exact (hord R v).1
        rw [List.Nodup, List.pairwise_map] at hnd
        refine hnd.imp fun {a b} hab => ?_
        intro w hwa hwb
        simp only [List.mem_map] at hwa hwb
        obtain ⟨_, ⟨γ, _, rfl⟩, rfl⟩ := hwa
        obtain ⟨_, ⟨γ', _, rfl⟩, h⟩ := hwb
        simp only [List.map_cons, List.cons.injEq] at h
        exact hab h.1.symm

/-- **The count.** `d^{-l} · #(descent paths of length l from (T,x) to z) ≤ G_l(x,z)`. -/
theorem mrow_sq_le_count [Fintype V] (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {x : V}
    (hx : x ∈ T) (d l : ℕ) (z : V) :
    ((d : ℝ)⁻¹) ^ l * (((SCGen.opaths ord T x z).filter (fun Γ => Γ.length = l)).length : ℝ) ≤
      Walks.greenLen G d l x z := by
  set A := (SCGen.opaths ord T x z).filter (fun Γ => Γ.length = l) with hA
  have hnd : (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).Nodup :=
    (mrow_sq_le_nodup hord z (T.card + 1) T x).sublist ((List.filter_sublist).map _)
  set P := (univ : Finset (G.Path x z)).filter (fun p => p.1.length = l) with hP
  have hsub : (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).toFinset ⊆
      P.image (fun p => p.1.support.tail) := by
    intro w hw
    rw [List.mem_toFinset, List.mem_map] at hw
    obtain ⟨Γ, hΓ, rfl⟩ := hw
    rw [hA, List.mem_filter] at hΓ
    obtain ⟨hΓ1, hΓ2⟩ := hΓ
    obtain ⟨π, hπ, hs, -⟩ := mrow_sq_le_walk hord z (T.card + 1) T x Γ hx hΓ1
    have hlen : π.length = l := by
      have h1 := π.length_support
      rw [hs] at h1
      simp only [List.length_cons, List.length_map] at h1
      simp only [decide_eq_true_eq] at hΓ2
      omega
    refine mem_image.2 ⟨⟨π, hπ⟩, mem_filter.2 ⟨mem_univ _, hlen⟩, ?_⟩
    simp [hs]
  have hcard : (A.length : ℝ) ≤ P.card := by
    have h1 : A.length = (A.map (fun Γ : List (Finset V × V) => Γ.map Prod.snd)).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    have h2 := (card_le_card hsub).trans card_image_le
    rw [← h1] at h2
    exact_mod_cast h2
  have hG : Walks.greenLen G d l x z = P.card * ((d : ℝ)⁻¹) ^ l := by
    unfold Walks.greenLen
    rw [← hP, sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, nsmul_eq_mul]
  rw [hG, mul_comm]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-! ### Occupancies along the ordered recursion -/

/-- `p = 1 − vac` at nonnegative activities. -/
theorem mrow_sq_le_occ_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (R : Finset V) (v : V) :
    SCGen.occf G b R v = 1 - SCGen.vacf G b R v := by
  have hpos : ∀ S, 0 < SCGen.Zf G b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb S)
  by_cases hv : v ∈ R
  · rw [SCGen.occf_self b hv]
    unfold SCGen.vacf
    have hdel := SCGen.Zf_delete (G := G) b hv
    have hR := (hpos R).ne'
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hR]
    linarith
  · rw [SCGen.occf_of_notMem b hv]
    unfold SCGen.vacf
    rw [erase_eq_of_notMem hv, div_self (hpos R).ne']
    ring

/-- Occupancies at activities in `[0, λ]` lie in `[0, 1 − 1/(1+λ)]`. -/
theorem mrow_sq_le_occ_bounds {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {lam : ℝ} (hbl : ∀ v, b v ≤ lam)
    (R : Finset V) (v : V) :
    0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ 1 - 1 / (1 + lam) := by
  rw [mrow_sq_le_occ_eq hb]
  have := SCGen.vacf_bounds (G := G) hb hbl R v
  constructor <;> linarith [this.1, this.2]

/-- **The ordered recursion in occupancies**: the occupancy of a node with at most `d` slots is
`parentOcc` of its activity and its (zero-padded) child occupancies. -/
theorem mrow_sq_le_occ_parent {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (hord : SCGen.IsSlotOrder G ord)
    {R : Finset V} {v : V} (hv : v ∈ R) {d : ℕ} (hlen : (ord R v).length ≤ d) :
    SCGen.occf G b R v = parentOcc (b v) (fun i : Fin d =>
      (((SCGen.kids (R.erase v) (ord R v))[(i : ℕ)]?).map
        (fun p => SCGen.occf G b p.1 p.2)).getD 0) := by
  set L := SCGen.kids (R.erase v) (ord R v) with hL
  have hpos : ∀ S, 0 < SCGen.Zf G b S := fun S => lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb S)
  have hZ : ∀ S ⊆ R, SCGen.Zf G b S ≠ 0 := fun S _ => (hpos S).ne'
  have hprod := SCGen.vacf_kids_prod (G := G) b (ord R v) (SCGen.sdiff_ord_eq_delN hord R v) hZ
  have hLlen : L.length ≤ d := (SCGen.length_kids _ _).trans_le hlen
  have hpad : ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun p => SCGen.occf G b p.1 p.2)).getD 0)) =
      (L.map (fun p => SCGen.vacf G b p.1 p.2)).prod := by
    calc ∏ i : Fin d, (1 - (((L[(i : ℕ)]?).map (fun p => SCGen.occf G b p.1 p.2)).getD 0))
        = ∏ i : Fin d, (((L[(i : ℕ)]?).map (fun p => SCGen.vacf G b p.1 p.2)).getD 1) := by
          refine prod_congr rfl fun i _ => ?_
          cases L[(i : ℕ)]? with
          | none => simp
          | some p => simp [mrow_sq_le_occ_eq hb]
      _ = _ := SCGen.prod_fin_pad (fun p : Finset V × V => SCGen.vacf G b p.1 p.2) L hLlen
  set Q := (L.map (fun p => SCGen.vacf G b p.1 p.2)).prod with hQ
  have hQ0 : 0 < Q := List.prod_pos (fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 ha
    unfold SCGen.vacf; exact div_pos (hpos _) (hpos _))
  have hE := hpos (R.erase v)
  unfold parentOcc
  rw [prod_inv_distrib, hpad, SCGen.occf_self b hv, SCGen.Zf_delete b hv, hprod]
  have hbv := hb v
  field_simp

/-! ### The row sums -/

variable (G ord) in
/-- The squared row sum `Σ_{children p} d^{-1} (e^θ d √(p(q) p(p)))²` at a descent node `q`. -/
def mrowSqRow (d : ℕ) (b : V → ℝ) (θ : ℝ) (q : Finset V × V) : ℝ :=
  ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun p =>
    (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) *
      Real.sqrt (SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2))) ^ 2)).sum

/-- **Noninitial row** (C5 at exponent two): at a node with at most `d` slots, discounted
activities and inflation `θ ≤ h τ`, the squared row sum is at most one. -/
theorem mrow_sq_le_row_le_one {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) (hord : SCGen.IsSlotOrder G ord)
    {q : Finset V × V} (hq : q.2 ∈ q.1) (hlen : (ord q.1 q.2).length ≤ d) {θ : ℝ}
    (hθ : θ ≤ SCAng.scH d * τ) :
    mrowSqRow G ord d (bDisc b τ) θ q ≤ 1 := by
  have hlc := lamc_pos hd
  have hpb0 : (0 : ℝ) ≤ 1 - 1 / (1 + lamc d) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hpb1 : 1 - 1 / (1 + lamc d) < 1 := by
    have : 0 < 1 / (1 + lamc d) := by positivity
    linarith
  obtain ⟨s, hs, hc5⟩ := SCAng.c5_global_b hd hpb0 hpb1
  set b' := bDisc b τ with hb'
  have hb'0 : ∀ v, 0 ≤ b' v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, b' v ≤ lamc d := fun v =>
    (mul_le_of_le_one_right (hb v).1 (Real.exp_le_one_iff.2 (by linarith))).trans (hb v).2
  set L := SCGen.kids (q.1.erase q.2) (ord q.1 q.2) with hL
  set pv : Fin d → ℝ := fun i => ((L[(i : ℕ)]?).map (fun p => SCGen.occf G b' p.1 p.2)).getD 0
    with hpv
  have hpv0 : ∀ i, 0 ≤ pv i := by
    intro i
    simp only [hpv]
    cases L[(i : ℕ)]? with
    | none => simp
    | some p => exact (mrow_sq_le_occ_bounds hb'0 hb'1 p.1 p.2).1
  have hpv1 : ∀ i, pv i ≤ 1 - 1 / (1 + lamc d) := by
    intro i
    simp only [hpv]
    cases L[(i : ℕ)]? with
    | none => simpa using hpb0
    | some p => exact (mrow_sq_le_occ_bounds hb'0 hb'1 p.1 p.2).2
  have hP : SCGen.occf G b' q.1 q.2 = parentOcc (b q.2 * Real.exp (-τ)) pv :=
    mrow_sq_le_occ_parent hb'0 hord hq hlen
  have hrow := hc5 2 (by norm_num) (by linarith) (b q.2) τ (hb _).1 (hb _).2 hτ pv hpv0 hpv1
  unfold SCAng.rowMean at hrow
  unfold mrowSqRow
  rw [← hL, ← mrow_sq_le_sum_fin_pad _ L (k := d) (by rw [hL, SCGen.length_kids]; exact hlen)]
  refine le_trans ?_ hrow
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Real.rpow_two]
  have hinf0 : 0 ≤ SCAng.infW d (b q.2) τ pv i := SCAng.infW_nonneg _ _ _ _ _
  cases hLi : L[(i : ℕ)]? with
  | none => simp only [Option.map_none, Option.getD_none]; positivity
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have hpvi : pv i = SCGen.occf G b' p.1 p.2 := by simp [hpv, hLi]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold SCAng.infW SCAng.angW
    rw [hP, ← hpvi]
    have hX : 0 ≤ (d : ℝ) * Real.sqrt (parentOcc (b q.2 * Real.exp (-τ)) pv * pv i) := by
      positivity
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hθ) hX

/-- **Root row**: at most `d+1` children, each term at most `d e^{2h}`. -/
theorem mrow_sq_le_row_root {d : ℕ} (hd : 1 ≤ d) {b : V → ℝ} (hb0 : ∀ v, 0 ≤ b v) {lam : ℝ}
    (hbl : ∀ v, b v ≤ lam) {q : Finset V × V} (hlen : (ord q.1 q.2).length ≤ d + 1) {θ : ℝ}
    (hθ : θ ≤ SCAng.scH d) :
    mrowSqRow G ord d b θ q ≤ (d + 1) * (d * Real.exp (2 * SCAng.scH d)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hone : ∀ R v, 0 ≤ SCGen.occf G b R v ∧ SCGen.occf G b R v ≤ 1 := by
    intro R v
    have h := mrow_sq_le_occ_bounds (G := G) hb0 hbl R v
    have hlam : 0 ≤ lam := (hb0 v).trans (hbl v)
    have : 0 ≤ 1 / (1 + lam) := by positivity
    exact ⟨h.1, by linarith [h.2]⟩
  have he : Real.exp θ ^ 2 ≤ Real.exp (2 * SCAng.scH d) := by
    rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  unfold mrowSqRow
  set L := SCGen.kids (q.1.erase q.2) (ord q.1 q.2) with hL
  calc (L.map (fun p => (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) *
          Real.sqrt (SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2))) ^ 2)).sum
      ≤ (L.map (fun _ => (d : ℝ) * Real.exp (2 * SCAng.scH d))).sum := by
        refine List.sum_le_sum fun p _ => ?_
        obtain ⟨ha0, ha1⟩ := hone q.1 q.2
        obtain ⟨hc0, hc1⟩ := hone p.1 p.2
        have hac : SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2 ≤ 1 := by nlinarith
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha0 hc0)]
        calc (d : ℝ)⁻¹ * (Real.exp θ ^ 2 * ((d : ℝ) ^ 2 *
              (SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2)))
            ≤ (d : ℝ)⁻¹ * (Real.exp (2 * SCAng.scH d) * ((d : ℝ) ^ 2 * 1)) := by gcongr
          _ = (d : ℝ) * Real.exp (2 * SCAng.scH d) := by field_simp
    _ = L.length * ((d : ℝ) * Real.exp (2 * SCAng.scH d)) := by
        rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    _ ≤ (d + 1) * (d * Real.exp (2 * SCAng.scH d)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hL, SCGen.length_kids]
        exact_mod_cast hlen

/-! ### The second moment along the descent -/

variable [Fintype V]

variable (G ord) in
/-- The second moment `Σ_z Σ_{Γ: q → z, |Γ| = l} d^{-l} (e^{θl} ∏ d√(p p'))²` of the descent from
the node `q` (fuel `n`). -/
def mrowSqMom (d : ℕ) (b : V → ℝ) (θ : ℝ) (n : ℕ) (q : Finset V × V) (l : ℕ) : ℝ :=
  ∑ z, ((SCGen.opathsN ord n q.1 q.2 z).map (fun Γ =>
    if Γ.length = l then
      ((d : ℝ)⁻¹) ^ l * (Real.exp (θ * l) * angProd G d b (SCGen.occf G b q.1 q.2) Γ) ^ 2
    else 0)).sum

theorem mrow_sq_le_mom_nonneg (d : ℕ) (b : V → ℝ) (θ : ℝ) (n : ℕ) (q : Finset V × V) (l : ℕ) :
    0 ≤ mrowSqMom G ord d b θ n q l := by
  unfold mrowSqMom
  refine sum_nonneg fun z _ => List.sum_nonneg fun y hy => ?_
  obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
  split_ifs <;> positivity

theorem mrow_sq_le_mom_zero (d : ℕ) (b : V → ℝ) (θ : ℝ) (q : Finset V × V) (l : ℕ) :
    mrowSqMom G ord d b θ 0 q l = 0 := by
  simp [mrowSqMom, SCGen.opathsN]

theorem mrow_sq_le_mom_len_zero (d : ℕ) (b : V → ℝ) (θ : ℝ) (n : ℕ) (q : Finset V × V) :
    mrowSqMom G ord d b θ (n + 1) q 0 ≤ 1 := by
  unfold mrowSqMom
  have key : ∀ z, ((SCGen.opathsN ord (n + 1) q.1 q.2 z).map (fun Γ =>
      if Γ.length = 0 then
        ((d : ℝ)⁻¹) ^ 0 * (Real.exp (θ * (0 : ℕ)) *
          angProd G d b (SCGen.occf G b q.1 q.2) Γ) ^ 2
      else 0)).sum = if q.2 = z then 1 else 0 := by
    intro z
    rw [SCGen.opathsN]
    split_ifs with hqz
    · simp [angProd]
    · rw [SCGen.sum_map_flatMap]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
      refine List.sum_eq_zero fun w hw => ?_
      obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hw
      obtain ⟨γ, _, rfl⟩ := List.mem_map.1 hΓ
      simp
  simp_rw [key]
  rw [sum_ite_eq]
  simp

theorem mrow_sq_le_mom_succ (d : ℕ) (b : V → ℝ) (θ : ℝ) (n : ℕ) (q : Finset V × V) (l : ℕ) :
    mrowSqMom G ord d b θ (n + 1) q (l + 1) ≤
      ((SCGen.kids (q.1.erase q.2) (ord q.1 q.2)).map (fun p =>
        (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) *
          Real.sqrt (SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2))) ^ 2 *
            mrowSqMom G ord d b θ n p l)).sum := by
  set L := SCGen.kids (q.1.erase q.2) (ord q.1 q.2) with hL
  set w : Finset V × V → ℝ := fun p => (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) *
    Real.sqrt (SCGen.occf G b q.1 q.2 * SCGen.occf G b p.1 p.2))) ^ 2 with hw
  set inner : Finset V × V → V → ℝ := fun p z => ((SCGen.opathsN ord n p.1 p.2 z).map (fun Γ =>
    if Γ.length = l then
      ((d : ℝ)⁻¹) ^ l * (Real.exp (θ * l) * angProd G d b (SCGen.occf G b p.1 p.2) Γ) ^ 2
    else 0)).sum with hinner
  have hw0 : ∀ p, 0 ≤ w p := fun p => by simp only [hw]; positivity
  have hin0 : ∀ p z, 0 ≤ inner p z := fun p z => by
    simp only [hinner]
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy
    split_ifs <;> positivity
  have key : ∀ z, ((SCGen.opathsN ord (n + 1) q.1 q.2 z).map (fun Γ =>
      if Γ.length = l + 1 then
        ((d : ℝ)⁻¹) ^ (l + 1) * (Real.exp (θ * ((l + 1 : ℕ) : ℝ)) *
          angProd G d b (SCGen.occf G b q.1 q.2) Γ) ^ 2
      else 0)).sum ≤ (L.map (fun p => w p * inner p z)).sum := by
    intro z
    rw [SCGen.opathsN]
    split_ifs with hqz
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
      rw [if_neg (by omega), add_zero]
      exact List.sum_nonneg fun y hy => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
        exact mul_nonneg (hw0 p) (hin0 p z)
    · rw [SCGen.sum_map_flatMap, ← hL]
      refine le_of_eq (congrArg List.sum (List.map_congr_left fun p _ => ?_))
      simp only [hinner, List.map_map]
      rw [← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun γ _ => ?_
      simp only [Function.comp_apply, List.length_cons, Nat.add_right_cancel_iff]
      split_ifs with hγ
      · have he : θ * ((l + 1 : ℕ) : ℝ) = θ + θ * l := by push_cast; ring
        rw [he, Real.exp_add]
        simp only [hw, angProd]
        ring
      · ring
  calc mrowSqMom G ord d b θ (n + 1) q (l + 1)
      ≤ ∑ z, (L.map (fun p => w p * inner p z)).sum := sum_le_sum fun z _ => key z
    _ = (L.map (fun p => ∑ z, w p * inner p z)).sum := mrow_sq_le_sum_comm L univ _
    _ = _ := by
        refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        rw [← mul_sum]
        rfl

/-- Properties of a child node: alive root, at most `d` slots (the parent is deleted). -/
theorem mrow_sq_le_kid_props {d : ℕ} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {r q : Finset V × V}
    (hmem : q ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) :
    q.2 ∈ q.1 ∧ (ord q.1 q.2).length ≤ d := by
  refine ⟨SCGen.kids_root_mem (fun y hy => by
      have := ((hord r.1 r.2).2 y).1 hy; exact mem_erase.2 ⟨this.2.1, this.1⟩) (hord r.1 r.2).1
      hmem, ?_⟩
  obtain ⟨hsub, hpr⟩ := SCGen.mem_kids hmem
  have hadj : G.Adj r.2 q.2 := (((hord r.1 r.2).2 q.2).1 hpr).2.2
  have hrp : r.2 ∉ q.1 := fun h => (mem_erase.1 (hsub h)).1 rfl
  rw [← List.toFinset_card_of_nodup (hord q.1 q.2).1]
  have hs : (ord q.1 q.2).toFinset ⊆ (G.neighborFinset q.2).erase r.2 := by
    intro y hy
    rw [List.mem_toFinset, (hord q.1 q.2).2 y] at hy
    exact mem_erase.2 ⟨fun h => hrp (h ▸ hy.1), (G.mem_neighborFinset _ _).2 hy.2.2⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg q.2
  omega

/-- The root has at most `d+1` slots. -/
theorem mrow_sq_le_root_len {d : ℕ} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (T : Finset V) (x : V) : (ord T x).length ≤ d + 1 := by
  rw [← List.toFinset_card_of_nodup (hord T x).1]
  have hs : (ord T x).toFinset ⊆ G.neighborFinset x := by
    intro y hy
    rw [List.mem_toFinset, (hord T x).2 y] at hy
    exact (G.mem_neighborFinset _ _).2 hy.2.2
  have hc := card_le_card hs
  rw [G.card_neighborFinset_eq_degree] at hc
  exact hc.trans (hdeg x)

/-- **Below the root** the second moment is at most one. -/
theorem mrow_sq_le_mom_le_one {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {θ : ℝ} (hθ : θ ≤ SCAng.scH d * τ) :
    ∀ (n : ℕ) (q : Finset V × V) (l : ℕ),
      (∃ r : Finset V × V, q ∈ SCGen.kids (r.1.erase r.2) (ord r.1 r.2)) →
        mrowSqMom G ord d (bDisc b τ) θ n q l ≤ 1 := by
  intro n
  induction n with
  | zero => intro q l _; rw [mrow_sq_le_mom_zero]; norm_num
  | succ n ih =>
    intro q l hq
    cases l with
    | zero => exact mrow_sq_le_mom_len_zero _ _ _ _ _
    | succ l =>
      obtain ⟨r, hr⟩ := hq
      obtain ⟨hq2, hqlen⟩ := mrow_sq_le_kid_props hord hdeg hr
      refine (mrow_sq_le_mom_succ _ _ _ _ _ _).trans ?_
      refine le_trans ?_ (mrow_sq_le_row_le_one hd hb hτ hord hq2 hqlen hθ)
      unfold mrowSqRow
      refine List.sum_le_sum fun p hp => ?_
      have h1 := ih p l ⟨q, hp⟩
      have h0 : 0 ≤ (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) * Real.sqrt
          (SCGen.occf G (bDisc b τ) q.1 q.2 * SCGen.occf G (bDisc b τ) p.1 p.2))) ^ 2 := by
        positivity
      calc _ ≤ (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) * Real.sqrt
            (SCGen.occf G (bDisc b τ) q.1 q.2 * SCGen.occf G (bDisc b τ) p.1 p.2))) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = _ := mul_one _

/-- **At the root** the second moment is at most `(d+1) d e^{2h}`. -/
theorem mrow_sq_le_mom_root {d : ℕ} (hd : 2 ≤ d) {b : V → ℝ}
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d) {τ : ℝ} (hτ : 0 ≤ τ) (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {θ : ℝ} (hθ : θ ≤ SCAng.scH d * τ)
    (hθ1 : θ ≤ SCAng.scH d) (T : Finset V) (x : V) (n l : ℕ) :
    mrowSqMom G ord d (bDisc b τ) θ n (T, x) l ≤ (d + 1) * (d * Real.exp (2 * SCAng.scH d)) := by
  have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hK : (1 : ℝ) ≤ (d + 1) * (d * Real.exp (2 * SCAng.scH d)) := by
    have he : 1 ≤ Real.exp (2 * SCAng.scH d) :=
      Real.one_le_exp (by have := SCAng.scH_pos hd; linarith)
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le hdpos he)
  have hb'0 : ∀ v, 0 ≤ bDisc b τ v := fun v => mul_nonneg (hb v).1 (Real.exp_pos _).le
  have hb'1 : ∀ v, bDisc b τ v ≤ lamc d := fun v =>
    (mul_le_of_le_one_right (hb v).1 (Real.exp_le_one_iff.2 (by linarith))).trans (hb v).2
  cases n with
  | zero => rw [mrow_sq_le_mom_zero]; linarith
  | succ n =>
    cases l with
    | zero => exact (mrow_sq_le_mom_len_zero _ _ _ _ _).trans hK
    | succ l =>
      refine (mrow_sq_le_mom_succ _ _ _ _ _ _).trans ?_
      refine le_trans ?_ (mrow_sq_le_row_root (G := G) (ord := ord) (q := (T, x)) (by omega)
        hb'0 hb'1 (mrow_sq_le_root_len hord hdeg T x) hθ1)
      unfold mrowSqRow
      refine List.sum_le_sum fun p hp => ?_
      have h1 := mrow_sq_le_mom_le_one hd hb hτ hord hdeg hθ n p l ⟨(T, x), hp⟩
      have h0 : 0 ≤ (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) * Real.sqrt
          (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2 *
            SCGen.occf G (bDisc b τ) p.1 p.2))) ^ 2 := by
        positivity
      calc _ ≤ (d : ℝ)⁻¹ * (Real.exp θ * ((d : ℝ) * Real.sqrt
            (SCGen.occf G (bDisc b τ) (T, x).1 (T, x).2 *
              SCGen.occf G (bDisc b τ) p.1 p.2))) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h1 h0
        _ = _ := mul_one _

end desc

/-- **[FIXED-ACTION]** (clocks.md §2: "A fixed-length transition `M_l` using these products
satisfies `|M_l f|² ≤ C G_l(f²)` … This follows by Cauchy–Schwarz and bounded column sums of
`G_l`. A different mixture of starting histories at each row is allowed"; exterior.tex
(fixedaction)). Proved form, under the name requested by the prover task; signature verbatim from
the frozen template (`SCClkRowsNodes.lean:244`). `C = (d+1) d e^{2h}`. -/
theorem mrow_sq_le_proof {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) ^ 2 ≤
            C * ∑ z, Walks.greenLen G d l x z * f z ^ 2 := by
  refine ⟨(d + 1) * (d * Real.exp (2 * SCAng.scH d)), by positivity, ?_⟩
  intro V _ _ G _ hdeg κ x hκ l f
  obtain ⟨hx, hb, hτ, hord⟩ := hκ
  have hh := (SCAng.scH_pos hd).le
  set θ := SCAng.scH d * min κ.τ 1 with hθdef
  have hθ : θ ≤ SCAng.scH d * κ.τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hh
  have hθ1 : θ ≤ SCAng.scH d := by
    have := mul_le_mul_of_nonneg_left (min_le_right κ.τ 1) hh
    simpa using this
  set b' := bDisc κ.b κ.τ with hb'
  set ν : ℝ := ((d : ℝ)⁻¹) ^ l with hν
  set A : V → List (List (Finset V × V)) := fun z =>
    (SCGen.opaths κ.ord κ.T x z).filter (fun Γ => Γ.length = l) with hA
  set a : List (Finset V × V) → ℝ := fun Γ =>
    Real.exp (θ * l) * angProd G d b' (SCGen.occf G b' κ.T x) Γ with ha
  have hM : ∀ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z = ν * ((A z).map a).sum := by
    intro z
    unfold Mrow
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun Γ _ => ?_)
    simp only [ha, hθdef]
    ring
  set S2 : V → ℝ := fun z => ν * ((A z).map (fun Γ => a Γ ^ 2)).sum with hS2
  set N : V → ℝ := fun z => ν * ((A z).length : ℝ) with hN
  have hν0 : 0 ≤ ν := by positivity
  have hS20 : ∀ z, 0 ≤ S2 z := fun z => mul_nonneg hν0 (List.sum_nonneg fun y hy => by
    obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hy; positivity)
  have hN0 : ∀ z, 0 ≤ N z := fun z => mul_nonneg hν0 (Nat.cast_nonneg _)
  have hMz : ∀ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z ^ 2 ≤ S2 z * N z := by
    intro z
    rw [hM z]
    have hcs := mrow_sq_le_list_cs (A z) a
    calc (ν * ((A z).map a).sum) ^ 2 = ν ^ 2 * ((A z).map a).sum ^ 2 := by ring
      _ ≤ ν ^ 2 * ((A z).length * ((A z).map (fun Γ => a Γ ^ 2)).sum) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = S2 z * N z := by simp only [hS2, hN]; ring
  have hSum : ∑ z, S2 z ≤ (d + 1) * (d * Real.exp (2 * SCAng.scH d)) := by
    have e : ∑ z, S2 z = mrowSqMom G κ.ord d b' θ (κ.T.card + 1) (κ.T, x) l := by
      unfold mrowSqMom
      refine sum_congr rfl fun z _ => ?_
      simp only [hS2, hA]
      rw [← List.sum_map_mul_left]
      rw [mrow_sq_le_sum_filter _ (fun Γ : List (Finset V × V) => Γ.length = l)]
      refine congrArg List.sum (List.map_congr_left fun Γ _ => ?_)
      split_ifs <;> simp only [ha, hν]
    rw [e]
    exact mrow_sq_le_mom_root hd hb hτ hord hdeg hθ hθ1 κ.T x _ l
  have hNG : ∀ z, N z ≤ Walks.greenLen G d l x z := fun z =>
    mrow_sq_le_count hord hx d l z
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset V)
    (r := fun z => Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) (f := S2)
    (g := fun z => N z * f z ^ 2) (fun z _ => hS20 z)
    (fun z _ => mul_nonneg (hN0 z) (sq_nonneg _))
    (fun z _ => by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hMz z) (sq_nonneg _))
  refine hCS.trans ?_
  refine mul_le_mul hSum (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hNG z) (sq_nonneg _))
    (sum_nonneg fun z _ => mul_nonneg (hN0 z) (sq_nonneg _)) (by positivity)

/-- **[FIXED-ACTION]** (clocks.md §2: "A fixed-length transition `M_l` using these products
satisfies `|M_l f|² ≤ C G_l(f²)` … This follows by Cauchy–Schwarz and bounded column sums of
`G_l`. A different mixture of starting histories at each row is allowed"; exterior.tex
(fixedaction)). The node under its plan name (§11.2); signature verbatim from the frozen
template. -/
theorem mrow_sq_le {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (κ : DescCfg V) (x : V), κ.Valid G d x →
        ∀ (l : ℕ) (f : V → ℝ),
          (∑ z, Mrow G d κ.b κ.τ κ.ord κ.T x l z * f z) ^ 2 ≤
            C * ∑ z, Walks.greenLen G d l x z * f z ^ 2 :=
  mrow_sq_le_proof hd

/-- Consumer form: the node discharges the `may_assume` proposition `MrowSqStmt d`
(`SCClkRowsDefsStmt.lean`) used by `c7` and `row_disc`. -/
theorem mrow_sq_le_asStmt {d : ℕ} (hd : 2 ≤ d) : MrowSqStmt d := mrow_sq_le hd

end NP
end SCClkRows
end CritFPTAS
