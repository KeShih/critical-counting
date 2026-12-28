import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_ext_sup

/-!
# SC-POSITIVE node `[EXT-DOM-GEN]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §13.3, §14.2 and §16.ext_dom_gen.
Proves `ext_dom_gen_proof : PosExtDomGenStmt d` (frozen statement `SCPositiveSplit.lean:134`), with
no `may_assume`. AI work, not human-reviewed.

Source (positive.md §2): "These numbers are uniformly bounded by the constant supersolution, and
dominate the angle changes on every deletion tree upon arrival on the same dart. This follows by
monotonicity and forgetting previous exclusions."

**Proof.**
1. *Child range* (`edg_bounds`, strong induction on `T`): every recursion family with parent
   activities `0 ≤ λ_v e^{θ_T(v)} ≤ eλ_c` takes values in `[0, p̄]`, `p̄ = pbarPos d`, on all
   subproblems `T ⊆ S`: the vacancy product `R` of the children lies in `(0, 1]` and
   `aR/(1+aR) ≤ eλ_c/(1+eλ_c)`. Both families qualify (`θ = 0`, and `|θ| ≤ b ≤ 1`).
2. *Padding* (`edg_parentOcc_pad`, `edg_sum_fin_pad`): the at most `d` ordered-deletion children
   (`edg_ord_len`: the arrival vertex `x ∉ T` is a neighbour of `v`) padded by zeros into `Fin d`
   give `P(T,v) = parentOcc (λ_v e^{θ}) p` (`aR/(1+aR) = a/(R⁻¹+a)`, `SCGen.prod_fin_pad`).
3. *Induction* (strong induction on `T`): (F4) (`IsF4`, `lam = λ_v`, `hp = θ_T(v)`, `b = b_v`)
   bounds `z + cz³` by `C₄b_v + (d⁻¹Σ_i z_i^q)^{1/q}`; each child `(T_k,u_k)` is an arrival on the
   dart `v → u_k` with history `u_k :: v :: x :: rest` (all outside `T_k`, duplicate-free), so the
   induction hypothesis bounds `z_k` by `extU` of that history; the deletion-tree children are among
   the extension-tree children (`ord T v ⊆ N(v) − (v :: x :: rest)`), and the fuel of `extU` at
   `v :: x :: rest` is one more than at its children (`List.Nodup.length_le_card`), so one unfolding
   of `extUN` gives `extU (v :: x :: rest) = cubInv c Y` with `z + cz³ ≤ Y`; hence `z ≤ cubInv c Y`
   (`cubInv_spec`, `cub_strictMono`).

**Reused (exact names).** `SCGen.kids`, `SCGen.mem_kids`, `SCGen.kids_root_mem`,
`SCGen.length_kids`, `SCGen.prod_fin_pad`, `SCGen.IsSlotOrder` (`SCGenOrdPath`, root); `parentOcc`
(`PoweredContraction`, root); `lamc_pos` (`Basic`); `pbarPos_nonneg`, `pbarPos_lt_one`,
`extUN_nonneg`, `cubInv_nonneg` (`SCPositiveBasic`); `cub_strictMono`, `cubInv_spec`,
`extArg_nonneg` (`SCPositiveN_ext_sup`); patterns: the degree count of `SCGen.opState_len_le`, the
zero padding `SCClkRows.NP.fh_sum_fin_pad` and the parent-occupancy identity
`SCClkRows.NP.fh_parentOcc_eq` (`scclkrowsN_firstHolder`, not in the root, so restated here for an
abstract family); Mathlib `Finset.strongInduction`, `Finset.ssubset_of_subset_of_ssubset`,
`Finset.erase_ssubset`, `List.sum_le_sum`, `List.sum_toFinset`, `List.Nodup.length_le_card`,
`List.toFinset_card_of_nodup`, `List.prod_pos`, `Finset.prod_inv_distrib`,
`Finset.sum_le_sum_of_subset_of_nonneg`, `Real.rpow_le_rpow`, `div_le_div_iff₀`, `mul_le_one₀`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

section edg

/-- Padding a short list by zeros (pattern `SCGen.prod_fin_pad`, `SCClkRows.NP.fh_sum_fin_pad`). -/
lemma edg_sum_fin_pad {α : Type*} (g : α → ℝ) (L : List α) {k : ℕ} (hk : L.length ≤ k) :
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

/-- A finite product of factors in `(0, 1]` lies in `(0, 1]`. -/
lemma edg_prod_mem (l : List ℝ) (h : ∀ y ∈ l, 0 < y ∧ y ≤ 1) : 0 < l.prod ∧ l.prod ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    have ha := h a List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨mul_pos ha.1 h1, mul_le_one₀ ha.2 h1.le h2⟩

/-- **The vacancy form of the parent occupancy** (pattern `SCClkRows.NP.fh_parentOcc_eq`): for a
list of at most `d` children with values `g < 1`, padded by zeros into `Fin d`,
`parentOcc a p = aR/(1+aR)` with `R = Π(1 − g)`. -/
lemma edg_parentOcc_pad {α : Type*} {d : ℕ} (a : ℝ) (L : List α) (g : α → ℝ) (hL : L.length ≤ d)
    (hg : ∀ r ∈ L, g r < 1) (ha : 0 ≤ a) :
    parentOcc a (fun i : Fin d => ((L[(i : ℕ)]?).map g).getD 0) =
      a * (L.map (fun r => 1 - g r)).prod / (1 + a * (L.map (fun r => 1 - g r)).prod) := by
  have hR : 0 < (L.map (fun r => 1 - g r)).prod := by
    refine List.prod_pos fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    linarith [hg r hr]
  have hprod : ∏ i : Fin d, (1 - ((L[(i : ℕ)]?).map g).getD 0) =
      (L.map (fun r => 1 - g r)).prod := by
    rw [← SCGen.prod_fin_pad (fun r => 1 - g r) L hL]
    refine Fintype.prod_congr _ _ fun i => ?_
    cases L[(i : ℕ)]? <;> simp
  unfold parentOcc
  rw [Finset.prod_inv_distrib, hprod]
  generalize (L.map (fun r => 1 - g r)).prod = R at hR ⊢
  have h1 : 0 < 1 + a * R := by positivity
  have h2 : 0 < R⁻¹ + a := by have := inv_pos.2 hR; linarith
  rw [div_eq_div_iff h2.ne' h1.ne']
  field_simp

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `kids R l` has the slot list as its list of roots. -/
lemma edg_kids_map_snd (R : Finset V) (l : List V) : (SCGen.kids R l).map Prod.snd = l := by
  induction l generalizing R with
  | nil => rfl
  | cons u l ih => simp [SCGen.kids, ih]

/-- The child facts at `(T, v)`: `T_k ⊆ T − v`, `u_k ∈ T_k`, `v ∼ u_k`, `u_k ∈ ord T v`. -/
lemma edg_kid {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {v : V}
    {r : Finset V × V} (hr : r ∈ SCGen.kids (T.erase v) (ord T v)) :
    r.1 ⊆ T.erase v ∧ r.2 ∈ r.1 ∧ G.Adj v r.2 ∧ r.2 ∈ ord T v := by
  obtain ⟨h1, h2⟩ := SCGen.mem_kids hr
  refine ⟨h1, SCGen.kids_root_mem (fun y hy => ?_) (hord T v).1 hr,
    (((hord T v).2 r.2).1 h2).2.2, h2⟩
  obtain ⟨hyT, hyv, -⟩ := ((hord T v).2 y).1 hy
  exact Finset.mem_erase.2 ⟨hyv, hyT⟩

/-- Upon arrival on a dart `x → v` with `x ∉ T` there are at most `d` slots (degree `≤ d+1`;
pattern `SCGen.opState_len_le`). -/
lemma edg_ord_len {d : ℕ} {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord)
    (hdeg : ∀ v, G.degree v ≤ d + 1) {T : Finset V} {v x : V} (hxv : G.Adj x v) (hx : x ∉ T) :
    (ord T v).length ≤ d := by
  rw [← List.toFinset_card_of_nodup (hord T v).1]
  have hs : (ord T v).toFinset ⊆ (G.neighborFinset v).erase x := by
    intro u hu
    rw [List.mem_toFinset, (hord T v).2 u] at hu
    exact Finset.mem_erase.2 ⟨fun h => hx (h ▸ hu.1), (G.mem_neighborFinset _ _).2 hu.2.2⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxv.symm),
    G.card_neighborFinset_eq_degree] at hc
  have := hdeg v
  omega

/-- **Child range** ("uniformly bounded … `λe^θ ≤ eλ_c`"): a recursion family whose parent
activities lie in `[0, eλ_c]` takes values in `[0, pbarPos d]` on every subproblem. -/
lemma edg_bounds {d : ℕ} (hd : 2 ≤ d) {ord : Finset V → V → List V}
    (hord : SCGen.IsSlotOrder G ord) {S : Finset V} {lam : V → ℝ} {θ P : Finset V → V → ℝ}
    (hP : IsRecFam ord S lam θ P)
    (ha : ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ lam v * Real.exp (θ T v) ∧
      lam v * Real.exp (θ T v) ≤ Real.exp 1 * lamc d) :
    ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ P T v ∧ P T v ≤ pbarPos d := by
  have hpb1 := pbarPos_lt_one hd
  have hl0 := lamc_pos hd
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hTS v hv
  have hR : 0 < recProd ord P T v ∧ recProd ord P T v ≤ 1 := by
    unfold recProd
    refine edg_prod_mem _ fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2, -⟩ := edg_kid hord hr
    have := ih r.1 (Finset.ssubset_of_subset_of_ssubset h1 (Finset.erase_ssubset hv))
      (h1.trans ((Finset.erase_subset v T).trans hTS)) r.2 h2
    constructor <;> linarith [this.1, this.2]
  rw [hP T hTS v hv]
  obtain ⟨ha0, ha1⟩ := ha T hTS v hv
  generalize lam v * Real.exp (θ T v) = a at ha0 ha1 ⊢
  generalize recProd ord P T v = R at hR ⊢
  have haR0 : 0 ≤ a * R := mul_nonneg ha0 hR.1.le
  have haR : a * R ≤ Real.exp 1 * lamc d := (mul_le_of_le_one_right ha0 hR.2).trans ha1
  have hE0 : 0 ≤ Real.exp 1 * lamc d := by positivity
  refine ⟨div_nonneg haR0 (by linarith), ?_⟩
  unfold pbarPos
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

end edg

/-- **[EXT-DOM-GEN]** (positive.md §2: "These numbers are uniformly bounded by the constant
supersolution, and dominate the angle changes on every deletion tree upon arrival on the same
dart. This follows by monotonicity and forgetting previous exclusions."). -/
theorem ext_dom_gen_proof {d : ℕ} (hd : 2 ≤ d) : PosExtDomGenStmt d := by
  intro q c C₄ hq1 hq2 hc hC₄ hF4 V _ _ G _ hdeg lam hlam b hb ord hord S θ P P' hθ hP hP'
  have hq : 0 < q := by linarith
  have hb0 : ∀ x, 0 ≤ b x := fun x => (hb x).1
  have hl0 := lamc_pos hd
  have hpb1 := pbarPos_lt_one hd
  have hpb0 := pbarPos_nonneg hd
  have hact : ∀ t : ℝ, t ≤ 1 → ∀ v, 0 ≤ lam v * Real.exp t ∧
      lam v * Real.exp t ≤ Real.exp 1 * lamc d := by
    intro t ht v
    refine ⟨mul_nonneg (hlam v).1 (Real.exp_pos _).le, ?_⟩
    calc lam v * Real.exp t ≤ lamc d * Real.exp 1 :=
          mul_le_mul (hlam v).2 (Real.exp_le_exp.2 ht) (Real.exp_pos _).le hl0.le
      _ = Real.exp 1 * lamc d := mul_comm _ _
  have hBP : ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ P T v ∧ P T v ≤ pbarPos d :=
    edg_bounds hd hord hP fun T _ v _ => hact 0 zero_le_one v
  have hBP' : ∀ T ⊆ S, ∀ v ∈ T, 0 ≤ P' T v ∧ P' T v ≤ pbarPos d :=
    edg_bounds hd hord hP' fun T hT v hv =>
      hact _ ((le_abs_self _).trans ((hθ T hT v hv).trans (hb v).2)) v
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hTS v x rest hv hxv hout hnd
  have hxT : x ∉ T := hout x List.mem_cons_self
  -- the children
  obtain ⟨L, hL⟩ : ∃ L, L = SCGen.kids (T.erase v) (ord T v) := ⟨_, rfl⟩
  have hlen : L.length ≤ d := by
    rw [hL, SCGen.length_kids]; exact edg_ord_len hord hdeg hxv hxT
  have hkid : ∀ r ∈ L, r.1 ⊂ T ∧ r.1 ⊆ S ∧ r.2 ∈ r.1 ∧ G.Adj v r.2 ∧
      (∀ y ∈ v :: x :: rest, y ∉ r.1) := by
    intro r hr
    rw [hL] at hr
    obtain ⟨h1, h2, h3, -⟩ := edg_kid hord hr
    refine ⟨Finset.ssubset_of_subset_of_ssubset h1 (Finset.erase_ssubset hv),
      h1.trans ((Finset.erase_subset v T).trans hTS), h2, h3, fun y hy hyr => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (Finset.mem_erase.1 (h1 hyr)).1 rfl
    · exact hout y hy (Finset.mem_of_mem_erase (h1 hyr))
  -- the padded child vectors
  obtain ⟨p, hp⟩ : ∃ p : Fin d → ℝ, p = fun i : Fin d => ((L[(i : ℕ)]?).map (fun r => P r.1 r.2)).getD 0 :=
    ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Fin d → ℝ,
      p' = fun i : Fin d => ((L[(i : ℕ)]?).map (fun r => P' r.1 r.2)).getD 0 := ⟨_, rfl⟩
  have hpb : ∀ i, 0 ≤ p i ∧ p i ≤ pbarPos d := by
    intro i
    rw [hp]
    dsimp only
    cases h : L[(i : ℕ)]? with
    | none => exact ⟨le_rfl, hpb0⟩
    | some r =>
      obtain ⟨-, hS, h2, -⟩ := hkid r (List.mem_of_getElem? h)
      exact hBP r.1 hS r.2 h2
  have hpb' : ∀ i, 0 ≤ p' i ∧ p' i ≤ pbarPos d := by
    intro i
    rw [hp']
    dsimp only
    cases h : L[(i : ℕ)]? with
    | none => exact ⟨le_rfl, hpb0⟩
    | some r =>
      obtain ⟨-, hS, h2, -⟩ := hkid r (List.mem_of_getElem? h)
      exact hBP' r.1 hS r.2 h2
  -- the two parent occupancies
  have hPT : parentOcc (lam v) p = P T v := by
    rw [hp, edg_parentOcc_pad (lam v) L (fun r => P r.1 r.2) hlen (fun r hr => by
      obtain ⟨-, hS, h2, -⟩ := hkid r hr
      exact lt_of_le_of_lt (hBP r.1 hS r.2 h2).2 hpb1) (hlam v).1, hP T hTS v hv]
    simp only [Real.exp_zero, mul_one, recProd, ← hL]
  have hPT' : parentOcc (lam v * Real.exp (θ T v)) p' = P' T v := by
    rw [hp', edg_parentOcc_pad (lam v * Real.exp (θ T v)) L (fun r => P' r.1 r.2) hlen
      (fun r hr => by
        obtain ⟨-, hS, h2, -⟩ := hkid r hr
        exact lt_of_le_of_lt (hBP' r.1 hS r.2 h2).2 hpb1)
      (mul_nonneg (hlam v).1 (Real.exp_pos _).le), hP' T hTS v hv]
    simp only [recProd, ← hL]
  -- (F4) at `(T, v)`
  have key := hF4 (lam v) (θ T v) (b v) (hlam v).1 (hlam v).2 (hθ T hTS v hv) (hb v).2 p p' hpb hpb'
  rw [hPT, hPT'] at key
  -- the fuel
  have hcard : (v :: x :: rest).length ≤ Fintype.card V := hnd.length_le_card
  obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card V - (v :: x :: rest).length := ⟨_, rfl⟩
  have hfuelc : ∀ w : V, extU G d q c C₄ b (w :: v :: x :: rest) =
      extUN G d q c C₄ b m (w :: v :: x :: rest) := by
    intro w; unfold extU; congr 1; simp only [List.length_cons] at hm ⊢; omega
  have hfuelp : extU G d q c C₄ b (v :: x :: rest) =
      extUN G d q c C₄ b (m + 1) (v :: x :: rest) := by
    unfold extU; congr 1; simp only [List.length_cons] at hm hcard ⊢; omega
  -- the child terms against the extension tree
  set E : V → ℝ := fun w => extUN G d q c C₄ b m (w :: v :: x :: rest) ^ q with hE
  have hE0 : ∀ w, 0 ≤ E w := fun w => Real.rpow_nonneg (extUN_nonneg G d q c C₄ b m _) _
  have hsum : ∑ i, |angY (p' i) - angY (p i)| ^ q ≤
      ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: x :: rest), E w := by
    have hsumeq : ∑ i, |angY (p' i) - angY (p i)| ^ q =
        (L.map (fun r => |angY (P' r.1 r.2) - angY (P r.1 r.2)| ^ q)).sum := by
      rw [← edg_sum_fin_pad _ L hlen]
      refine Fintype.sum_congr _ _ fun i => ?_
      rw [hp, hp']
      dsimp only
      cases L[(i : ℕ)]? with
      | none => simp [Real.zero_rpow hq.ne']
      | some r => rfl
    rw [hsumeq]
    calc (L.map (fun r => |angY (P' r.1 r.2) - angY (P r.1 r.2)| ^ q)).sum
        ≤ (L.map (fun r => E r.2)).sum := by
          refine List.sum_le_sum fun r hr => ?_
          obtain ⟨hss, hS, h2, h3, h4⟩ := hkid r hr
          have hnd' : (r.2 :: v :: x :: rest).Nodup :=
            List.nodup_cons.2 ⟨fun hmem => h4 r.2 hmem h2, hnd⟩
          have := ih r.1 hss hS r.2 v (x :: rest) h2 h3 h4 hnd'
          rw [hfuelc] at this
          exact Real.rpow_le_rpow (abs_nonneg _) this hq.le
      _ = ((L.map Prod.snd).map E).sum := by rw [List.map_map]; rfl
      _ = ((ord T v).map E).sum := by rw [hL, edg_kids_map_snd]
      _ = ∑ w ∈ (ord T v).toFinset, E w := (List.sum_toFinset E (hord T v).1).symm
      _ ≤ ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: x :: rest), E w := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun w _ _ => hE0 w
          rw [List.mem_toFinset, (hord T v).2 u] at hu
          obtain ⟨huT, huv, hadj⟩ := hu
          refine Finset.mem_filter.2 ⟨(G.mem_neighborFinset _ _).2 hadj, fun hmem => ?_⟩
          rcases List.mem_cons.1 hmem with h | h
          · exact huv h
          · exact hout u h huT
  -- conclude through `cubInv`
  set Y := C₄ * b v + ((d : ℝ)⁻¹ *
      ∑ w ∈ (G.neighborFinset v).filter (fun w => w ∉ v :: x :: rest), E w) ^ (1 / q) with hY
  have hY0 : 0 ≤ Y := extArg_nonneg d hC₄ hb0 v _ _ fun w => extUN_nonneg G d q c C₄ b m _
  have key2 : |angY (P' T v) - angY (P T v)| + c * |angY (P' T v) - angY (P T v)| ^ 3 ≤ Y := by
    refine key.trans (add_le_add le_rfl (Real.rpow_le_rpow ?_
      (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg d))) (by positivity)))
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hunf : extUN G d q c C₄ b (m + 1) (v :: x :: rest) = cubInv c Y := by
    simp only [extUN, hY, hE]
  rw [hfuelp, hunf]
  by_contra hlt
  have hlt := not_le.1 hlt
  have h1 := cub_strictMono hc (cubInv_nonneg c Y) hlt
  rw [cubInv_spec hc hY0] at h1
  linarith

end CritFPTAS.SCPositive
