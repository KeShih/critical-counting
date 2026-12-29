import CritFPTAS.SCChainDefs
import CritFPTAS.SCInterpN_i6_rect
import CritFPTAS.SCV6N_stat_law_path_act
import CritFPTAS.SCClkRowsRd
import CritFPTAS.SCN10Lemmas

/-!
# SC-CHAIN node `aux_graph_id` (`proof/chain.md:99–110`)

Proves `CritFPTAS.SCChain.N.aux_graph_id_proof`, verbatim type of `SCChainNodes.lean:82`, from the
hypotheses `RetainBasicStmt`, `OwnerPropsStmt`, `SCSparse.FwCondStmt` of the frozen template.
Helpers live in `CritFPTAS.SCChain.AGI`.

Structure: pivot-pattern fibres of `Z_a` (`Za_pattern`), exterior Gibbs identity
(`ext_identity`, from `FwCond`), closed form of `statLaw` (`stat_law_path_act_proof`) giving
`Za_identity` and `activeLawI_eq`; pinning of the pivots with nonzero deficit and of `X ∖ Y`
(`Za_upper`, `Za_lower`; chords excluded by the degree bound); slot-factor comparison for `Hlab`
(`Hlab_bounds`); counts by `nExc` and `|ordRoots ∖ Y|` (`card_excSideSlots_le`, `card_pinA_le`).

Reused: `SCV6.N.stat_law_path_act_proof`, `SCV6.excSideSlots`, `SCInterp.I6R` (`pivAt_inj`,
`pivAt_mem_S`, `bareAt_some_of_bareLive`, `chosen_slot_eq_next`, `ordAddr*`, `slotsTo_*`,
`Kext_nonneg`, `labF_pos`), `SCClkRows.NP.rd_Zw_mono`/`rd_Zw_sdiff_le`, `SCN10.L.Z_le_pow_sdiff`,
`SCN10.hcE_nonneg`, `SCClock.Zw_delete`/`sum_filter_mem_eq`/`Zw_const`/`Zw_congr`,
`AH.statLaw_nonneg`/`statLaw_sum`, `AH.dampU_antitone`, `DirectedProblem.GS_degree_le`, `bdc_inv`.
Adapted (private upstream): the isolated-vertex split of `SCV6N_ext_gibbs_fw.lean:154`; the
`ze_norm_bound` pattern (`SCV6N_ze_norm_bound.lean:89`, live words, `omitLab` labels only).
Negative searches (grep in `CritFPTAS`, `CriticalCounting`, Mathlib): no public bare-live version
of `BarePathDecompStmt`/`ExtGibbsFwStmt` for general labels, no public `hcE` restriction from
`exH` on `univ` to `extV`, no single-vertex pin bound for weighted sums, no `card_sideSlots`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace AGI

open Finset SimpleGraph AH

/-! ## §1. Scalar facts -/

section scalar

variable {d : ℕ}

lemma d_sub_pos (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- `ℓ_y(σ) ≥ 0` for `y ∈ [0, 1]` (`chain.md:5`). -/
lemma ellR_nonneg (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (occ : Bool) :
    0 ≤ ellR d y occ := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  cases occ <;> simp only [ellR, SCSparse.xSpin]
  · simpa using add_nonneg zero_le_one (mul_nonneg h0 h2)
  · simp; linarith

/-- `ℓ_u(σ) > 0` for `u ∈ [0, 1)` (`chain.md:5`). -/
lemma ellR_pos (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (occ : Bool) :
    0 < ellR d y occ := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  cases occ <;> simp only [ellR, SCSparse.xSpin]
  · simpa using add_pos_of_pos_of_nonneg one_pos (mul_nonneg h0 h2)
  · simp; linarith

/-- `κ = 1 + 1/(d-1)` bounds every root factor with label in `[0, 1]`. -/
def kap (d : ℕ) : ℝ := 1 + 1 / ((d : ℝ) - 1)

lemma one_le_kap (hd : 2 ≤ d) : 1 ≤ kap d := by
  unfold kap; have := one_div_nonneg.2 (d_sub_pos hd).le; linarith

/-- `min a 1 ≤ ℓ_y(σ) ≤ κ` for `y ∈ [0, 1 - a]` (`chain.md:5`). -/
lemma ellR_bounds (hd : 2 ≤ d) {a y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 - a) (ha : 0 < a)
    (occ : Bool) : min a 1 ≤ ellR d y occ ∧ ellR d y occ ≤ kap d := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  have hy1 : y ≤ 1 := by linarith
  cases occ <;> simp only [ellR, SCSparse.xSpin, kap]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨(min_le_right _ _).trans (by nlinarith), ?_⟩
    nlinarith
  · simp only [↓reduceIte]
    refine ⟨(min_le_left _ _).trans (by linarith), by linarith⟩

/-- `1 + y X_i(J) = ℓ_y(σ_i)` (`SCSparseDefs.lean:88`, `AHPivotData.lean:163`). -/
lemma one_add_Xsp (hd : 2 ≤ d) {V : Type*} [DecidableEq V] (y : ℝ) (J : Finset V) (i : V) :
    1 + y * Xsp (d := d) J (some i) = ellR d y (decide (i ∈ J)) := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have hd1 : (d : ℝ) - 1 ≠ 0 := (d_sub_pos hd).ne'
  have hd0 : (d : ℝ) ≠ 0 := by have := d_sub_pos hd; positivity
  unfold Xsp spinO spinV ellR SCSparse.xSpin
  by_cases hi : i ∈ J
  · simp [hi]
  · simp only [hi, ↓reduceIte, decide_false, Bool.false_eq_true]
    congr 2
    unfold qd; field_simp; ring

/-- Root activity times the vacant factor: `rootAct(y) ℓ_y(0) = λ_c ℓ_y(1)` (`chain.md:100`). -/
lemma rootAct_mul_ell (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) :
    SCArms.rootAct d y * ellR d y false = lamc d * ellR d y true := by
  have h2 : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 (d_sub_pos hd).le
  have hne : 1 + y / ((d : ℝ) - 1) ≠ 0 := by linarith
  unfold SCArms.rootAct ellR SCSparse.xSpin
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show 1 + y * (1 / ((d : ℝ) - 1)) = 1 + y / ((d : ℝ) - 1) by ring]
  field_simp
  ring

lemma rootAct_nonneg (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    0 ≤ SCArms.rootAct d y := by
  have h2 : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 (d_sub_pos hd).le
  have h3 : 0 ≤ 1 - y := by linarith
  unfold SCArms.rootAct
  have := (lamc_pos hd).le
  exact div_nonneg (mul_nonneg this h3) (by linarith)

lemma rootAct_le (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (_h1 : y ≤ 1) :
    SCArms.rootAct d y ≤ lamc d := by
  have h2 : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 (d_sub_pos hd).le
  unfold SCArms.rootAct
  have hl := (lamc_pos hd).le
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma rootAct_pos (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    0 < SCArms.rootAct d y := by
  have h2 : 0 ≤ y / ((d : ℝ) - 1) := div_nonneg h0 (d_sub_pos hd).le
  unfold SCArms.rootAct
  have := lamc_pos hd
  apply div_pos (mul_pos this (by linarith)) (by linarith)

/-- `q^{I} ℓ_{I}(σ) = 1{¬(I ∧ σ)}`, the attachment indicator (`chain.md:100`). -/
lemma q_mul_ell (hd : 2 ≤ d) (b σ : Bool) :
    (if b then qd d else 1) * ellR d (if b then 1 else 0) σ = if b && σ then 0 else 1 := by
  have hd1 : (d : ℝ) - 1 ≠ 0 := (d_sub_pos hd).ne'
  have hd0 : (d : ℝ) ≠ 0 := by have := d_sub_pos hd; positivity
  cases b <;> cases σ <;> simp [ellR, SCSparse.xSpin, qd]
  field_simp; ring

lemma p0_lt_one' (hd : 2 ≤ d) : p0 d < 1 := p0_lt_one (by omega)

end scalar

section geo

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

lemma termV_mem_S (hw : P.bareLiveP t w) : SCInterp.termV P w ∈ P.S := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨hcv, hvS⟩ := P.bdc_inv w bs hbs
  unfold SCInterp.termV; rw [hbs]; exact hvS hcv

lemma consec_adj (hw : P.bareLiveP t w) (k : ℕ) (hk : k + 1 < t) :
    P.GS.Adj (pivAt P w ⟨k, by omega⟩) (pivAt P w ⟨k + 1, hk⟩) := by
  set kk : Fin t := ⟨k, by omega⟩ with hkk
  obtain ⟨bs, hba, hcur, -, -⟩ := SCInterp.I6R.bareAt_some_of_bareLive P w hw kk
  obtain ⟨u, bs', hbs', hu, rfl⟩ := SCInterp.I6R.chosen_slot_eq_next P w hw kk hba
  have hnext : pivAt P w ⟨k + 1, hk⟩ = u := by
    unfold pivAt
    rw [SCInterp.I6R.bareAt_eq_wpre]
    have : P.bareRun (SCGreen.wpre w (k + 1) (le_of_lt hk)) =
        P.bareRun (SCGreen.wpre w (kk.1 + 1) kk.2) := rfl
    rw [this, hbs']
  have hadj := (P.slot_adj _ _ _ _ hu).1
  rw [hcur] at hadj
  refine ⟨?_, SCInterp.I6R.pivAt_mem_S P w hw kk, SCInterp.I6R.pivAt_mem_S P w hw _⟩
  rw [hnext]; exact hadj

lemma mem_depSet {v : V} : v ∈ depSet P w ↔ ∃ k, pivAt P w k = v := by
  simp [depSet]

lemma pivAt_mem_depSet (k : Fin t) : pivAt P w k ∈ depSet P w :=
  (mem_depSet P w).2 ⟨k, rfl⟩

/-- Facts extracted from `OwnerPropsStmt` (`SCChainDefs.lean:541`). -/
lemma own_facts (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) :
    (SCGreen.barePath P w).toFinset = insert (SCInterp.termV P w) (depSet P w) ∧
    SCInterp.termV P w ∉ depSet P w ∧
    (∀ i ∈ SCInterp.ordRoots P w, ∃ hk : ownerIdxNat P w i < t,
        ownerAsg P w i = pivAt P w ⟨ownerIdxNat P w i, hk⟩ ∧
        P.GS.Adj (ownerAsg P w i) i ∧
        ∀ v ∈ (SCGreen.barePath P w).toFinset, P.GS.Adj v i ↔ v = ownerAsg P w i) ∧
    (∀ k : ℕ, ((SCInterp.ordRoots P w).filter (fun i => ownerIdxNat P w i = k)).card ≤ d - 1) := by
  have h := H_own V P w hw
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

lemma l_sub_S (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) :
    (SCGreen.barePath P w).toFinset ⊆ P.S := by
  rw [(own_facts P w H_own hw).1]
  intro v hv
  rcases mem_insert.1 hv with rfl | hv
  · exact termV_mem_S P w hw
  · obtain ⟨k, rfl⟩ := (mem_depSet P w).1 hv
    exact SCInterp.I6R.pivAt_mem_S P w hw k

lemma pivAt_mem_l (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (k : Fin t) :
    pivAt P w k ∈ (SCGreen.barePath P w).toFinset := by
  rw [(own_facts P w H_own hw).1]; exact mem_insert_of_mem (pivAt_mem_depSet P w k)

lemma termV_mem_l (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) :
    SCInterp.termV P w ∈ (SCGreen.barePath P w).toFinset := by
  rw [(own_facts P w H_own hw).1]; exact mem_insert_self _ _

lemma exX_sub_extV (l : List V) : SCForest.exX P l ⊆ SCClkRows.extV P l := by
  intro x hx
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hx
  obtain ⟨hxl, v, -, hadj⟩ := hx
  exact mem_sdiff.2 ⟨hadj.2.2, hxl⟩

lemma exX_not_mem_l (l : List V) {x : V} (hx : x ∈ SCForest.exX P l) : x ∉ l.toFinset := by
  simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and] at hx
  exact hx.1

lemma extV_not_mem_l (l : List V) {x : V} (hx : x ∈ SCClkRows.extV P l) : x ∉ l.toFinset :=
  (mem_sdiff.1 hx).2

/-- `S ∖ {v_t}` is the disjoint union of the departed pivots and the exterior. -/
lemma mem_erase_termV_iff (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (v : V) :
    v ∈ P.S.erase (SCInterp.termV P w) ↔
      v ∈ depSet P w ∨ v ∈ SCClkRows.extV P (SCGreen.barePath P w) := by
  have hl := (own_facts P w H_own hw).1
  have htd := (own_facts P w H_own hw).2.1
  constructor
  · intro hv
    obtain ⟨hne, hvS⟩ := mem_erase.1 hv
    by_cases hvl : v ∈ (SCGreen.barePath P w).toFinset
    · rw [hl] at hvl
      rcases mem_insert.1 hvl with h | h
      · exact absurd h hne
      · exact Or.inl h
    · exact Or.inr (mem_sdiff.2 ⟨hvS, hvl⟩)
  · rintro (h | h)
    · refine mem_erase.2 ⟨fun he => htd (he ▸ h), ?_⟩
      obtain ⟨k, rfl⟩ := (mem_depSet P w).1 h
      exact SCInterp.I6R.pivAt_mem_S P w hw k
    · refine mem_erase.2 ⟨fun he => ?_, (mem_sdiff.1 h).1⟩
      exact (mem_sdiff.1 h).2 (he ▸ termV_mem_l P w H_own hw)

lemma depSet_not_extV (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (k : Fin t) :
    pivAt P w k ∉ SCClkRows.extV P (SCGreen.barePath P w) :=
  fun h => (mem_sdiff.1 h).2 (pivAt_mem_l P w H_own hw k)

/-- An ordinary root addressed by the side slot `s` of departure `k` is owned by `k`. -/
lemma ownerIdx_of_slot {i : V} (hi : i ∈ SCInterp.ordRoots P w) {k : Fin t} {s : Fin d}
    (hs : s ∈ sideSlots (letterAt w k)) (hslot : slotAt P w k s = some i) :
    ownerIdxNat P w i = k.1 := by
  have hk : k = (SCInterp.I6R.ordAddr P w hi).1 :=
    congrArg Prod.fst (SCInterp.I6R.ordAddr_unique P w hi hs hslot)
  have hex : ∃ k' : Fin t, (SCInterp.slotsTo P w k' i).Nonempty :=
    ⟨k, ⟨s, mem_filter.2 ⟨hs, hslot⟩⟩⟩
  unfold ownerIdxNat
  rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  rw [SCInterp.I6R.slotsTo_eq_of_ordRoots P w hi] at hc
  split_ifs at hc with hck
  · rw [hck, hk]
  · exact absurd hc (by simp)

lemma auxDegY_le (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (k : Fin t) : auxDegY P w Y k ≤ d - 1 := by
  refine le_trans (card_le_card ?_) ((own_facts P w H_own hw).2.2.2 k.1)
  intro x hx
  simp only [mem_filter] at hx ⊢
  exact ⟨hY hx.1, hx.2⟩

end geo


section auxadj

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

lemma auxG_le (Y : Finset V) {x y : V} (h : (auxG P w Y).Adj x y) : P.GS.Adj x y := h.1

lemma auxG_piv_piv (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (j k : Fin t) :
    (auxG P w Y).Adj (pivAt P w j) (pivAt P w k) ↔ (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) := by
  have hinj := SCInterp.I6R.pivAt_inj P w hw
  have hYX : ∀ {x}, x ∈ Y → x ∉ (SCGreen.barePath P w).toFinset := fun hx =>
    exX_not_mem_l P _ (SCInterp.ordRoots_subset P w (hY hx))
  constructor
  · rintro ⟨-, h | ⟨k', h | h⟩ | h | h⟩
    · exact absurd (pivAt_mem_l P w H_own hw j) h.2.1
    · left
      have h1 := hinj h.1; have h2 := hinj h.2
      rw [h1, h2]
    · right
      have h1 := hinj h.1; have h2 := hinj h.2
      rw [h1, h2]
    · exact absurd (pivAt_mem_l P w H_own hw j) (hYX h.1)
    · exact absurd (pivAt_mem_l P w H_own hw k) (hYX h.1)
  · rcases j with ⟨j, hj⟩
    rcases k with ⟨k, hk⟩
    rintro (h | h) <;> simp only at h <;> subst h
    · exact ⟨consec_adj P w hw j hk, Or.inr (Or.inl ⟨⟨j, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨(consec_adj P w hw k hj).symm, Or.inr (Or.inl ⟨⟨k, by omega⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩

lemma auxG_piv_ext (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (k : Fin t) {x : V}
    (hx : x ∈ SCClkRows.extV P (SCGreen.barePath P w)) :
    (auxG P w Y).Adj (pivAt P w k) x ↔ x ∈ Y ∧ ownerIdxNat P w x = k.1 := by
  have hinj := SCInterp.I6R.pivAt_inj P w hw
  have hxl := extV_not_mem_l P _ hx
  have hown := (own_facts P w H_own hw).2.2.1
  constructor
  · rintro ⟨-, h | ⟨k', h | h⟩ | h | h⟩
    · exact absurd (pivAt_mem_l P w H_own hw k) h.2.1
    · exact absurd (h.2 ▸ pivAt_mem_l P w H_own hw _) hxl
    · exact absurd (h.1 ▸ pivAt_mem_l P w H_own hw _) hxl
    · exact absurd (pivAt_mem_l P w H_own hw k)
        (exX_not_mem_l P _ (SCInterp.ordRoots_subset P w (hY h.1)))
    · refine ⟨h.1, ?_⟩
      obtain ⟨hk, heq, -, -⟩ := hown x (hY h.1)
      have := hinj (h.2.trans heq)
      rw [this]
  · rintro ⟨hxY, hxk⟩
    obtain ⟨hk, heq, hadj, -⟩ := hown x (hY hxY)
    have hpk : ownerAsg P w x = pivAt P w k := by
      rw [heq]; congr 1; exact Fin.ext hxk
    refine ⟨hpk ▸ hadj, Or.inr (Or.inr (Or.inr ⟨hxY, hpk.symm⟩))⟩

lemma auxG_ext_ext {Y : Finset V} {x y : V} (hx : x ∈ SCClkRows.extV P (SCGreen.barePath P w))
    (hy : y ∈ SCClkRows.extV P (SCGreen.barePath P w)) :
    (auxG P w Y).Adj x y ↔ P.GS.Adj x y :=
  ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨h, extV_not_mem_l P _ hx, extV_not_mem_l P _ hy⟩⟩⟩

lemma auxAct_piv (hw : P.bareLiveP t w) (u : V → ℝ) (Y : Finset V) (k : Fin t) :
    auxAct P w u Y (pivAt P w k) =
      lamc d * qd d ^ (d + 1 - auxDegPath t k - auxDegY P w Y k) := by
  have hex : ∃ k' : Fin t, pivAt P w k' = pivAt P w k := ⟨k, rfl⟩
  have hc : Classical.choose hex = k :=
    SCInterp.I6R.pivAt_inj P w hw (Classical.choose_spec hex)
  unfold auxAct
  rw [dif_pos hex]
  simp only [hc]

lemma auxAct_ext (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (u : V → ℝ) (Y : Finset V)
    {x : V} (hx : x ∈ SCClkRows.extV P (SCGreen.barePath P w)) :
    auxAct P w u Y x =
      if x ∈ SCForest.exX P (SCGreen.barePath P w) \ Y then SCArms.rootAct d (u x) else lamc d := by
  have hne : ¬ ∃ k : Fin t, pivAt P w k = x := by
    rintro ⟨k, rfl⟩; exact depSet_not_extV P w H_own hw k hx
  unfold auxAct
  rw [dif_neg hne]

lemma auxAct_bounds (hd : 2 ≤ d) (u : V → ℝ) (Y : Finset V)
    (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u i ∧ u i ≤ 1) (v : V) :
    0 ≤ auxAct P w u Y v ∧ auxAct P w u Y v ≤ lamc d := by
  have hl := lamc_pos hd
  have hq0 := (qd_pos hd).le
  have hq1 := (qd_lt_one hd).le
  unfold auxAct
  split_ifs with h1 h2
  · refine ⟨mul_nonneg hl.le (pow_nonneg hq0 _), ?_⟩
    exact mul_le_of_le_one_right hl.le (pow_le_one₀ hq0 hq1)
  · exact ⟨rootAct_nonneg hd (hu v h2).1 (hu v h2).2, rootAct_le hd (hu v h2).1 (hu v h2).2⟩
  · exact ⟨hl.le, le_rfl⟩

end auxadj

section pattern

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

/-- The occupied departed pivots `{v_k : I_k = 1}` of a pivot pattern `I`. -/
def KI (I : Fin t → Bool) : Finset V := (univ.filter (fun k => I k = true)).image (pivAt P w)

/-- `I_n` as a Boolean on `ℕ` (`false` beyond `t`). -/
def bI (I : Fin t → Bool) (n : ℕ) : Bool := if h : n < t then I ⟨n, h⟩ else false

lemma boolSeq_eq_bI (I : Fin t → Bool) (n : ℕ) :
    boolSeq I n = if bI I n then 1 else 0 := by
  unfold boolSeq bI; split_ifs <;> simp_all

lemma bI_fin (I : Fin t → Bool) (k : Fin t) : bI I k.1 = I k := by
  unfold bI; rw [dif_pos k.2]

lemma pivAt_mem_KI (hw : P.bareLiveP t w) (I : Fin t → Bool) (k : Fin t) :
    pivAt P w k ∈ KI P w I ↔ I k = true := by
  unfold KI
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k', hk', he⟩; rw [← SCInterp.I6R.pivAt_inj P w hw he]; exact hk'
  · intro h; exact ⟨k, h, rfl⟩

lemma KI_not_extV (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (I : Fin t → Bool)
    {v : V} (hv : v ∈ KI P w I) : v ∉ SCClkRows.extV P (SCGreen.barePath P w) := by
  unfold KI at hv
  obtain ⟨k, -, rfl⟩ := mem_image.1 hv
  exact depSet_not_extV P w H_own hw k

lemma prod_KI (hw : P.bareLiveP t w) (I : Fin t → Bool) (f : V → ℝ) :
    ∏ v ∈ KI P w I, f v = ∏ k : Fin t, if I k then f (pivAt P w k) else 1 := by
  unfold KI
  rw [prod_image (fun x _ y _ h => SCInterp.I6R.pivAt_inj P w hw h), prod_filter]

/-- A configuration of `S ∖ {v_t}` with pivot pattern `I` is `K_I ∪ (K ∩ ext)`. -/
lemma pattern_split (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) (I : Fin t → Bool)
    {K : Finset V} (hK : K ⊆ P.S.erase (SCInterp.termV P w))
    (hpat : ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k) :
    K = KI P w I ∪ (K ∩ SCClkRows.extV P (SCGreen.barePath P w)) := by
  ext v
  simp only [mem_union, mem_inter]
  constructor
  · intro hv
    rcases (mem_erase_termV_iff P w H_own hw v).1 (hK hv) with h | h
    · obtain ⟨k, rfl⟩ := (mem_depSet P w).1 h
      left
      rw [pivAt_mem_KI P w hw, ← hpat k]
      simpa using hv
    · exact Or.inr ⟨hv, h⟩
  · rintro (h | h)
    · unfold KI at h
      obtain ⟨k, hk, rfl⟩ := mem_image.1 h
      have := hpat k
      rw [(mem_filter.1 hk).2] at this
      simpa using this
    · exact h.1

open Classical in
/-- Fibre of the pivot pattern `I` in `Zw(G_a)` (`chain.md:101`). -/
lemma sum_pattern (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (b : V → ℝ) (I : Fin t → Bool) :
    ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
        (∏ v ∈ K, b v) * (if ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k then 1 else 0) =
      ∑ J ∈ indepSets P.GS (SCClkRows.extV P (SCGreen.barePath P w)),
        (if IsIndep (auxG P w Y) (KI P w I ∪ J) then ∏ v ∈ KI P w I ∪ J, b v else 0) := by
  set E := SCClkRows.extV P (SCGreen.barePath P w)
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun K => K ∩ E) (fun J => KI P w I ∪ J) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    simp only [mem_filter, SCClock.mem_indepSets] at hK ⊢
    obtain ⟨⟨hKS, hKi⟩, hpat⟩ := hK
    have hsplit := pattern_split P w H_own hw I hKS hpat
    refine ⟨⟨inter_subset_right, fun x hx y hy hxy => ?_⟩, ?_⟩
    · exact hKi x (mem_inter.1 hx).1 y (mem_inter.1 hy).1
        ((auxG_ext_ext P w (mem_inter.1 hx).2 (mem_inter.1 hy).2).2 hxy)
    · rw [← hsplit]; exact hKi
  · intro J hJ
    simp only [mem_filter, SCClock.mem_indepSets] at hJ ⊢
    obtain ⟨⟨hJE, -⟩, hind⟩ := hJ
    refine ⟨⟨fun v hv => ?_, hind⟩, fun k => ?_⟩
    · rcases mem_union.1 hv with h | h
      · unfold KI at h
        obtain ⟨k, -, rfl⟩ := mem_image.1 h
        exact (mem_erase_termV_iff P w H_own hw _).2 (Or.inl (pivAt_mem_depSet P w k))
      · exact (mem_erase_termV_iff P w H_own hw _).2 (Or.inr (hJE h))
    · have hnJ : pivAt P w k ∉ J := fun h => depSet_not_extV P w H_own hw k (hJE h)
      have := pivAt_mem_KI P w hw I k
      cases hIk : I k <;> simp_all
  · intro K hK
    simp only [mem_filter, SCClock.mem_indepSets] at hK
    exact (pattern_split P w H_own hw I hK.1.1 hK.2).symm
  · intro J hJ
    simp only [mem_filter, SCClock.mem_indepSets] at hJ
    ext v
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, hvE⟩
      · exact absurd hvE (KI_not_extV P w H_own hw I h)
      · exact h
    · intro h; exact ⟨Or.inr h, hJ.1.1 h⟩
  · intro K hK
    simp only [mem_filter, SCClock.mem_indepSets] at hK
    rw [← pattern_split P w H_own hw I hK.1.1 hK.2]

open Classical in
/-- `K_I ∪ J` is `G_a`-independent iff `I` is path-independent and `J` avoids occupied owners (`chain.md:99`). -/
lemma indep_KI_union_iff (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (I : Fin t → Bool) {J : Finset V}
    (hJ : J ∈ indepSets P.GS (SCClkRows.extV P (SCGreen.barePath P w))) :
    IsIndep (auxG P w Y) (KI P w I ∪ J) ↔
      (∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true)) ∧
      (∀ i ∈ Y, i ∈ J → bI I (ownerIdxNat P w i) = false) := by
  obtain ⟨hJE, hJi⟩ := SCClock.mem_indepSets.1 hJ
  have hown := (own_facts P w H_own hw).2.2.1
  constructor
  · intro hind
    refine ⟨fun k ⟨h1, h2⟩ => ?_, fun i hi hiJ => ?_⟩
    · refine hind _ (mem_union_left _ ((pivAt_mem_KI P w hw I _).2 h1)) _
        (mem_union_left _ ((pivAt_mem_KI P w hw I _).2 h2)) ?_
      exact (auxG_piv_piv P w H_own hw hY _ _).2 (Or.inl rfl)
    · obtain ⟨hk, -, -, -⟩ := hown i (hY hi)
      have hbe : bI I (ownerIdxNat P w i) = I ⟨_, hk⟩ := bI_fin I ⟨_, hk⟩
      rw [hbe]
      by_contra hb
      have hb' : I ⟨ownerIdxNat P w i, hk⟩ = true := by simpa using hb
      refine hind _ (mem_union_left _ ((pivAt_mem_KI P w hw I _).2 hb')) i (mem_union_right _ hiJ) ?_
      exact (auxG_piv_ext P w H_own hw hY _ (hJE hiJ)).2 ⟨hi, rfl⟩
  · rintro ⟨hpath, hroot⟩
    have key : ∀ k : Fin t, I k = true → ∀ x ∈ J, ¬ (auxG P w Y).Adj (pivAt P w k) x := by
      intro k hk x hx hadj
      obtain ⟨hxY, hxk⟩ := (auxG_piv_ext P w H_own hw hY k (hJE hx)).1 hadj
      have := hroot x hxY hx
      rw [hxk, bI_fin, hk] at this
      exact Bool.noConfusion this
    intro x hx y hy hxy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · unfold KI at hx hy
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      rcases (auxG_piv_piv P w H_own hw hY j k).1 hxy with h | h
      · exact hpath ⟨j.1, by omega⟩ ⟨by simpa using (mem_filter.1 hj).2,
          by convert (mem_filter.1 hk).2 using 2; exact Fin.ext h⟩
      · exact hpath ⟨k.1, by omega⟩ ⟨by simpa using (mem_filter.1 hk).2,
          by convert (mem_filter.1 hj).2 using 2; exact Fin.ext h⟩
    · unfold KI at hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact key k (mem_filter.1 hk).2 y hy hxy
    · unfold KI at hy
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      exact key k (mem_filter.1 hk).2 x hx hxy.symm
    · exact hJi x hx y hy hxy.1

end pattern

section zapattern

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

/-- Path independence indicator of a pivot pattern (`SCV6Defs.lean:652`). -/
def pathInd (I : Fin t → Bool) : ℝ :=
  ∏ k : Fin (t - 1), if I ⟨k.1, by omega⟩ && I ⟨k.1 + 1, by omega⟩ then (0 : ℝ) else 1

/-- Pivot activities `∏_{k : I_k = 1} λ_c q^{d+1-deg_path(k)}` (`chain.md:100`). -/
def pathAct (d : ℕ) (I : Fin t → Bool) : ℝ :=
  ∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - auxDegPath t k) else 1

/-- The real label `I_n ∈ {0, 1}`. -/
def bv (I : Fin t → Bool) (n : ℕ) : ℝ := if bI I n then 1 else 0

/-- The exterior partition sum with labels `I_{k(i)}` on `Y` and `u` on `X ∖ Y` (`chain.md:101`). -/
def WtY (Y : Finset V) (u : V → ℝ) (I : Fin t → Bool) : ℝ :=
  ∑ J ∈ indepSets P.GS (SCClkRows.extV P (SCGreen.barePath P w)),
    lamc d ^ J.card * (∏ i ∈ Y, ellR d (bv I (ownerIdxNat P w i)) (decide (i ∈ J))) *
      ∏ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, ellR d (u v) (decide (v ∈ J))

lemma pathInd_eq (I : Fin t → Bool) :
    pathInd I = if (∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true))
      then 1 else 0 := by
  unfold pathInd
  split_ifs with hc
  · refine prod_eq_one fun k _ => ?_
    have := hc k
    cases h1 : I ⟨k.1, by omega⟩ <;> cases h2 : I ⟨k.1 + 1, by omega⟩ <;> simp_all
  · push Not at hc
    obtain ⟨k, h1, h2⟩ := hc
    exact prod_eq_zero (mem_univ k) (by simp [h1, h2])

lemma rootc_eq {Y : Finset V} (I : Fin t → Bool) (J : Finset V) :
    (∏ i ∈ Y, if bI I (ownerIdxNat P w i) && decide (i ∈ J) then (0 : ℝ) else 1) =
      if (∀ i ∈ Y, i ∈ J → bI I (ownerIdxNat P w i) = false) then 1 else 0 := by
  split_ifs with hc
  · refine prod_eq_one fun i hi => ?_
    by_cases hiJ : i ∈ J
    · simp [hc i hi hiJ]
    · simp [hiJ]
  · push Not at hc
    obtain ⟨i, hi, hiJ, hb⟩ := hc
    exact prod_eq_zero hi (by simp [hiJ, hb])

open Classical in
lemma ite_indep (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (b : V → ℝ) (I : Fin t → Bool) {J : Finset V}
    (hJ : J ∈ indepSets P.GS (SCClkRows.extV P (SCGreen.barePath P w))) :
    (if IsIndep (auxG P w Y) (KI P w I ∪ J) then ∏ v ∈ KI P w I ∪ J, b v else 0) =
      pathInd I * (∏ i ∈ Y, if bI I (ownerIdxNat P w i) && decide (i ∈ J) then (0 : ℝ) else 1) *
        ((∏ v ∈ KI P w I, b v) * ∏ v ∈ J, b v) := by
  have hdisj : Disjoint (KI P w I) J := disjoint_left.2 fun v hv hvJ =>
    KI_not_extV P w H_own hw I hv ((SCClock.mem_indepSets.1 hJ).1 hvJ)
  rw [pathInd_eq, rootc_eq, prod_union hdisj]
  have hiff := indep_KI_union_iff P w H_own hw hY I hJ
  by_cases h1 : (∀ k : Fin (t - 1), ¬ (I ⟨k.1, by omega⟩ = true ∧ I ⟨k.1 + 1, by omega⟩ = true))
  · by_cases h2 : (∀ i ∈ Y, i ∈ J → bI I (ownerIdxNat P w i) = false)
    · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 (hiff.1 h).2), if_neg h2]; ring
  · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1]; ring

/-- Root factors on `X ∖ Y` absorb the root activities (`chain.md:100`). -/
lemma prod_ext_identity {E A J : Finset V} (hA : A ⊆ E) (hJ : J ⊆ E) (g : V → ℝ)
    (ℓ : V → Bool → ℝ) (lam : ℝ) (h : ∀ v ∈ A, g v * ℓ v false = lam * ℓ v true) :
    (∏ i ∈ A, ℓ i false) * ∏ v ∈ J, (if v ∈ A then g v else lam) =
      lam ^ J.card * ∏ i ∈ A, ℓ i (decide (i ∈ J)) := by
  have eA : ∀ f : V → ℝ, ∏ i ∈ A, f i = ∏ v ∈ E, (if v ∈ A then f v else 1) := fun f => by
    rw [prod_ite_mem, inter_eq_right.2 hA]
  have eJ : ∀ f : V → ℝ, ∏ i ∈ J, f i = ∏ v ∈ E, (if v ∈ J then f v else 1) := fun f => by
    rw [prod_ite_mem, inter_eq_right.2 hJ]
  rw [eA, eJ, ← prod_const, eJ, eA, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hvA : v ∈ A <;> by_cases hvJ : v ∈ J <;> simp [hvA, hvJ]
  rw [mul_comm]; exact h v hvA

lemma auxDegY_eq (Y : Finset V) (k : Fin t) :
    auxDegY P w Y k = (Y.filter (fun i => ownerIdxNat P w i = k.1)).card := by
  unfold auxDegY; congr 1

lemma prod_Y_q (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (I : Fin t → Bool) (c : ℝ) :
    ∏ i ∈ Y, (if bI I (ownerIdxNat P w i) then c else 1) =
      ∏ k : Fin t, if I k then c ^ auxDegY P w Y k else 1 := by
  have hmap : ∀ i ∈ Y, ownerIdxNat P w i ∈ range t := fun i hi =>
    mem_range.2 ((own_facts P w H_own hw).2.2.1 i (hY hi)).1
  rw [← prod_fiberwise_of_maps_to hmap]
  have hR : (∏ k : Fin t, if I k then c ^ auxDegY P w Y k else 1) =
      ∏ n ∈ range t, (if bI I n then c ^ (Y.filter (fun i => ownerIdxNat P w i = n)).card
        else 1) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun k _ => ?_
    rw [bI_fin, auxDegY_eq]
  rw [hR]
  refine prod_congr rfl fun n _ => ?_
  rw [prod_congr rfl (g := fun _ => if bI I n then c else 1) (fun i hi => by
    rw [(mem_filter.1 hi).2]), prod_const]
  split_ifs <;> simp

lemma pathAct_split (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w)
    {Y : Finset V} (hY : Y ⊆ SCInterp.ordRoots P w) (I : Fin t → Bool) :
    (∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - auxDegPath t k - auxDegY P w Y k) else 1) *
        (∏ k : Fin t, if I k then qd d ^ auxDegY P w Y k else 1) = pathAct d I := by
  unfold pathAct
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  cases I k
  · simp
  · simp only [↓reduceIte]
    have h1 := auxDegY_le P w H_own hw hY k
    have h2 : auxDegPath t k ≤ 2 := by unfold auxDegPath; split_ifs <;> omega
    rw [mul_assoc, ← pow_add]
    congr 2
    omega

open Classical in
/-- Per-pattern identity `∏_{X∖Y} ℓ_u(0) · Z_a[I] = pathInd · pathAct · W(I)` (`chain.md:100–101`). -/
lemma Za_pattern (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w)
    {Y : Finset V} (hY : Y ⊆ SCInterp.ordRoots P w) (u : V → ℝ)
    (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u i) (I : Fin t → Bool) :
    (∏ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, ellR d (u i) false) *
        ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
          (∏ v ∈ K, auxAct P w u Y v) *
            (if ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k then 1 else 0) =
      pathInd I * pathAct d I * WtY P w Y u I := by
  classical
  set X := SCForest.exX P (SCGreen.barePath P w)
  set E := SCClkRows.extV P (SCGreen.barePath P w)
  rw [sum_pattern P w H_own hw, mul_sum]
  unfold WtY
  rw [mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hJE := (SCClock.mem_indepSets.1 hJ).1
  rw [ite_indep P w H_own hw hY _ I hJ, prod_KI P w hw]
  simp only [auxAct_piv P w hw]
  have hext : (∏ i ∈ X \ Y, ellR d (u i) false) * ∏ v ∈ J, auxAct P w u Y v =
      lamc d ^ J.card * ∏ i ∈ X \ Y, ellR d (u i) (decide (i ∈ J)) := by
    rw [prod_congr rfl (fun v hv => auxAct_ext P w H_own hw u Y (hJE hv))]
    exact prod_ext_identity (sdiff_subset.trans (exX_sub_extV P _)) hJE _ (fun v b => ellR d (u v) b)
      (lamc d) (fun v hv => rootAct_mul_ell hd (hu v hv))
  have hroot : (∏ i ∈ Y, if bI I (ownerIdxNat P w i) && decide (i ∈ J) then (0 : ℝ) else 1) =
      (∏ k : Fin t, if I k then qd d ^ auxDegY P w Y k else 1) *
        ∏ i ∈ Y, ellR d (bv I (ownerIdxNat P w i)) (decide (i ∈ J)) := by
    rw [← prod_Y_q P w H_own hw hY, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← q_mul_ell hd]
    unfold bv
    cases bI I (ownerIdxNat P w i) <;> simp
  rw [hroot, ← pathAct_split P w hd H_own hw hY I]
  calc (∏ i ∈ X \ Y, ellR d (u i) false) *
        (pathInd I * ((∏ k : Fin t, if I k then qd d ^ auxDegY P w Y k else 1) *
          ∏ i ∈ Y, ellR d (bv I (ownerIdxNat P w i)) (decide (i ∈ J))) *
        ((∏ k : Fin t, if I k then lamc d * qd d ^ (d + 1 - auxDegPath t k - auxDegY P w Y k)
            else 1) * ∏ v ∈ J, auxAct P w u Y v))
      = pathInd I * ((∏ k : Fin t, if I k then lamc d * qd d ^
            (d + 1 - auxDegPath t k - auxDegY P w Y k) else 1) *
          (∏ k : Fin t, if I k then qd d ^ auxDegY P w Y k else 1)) *
          (((∏ i ∈ X \ Y, ellR d (u i) false) * ∏ v ∈ J, auxAct P w u Y v) *
            ∏ i ∈ Y, ellR d (bv I (ownerIdxNat P w i)) (decide (i ∈ J))) := by ring
    _ = _ := by rw [hext]; ring

end zapattern

section split

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Isolated-vertex split of `indepSets H univ` (adapted from `SCV6N_ext_gibbs_fw.lean:154`). -/
lemma sum_indepSets_split (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V)
    (hH : ∀ x y, H.Adj x y → x ∈ T ∧ y ∈ T) (b : V → ℝ) (g : Finset V → ℝ)
    (hg : ∀ K : Finset V, g K = g (K ∩ T)) :
    ∑ K ∈ indepSets H univ, (∏ v ∈ K, b v) * g K =
      (∑ B ∈ (univ \ T).powerset, ∏ v ∈ B, b v) *
        (∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * g J) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨B, J⟩ hp
    obtain ⟨hB, hJ⟩ := Finset.mem_product.1 hp
    have hBsub : B ⊆ univ \ T := Finset.mem_powerset.1 hB
    obtain ⟨-, hJind⟩ := SCClock.mem_indepSets.1 hJ
    refine SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, fun x hx y hy hadj => ?_⟩
    obtain ⟨hxT, hyT⟩ := hH x y hadj
    have hxJ : x ∈ J := (Finset.mem_union.1 hx).resolve_left
      (fun h => (Finset.mem_sdiff.1 (hBsub h)).2 hxT)
    have hyJ : y ∈ J := (Finset.mem_union.1 hy).resolve_left
      (fun h => (Finset.mem_sdiff.1 (hBsub h)).2 hyT)
    exact hJind x hxJ y hyJ hadj
  · rintro ⟨B1, J1⟩ hp1 ⟨B2, J2⟩ hp2 heq
    obtain ⟨hB1, hJ1⟩ := Finset.mem_product.1 hp1
    obtain ⟨hB2, hJ2⟩ := Finset.mem_product.1 hp2
    have hB1s : B1 ⊆ univ \ T := Finset.mem_powerset.1 hB1
    have hB2s : B2 ⊆ univ \ T := Finset.mem_powerset.1 hB2
    have hJ1T : J1 ⊆ T := (SCClock.mem_indepSets.1 hJ1).1
    have hJ2T : J2 ⊆ T := (SCClock.mem_indepSets.1 hJ2).1
    have key : ∀ {B J : Finset V}, B ⊆ univ \ T → J ⊆ T → (B ∪ J) ∩ T = J ∧ (B ∪ J) \ T = B :=
      fun {B J} hB hJ => by
        constructor
        · ext v; simp only [mem_inter, mem_union]
          exact ⟨fun ⟨h, hvT⟩ => h.resolve_left (fun hv => (mem_sdiff.1 (hB hv)).2 hvT),
            fun h => ⟨Or.inr h, hJ h⟩⟩
        · ext v; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨h, hvT⟩ => h.resolve_right (fun hv => hvT (hJ hv)),
            fun h => ⟨Or.inl h, (mem_sdiff.1 (hB h)).2⟩⟩
    have e1 := key hB1s hJ1T
    have e2 := key hB2s hJ2T
    simp only at heq
    refine Prod.ext ?_ ?_
    · rw [← e1.2, heq, e2.2]
    · rw [← e1.1, heq, e2.1]
  · intro K hK
    obtain ⟨-, hKind⟩ := SCClock.mem_indepSets.1 hK
    refine ⟨(K \ T, K ∩ T), Finset.mem_product.2 ⟨Finset.mem_powerset.2 ?_,
      SCClock.mem_indepSets.2 ⟨Finset.inter_subset_right, fun x hx y hy =>
        hKind x (Finset.mem_inter.1 hx).1 y (Finset.mem_inter.1 hy).1⟩⟩, ?_⟩
    · intro x hx; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hx).2⟩
    · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  · rintro ⟨B, J⟩ hp
    obtain ⟨hB, hJ⟩ := Finset.mem_product.1 hp
    have hBsub : B ⊆ univ \ T := Finset.mem_powerset.1 hB
    have hJT : J ⊆ T := (SCClock.mem_indepSets.1 hJ).1
    have hdisj : Disjoint B J := Finset.disjoint_left.2 fun x hxB hxJ =>
      (Finset.mem_sdiff.1 (hBsub hxB)).2 (hJT hxJ)
    have hinter : (B ∪ J) ∩ T = J := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hxT⟩ => h.resolve_left (fun hxB => (Finset.mem_sdiff.1 (hBsub hxB)).2 hxT),
        fun hxJ => ⟨Or.inr hxJ, hJT hxJ⟩⟩
    simp only
    rw [Finset.prod_union hdisj, hg (B ∪ J), hinter]
    ring

/-- Normalized form: the hard-core expectation on `univ` equals that on `T`. -/
lemma ratio_univ_eq (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V)
    (hH : ∀ x y, H.Adj x y → x ∈ T ∧ y ∈ T) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (g : Finset V → ℝ)
    (hg : ∀ K : Finset V, g K = g (K ∩ T)) :
    (∑ K ∈ indepSets H univ, (∏ v ∈ K, b v) * g K) / SCClock.Zw H b univ =
      (∑ J ∈ indepSets H T, (∏ v ∈ J, b v) * g J) / SCClock.Zw H b T := by
  have h1 := sum_indepSets_split H T hH b g hg
  have h2 := sum_indepSets_split H T hH b (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at h2
  have hc : 0 < ∑ B ∈ (univ \ T).powerset, ∏ v ∈ B, b v := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ?_
    have := single_le_sum (f := fun B : Finset V => ∏ v ∈ B, b v)
      (fun B _ => prod_nonneg fun v _ => hb v) (empty_mem_powerset (univ \ T))
    simpa using this
  unfold SCClock.Zw
  rw [h1, h2, mul_div_mul_left _ _ hc.ne']

end split

section extid

lemma ellR_false_pos {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) : 0 < ellR d y false := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  simp only [ellR, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
  nlinarith [mul_nonneg h0 h2]

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

lemma exH_adj_mem (l : List V) {x y : V} (h : (SCForest.exH P l).Adj x y) :
    x ∈ SCClkRows.extV P l ∧ y ∈ SCClkRows.extV P l :=
  ⟨mem_sdiff.2 ⟨h.1.2.1, h.2.1⟩, mem_sdiff.2 ⟨h.1.2.2, h.2.2⟩⟩

lemma indepSets_exH_eq (l : List V) :
    indepSets (SCForest.exH P l) (SCClkRows.extV P l) = indepSets P.GS (SCClkRows.extV P l) := by
  ext J
  simp only [SCClock.mem_indepSets]
  constructor
  · rintro ⟨hJ, hi⟩
    exact ⟨hJ, fun x hx y hy hxy => hi x hx y hy
      ⟨hxy, (mem_sdiff.1 (hJ hx)).2, (mem_sdiff.1 (hJ hy)).2⟩⟩
  · rintro ⟨hJ, hi⟩
    exact ⟨hJ, fun x hx y hy hxy => hi x hx y hy hxy.1⟩

/-- `Z_e = ∑_{J ⊆ ext} λ_c^{|J|} ∏_{X} ℓ_{u_i}(σ_i)` (`SCChainDefs.lean:278`). -/
lemma Ze_eq_sum (hd : 2 ≤ d) (l : List V) (u : V → ℝ) :
    Ze P l u = ∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
      lamc d ^ J.card * ∏ i ∈ SCForest.exX P l, ellR d (u i) (decide (i ∈ J)) := by
  unfold Ze SCScores.labF SCClock.hcE
  have hZ := (SCClock.Zw_pos (G := P.GS) (fun _ => (lamc_pos hd).le) (SCClkRows.extV P l)).ne'
  rw [mul_div_cancel₀ _ hZ]
  refine sum_congr rfl fun J _ => ?_
  rw [prod_const]
  congr 1
  exact prod_congr rfl fun i _ => one_add_Xsp hd (u i) J i

/-- Real-cast form of `fNum` at real labels (`SCSparseDefs.lean:190`). -/
lemma fNum_cl (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ)
    (Y D ω : Finset V) (y0 : V → ℝ) :
    SCSparse.fNum H X d u Y D ω (SCSparse.cl y0) =
      ((∑ I ∈ indepSets H (SCArms.jSet H (SCArms.extAct d X u) D ω),
        (∏ v ∈ I, SCArms.extAct d X u v) *
          ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) : ℝ) : ℂ) := by
  unfold SCSparse.fNum
  push_cast
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [SCSparse.ellC, ellR, SCSparse.cl]

/-- The real numerator of `F_ω` at labels in `[0, 1]` is positive (`sparse.md:17`). -/
lemma fReal_pos (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y D ω : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (y0 : V → ℝ)
    (hy : ∀ i ∈ Y, 0 ≤ y0 i ∧ y0 i ≤ 1) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) :
    0 < ∑ I ∈ indepSets H (SCArms.jSet H (SCArms.extAct d X u) D ω),
        (∏ v ∈ I, SCArms.extAct d X u v) *
          ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) := by
  have hnn : ∀ I, 0 ≤ (∏ v ∈ I, SCArms.extAct d X u v) *
      ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ I)) / ellR d (u i) (decide (i ∈ I)) := fun I =>
    mul_nonneg (prod_nonneg fun v _ => hact v) (prod_nonneg fun i hi =>
      div_nonneg (ellR_nonneg hd (hy i hi).1 (hy i hi).2 _)
        (ellR_pos hd (hu i hi).1 (hu i hi).2 _).le)
  refine Finset.sum_pos' (fun I _ => hnn I) ⟨∅, SCClock.empty_mem_indepSets _, ?_⟩
  simp only [prod_empty, one_mul, Finset.notMem_empty, decide_false]
  exact prod_pos fun i hi => div_pos (ellR_false_pos hd (hy i hi).1)
    (ellR_pos hd (hu i hi).1 (hu i hi).2 _)

lemma extAct_nonneg' (hd : 2 ≤ d) {X : Finset V} {u : V → ℝ} (hu : ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1)
    (v : V) : 0 ≤ SCArms.extAct d X u v := by
  unfold SCArms.extAct
  split_ifs with h
  · exact rootAct_nonneg hd (hu v h).1 (hu v h).2
  · exact (lamc_pos hd).le

/-- Real part of `(FwCond)` (`SCSparseDefs.lean:517`). -/
lemma Fw_re_mul (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {Y D : Finset V} (hYX : Y ⊆ X)
    (hFar : SCSparse.FarFromD H D Y) {u : V → ℝ} (hu : ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1)
    (huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) {ω : Finset V} (hω : ω ⊆ D) (y0 : V → ℝ) :
    (SCSparse.Fw H X d u Y D ω (SCSparse.cl y0)).re *
        (∑ K ∈ indepSets H univ, if K ∩ D = ω then ∏ v ∈ K, SCArms.extAct d X u v else 0) =
      ∑ K ∈ indepSets H univ, if K ∩ D = ω then (∏ v ∈ K, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K)) / ellR d (u i) (decide (i ∈ K)) else 0 := by
  have hact := extAct_nonneg' hd hu
  have hactY : ∀ i ∈ Y, 0 < SCArms.extAct d X u i := fun i hi => by
    unfold SCArms.extAct; rw [if_pos (hYX hi)]; exact rootAct_pos hd (huY i hi).1 (huY i hi).2
  have h := H_fwc V H X u Y D hact hactY huY hFar ω hω (SCSparse.cl y0)
  have hL : (∑ K ∈ indepSets H univ, if K ∩ D = ω then
        ((∏ v ∈ K, SCArms.extAct d X u v : ℝ) : ℂ) *
          ∏ i ∈ Y, SCSparse.ellC d (SCSparse.cl y0 i) (decide (i ∈ K)) /
            SCSparse.ellC d (u i : ℂ) (decide (i ∈ K)) else 0) =
      ((∑ K ∈ indepSets H univ, if K ∩ D = ω then (∏ v ∈ K, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K)) / ellR d (u i) (decide (i ∈ K)) else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun K _ => ?_
    split_ifs
    · rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      rw [Complex.ofReal_div]
      simp [SCSparse.ellC, ellR, SCSparse.cl]
    · simp
  rw [hL] at h
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_mul_ofReal] at h2
  exact h2.symm

/-- `ν`-average of `Re F_ω(y)` as a ratio of `π`-sums (`chain.md:12`, `sparse.md:17`). -/
lemma nuExp_Fw_eq (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) (H : SimpleGraph V)
    [DecidableRel H.Adj] (X : Finset V) {Y D : Finset V} (hYX : Y ⊆ X)
    (hFar : SCSparse.FarFromD H D Y) {u : V → ℝ} (hu : ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1)
    (huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (y0 : V → ℝ) :
    nuExp H X d u D (fun ω => (SCSparse.Fw H X d u Y D ω (SCSparse.cl y0)).re) =
      (∑ K ∈ indepSets H univ, (∏ v ∈ K, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K)) / ellR d (u i) (decide (i ∈ K))) /
        SCClock.Zw H (SCArms.extAct d X u) univ := by
  unfold nuExp nuLaw SCClock.hcE
  simp_rw [mul_ite, mul_one, mul_zero]
  have hstep : ∀ ω ∈ D.powerset,
      (∑ K ∈ indepSets H univ, if K ∩ D = ω then ∏ v ∈ K, SCArms.extAct d X u v else 0) /
          SCClock.Zw H (SCArms.extAct d X u) univ *
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl y0)).re =
      (∑ K ∈ indepSets H univ, if K ∩ D = ω then (∏ v ∈ K, SCArms.extAct d X u v) *
        ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K)) / ellR d (u i) (decide (i ∈ K)) else 0) /
          SCClock.Zw H (SCArms.extAct d X u) univ := by
    intro ω hω
    rw [div_mul_eq_mul_div, mul_comm, Fw_re_mul hd H_fwc H X hYX hFar hu huY
      (mem_powerset.1 hω) y0]
  rw [sum_congr rfl hstep, ← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun K _ => ?_
  rw [sum_ite_eq]
  rw [if_pos (mem_powerset.2 inter_subset_right)]

/-- Exterior Gibbs identity `Z_e · E_ν[Re F_ω(y)] = W(y)` (`chain.md:101`). -/
lemma ext_identity (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) (l : List V) {Y D : Finset V}
    (hYX : Y ⊆ SCForest.exX P l) (hFar : SCSparse.FarFromD (SCForest.exH P l) D Y) {u : V → ℝ}
    (hu : ∀ i ∈ SCForest.exX P l, 0 ≤ u i ∧ u i ≤ 1) (huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1)
    (y0 : V → ℝ) :
    Ze P l u * nuExp (SCForest.exH P l) (SCForest.exX P l) d u D
        (fun ω => (SCSparse.Fw (SCForest.exH P l) (SCForest.exX P l) d u Y D ω
          (SCSparse.cl y0)).re) =
      ∑ J ∈ indepSets P.GS (SCClkRows.extV P l),
        lamc d ^ J.card * (∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ J))) *
          ∏ v ∈ SCForest.exX P l \ Y, ellR d (u v) (decide (v ∈ J)) := by
  set H := SCForest.exH P l
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  have hXE : X ⊆ E := exX_sub_extV P l
  have hact := extAct_nonneg' hd hu
  rw [nuExp_Fw_eq hd H_fwc H X hYX hFar hu huY y0]
  have hHE : ∀ x y, H.Adj x y → x ∈ E ∧ y ∈ E := fun x y h => exH_adj_mem P l h
  have hQ : ∀ K : Finset V,
      (∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K)) / ellR d (u i) (decide (i ∈ K))) =
        ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ K ∩ E)) / ellR d (u i) (decide (i ∈ K ∩ E)) :=
    fun K => prod_congr rfl fun i hi => by
      have : i ∈ K ∩ E ↔ i ∈ K := ⟨fun h => (mem_inter.1 h).1,
        fun h => mem_inter.2 ⟨h, hXE (hYX hi)⟩⟩
      simp only [this]
  rw [ratio_univ_eq H E hHE hact _ hQ, indepSets_exH_eq P l]
  unfold SCClock.Zw
  rw [indepSets_exH_eq P l, Ze_eq_sum P hd l u]
  set Cx := ∏ i ∈ X, ellR d (u i) false
  have hCx : 0 < Cx := prod_pos fun i hi => ellR_false_pos hd (hu i hi).1
  have hw1 : ∀ J ∈ indepSets P.GS E, Cx * ∏ v ∈ J, SCArms.extAct d X u v =
      lamc d ^ J.card * ∏ i ∈ X, ellR d (u i) (decide (i ∈ J)) := fun J hJ =>
    prod_ext_identity hXE (SCClock.mem_indepSets.1 hJ).1 _ (fun v b => ellR d (u v) b) (lamc d)
      (fun v hv => rootAct_mul_ell hd (hu v hv).1)
  have hw2 : ∀ J ∈ indepSets P.GS E, Cx * ((∏ v ∈ J, SCArms.extAct d X u v) *
      ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ J)) / ellR d (u i) (decide (i ∈ J))) =
      lamc d ^ J.card * (∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ J))) *
        ∏ v ∈ X \ Y, ellR d (u v) (decide (v ∈ J)) := by
    intro J hJ
    rw [← mul_assoc, hw1 J hJ, ← prod_sdiff hYX, prod_div_distrib]
    have hne : (∏ i ∈ Y, ellR d (u i) (decide (i ∈ J))) ≠ 0 :=
      (prod_pos fun i hi => ellR_pos hd (huY i hi).1 (huY i hi).2 _).ne'
    field_simp
  have hS1 : ∑ J ∈ indepSets P.GS E, ∏ v ∈ J, SCArms.extAct d X u v =
      (∑ J ∈ indepSets P.GS E, lamc d ^ J.card * ∏ i ∈ X, ellR d (u i) (decide (i ∈ J))) / Cx := by
    rw [eq_div_iff hCx.ne', sum_mul]
    exact sum_congr rfl fun J hJ => by rw [mul_comm]; exact hw1 J hJ
  have hS2 : ∑ J ∈ indepSets P.GS E, (∏ v ∈ J, SCArms.extAct d X u v) *
      ∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ J)) / ellR d (u i) (decide (i ∈ J)) =
      (∑ J ∈ indepSets P.GS E, lamc d ^ J.card * (∏ i ∈ Y, ellR d (y0 i) (decide (i ∈ J))) *
        ∏ v ∈ X \ Y, ellR d (u v) (decide (v ∈ J))) / Cx := by
    rw [eq_div_iff hCx.ne', sum_mul]
    exact sum_congr rfl fun J hJ => by rw [mul_comm]; exact hw2 J hJ
  have hZe : 0 < ∑ J ∈ indepSets P.GS E, lamc d ^ J.card * ∏ i ∈ X, ellR d (u i) (decide (i ∈ J)) := by
    refine Finset.sum_pos' (fun J _ => mul_nonneg (pow_nonneg (lamc_pos hd).le _)
      (prod_nonneg fun i hi => ellR_nonneg hd (hu i hi).1 (hu i hi).2 _))
      ⟨∅, SCClock.empty_mem_indepSets _, ?_⟩
    simp only [card_empty, pow_zero, one_mul, notMem_empty, decide_false]
    exact hCx
  rw [hS1, hS2]
  field_simp
  ring

end extid

section assembly

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

open Classical in
/-- `Zw(G_a)` as the sum of its pivot-pattern fibres. -/
lemma Zw_eq_sum_pattern (Y : Finset V) (b : V → ℝ) :
    SCClock.Zw (auxG P w Y) b (P.S.erase (SCInterp.termV P w)) =
      ∑ I : Fin t → Bool, ∑ K ∈ indepSets (auxG P w Y) (P.S.erase (SCInterp.termV P w)),
        (∏ v ∈ K, b v) * (if ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k then 1 else 0) := by
  unfold SCClock.Zw
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  rw [← mul_sum]
  have h : ∀ I : Fin t → Bool, (∀ k : Fin t, decide (pivAt P w k ∈ K) = I k) ↔
      (fun k => decide (pivAt P w k ∈ K)) = I :=
    fun I => ⟨fun h => funext h, fun h k => congrFun h k⟩
  simp_rw [h]
  rw [sum_ite_eq]
  simp

/-- The chain labels `y^I = (I_{k(i)})_{i ∈ Y}` (`chain.md:51` with `c ≡ 1`). -/
lemma chainY_one_mem {Y : Finset V} (u : V → ℝ) (kF : V → ℕ) (I : Fin t → Bool) {i : V}
    (hi : i ∈ Y) : chainY d u Y kF (fun _ => 1) I i = bv I (kF i) := by
  unfold chainY bv
  rw [if_pos hi, boolSeq_eq_bI]
  ring

lemma bv_mem (I : Fin t → Bool) (n : ℕ) : 0 ≤ bv I n ∧ bv I n ≤ 1 := by
  unfold bv; split_ifs <;> norm_num

/-- `W(I) = Z_e · E_ν[Re F_ω(y^I)]` (`chain.md:101`). -/
lemma WtY_eq (hd : 2 ≤ d) (H_fwc : SCSparse.FwCondStmt d) {Y D : Finset V}
    (hYX : Y ⊆ SCForest.exX P (SCGreen.barePath P w))
    (hFar : SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P w)) D Y) {u : V → ℝ}
    (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w), 0 ≤ u i ∧ u i ≤ 1)
    (huY : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (I : Fin t → Bool) :
    WtY P w Y u I = Ze P (SCGreen.barePath P w) u *
      nuExp (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d u D
        (fun ω => (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
          (SCForest.exX P (SCGreen.barePath P w)) d u Y D ω
          (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re) := by
  rw [ext_identity P hd H_fwc _ hYX hFar hu huY]
  unfold WtY
  refine sum_congr rfl fun J _ => ?_
  congr 2
  exact prod_congr rfl fun i hi => by rw [chainY_one_mem u _ I hi]

/-- `N = ∑_I statLaw(I) E_ν[Re F_ω(y^I)]` (`chain.md:86`). -/
lemma auxN_eq_sum (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (u : V → ℝ)
    (Y D : Finset V) (kF : V → ℕ) :
    auxN H X d u Y D kF t = ∑ I : Fin t → Bool, statLaw d t I *
      nuExp H X d u D (fun ω =>
        (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kF (fun _ => 1) I))).re) := by
  unfold auxN nuExp Jval statExp
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun I _ => sum_congr rfl fun ω _ => by ring

lemma cstar_pos' (hd : 2 ≤ d) : 0 < cstar d := by
  unfold cstar
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have : ((d : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact inv_pos.2 (by linarith)

lemma Ze_pos (hd : 2 ≤ d) (l : List V) {u : V → ℝ}
    (hu : ∀ i ∈ SCForest.exX P l, 0 ≤ u i ∧ u i ≤ 1) : 0 < Ze P l u := by
  rw [Ze_eq_sum P hd l u]
  refine Finset.sum_pos' (fun J _ => mul_nonneg (pow_nonneg (lamc_pos hd).le _)
    (prod_nonneg fun i hi => ellR_nonneg hd (hu i hi).1 (hu i hi).2 _))
    ⟨∅, SCClock.empty_mem_indepSets _, ?_⟩
  simp only [card_empty, pow_zero, one_mul, notMem_empty, decide_false]
  exact prod_pos fun i hi => ellR_false_pos hd (hu i hi).1

/-- `Re F_ω(y) > 0` at real labels in `[0, 1]` (`sparse.md:17`). -/
lemma Fw_re_pos (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y D ω : Finset V) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (y0 : V → ℝ)
    (hy : ∀ i ∈ Y, 0 ≤ y0 i ∧ y0 i ≤ 1) (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) :
    0 < (SCSparse.Fw H X d u Y D ω (SCSparse.cl y0)).re := by
  unfold SCSparse.Fw
  rw [fNum_cl, fNum_cl, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos (fReal_pos hd H X u Y D ω hact y0 hy hu)
    (fReal_pos hd H X u Y D ω hact u (fun i hi => ⟨(hu i hi).1, (hu i hi).2.le⟩) hu)

lemma Jval_pos (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y D : Finset V) (kF : V → ℕ) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) (ω : Finset V) :
    0 < Jval H X d u Y D kF t ω := by
  unfold Jval statExp
  have hF : ∀ I : Fin t → Bool,
      0 < (SCSparse.Fw H X d u Y D ω (SCSparse.cl (chainY d u Y kF (fun _ => 1) I))).re :=
    fun I => Fw_re_pos hd H X u Y D ω hact _ (fun i hi => by
      rw [chainY_one_mem u kF I hi]; exact bv_mem I _) hu
  have hsum := statLaw_sum hd t
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ)
    (f := fun I => statLaw d t I) (by rw [hsum]; norm_num)
  refine Finset.sum_pos' (fun I _ => mul_nonneg (statLaw_nonneg hd t I) (hF I).le)
    ⟨I₀, mem_univ _, mul_pos (lt_of_le_of_ne (statLaw_nonneg hd t I₀) (Ne.symm hI₀)) (hF I₀)⟩

lemma nuLaw_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {u : V → ℝ}
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (D ω : Finset V) : 0 ≤ nuLaw H X d u D ω :=
  SCN10.hcE_nonneg hact fun J _ => by split_ifs <;> norm_num

lemma nuLaw_empty_pos (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) {u : V → ℝ}
    (hact : ∀ v, 0 ≤ SCArms.extAct d X u v) (D : Finset V) : 0 < nuLaw H X d u D ∅ := by
  unfold nuLaw SCClock.hcE
  refine div_pos (Finset.sum_pos' (fun K _ => mul_nonneg (prod_nonneg fun v _ => hact v)
    (by simp only; split_ifs <;> norm_num)) ⟨∅, SCClock.empty_mem_indepSets _, by simp⟩)
    (SCClock.Zw_pos hact _)

lemma auxN_pos (hd : 2 ≤ d) (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (u : V → ℝ) (Y D : Finset V) (kF : V → ℕ) (hact : ∀ v, 0 ≤ SCArms.extAct d X u v)
    (hu : ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1) : 0 < auxN H X d u Y D kF t := by
  unfold auxN nuExp
  refine Finset.sum_pos' (fun ω _ => mul_nonneg (nuLaw_nonneg H X hact D ω)
    (Jval_pos hd H X u Y D kF hact hu ω).le)
    ⟨∅, empty_mem_powerset D, mul_pos (nuLaw_empty_pos H X hact D)
      (Jval_pos hd H X u Y D kF hact hu ∅)⟩

/-- Hypotheses of one instance: `Y ⊆ ordRoots`, `FarFromD`, labels `p₀` on `Y`, `[0,1]` on `X` (`chain.md:83`). -/
structure Inst (d : ℕ) (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (Y D : Finset V)
    (u : V → ℝ) : Prop where
  hY : Y ⊆ SCInterp.ordRoots P w
  hFar : SCSparse.FarFromD (SCForest.exH P (SCGreen.barePath P w)) D Y
  hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w), 0 ≤ u i ∧ u i ≤ 1
  huY : ∀ i ∈ Y, u i = p0 d

variable {P w}

lemma Inst.hYX {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) :
    Y ⊆ SCForest.exX P (SCGreen.barePath P w) :=
  h.hY.trans (SCInterp.ordRoots_subset P w)

lemma Inst.huY' (hd : 2 ≤ d) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) :
    ∀ i ∈ Y, 0 ≤ u i ∧ u i < 1 := fun i hi => by
  rw [h.huY i hi]; exact ⟨(p0_pos d).le, p0_lt_one' hd⟩

lemma Inst.hact (hd : 2 ≤ d) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) :
    ∀ v, 0 ≤ SCArms.extAct d (SCForest.exX P (SCGreen.barePath P w)) u v :=
  extAct_nonneg' hd h.hu

variable (P w)

open Classical in
lemma Za_eq_sum (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (hw : P.bareLiveP t w) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) :
    Za P w u Y = ∑ I : Fin t → Bool, pathInd I * pathAct d I *
      (Ze P (SCGreen.barePath P w) u *
        nuExp (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d u D
          (fun ω => (SCSparse.Fw (SCForest.exH P (SCGreen.barePath P w))
            (SCForest.exX P (SCGreen.barePath P w)) d u Y D ω
            (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re)) := by
  unfold Za
  rw [Zw_eq_sum_pattern, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Za_pattern P w hd H_own hw h.hY u (fun i hi => (h.hu i (mem_sdiff.1 hi).1).1) I,
    WtY_eq P w hd H_fwc h.hYX h.hFar h.hu (h.huY' hd) I]

lemma pathInd_mul_pathAct (hd : 2 ≤ d) (ht : 1 ≤ t) (I : Fin t → Bool) :
    pathInd I * pathAct d I = (qd d)⁻¹ ^ t / cstar d * statLaw d t I :=
  SCV6.N.stat_law_path_act_proof hd t ht I

/-- **`Z_a = q^{-t} Z_e N / c_*`** (`chain.md:101–106`). -/
lemma Za_identity (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (hw : P.bareLiveP t w) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) (ht : 1 ≤ t) :
    Za P w u Y = (qd d)⁻¹ ^ t * Ze P (SCGreen.barePath P w) u *
      auxN (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d u Y D
        (ownerIdxNat P w) t / cstar d := by
  rw [Za_eq_sum P w hd H_own H_fwc hw h, auxN_eq_sum, mul_sum, sum_div]
  refine sum_congr rfl fun I _ => ?_
  rw [pathInd_mul_pathAct hd ht]
  ring

/-- At `t = 0`: `Z_a = Z_e N`. -/
lemma Za_identity0 (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (hw : P.bareLiveP t w) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) (ht : t = 0) :
    Za P w u Y = Ze P (SCGreen.barePath P w) u *
      auxN (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d u Y D
        (ownerIdxNat P w) t := by
  rw [Za_eq_sum P w hd H_own H_fwc hw h, auxN_eq_sum, mul_sum]
  subst ht
  refine sum_congr rfl fun I _ => ?_
  simp [pathInd, pathAct, statLaw]

open Classical in
/-- **Active pivot marginal** (`chain.md:107`): `activeLawI(I) = P_{G_a}(σ_P = I)`. -/
lemma activeLawI_eq (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (H_fwc : SCSparse.FwCondStmt d)
    (hw : P.bareLiveP t w) {Y D : Finset V} {u : V → ℝ} (h : Inst d P w Y D u) (ht : 1 ≤ t)
    (I : Fin t → Bool) :
    activeLawI (SCForest.exH P (SCGreen.barePath P w)) (SCForest.exX P (SCGreen.barePath P w)) d u
        Y D (ownerIdxNat P w) t I =
      SCClock.hcE (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))
        (fun K => if ∀ k : Fin t, decide (pivAt P w k ∈ K) = I k then 1 else 0) := by
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set H := SCForest.exH P l
  set Cl := ∏ i ∈ X \ Y, ellR d (u i) false
  have hCl : 0 < Cl := prod_pos fun i hi => ellR_false_pos hd (h.hu i (mem_sdiff.1 hi).1).1
  have hN := auxN_pos (t := t) hd H X u Y D (ownerIdxNat P w) (h.hact hd) (h.huY' hd)
  have hZe := Ze_pos P hd l h.hu
  have hc := cstar_pos' hd
  have hq : 0 < (qd d)⁻¹ ^ t := pow_pos (inv_pos.2 (qd_pos hd)) t
  have hZa := Za_identity P w hd H_own H_fwc hw h ht
  have hpat := Za_pattern P w hd H_own hw h.hY u (fun i hi => (h.hu i (mem_sdiff.1 hi).1).1) I
  rw [WtY_eq P w hd H_fwc h.hYX h.hFar h.hu (h.huY' hd) I, pathInd_mul_pathAct hd ht] at hpat
  unfold Za at hZa
  unfold activeLawI SCClock.hcE
  rw [eq_div_iff (SCClock.Zw_pos (fun v => (auxAct_bounds P w hd u Y
    (fun i hi => h.hu i (mem_sdiff.1 hi).1) v).1) _).ne']
  apply mul_left_cancel₀ hCl.ne'
  simp_rw [mul_ite, mul_one, mul_zero] at hpat ⊢
  rw [hpat]
  have e2 : Cl * (statLaw d t I * nuExp H X d u D (fun ω => (SCSparse.Fw H X d u Y D ω
      (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re) /
        auxN H X d u Y D (ownerIdxNat P w) t *
      SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))) =
      statLaw d t I * nuExp H X d u D (fun ω => (SCSparse.Fw H X d u Y D ω
        (SCSparse.cl (chainY d u Y (ownerIdxNat P w) (fun _ => 1) I))).re) /
        auxN H X d u Y D (ownerIdxNat P w) t *
      (Cl * SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w))) := by ring
  rw [e2, hZa]
  field_simp
  ring

end assembly

section count

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

lemma card_sideSlots (ℓ : Letter d) : (sideSlots ℓ).card = d - 1 := by
  unfold sideSlots
  have : (univ : Finset (Fin d)).filter (fun s => s ≠ ℓ.1 ℓ.2) = univ.erase (ℓ.1 ℓ.2) := by
    ext s; simp [Finset.mem_erase]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Side slots not addressing `Y`: at most `nExc + |ordRoots ∖ Y|` (`interpolation.md:91`). -/
lemma card_excSideSlots_le {Y : Finset V} :
    (SCV6.excSideSlots P w Y).card ≤
      (∑ k : Fin t, (SCInterp.excSlots P w k).card) + (SCInterp.ordRoots P w \ Y).card := by
  set A₁ : Finset (Fin t × Fin d) := univ.filter (fun ks => ks.2 ∈ SCInterp.excSlots P w ks.1)
  set A₂ : Finset (Fin t × Fin d) := univ.filter (fun ks => ks.2 ∈ sideSlots (letterAt w ks.1) ∧
    ∃ i ∈ SCInterp.ordRoots P w \ Y, slotAt P w ks.1 ks.2 = some i)
  have hsub : SCV6.excSideSlots P w Y ⊆ A₁ ∪ A₂ := by
    intro ks hks
    simp only [SCV6.excSideSlots, mem_filter, mem_univ, true_and] at hks
    by_cases h : ∀ i ∈ SCInterp.ordRoots P w, slotAt P w ks.1 ks.2 ≠ some i
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨hks.1, h⟩⟩)
    · push Not at h
      obtain ⟨i, hi, hs⟩ := h
      refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, hks.1, i, mem_sdiff.2 ⟨hi, ?_⟩, hs⟩)
      intro hiY; exact hks.2 i hiY hs
  have h1 : A₁.card = ∑ k : Fin t, (SCInterp.excSlots P w k).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [← card_filter]; congr 1; ext s; simp
  have h2 : A₂.card ≤ (SCInterp.ordRoots P w \ Y).card := by
    refine card_le_card_of_injOn (fun ks => (slotAt P w ks.1 ks.2).getD P.root) ?_ ?_
    · intro ks hks
      obtain ⟨-, -, i, hi, hs⟩ := mem_filter.1 hks
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe]
      rw [hs]; exact ⟨(mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩
    · intro ks hks ks' hks' heq
      obtain ⟨-, hside, i, hi, hs⟩ := mem_filter.1 hks
      obtain ⟨-, hside', i', hi', hs'⟩ := mem_filter.1 hks'
      simp only [hs, hs', Option.getD_some] at heq
      subst heq
      have e1 := SCInterp.I6R.ordAddr_unique P w (mem_sdiff.1 hi).1 hside hs
      have e2 := SCInterp.I6R.ordAddr_unique P w (mem_sdiff.1 hi).1 hside' hs'
      exact e1.trans e2.symm
  calc (SCV6.excSideSlots P w Y).card ≤ (A₁ ∪ A₂).card := card_le_card hsub
    _ ≤ A₁.card + A₂.card := card_union_le _ _
    _ ≤ _ := by rw [h1]; exact Nat.add_le_add_left h2 _

lemma sum_excSlots_le_nExc : (∑ k : Fin t, (SCInterp.excSlots P w k).card) ≤ SCInterp.nExc P w := by
  unfold SCInterp.nExc; omega

lemma card_X_sdiff_le (Y : Finset V) :
    (SCForest.exX P (SCGreen.barePath P w) \ Y).card ≤
      SCInterp.nExc P w + (SCInterp.ordRoots P w \ Y).card := by
  have hsub : SCForest.exX P (SCGreen.barePath P w) \ Y ⊆
      (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w) ∪
        (SCInterp.ordRoots P w \ Y) := by
    intro x hx
    obtain ⟨hxX, hxY⟩ := mem_sdiff.1 hx
    by_cases ho : x ∈ SCInterp.ordRoots P w
    · exact mem_union_right _ (mem_sdiff.2 ⟨ho, hxY⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hxX, ho⟩)
  have h3 : (SCForest.exX P (SCGreen.barePath P w) \ SCInterp.ordRoots P w).card ≤
      SCInterp.nExc P w := by unfold SCInterp.nExc; omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by omega

/-- The pivot deficit `m_k = d + 1 - deg_path(k) - deg_Y(k)` (`chain.md:100`). -/
def mDef (Y : Finset V) (k : Fin t) : ℕ := d + 1 - auxDegPath t k - auxDegY P w Y k

/-- Pivots with `m_k ≠ 0`: the two ends and pivots with a side slot not addressing `Y`. -/
lemma card_mDef_ne_le (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) :
    (univ.filter (fun k : Fin t => mDef P w Y k ≠ 0)).card ≤ 2 + (SCV6.excSideSlots P w Y).card := by
  have hsub : univ.filter (fun k : Fin t => mDef P w Y k ≠ 0) ⊆
      (univ.filter (fun k : Fin t => k.1 = 0)) ∪ (univ.filter (fun k : Fin t => k.1 + 1 = t)) ∪
        (SCV6.excSideSlots P w Y).image Prod.fst := by
    intro k hk
    have hm := (mem_filter.1 hk).2
    by_cases h0 : k.1 = 0
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, h0⟩))
    by_cases h1 : k.1 + 1 = t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩))
    refine mem_union_right _ ?_
    have hdp : auxDegPath t k = 2 := by
      unfold auxDegPath; rw [if_pos (by omega), if_pos (by omega)]
    have hdy := auxDegY_le P w H_own hw hY k
    have hlt : auxDegY P w Y k < d - 1 := by
      unfold mDef at hm; rw [hdp] at hm; omega
    by_contra hnot
    have hall : ∀ s ∈ sideSlots (letterAt w k), ∃ i ∈ Y, slotAt P w k s = some i := by
      intro s hs
      by_contra hne
      push Not at hne
      exact hnot (mem_image.2 ⟨(k, s), by
        simp only [SCV6.excSideSlots, mem_filter, mem_univ, true_and]; exact ⟨hs, hne⟩, rfl⟩)
    have hsub2 : sideSlots (letterAt w k) ⊆
        (Y.filter (fun i => ownerIdxNat P w i = k.1)).biUnion (fun i => SCInterp.slotsTo P w k i) := by
      intro s hs
      obtain ⟨i, hi, hsi⟩ := hall s hs
      refine mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, ownerIdx_of_slot P w (hY hi) hs hsi⟩,
        mem_filter.2 ⟨hs, hsi⟩⟩
    have hc := card_le_card hsub2
    rw [card_sideSlots] at hc
    have hc2 := hc.trans card_biUnion_le
    have hc3 : ∑ i ∈ Y.filter (fun i => ownerIdxNat P w i = k.1), (SCInterp.slotsTo P w k i).card ≤
        (Y.filter (fun i => ownerIdxNat P w i = k.1)).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun i _ => SCInterp.I6R.slotsTo_card_le_one P w k i
    rw [← auxDegY_eq] at hc3
    omega
  have hA : (univ.filter (fun k : Fin t => k.1 = 0)).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.ext (by rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2])
  have hB : (univ.filter (fun k : Fin t => k.1 + 1 = t)).card ≤ 1 :=
    card_le_one.2 fun a ha b hb => Fin.ext (by have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ 2 + (SCV6.excSideSlots P w Y).card := by
      have := card_image_le (s := SCV6.excSideSlots P w Y) (f := Prod.fst); omega

end count

section compare

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

lemma indepSets_congr {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {T : Finset V} (h : ∀ x ∈ T, ∀ y ∈ T, G₁.Adj x y ↔ G₂.Adj x y) :
    indepSets G₁ T = indepSets G₂ T := by
  ext J
  simp only [SCClock.mem_indepSets]
  constructor
  · rintro ⟨hJ, hi⟩
    exact ⟨hJ, fun x hx y hy hxy => hi x hx y hy ((h x (hJ hx) y (hJ hy)).2 hxy)⟩
  · rintro ⟨hJ, hi⟩
    exact ⟨hJ, fun x hx y hy hxy => hi x hx y hy ((h x (hJ hx) y (hJ hy)).1 hxy)⟩

lemma Z_G_eq_Zw_GS {T : Finset V} (hT : T ⊆ P.S) (lam : ℝ) :
    Z P.G lam T = SCClock.Zw P.GS (fun _ => lam) T := by
  rw [SCClock.Zw_const]
  unfold Z
  rw [indepSets_congr (G₁ := P.G) (G₂ := P.GS) (fun x hx y hy =>
    ⟨fun h => ⟨h, hT hx, hT hy⟩, fun h => h.1⟩)]

/-- No pivot chord at a zero-deficit pivot, by the degree bound `ScaleLocal.lean:1564` (`chain.md:100`). -/
lemma no_chord (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) {j k : Fin t} (hj : mDef P w Y j = 0)
    (hadj : P.GS.Adj (pivAt P w j) (pivAt P w k)) : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := by
  classical
  by_contra hnc
  push Not at hnc
  have hinj := SCInterp.I6R.pivAt_inj P w hw
  have hdy := auxDegY_le P w H_own hw hY j
  have hdp2 : auxDegPath t j ≤ 2 := by unfold auxDegPath; split_ifs <;> omega
  have hsum : d + 1 ≤ auxDegPath t j + auxDegY P w Y j := by unfold mDef at hj; omega
  have hdp : auxDegPath t j = 2 := by omega
  have hdyeq : auxDegY P w Y j = d - 1 := by omega
  have hj0 : 0 < j.1 := by
    by_contra h0; unfold auxDegPath at hdp; rw [if_neg h0] at hdp; split_ifs at hdp <;> omega
  have hj1 : j.1 + 1 < t := by
    by_contra h0; unfold auxDegPath at hdp; rw [if_neg h0] at hdp; split_ifs at hdp; omega
  set a := pivAt P w ⟨j.1 - 1, by omega⟩
  set b := pivAt P w ⟨j.1 + 1, hj1⟩
  set c := pivAt P w k
  set own := Y.filter (fun i => ownerIdxNat P w i = j.1)
  have hown := (own_facts P w H_own hw).2.2.1
  have hnotl : ∀ i ∈ own, i ∉ (SCGreen.barePath P w).toFinset := fun i hi =>
    exX_not_mem_l P _ (SCInterp.ordRoots_subset P w (hY (mem_filter.1 hi).1))
  have hT : insert c (insert a (insert b own)) ⊆ P.GS.neighborFinset (pivAt P w j) := by
    intro v hv
    rw [mem_neighborFinset]
    rcases mem_insert.1 hv with rfl | hv
    · exact hadj
    rcases mem_insert.1 hv with rfl | hv
    · have := consec_adj P w hw (j.1 - 1) (by omega)
      have e : pivAt P w ⟨j.1 - 1 + 1, by omega⟩ = pivAt P w j := by
        congr 1; exact Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
      rw [e] at this; exact this.symm
    rcases mem_insert.1 hv with rfl | hv
    · exact consec_adj P w hw j.1 hj1
    · obtain ⟨hk, heq, hadj', -⟩ := hown v (hY (mem_filter.1 hv).1)
      have e : ownerAsg P w v = pivAt P w j := by
        rw [heq]; congr 1; exact Fin.ext (mem_filter.1 hv).2
      rw [← e]; exact hadj'
  have hcard : (insert c (insert a (insert b own))).card = d + 2 := by
    have hb : b ∉ own := fun h => hnotl b h (pivAt_mem_l P w H_own hw _)
    have ha : a ∉ insert b own := by
      rw [mem_insert]; rintro (h | h)
      · have := congrArg Fin.val (hinj h); simp only at this; omega
      · exact hnotl a h (pivAt_mem_l P w H_own hw _)
    have hc : c ∉ insert a (insert b own) := by
      rw [mem_insert, mem_insert]; rintro (h | h | h)
      · have := congrArg Fin.val (hinj h); simp only at this; omega
      · have := congrArg Fin.val (hinj h); simp only at this; omega
      · exact hnotl c h (pivAt_mem_l P w H_own hw _)
    rw [card_insert_of_notMem hc, card_insert_of_notMem ha, card_insert_of_notMem hb,
      ← auxDegY_eq, hdyeq]
    omega
  have h1 := card_le_card hT
  rw [hcard, card_neighborFinset_eq_degree] at h1
  have h2 := P.GS_degree_le (pivAt P w j)
  omega

/-- The pinned set: pivots with nonzero deficit and the omitted roots `X ∖ Y`. -/
def pinA (Y : Finset V) : Finset V :=
  (univ.filter (fun k : Fin t => mDef P w Y k ≠ 0)).image (pivAt P w) ∪
    (SCForest.exX P (SCGreen.barePath P w) \ Y)

/-- Off the pinned set, `G[S ∖ {v_t}]` and `G_a` have the same edges (`chain.md:100`). -/
lemma adj_off_pin (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) {x y : V}
    (hx : x ∈ P.S.erase (SCInterp.termV P w)) (hy : y ∈ P.S.erase (SCInterp.termV P w))
    (hxA : x ∉ pinA P w Y) (hyA : y ∉ pinA P w Y) (hxy : P.GS.Adj x y) :
    (auxG P w Y).Adj x y := by
  have hown := (own_facts P w H_own hw).2.2.1
  have hinj := SCInterp.I6R.pivAt_inj P w hw
  have hm0 : ∀ k : Fin t, pivAt P w k ∉ pinA P w Y → mDef P w Y k = 0 := fun k hk => by
    by_contra h
    exact hk (mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩))
  have hpe : ∀ (k : Fin t) {z : V}, z ∈ SCClkRows.extV P (SCGreen.barePath P w) →
      z ∉ pinA P w Y → P.GS.Adj (pivAt P w k) z → (auxG P w Y).Adj (pivAt P w k) z := by
    intro k z hz hzA hadj
    have hzX : z ∈ SCForest.exX P (SCGreen.barePath P w) := by
      simp only [SCForest.exX, SCForest.extRoots, mem_filter, mem_univ, true_and]
      exact ⟨extV_not_mem_l P _ hz, pivAt P w k, pivAt_mem_l P w H_own hw k, hadj⟩
    have hzY : z ∈ Y := by
      by_contra hzY; exact hzA (mem_union_right _ (mem_sdiff.2 ⟨hzX, hzY⟩))
    obtain ⟨hk, heq, -, huniq⟩ := hown z (hY hzY)
    have e := (huniq _ (pivAt_mem_l P w H_own hw k)).1 hadj
    rw [heq] at e
    have := hinj e
    exact (auxG_piv_ext P w H_own hw hY k hz).2 ⟨hzY, by rw [this]⟩
  rcases (mem_erase_termV_iff P w H_own hw x).1 hx with hxd | hxe <;>
    rcases (mem_erase_termV_iff P w H_own hw y).1 hy with hyd | hye
  · obtain ⟨j, rfl⟩ := (mem_depSet P w).1 hxd
    obtain ⟨k, rfl⟩ := (mem_depSet P w).1 hyd
    exact (auxG_piv_piv P w H_own hw hY j k).2 (no_chord P w hd H_own hw hY (hm0 j hxA) hxy)
  · obtain ⟨j, rfl⟩ := (mem_depSet P w).1 hxd
    exact hpe j hye hyA hxy
  · obtain ⟨k, rfl⟩ := (mem_depSet P w).1 hyd
    exact (hpe k hxe hxA hxy.symm).symm
  · exact (auxG_ext_ext P w hxe hye).2 hxy

open Classical in
lemma Zw_off_pin (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) (u : V → ℝ) :
    SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w) \ pinA P w Y) =
      Z P.G (lamc d) (P.S.erase (SCInterp.termV P w) \ pinA P w Y) := by
  set T := P.S.erase (SCInterp.termV P w) \ pinA P w Y
  have hTS : T ⊆ P.S := fun v hv => (mem_erase.1 (mem_sdiff.1 hv).1).2
  have hact : ∀ v ∈ T, auxAct P w u Y v = lamc d := by
    intro v hv
    obtain ⟨hv1, hvA⟩ := mem_sdiff.1 hv
    rcases (mem_erase_termV_iff P w H_own hw v).1 hv1 with hvd | hve
    · obtain ⟨k, rfl⟩ := (mem_depSet P w).1 hvd
      have hm : mDef P w Y k = 0 := by
        by_contra h
        exact hvA (mem_union_left _ (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩))
      rw [auxAct_piv P w hw]
      unfold mDef at hm
      rw [hm, pow_zero, mul_one]
    · rw [auxAct_ext P w H_own hw u Y hve, if_neg]
      intro h; exact hvA (mem_union_right _ h)
  rw [SCClock.Zw_congr hact, Z_G_eq_Zw_GS P hTS]
  unfold SCClock.Zw
  rw [indepSets_congr (G₁ := auxG P w Y) (G₂ := P.GS) (T := T) (fun x hx y hy =>
    ⟨fun h => h.1, fun h => adj_off_pin P w hd H_own hw hY (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1
      (mem_sdiff.1 hx).2 (mem_sdiff.1 hy).2 h⟩)]

lemma ellR_false_le (hd : 2 ≤ d) {y : ℝ} (h1 : y ≤ 1) : ellR d y false ≤ kap d := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  simp only [ellR, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte, kap]
  nlinarith

lemma one_le_ellR_false (hd : 2 ≤ d) {y : ℝ} (h0 : 0 ≤ y) : 1 ≤ ellR d y false := by
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  simp only [ellR, SCSparse.xSpin, Bool.false_eq_true, ↓reduceIte]
  nlinarith [mul_nonneg h0 h2]

open Classical in
/-- **Upper comparison** `Z_a ≤ κ^{|X∖Y|} (1+λ_c)^{|A|} Z(G[S])` (`chain.md:101`). -/
lemma Za_upper (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) {u : V → ℝ}
    (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w), 0 ≤ u i ∧ u i ≤ 1) :
    Za P w u Y ≤ kap d ^ (SCForest.exX P (SCGreen.barePath P w) \ Y).card *
      (1 + lamc d) ^ (pinA P w Y).card * Z P.G (lamc d) P.S := by
  have hb := auxAct_bounds P w hd u Y (fun i hi => hu i (mem_sdiff.1 hi).1)
  have hl := (lamc_pos hd).le
  unfold Za
  have hCl : (∏ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, ellR d (u i) false) ≤
      kap d ^ (SCForest.exX P (SCGreen.barePath P w) \ Y).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i hi => (ellR_false_pos hd (hu i (mem_sdiff.1 hi).1).1).le)
      (fun i hi => ellR_false_le hd (hu i (mem_sdiff.1 hi).1).2)
  have hZ1 := SCClkRows.NP.rd_Zw_sdiff_le (auxG P w Y) (fun v => (hb v).1) (fun v => (hb v).2)
    (P.S.erase (SCInterp.termV P w)) (pinA P w Y)
  rw [Zw_off_pin P w hd H_own hw hY u] at hZ1
  have hZ2 : Z P.G (lamc d) (P.S.erase (SCInterp.termV P w) \ pinA P w Y) ≤ Z P.G (lamc d) P.S :=
    Z_mono hl (fun v hv => (mem_erase.1 (mem_sdiff.1 hv).1).2)
  have hk : 0 ≤ kap d ^ (SCForest.exX P (SCGreen.barePath P w) \ Y).card :=
    pow_nonneg (le_trans zero_le_one (one_le_kap hd)) _
  have hZw0 := (SCClock.Zw_pos (G := auxG P w Y) (fun v => (hb v).1)
    (P.S.erase (SCInterp.termV P w))).le
  have hp : 0 ≤ (1 + lamc d) ^ (pinA P w Y).card := by positivity
  calc _ ≤ kap d ^ (SCForest.exX P (SCGreen.barePath P w) \ Y).card *
        SCClock.Zw (auxG P w Y) (auxAct P w u Y) (P.S.erase (SCInterp.termV P w)) :=
        mul_le_mul_of_nonneg_right hCl hZw0
    _ ≤ kap d ^ (SCForest.exX P (SCGreen.barePath P w) \ Y).card *
        ((1 + lamc d) ^ (pinA P w Y).card * Z P.G (lamc d) P.S) :=
        mul_le_mul_of_nonneg_left (hZ1.trans (mul_le_mul_of_nonneg_left hZ2 hp)) hk
    _ = _ := by ring

open Classical in
/-- **Lower comparison** `Z(G[S]) ≤ (1+λ_c)^{|A|+1} Z_a` (`chain.md:101`). -/
lemma Za_lower (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) {u : V → ℝ}
    (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w), 0 ≤ u i ∧ u i ≤ 1) :
    Z P.G (lamc d) P.S ≤ (1 + lamc d) ^ ((pinA P w Y).card + 1) * Za P w u Y := by
  have hb := auxAct_bounds P w hd u Y (fun i hi => hu i (mem_sdiff.1 hi).1)
  have hl := (lamc_pos hd).le
  set T := P.S.erase (SCInterp.termV P w) \ pinA P w Y
  have hTS : T ⊆ P.S := fun v hv => (mem_erase.1 (mem_sdiff.1 hv).1).2
  have h1 := SCN10.L.Z_le_pow_sdiff (G := P.G) hl hTS
  have hcard : (P.S \ T).card ≤ (pinA P w Y).card + 1 := by
    have hsub : P.S \ T ⊆ insert (SCInterp.termV P w) (pinA P w Y) := by
      intro v hv
      obtain ⟨hvS, hvT⟩ := mem_sdiff.1 hv
      by_cases hv1 : v = SCInterp.termV P w
      · exact hv1 ▸ mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        by_contra hvA
        exact hvT (mem_sdiff.2 ⟨mem_erase.2 ⟨hv1, hvS⟩, hvA⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have h2 : (1 + lamc d) ^ (P.S \ T).card ≤ (1 + lamc d) ^ ((pinA P w Y).card + 1) :=
    pow_le_pow_right₀ (by linarith) hcard
  have h3 : Z P.G (lamc d) T ≤ Za P w u Y := by
    rw [← Zw_off_pin P w hd H_own hw hY u]
    unfold Za
    have hm := SCClkRows.NP.rd_Zw_mono (auxG P w Y) (fun v => (hb v).1)
      (sdiff_subset (s := P.S.erase (SCInterp.termV P w)) (t := pinA P w Y))
    have hCl : 1 ≤ ∏ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, ellR d (u i) false :=
      Finset.one_le_prod₀ fun i hi => one_le_ellR_false hd (hu i (mem_sdiff.1 hi).1).1
    have hZw0 := (SCClock.Zw_pos (G := auxG P w Y) (fun v => (hb v).1)
      (P.S.erase (SCInterp.termV P w))).le
    nlinarith
  have hZT := (Z_pos (G := P.G) hl T).le
  calc _ ≤ (1 + lamc d) ^ (P.S \ T).card * Z P.G (lamc d) T := h1
    _ ≤ (1 + lamc d) ^ ((pinA P w Y).card + 1) * Z P.G (lamc d) T :=
        mul_le_mul_of_nonneg_right h2 hZT
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma card_pinA_le (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) {Y : Finset V}
    (hY : Y ⊆ SCInterp.ordRoots P w) :
    (pinA P w Y).card ≤ 2 + (SCV6.excSideSlots P w Y).card +
      (SCForest.exX P (SCGreen.barePath P w) \ Y).card := by
  unfold pinA
  have := card_mDef_ne_le P w H_own hw hY
  have h2 := card_image_le (s := univ.filter (fun k : Fin t => mDef P w Y k ≠ 0)) (f := pivAt P w)
  have h3 := card_union_le ((univ.filter (fun k : Fin t => mDef P w Y k ≠ 0)).image (pivAt P w))
    (SCForest.exX P (SCGreen.barePath P w) \ Y)
  omega

end compare


section hlab

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) {t : ℕ}
  (w : Word d t)

/-- A slot factor `1 + c X_r` with `c ∈ [0, 1 - a₁]` lies in `[min a₁ 1, κ]`. -/
lemma slot_factor_bounds (hd : 2 ≤ d) {a₁ c : ℝ} (ha : 0 < a₁) (h0 : 0 ≤ c) (h1 : c ≤ 1 - a₁)
    (I : Finset V) (o : Option V) :
    min a₁ 1 ≤ 1 + c * Xsp (d := d) I o ∧ 1 + c * Xsp (d := d) I o ≤ kap d := by
  have hq : qd d ≠ 0 := (qd_pos hd).ne'
  have hd1 : (d : ℝ) - 1 ≠ 0 := (d_sub_pos hd).ne'
  have hd0 : (d : ℝ) ≠ 0 := by have := d_sub_pos hd; positivity
  have h2 : 0 ≤ 1 / ((d : ℝ) - 1) := one_div_nonneg.2 (d_sub_pos hd).le
  have hX : Xsp (d := d) I o = -1 ∨ Xsp (d := d) I o = 1 / ((d : ℝ) - 1) := by
    unfold Xsp
    cases o with
    | none => right; simp only [spinO, sub_zero]; unfold qd; field_simp; ring
    | some v =>
      simp only [spinO, spinV]
      split_ifs
      · left; simp
      · right; simp only [sub_zero]; unfold qd; field_simp; ring
  unfold kap
  rcases hX with h | h <;> rw [h]
  · exact ⟨(min_le_left _ _).trans (by linarith), by linarith⟩
  · refine ⟨(min_le_right _ _).trans (by nlinarith), by nlinarith⟩

/-- `∏_k ∏_{s ∈ side k}` as a product over the side-slot set. -/
lemma prod_side_eq (f : Fin t → Fin d → ℝ) :
    ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k), f k s =
      ∏ ks ∈ univ.filter (fun ks : Fin t × Fin d => ks.2 ∈ sideSlots (letterAt w ks.1)),
        f ks.1 ks.2 := by
  rw [prod_filter, Fintype.prod_prod_type]
  refine prod_congr rfl fun k _ => ?_
  dsimp only
  rw [prod_ite_mem, univ_inter]

/-- Side-slot product = retained-root factors × `excSideSlots` factors (`interpolation.md:95`). -/
lemma prod_side_split {Y : Finset V} (hY : Y ⊆ SCInterp.ordRoots P w)
    (lab : Fin t → Fin d → ℝ) (v : V → ℝ)
    (hslot : ∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k s = some i → lab k s = v i)
    (I : Finset V) :
    ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k), (1 + lab k s * Xsp (d := d) I (slotAt P w k s)) =
      (∏ i ∈ Y, (1 + v i * Xsp (d := d) I (some i))) *
        ∏ ks ∈ SCV6.excSideSlots P w Y,
          (1 + lab ks.1 ks.2 * Xsp (d := d) I (slotAt P w ks.1 ks.2)) := by
  classical
  rw [prod_side_eq w (fun k s => 1 + lab k s * Xsp (d := d) I (slotAt P w k s))]
  set Sl := univ.filter (fun ks : Fin t × Fin d => ks.2 ∈ sideSlots (letterAt w ks.1))
  rw [← prod_filter_mul_prod_filter_not Sl (fun ks => ∃ i ∈ Y, slotAt P w ks.1 ks.2 = some i)]
  have hexc : Sl.filter (fun ks => ¬ ∃ i ∈ Y, slotAt P w ks.1 ks.2 = some i) =
      SCV6.excSideSlots P w Y := by
    ext ks
    simp only [Sl, SCV6.excSideSlots, mem_filter, mem_univ, true_and, not_exists, not_and]
  rw [hexc]
  congr 1
  symm
  refine prod_bij (fun i hi => SCInterp.I6R.ordAddr P w (hY hi)) ?_ ?_ ?_ ?_
  · intro i hi
    have hs := SCInterp.I6R.ordAddr_spec P w (hY hi)
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hs.1⟩, i, hi, hs.2⟩
  · intro i hi j hj h
    exact SCInterp.I6R.ordAddr_inj P w (hY hi) (hY hj) h
  · intro ks hks
    obtain ⟨hks1, i, hi, hs⟩ := mem_filter.1 hks
    exact ⟨i, hi, (SCInterp.I6R.ordAddr_unique P w (hY hi) (mem_filter.1 hks1).2 hs).symm⟩
  · intro i hi
    have hs := SCInterp.I6R.ordAddr_spec P w (hY hi)
    rw [hs.2, hslot _ _ hs.1 i hi hs.2]

/-- `P_Y F₁ ≤ (κ/α)^{n₁+n₂} P_Y F₂` from `F₁ ≤ κ^{n₁}`, `α^{n₂} ≤ F₂`. -/
lemma ratio_bound {PY F1 F2 α κ : ℝ} {n1 n2 : ℕ} (hP : 0 ≤ PY) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hκ : 1 ≤ κ) (hF1 : F1 ≤ κ ^ n1) (hF2 : α ^ n2 ≤ F2) :
    PY * F1 ≤ (κ / α) ^ (n1 + n2) * (PY * F2) := by
  have hρ : 1 ≤ κ / α := by rw [le_div_iff₀ hα0]; linarith
  have hκρ : κ ≤ κ / α := by rw [le_div_iff₀ hα0]; nlinarith
  have e : (κ / α) ^ n2 * α ^ n2 = κ ^ n2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hα0.ne']
  have h1 : κ ^ n1 ≤ (κ / α) ^ n1 := pow_le_pow_left₀ (by linarith) hκρ n1
  have h2 : 1 ≤ κ ^ n2 := one_le_pow₀ hκ
  have h3 : F1 ≤ (κ / α) ^ (n1 + n2) * F2 := by
    rw [pow_add]
    calc F1 ≤ (κ / α) ^ n1 * 1 := by linarith
      _ ≤ (κ / α) ^ n1 * ((κ / α) ^ n2 * α ^ n2) := by
          rw [e]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      _ ≤ (κ / α) ^ n1 * ((κ / α) ^ n2 * F2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF2 (pow_nonneg (by linarith) _))
            (pow_nonneg (by linarith) _)
      _ = _ := by ring
  calc PY * F1 ≤ PY * ((κ / α) ^ (n1 + n2) * F2) := mul_le_mul_of_nonneg_left h3 hP
    _ = _ := by ring

lemma prod_bounds_of {ι : Type*} (s : Finset ι) (f : ι → ℝ) {α κ : ℝ} (hα : 0 ≤ α)
    (h : ∀ i ∈ s, α ≤ f i ∧ f i ≤ κ) : α ^ s.card ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ κ ^ s.card := by
  constructor
  · rw [← prod_const]; exact prod_le_prod₀ (fun _ _ => hα) fun i hi => (h i hi).1
  · rw [← prod_const]
    exact prod_le_prod₀ (fun i hi => hα.trans (h i hi).1) fun i hi => (h i hi).2

/-- Pin one vertex: `∑_{K ⊆ T} λ^{|K|} g(K - v) ≤ (1 + λ) ∑_{J ⊆ T - v} λ^{|J|} g(J)`. -/
lemma pin_upper (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hl : 0 ≤ lam) (T : Finset V)
    (v : V) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    ∑ K ∈ indepSets G T, lam ^ K.card * g (K.erase v) ≤
      (1 + lam) * ∑ J ∈ indepSets G (T.erase v), lam ^ J.card * g J := by
  have hnn : ∀ J, 0 ≤ lam ^ J.card * g J := fun J => mul_nonneg (pow_nonneg hl _) (hg J)
  by_cases hv : v ∈ T
  · rw [← sum_filter_add_sum_filter_not (indepSets G T) (fun K => v ∈ K)]
    have hA : (indepSets G T).filter (fun K => ¬ v ∈ K) = indepSets G (T.erase v) := by
      ext K
      simp only [mem_filter, SCClock.mem_indepSets]
      constructor
      · rintro ⟨⟨hKT, hK⟩, hvK⟩
        exact ⟨fun x hx => mem_erase.2 ⟨fun h => hvK (h ▸ hx), hKT hx⟩, hK⟩
      · rintro ⟨hKT, hK⟩
        exact ⟨⟨fun x hx => (mem_erase.1 (hKT hx)).2, hK⟩, fun h => (mem_erase.1 (hKT h)).1 rfl⟩
    rw [hA, SCClock.sum_filter_mem_eq hv]
    have h1 : ∑ K ∈ indepSets G (T.erase v), lam ^ K.card * g (K.erase v) =
        ∑ J ∈ indepSets G (T.erase v), lam ^ J.card * g J := by
      refine sum_congr rfl fun K hK => ?_
      rw [erase_eq_of_notMem (fun h => (mem_erase.1 ((SCClock.mem_indepSets.1 hK).1 h)).1 rfl)]
    have h2 : ∑ J ∈ indepSets G (delN G T v), lam ^ (insert v J).card * g ((insert v J).erase v) ≤
        lam * ∑ J ∈ indepSets G (T.erase v), lam ^ J.card * g J := by
      rw [mul_sum]
      have hsub : indepSets G (delN G T v) ⊆ indepSets G (T.erase v) := by
        intro J hJ
        rw [SCClock.mem_indepSets] at hJ ⊢
        exact ⟨hJ.1.trans (filter_subset _ _), hJ.2⟩
      refine le_trans (le_of_eq (sum_congr rfl fun J hJ => ?_))
        (sum_le_sum_of_subset_of_nonneg hsub fun J _ _ => mul_nonneg hl (hnn J))
      have hvJ : v ∉ J := fun h => by
        have := (SCClock.mem_indepSets.1 hJ).1 h
        unfold delN at this
        exact (mem_erase.1 (mem_filter.1 this).1).1 rfl
      rw [card_insert_of_notMem hvJ, erase_insert hvJ, pow_succ]; ring
    rw [h1]; linarith
  · rw [erase_eq_of_notMem hv]
    have : ∀ K ∈ indepSets G T, K.erase v = K := fun K hK =>
      erase_eq_of_notMem fun h => hv ((SCClock.mem_indepSets.1 hK).1 h)
    rw [sum_congr rfl fun K hK => by rw [this K hK]]
    have h0 := sum_nonneg fun J (_ : J ∈ indepSets G T) => hnn J
    nlinarith [mul_nonneg hl h0]

lemma Hlab_real (hw : P.bareLiveP t w) (Dp : V → ℝ) (rb bexp : ℕ) (lab : Fin t → Fin d → ℝ) :
    SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ)) =
      ((P.dampU Dp rb bexp t w * (qd d)⁻¹ ^ t *
        ∑ I ∈ indepSets P.G P.S, (gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k))) *
          ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
            (1 + lab k s * Xsp (d := d) I (slotAt P w k s)) : ℝ) : ℂ) := by
  unfold SCInterp.Hlab
  rw [if_pos (show (P.bareRun w).isSome = true from hw)]
  push_cast
  rfl

lemma piv_factor (I : Finset V) :
    ∏ k : Fin t, (1 - spinV I (pivAt P w k)) =
      if ∀ k : Fin t, pivAt P w k ∉ I then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun k _ => by simp [spinV, h k]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    exact prod_eq_zero (mem_univ k) (by simp [spinV, hk])

lemma R_eq (Pi : Finset V → ℝ) :
    ∑ I ∈ indepSets P.G P.S, (gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k))) * Pi I =
      (∑ I ∈ indepSets P.G (P.S \ depSet P w), lamc d ^ I.card * Pi I) / Z P.G (lamc d) P.S := by
  rw [sum_div]
  have hsub : indepSets P.G (P.S \ depSet P w) ⊆ indepSets P.G P.S := fun I hI => by
    rw [SCClock.mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans sdiff_subset, hI.2⟩
  have hzero : ∀ I ∈ indepSets P.G P.S, I ∉ indepSets P.G (P.S \ depSet P w) →
      (gibbsW P I * ∏ k : Fin t, (1 - spinV I (pivAt P w k))) * Pi I = 0 := by
    intro I hI hnot
    have hex : ¬ ∀ k : Fin t, pivAt P w k ∉ I := by
      intro hall
      apply hnot
      rw [SCClock.mem_indepSets] at hI ⊢
      refine ⟨fun x hx => mem_sdiff.2 ⟨hI.1 hx, fun hxd => ?_⟩, hI.2⟩
      obtain ⟨k, rfl⟩ := (mem_depSet P w).1 hxd
      exact hall k hx
    rw [piv_factor P w, if_neg hex]; ring
  rw [← sum_subset hsub hzero]
  refine sum_congr rfl fun I hI => ?_
  have hall : ∀ k : Fin t, pivAt P w k ∉ I := fun k hk =>
    (mem_sdiff.1 ((SCClock.mem_indepSets.1 hI).1 hk)).2 (pivAt_mem_depSet P w k)
  rw [piv_factor P w, if_pos hall]
  unfold gibbsW; ring

lemma sdiff_dep_erase (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w) :
    (P.S \ depSet P w).erase (SCInterp.termV P w) = SCClkRows.extV P (SCGreen.barePath P w) := by
  ext v
  simp only [mem_erase, mem_sdiff, SCClkRows.extV, (own_facts P w H_own hw).1, mem_insert]
  tauto

lemma Xsp_erase_some {I : Finset V} {x i : V} (h : i ≠ x) :
    Xsp (d := d) (I.erase x) (some i) = Xsp (d := d) I (some i) := by
  simp [Xsp, spinO, spinV, mem_erase, h]

/-- `Hlab` vs `K_ext · F(v)` within `(1 + λ_c) ρ^n`, `ρ = κ / min(a₁, 1)` (`chain.md:109`). -/
lemma Hlab_bounds (hd : 2 ≤ d) (H_own : OwnerPropsStmt d) (hw : P.bareLiveP t w)
    {Y : Finset V} (hY : Y ⊆ SCInterp.ordRoots P w) {a a₁ : ℝ} (ha₁ : 0 < a₁) (haa : a₁ ≤ a)
    {u : V → ℝ} (hu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, 0 ≤ u i ∧ u i ≤ 1 - a)
    {Dp : V → ℝ} (hDp : ∀ v, 0 ≤ Dp v ∧ Dp v ≤ 1) (rb bexp : ℕ) (lab : Fin t → Fin d → ℝ)
    (v : V → ℝ) (hlab : ∀ k s, 0 ≤ lab k s ∧ lab k s ≤ 1 - a₁)
    (hv : ∀ i ∈ Y, 0 ≤ v i ∧ v i ≤ 1 - a₁)
    (hvu : ∀ i ∈ SCForest.exX P (SCGreen.barePath P w) \ Y, v i = u i)
    (hslot : ∀ k, ∀ s ∈ sideSlots (letterAt w k), ∀ i ∈ Y, slotAt P w k s = some i → lab k s = v i) :
    ((kap d / min a₁ 1) ^ ((SCV6.excSideSlots P w Y).card +
        (SCForest.exX P (SCGreen.barePath P w) \ Y).card))⁻¹ *
        (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) v) ≤
      ‖SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖ ∧
    ‖SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖ ≤
      (1 + lamc d) * (kap d / min a₁ 1) ^ ((SCV6.excSideSlots P w Y).card +
        (SCForest.exX P (SCGreen.barePath P w) \ Y).card) *
        (SCInterp.Kext P Dp rb bexp w * SCScores.labF P (SCGreen.barePath P w) v) := by
  set l := SCGreen.barePath P w
  set X := SCForest.exX P l
  set E := SCClkRows.extV P l
  set Ec := (SCV6.excSideSlots P w Y).card
  set n' := (X \ Y).card
  set α := min a₁ 1
  set κ := kap d
  set ρ := κ / α
  have hα0 : 0 < α := lt_min ha₁ one_pos
  have hα1 : α ≤ 1 := min_le_right _ _
  have hκ : 1 ≤ κ := one_le_kap hd
  have hρ1 : 1 ≤ ρ := by rw [le_div_iff₀ hα0]; linarith
  have hρn : 0 < ρ ^ (Ec + n') := pow_pos (by linarith) _
  have hl := (lamc_pos hd).le
  set Pi : Finset V → ℝ := fun I => ∏ k : Fin t, ∏ s ∈ sideSlots (letterAt w k),
    (1 + lab k s * Xsp (d := d) I (slotAt P w k s))
  set Lam : Finset V → ℝ := fun J => ∏ i ∈ X, (1 + v i * Xsp (d := d) J (some i))
  set PY : Finset V → ℝ := fun I => ∏ i ∈ Y, (1 + v i * Xsp (d := d) I (some i))
  set Fe : Finset V → ℝ := fun I => ∏ ks ∈ SCV6.excSideSlots P w Y,
    (1 + lab ks.1 ks.2 * Xsp (d := d) I (slotAt P w ks.1 ks.2))
  set Fx : Finset V → ℝ := fun J => ∏ i ∈ X \ Y, (1 + u i * Xsp (d := d) J (some i))
  have hPi : ∀ I, Pi I = PY I * Fe I := fun I => prod_side_split P w hY lab v hslot I
  have hLam : ∀ J, Lam J = PY J * Fx J := fun J => by
    simp only [Lam, PY, Fx]
    rw [← prod_sdiff (h := hY.trans (SCInterp.ordRoots_subset P w)), mul_comm]
    congr 1
    exact prod_congr rfl fun i hi => by rw [hvu i hi]
  have hPY0 : ∀ I, 0 ≤ PY I := fun I => prod_nonneg fun i hi =>
    hα0.le.trans (slot_factor_bounds hd ha₁ (hv i hi).1 (hv i hi).2 I (some i)).1
  have hFe : ∀ I, α ^ Ec ≤ Fe I ∧ Fe I ≤ κ ^ Ec := fun I =>
    prod_bounds_of _ _ hα0.le fun ks _ =>
      slot_factor_bounds hd ha₁ (hlab _ _).1 (hlab _ _).2 I _
  have hFx : ∀ J, α ^ n' ≤ Fx J ∧ Fx J ≤ κ ^ n' := fun J =>
    prod_bounds_of _ _ hα0.le fun i hi =>
      slot_factor_bounds hd ha₁ (hu i hi).1 (by linarith [(hu i hi).2]) J _
  have hLam0 : ∀ J, 0 ≤ Lam J := fun J => by
    rw [hLam]; exact mul_nonneg (hPY0 J) (le_trans (pow_nonneg hα0.le _) (hFx J).1)
  have hPi0 : ∀ I, 0 ≤ Pi I := fun I => by
    rw [hPi]; exact mul_nonneg (hPY0 I) (le_trans (pow_nonneg hα0.le _) (hFe I).1)
  -- pointwise comparisons
  have hup : ∀ I, Pi I ≤ ρ ^ (Ec + n') * Lam (I.erase (SCInterp.termV P w)) := by
    intro I
    have hPYe : PY I = PY (I.erase (SCInterp.termV P w)) := by
      simp only [PY]
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ SCInterp.termV P w := fun h =>
        exX_not_mem_l P _ (SCInterp.ordRoots_subset P w (hY hi)) (h ▸ termV_mem_l P w H_own hw)
      rw [Xsp_erase_some hne]
    rw [hPi, hLam, hPYe]
    exact ratio_bound (hPY0 _) hα0 hα1 hκ (hFe I).2 (hFx _).1
  have hlo : ∀ J, Lam J ≤ ρ ^ (Ec + n') * Pi J := by
    intro J
    rw [hPi, hLam, add_comm Ec n']
    exact ratio_bound (hPY0 _) hα0 hα1 hκ (hFx J).2 (hFe J).1
  -- the two sums
  set W := ∑ J ∈ indepSets P.GS E, lamc d ^ J.card * Lam J
  set R' := ∑ I ∈ indepSets P.G (P.S \ depSet P w), lamc d ^ I.card * Pi I
  have hES : E ⊆ P.S := sdiff_subset
  have hsubE : indepSets P.GS E ⊆ indepSets P.G (P.S \ depSet P w) := by
    intro J hJ
    rw [SCClock.mem_indepSets] at hJ ⊢
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => hJ.2 x hx y hy ⟨hxy, hES (hJ.1 hx), hES (hJ.1 hy)⟩⟩
    have h' : x ∈ (P.S \ depSet P w).erase (SCInterp.termV P w) := by
      rw [sdiff_dep_erase P w H_own hw]; exact hJ.1 hx
    exact (mem_erase.1 h').2
  have hRlo : (ρ ^ (Ec + n'))⁻¹ * W ≤ R' := by
    rw [mul_sum]
    calc ∑ J ∈ indepSets P.GS E, (ρ ^ (Ec + n'))⁻¹ * (lamc d ^ J.card * Lam J)
        ≤ ∑ J ∈ indepSets P.GS E, lamc d ^ J.card * Pi J := by
          refine sum_le_sum fun J _ => ?_
          rw [inv_mul_le_iff₀ hρn]
          have := mul_le_mul_of_nonneg_left (hlo J) (pow_nonneg hl J.card)
          nlinarith
      _ ≤ R' := sum_le_sum_of_subset_of_nonneg hsubE fun J _ _ =>
          mul_nonneg (pow_nonneg hl _) (hPi0 J)
  have hRup : R' ≤ (1 + lamc d) * ρ ^ (Ec + n') * W := by
    have h1 : R' ≤ ∑ I ∈ indepSets P.G (P.S \ depSet P w),
        lamc d ^ I.card * (ρ ^ (Ec + n') * Lam (I.erase (SCInterp.termV P w))) :=
      sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hup I) (pow_nonneg hl _)
    have h2 := pin_upper P.G hl (P.S \ depSet P w) (SCInterp.termV P w)
      (fun J => ρ ^ (Ec + n') * Lam J) (fun J => mul_nonneg hρn.le (hLam0 J))
    rw [sdiff_dep_erase P w H_own hw] at h2
    have e : indepSets P.G E = indepSets P.GS E :=
      indepSets_congr fun x hx y hy => ⟨fun h => ⟨h, hES hx, hES hy⟩, fun h => h.1⟩
    rw [e] at h2
    have h3 : ∑ J ∈ indepSets P.GS E, lamc d ^ J.card * (ρ ^ (Ec + n') * Lam J) =
        ρ ^ (Ec + n') * W := by
      rw [mul_sum]; exact sum_congr rfl fun J _ => by ring
    rw [h3] at h2
    calc R' ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := by ring
  -- assemble
  have hU := (AH.dampU_antitone P (fun x => ⟨(hDp x).1, by linarith [(hDp x).2]⟩)
    (le_refl rb) (le_refl bexp) t w).1
  set U := P.dampU Dp rb bexp t w
  have hq : 0 ≤ (qd d)⁻¹ ^ t := pow_nonneg (inv_nonneg.2 (qd_pos hd).le) t
  have hZ := Z_pos (G := P.G) hl P.S
  have hH : ‖SCInterp.Hlab P Dp rb bexp w (fun k s => (lab k s : ℂ))‖ =
      U * (qd d)⁻¹ ^ t * R' / Z P.G (lamc d) P.S := by
    rw [Hlab_real P w hw, R_eq P w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · ring
    · exact mul_nonneg (mul_nonneg hU hq) (div_nonneg (sum_nonneg fun I _ =>
        mul_nonneg (pow_nonneg hl _) (hPi0 I)) hZ.le)
  have hK : SCInterp.Kext P Dp rb bexp w * SCScores.labF P l v =
      U * (qd d)⁻¹ ^ t * W / Z P.G (lamc d) P.S := by
    unfold SCInterp.Kext SCScores.labF SCClock.hcE
    rw [Z_G_eq_Zw_GS P hES]
    have hZw := (SCClock.Zw_pos (G := P.GS) (fun _ => hl) E).ne'
    have hW : ∑ J ∈ indepSets P.GS E, (∏ _x ∈ J, lamc d) *
        ∏ i ∈ X, (1 + v i * Xsp (d := d) J (some i)) = W :=
      sum_congr rfl fun J _ => by rw [prod_const]
    rw [hW]
    have e : SCClock.Zw P.GS (fun _ => lamc d) (SCClkRows.extV P l) =
        SCClock.Zw P.GS (fun _ => lamc d) E := rfl
    rw [e]
    field_simp
    rw [show U = P.dampU Dp rb bexp t w from rfl]
    ring
  have hM : 0 ≤ U * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S := div_nonneg (mul_nonneg hU hq) hZ.le
  rw [hH, hK]
  constructor
  · have := mul_le_mul_of_nonneg_left hRlo hM
    calc _ = U * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S * ((ρ ^ (Ec + n'))⁻¹ * W) := by ring
      _ ≤ U * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S * R' := this
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_left hRup hM
    calc _ = U * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S * R' := by ring
      _ ≤ U * (qd d)⁻¹ ^ t / Z P.G (lamc d) P.S * ((1 + lamc d) * ρ ^ (Ec + n') * W) := this
      _ = _ := by ring

end hlab

section finalscalar

variable {d : ℕ}

lemma pow_le_exp_mul {x M : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : (n : ℝ) ≤ M) :
    x ^ n ≤ Real.exp (M * Real.log x) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.exp_log (pow_pos hx0 n), Real.log_pow]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn (Real.log_nonneg hx))

lemma cstar_bounds (hd : 2 ≤ d) : 1 ≤ cstar d ∧ cstar d ≤ 4 / 3 := by
  unfold cstar
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hi0 : 0 < ((d : ℝ) ^ 2)⁻¹ := inv_pos.2 (by linarith)
  have hi1 : ((d : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
  constructor
  · rw [one_le_inv₀ (by linarith)]; linarith
  · have h34 : (3 : ℝ) / 4 ≤ 1 - ((d : ℝ) ^ 2)⁻¹ := by linarith
    calc (1 - ((d : ℝ) ^ 2)⁻¹)⁻¹ ≤ ((3 : ℝ) / 4)⁻¹ := inv_anti₀ (by norm_num) h34
      _ = 4 / 3 := by norm_num

end finalscalar

end AGI

namespace N

open Finset SimpleGraph AH AGI

variable {d : ℕ} (hd : 2 ≤ d)
include hd

/-- Node 13 (`proof/chain.md:99–110`): auxiliary-graph identities and comparisons. -/
theorem aux_graph_id_proof (H_ret : RetainBasicStmt d) (H_own : OwnerPropsStmt d)
    (H_fwc : SCSparse.FwCondStmt d) : AuxGraphIdStmt d := by
  intro a ha
  have hl := lamc_pos hd
  have hκ := one_le_kap hd
  have hlog1 : 0 ≤ Real.log (1 + lamc d) := Real.log_nonneg (by linarith)
  have hlogk : 0 ≤ Real.log (kap d) := Real.log_nonneg hκ
  refine ⟨Real.log (kap d) + 3 * Real.log (1 + lamc d) + 1, by linarith, fun a₁ ha₁ ha₁a => ?_⟩
  have hα0 : 0 < min a₁ 1 := lt_min ha₁ one_pos
  have hρ1 : 1 ≤ kap d / min a₁ 1 := by
    rw [le_div_iff₀ hα0]; linarith [min_le_right a₁ 1]
  have hlogρ : 0 ≤ Real.log (kap d / min a₁ 1) := Real.log_nonneg hρ1
  refine ⟨2 * Real.log (kap d / min a₁ 1) + Real.log (1 + lamc d), by linarith, ?_⟩
  intro V _ _ P t w hw
  dsimp only
  intro par L m hBFS u hu
  obtain ⟨hYord, -, -, hFar, -⟩ := H_ret V P w par m L a u
  set C1 : ℝ := Real.log (kap d) + 3 * Real.log (1 + lamc d) with hC1
  set CH : ℝ := 2 * Real.log (kap d / min a₁ 1) + Real.log (1 + lamc d) with hCH
  set l := SCGreen.barePath P w with hl_def
  set X := SCForest.exX P l with hX_def
  set Y := retainRoots P w par m with hY_def
  set D := SCArms.crowdSet (SCForest.exH P l) X par L with hD_def
  have hX01 : ∀ i ∈ X, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i hi
    by_cases hiY : i ∈ Y
    · rw [hu.1 i hiY]; exact ⟨(p0_pos d).le, (p0_lt_one' hd).le⟩
    · have := hu.2 i (mem_sdiff.2 ⟨hi, hiY⟩); exact ⟨this.1, by linarith⟩
  have hI : Inst d P w Y D u := ⟨hYord, hFar, hX01, hu.1⟩
  -- the omission count
  set B : ℝ := bStar P w par m with hB_def
  have hB : B = 2 + (SCInterp.nExc P w : ℝ) + ((SCInterp.ordRoots P w \ Y).card : ℝ) := rfl
  have hn0 : (0 : ℝ) ≤ (SCInterp.nExc P w : ℝ) := Nat.cast_nonneg _
  have hn1 : (0 : ℝ) ≤ ((SCInterp.ordRoots P w \ Y).card : ℝ) := Nat.cast_nonneg _
  have hB2 : 2 ≤ B := by rw [hB]; linarith
  have hExc : ((SCV6.excSideSlots P w Y).card : ℝ) ≤ B - 2 := by
    have h1 := card_excSideSlots_le P w (Y := Y)
    have h2 := sum_excSlots_le_nExc P w
    have h3 : (SCV6.excSideSlots P w Y).card ≤
        SCInterp.nExc P w + (SCInterp.ordRoots P w \ Y).card := by omega
    have h4 : ((SCV6.excSideSlots P w Y).card : ℝ) ≤ (SCInterp.nExc P w : ℝ) +
        ((SCInterp.ordRoots P w \ Y).card : ℝ) := by exact_mod_cast h3
    rw [hB]; linarith
  have hXY : (((X \ Y).card : ℕ) : ℝ) ≤ B - 2 := by
    have := card_X_sdiff_le P w Y
    have h' : (((X \ Y).card : ℕ) : ℝ) ≤ (SCInterp.nExc P w : ℝ) +
        ((SCInterp.ordRoots P w \ Y).card : ℝ) := by exact_mod_cast this
    rw [hB]; linarith
  have hAc : (((pinA P w Y).card : ℕ) : ℝ) ≤ 2 * B - 2 := by
    have := card_pinA_le P w H_own hw hYord
    have h' : (((pinA P w Y).card : ℕ) : ℝ) ≤ 2 + ((SCV6.excSideSlots P w Y).card : ℝ) +
        (((X \ Y).card : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  -- `Z_a / Z(G)` bounds
  have hZpos := Z_pos (G := P.G) hl.le P.S
  have hZaU := Za_upper P w hd H_own hw hYord hX01
  have hZaL := Za_lower P w hd H_own hw hYord hX01
  have hZa_up : Za P w u Y / Z P.G (lamc d) P.S ≤ Real.exp (C1 * B) := by
    rw [div_le_iff₀ hZpos]
    have e1 := pow_le_exp_mul hκ (n := (X \ Y).card) (M := B) (by linarith)
    have e2 := pow_le_exp_mul (x := 1 + lamc d) (by linarith) (n := (pinA P w Y).card)
      (M := 2 * B) (by linarith)
    have e3 : Real.exp (B * Real.log (kap d)) * Real.exp (2 * B * Real.log (1 + lamc d)) ≤
        Real.exp (C1 * B) := by
      have : 0 ≤ Real.log (1 + lamc d) * B := mul_nonneg hlog1 (by linarith)
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; rw [hC1]; linarith
    calc Za P w u Y ≤ kap d ^ (X \ Y).card * (1 + lamc d) ^ (pinA P w Y).card *
          Z P.G (lamc d) P.S := hZaU
      _ ≤ Real.exp (B * Real.log (kap d)) * Real.exp (2 * B * Real.log (1 + lamc d)) *
          Z P.G (lamc d) P.S := by
          apply mul_le_mul_of_nonneg_right _ hZpos.le
          exact mul_le_mul e1 e2 (by positivity) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 hZpos.le
  have hZa_lo : Real.exp (-(C1 * B)) ≤ Za P w u Y / Z P.G (lamc d) P.S := by
    rw [le_div_iff₀ hZpos]
    have e2 := pow_le_exp_mul (x := 1 + lamc d) (by linarith) (n := (pinA P w Y).card + 1)
      (M := 3 * B) (by push_cast; linarith)
    have e3 : (1 + lamc d) ^ ((pinA P w Y).card + 1) ≤ Real.exp (C1 * B) := by
      have : 0 ≤ Real.log (kap d) * B := mul_nonneg hlogk (by linarith)
      refine e2.trans (Real.exp_le_exp.2 ?_); rw [hC1]; linarith
    have hZa0 : 0 ≤ Za P w u Y := by
      have := hZaL; have hp : 0 < (1 + lamc d) ^ ((pinA P w Y).card + 1) := by positivity
      nlinarith
    calc Real.exp (-(C1 * B)) * Z P.G (lamc d) P.S
        ≤ Real.exp (-(C1 * B)) * ((1 + lamc d) ^ ((pinA P w Y).card + 1) * Za P w u Y) :=
          mul_le_mul_of_nonneg_left hZaL (Real.exp_pos _).le
      _ ≤ Real.exp (-(C1 * B)) * (Real.exp (C1 * B) * Za P w u Y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 hZa0) (Real.exp_pos _).le
      _ = Za P w u Y := by rw [← mul_assoc, ← Real.exp_add]; simp
  -- normalization
  have hNpos := auxN_pos (t := t) hd (SCForest.exH P l) X u Y D (ownerIdxNat P w) (hI.hact hd)
    (hI.huY' hd)
  have hZe := Ze_pos P hd l hX01
  have hcs := cstar_bounds hd
  have hcs0 : 0 < cstar d := by linarith [hcs.1]
  set N := auxN (SCForest.exH P l) X d u Y D (ownerIdxNat P w) t with hN_def
  -- `q^{-t} Z_e / (c_* Z) = θ · (Z_a / Z) / N` with `θ ∈ [e^{-B}, 1]`
  have hθ : ∃ θ : ℝ, Real.exp (-B) ≤ θ ∧ θ ≤ 1 ∧
      (qd d)⁻¹ ^ t * Ze P l u / (cstar d * Z P.G (lamc d) P.S) =
        θ * (Za P w u Y / Z P.G (lamc d) P.S) / N := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · refine ⟨(cstar d)⁻¹, ?_, inv_le_one_of_one_le₀ hcs.1, ?_⟩
      · rw [Real.exp_neg]
        refine inv_anti₀ hcs0 (hcs.2.trans ?_)
        have := Real.add_one_le_exp B; linarith
      · rw [Za_identity0 P w hd H_own H_fwc hw hI ht]
        subst ht
        field_simp
        rfl
    · refine ⟨1, (Real.exp_le_one_iff).2 (by linarith), le_rfl, ?_⟩
      rw [Za_identity P w hd H_own H_fwc hw hI ht]
      field_simp
      rfl
  obtain ⟨θ, hθ1, hθ2, hθeq⟩ := hθ
  have hθ0 : 0 < θ := lt_of_lt_of_le (Real.exp_pos _) hθ1
  refine ⟨hNpos, fun ω => Jval_pos hd _ X u Y D _ (hI.hact hd) (hI.huY' hd) ω, ?_, ?_, ?_, ?_⟩
  · intro ht
    have hBB : C1 * B ≤ (C1 + 1) * B := by nlinarith
    refine ⟨Za_identity P w hd H_own H_fwc hw hI ht,
      (Real.exp_le_exp.2 (by linarith)).trans hZa_lo, hZa_up.trans (Real.exp_le_exp.2 hBB),
      fun I => activeLawI_eq P w hd H_own H_fwc hw hI ht I⟩
  · rw [hθeq]
    apply div_le_div_of_nonneg_right _ hNpos.le
    calc Real.exp (-((C1 + 1) * B)) = Real.exp (-B) * Real.exp (-(C1 * B)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ θ * (Za P w u Y / Z P.G (lamc d) P.S) :=
          mul_le_mul hθ1 hZa_lo (Real.exp_pos _).le hθ0.le
  · rw [hθeq]
    apply div_le_div_of_nonneg_right _ hNpos.le
    have hZa0 : 0 ≤ Za P w u Y / Z P.G (lamc d) P.S := (Real.exp_pos _).le.trans hZa_lo
    calc θ * (Za P w u Y / Z P.G (lamc d) P.S) ≤ 1 * Real.exp (C1 * B) :=
          mul_le_mul hθ2 hZa_up hZa0 zero_le_one
      _ ≤ Real.exp ((C1 + 1) * B) := by
          rw [one_mul]; exact Real.exp_le_exp.2 (by linarith)
  · intro Dp rb bexp hDp lab v hlab hv hvu hslot
    obtain ⟨hlo, hup⟩ := Hlab_bounds P w hd H_own hw hYord ha₁ ha₁a hu.2 hDp rb bexp lab v hlab
      hv hvu hslot
    set n := (SCV6.excSideSlots P w Y).card + (X \ Y).card
    have hn : (n : ℝ) ≤ 2 * B := by push_cast [n]; linarith
    have hρn := pow_le_exp_mul hρ1 hn
    have hKL : 0 ≤ SCInterp.Kext P Dp rb bexp w * SCScores.labF P l v := by
      refine mul_nonneg (SCInterp.I6R.Kext_nonneg hd P hDp rb bexp w)
        (SCInterp.I6R.labF_pos hd P l (fun i hi => ?_)).le
      by_cases hiY : i ∈ Y
      · exact ⟨(hv i hiY).1, by linarith [(hv i hiY).2]⟩
      · rw [hvu i (mem_sdiff.2 ⟨hi, hiY⟩)]; exact hX01 i hi
    have hE : (kap d / min a₁ 1) ^ n ≤ Real.exp (CH * B) := by
      have : 0 ≤ Real.log (1 + lamc d) * B := mul_nonneg hlog1 (by linarith)
      refine hρn.trans (Real.exp_le_exp.2 ?_); rw [hCH]; linarith
    have hE2 : (1 + lamc d) * (kap d / min a₁ 1) ^ n ≤ Real.exp (CH * B) := by
      have h1 : 1 + lamc d ≤ Real.exp (B * Real.log (1 + lamc d)) := by
        have := pow_le_exp_mul (x := 1 + lamc d) (by linarith) (n := 1) (M := B)
          (by push_cast; linarith)
        simpa using this
      calc (1 + lamc d) * (kap d / min a₁ 1) ^ n ≤
            Real.exp (B * Real.log (1 + lamc d)) * Real.exp (2 * B * Real.log (kap d / min a₁ 1)) :=
            mul_le_mul h1 hρn (by positivity) (Real.exp_pos _).le
        _ = Real.exp (CH * B) := by rw [← Real.exp_add, hCH]; congr 1; ring
    constructor
    · refine le_trans ?_ hlo
      apply mul_le_mul_of_nonneg_right _ hKL
      rw [Real.exp_neg]
      exact inv_anti₀ (pow_pos (by linarith) _) hE
    · exact hup.trans (mul_le_mul_of_nonneg_right hE2 hKL)

end N
end SCChain
end CritFPTAS
