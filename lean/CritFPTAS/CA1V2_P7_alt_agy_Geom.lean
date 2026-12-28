import CritFPTAS.CA1V2_P7_alt_agy_Eval
import CritFPTAS.CA1V2_P7
import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P6
import CritFPTAS.SCB25Final
import CritFPTAS.SCPhi4Valid

/-!
# CA-1 v2, P7 (altAgy). Structural validity, clean spans, N2 separation, and constant deliveries
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SCCutsPre (Cut IsCut)

open private P4.Has P4.region P4.loc P4.at_ob P4.Ob P4.cover_spans P4.accounts
  P4.Account P4.Account.paid P4.Account.inside P4.Account.cover P4.contains_of_cover
  P4.sep_work P4.has_loc P4.Apart P4.grouped_slices P4.Slices P4.Slices.sep P4.Slices.ord
  P4.Slices.cover P4.grouped_gaps P4.piece_bounds P4.piece_gap P4.last_mem P4.Closed
  P4.terminal_eq P4.stretch_eq P4.compare_spans P4.slice_flat
  from CritFPTAS.CA1V2_P4
open private P5.in_product P5.group_proper P5.Before P5.Proper P5.shape_of_frame
  P5.Shape P5.terminal_local P5.wall_bounds P5.aux_card
  from CritFPTAS.CA1V2_P5
open private P6.pivot_bounds from CritFPTAS.CA1V2_P6
open private row_project arrows_keep frame_info group_terminal slot_info side_info
  terminal_info outputs_pos alternatives_pos terms_pos
  from CritFPTAS.CA1V2_P7_Address
open private Stretch.left_paid from CritFPTAS.CA1V2_P7_Blockers
open private Stretch.product_hist from CritFPTAS.CA1V2_P7_Stretches
open private Shuffle.word_mem Shuffle.grouped_transfer
  from CritFPTAS.CA1V2_P7_Shuffle

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## 1. Plan and grid parameter lemmas -/

section PlanParams
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

theorem plan_g_ge : 6 ≤ (plan hd Q ε h).block.g := le_max_left _ _
theorem plan_g_ge2 : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (plan_g_ge hd Q ε h)
theorem plan_Lblk_ge : 8 ≤ (plan hd Q ε h).block.Lblk := le_max_left _ _
theorem plan_Lblk_ge1 : 1 ≤ (plan hd Q ε h).block.Lblk := le_trans (by decide : 1 ≤ 8) (plan_Lblk_ge hd Q ε h)

theorem plan_bblk_ge2 : 2 ≤ (plan hd Q ε h).block.bblk := by
  change 2 ≤ ConcreteCA1.L.bblkT d (D0.small hd ε)
  unfold ConcreteCA1.L.bblkT
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem plan_Dc_ge1 : 1 ≤ (plan hd Q ε h).block.Dc := by
  change 1 ≤ D0.last d (D0.small hd ε) + 1
  omega

theorem plan_Caux_ge1 : 1 ≤ (plan hd Q ε h).block.Caux := by
  change 1 ≤ ⌈D0.tagPrice d (D0.small hd ε)⌉₊ + D0.sitePrice d (D0.small hd ε) + 4
  omega

theorem plan_grid_ok : (D6.Grid (plan hd Q ε h) p x).Ok := (P6.grid hd Q ε h p x).2.1

theorem plan_grid_eq :
    D6.Grid (plan hd Q ε h) p x =
      {(plan hd Q ε h).block with Hc := H p x, M20 := M20 (plan hd Q ε h) p x} :=
  (P6.grid hd Q ε h p x).1

end PlanParams

/-! ## 2. Residual nonemptiness, clean spans, and occupied slots -/

section CleanAndSlots
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem support_nonempty_of_ne_neutral {t R : ℕ} {s : Source d t}
    (hs : s ∈ D2.sources d t) (hne : s.occurrence ≠ [0]) :
    (D2.support R s).Nonempty := by
  obtain ⟨pin, f, e, v, C, rfl, _, _⟩ := P3.source_mem hs
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hpin : pin = false := by
    cases pin with
    | false => rfl
    | true =>
      have h0 : 0 ∈ D2.support R (D2.source true f e v C) := by
        simp [D2.support, D2.optional, D2.source]
      rw [hemp] at h0; simp at h0
  have hf : ∀ k : Fin t, f k = none := by
    intro k
    cases hfk : f k with
    | none => rfl
    | some n =>
      have hk : k.val ∈ D2.support R (D2.source pin f e v C) := by
        refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩))
        change k.val ∈ D2.armSites k.val (f k)
        rw [hfk]
        rcases n with _ | _ | r
        · simp [D2.armSites]
        · simp [D2.armSites]
        · have hl := P3.long_valid hs k hfk
          simp only [D2.armSites, mem_Icc]; omega
      rw [hemp] at hk; simp at hk
  have hv : ∀ k : Fin t, ¬ (D2.labels (v k)).Nonempty := by
    intro k hne'
    have hk : k.val ∈ D2.support R (D2.source pin f e v C) := by
      refine mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, ?_⟩)
      rw [D2.row_source, if_pos hne']; exact mem_singleton_self _
    rw [hemp] at hk; simp at hk
  apply hne
  change pin.toNat :: (List.finRange t).flatMap (fun k => D2.entry k (f k) (e k) (v k) (decide (k ∈ C))) = [0]
  rw [hpin]
  have hflat : (List.finRange t).flatMap (fun k => D2.entry k (f k) (e k) (v k) (decide (k ∈ C))) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro k _
    simp [D2.entry, hf k, hv k]
  rw [hflat]; rfl

theorem group_nonempty_of_residual (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (hres : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work []) :
    bs ≠ [] := by
  obtain ⟨hf, hne⟩ := List.mem_filter.mp hres
  have hne' : r.src.occurrence ≠ [0] := by
    have h1 : ¬ Covered L p x r.src ∧ ¬ r.src.occurrence = [0] := by simpa using hne
    exact h1.2
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hsrc : r.src ∈ D2.sources d x.t := (P3.layer_reach p x L w hf).1
  obtain ⟨k, hk⟩ := support_nonempty_of_ne_neutral (R := p.R) hsrc hne'
  have hinv := (P3.layer_valid p x L w hr hg hf).1
  have hacc := P4.accounts hd p x L w hr hg hf
  have hbd := P7.Stretch.bounds_layer hr hg hf
  have hcut := (P4.grouped_slices (by omega : 1 ≤ L.block.g) hinv hbd hacc
    (ws := []) (xs := r.work) (by simp) (by simp) (P3.Barrier.all_gaps hinv.gap hinv.lohi) hbs).1
  have hcov := P4.Slices.cover hcut k hk (P4.Account.cover hacc k hk)
  intro hnil
  subst hnil
  simp [P4.Has] at hcov

theorem word_clean (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) {r : Replay d x.t} (hf : r ∈ finals L p x (permanents x.P w))
    {u : WWord d} (hu : Item.wd u ∈ r.work) :
    1 ≤ u.s ∧ u.s ≤ u.e ∧ u.e + L.block.g < x.t ∧
      Disjoint (Icc u.s u.e) (permanents x.P w) ∧ SCB25.cleanBare x.P w u.s u.e := by
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hinv := (P3.layer_valid p x L w hr hg hf).1
  have hprot := P3.Barrier.layer_protected p x L w hr hg hf
  have hgap := P3.Barrier.all_gaps hinv.gap hinv.lohi
  have hse : u.s ≤ u.e := hinv.lohi (.wd u) hu
  have hdisj : Disjoint (Icc u.s u.e) (permanents x.P w) := by
    rw [Finset.disjoint_left]
    intro k hk hkp
    obtain ⟨z, hz, hzk⟩ := hprot.holds k (mem_insert_of_mem (mem_insert_of_mem hkp))
    have hzk' := P4.at_ob.mp hzk
    rcases P4.compare_spans (P4.sep_work hinv) (List.mem_map_of_mem hu) (List.mem_map_of_mem hz) with heq | hlt | hlt
    · have hneq : (Item.wd u) ≠ z := by intro h; subst h; simp [SC.Phi.N.lemmaB_inj_aux.isOb] at hzk'
      have hpw := List.pairwise_iff_get.mp hgap
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz
      have hij : i ≠ j := fun h => hneq (hi ▸ hj ▸ congrArg r.work.get h)
      rcases lt_or_gt_of_ne hij with hlt' | hlt'
      · have h1 := hpw i j hlt'; rw [hi, hj] at h1
        have h2 := hinv.lohi _ hu
        simp only [P4.loc, Item.lo, Item.hi, Prod.mk.injEq] at heq h1 h2; omega
      · have h1 := hpw j i hlt'; rw [hi, hj] at h1
        have h2 := hinv.lohi _ hz
        simp only [P4.loc, Item.lo, Item.hi, Prod.mk.injEq] at heq h1 h2; omega
    · simp only [P4.Apart, P4.loc, P4.region, Item.hi, Item.lo] at hlt hzk'
      have := mem_Icc.mp hk; have := mem_Icc.mp hzk'.2; omega
    · simp only [P4.Apart, P4.loc, P4.region, Item.hi, Item.lo] at hlt hzk'
      have := mem_Icc.mp hk; have := mem_Icc.mp hzk'.2; omega
  -- 0 and x.t are held by obstacles in r.work
  have h0_lt : 0 + L.block.g < u.s := by
    obtain ⟨z, hz, hz0⟩ := hprot.holds 0 (mem_insert_self ..)
    have hz0' := P4.at_ob.mp hz0
    have hpw := List.pairwise_iff_get.mp hgap
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hu
    have hij : i ≠ j := by
      intro h; have hzu : z = Item.wd u := by rw [← hi, h, hj]
      rw [hzu] at hz0'; simp [SC.Phi.N.lemmaB_inj_aux.isOb] at hz0'
    simp only [P4.region, P4.loc, Item.lo, Item.hi] at hz0'
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 := hpw i j hlt; rw [hi, hj] at h1
      simp only [Item.lo, Item.hi] at h1
      have := (mem_Icc.mp hz0'.2).2; omega
    · have h1 := hpw j i hlt; rw [hi, hj] at h1
      simp only [Item.lo, Item.hi] at h1
      have := (mem_Icc.mp hz0'.2).1; omega
  have ht_lt : u.e + L.block.g < x.t := by
    obtain ⟨z, hz, hzt⟩ := hprot.holds x.t (mem_insert_of_mem (mem_insert_self ..))
    have hzt' := P4.at_ob.mp hzt
    have hbd := P7.Stretch.bounds_layer hr hg hf z hz
    have hpw := List.pairwise_iff_get.mp hgap
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hz
    have hij : i ≠ j := by
      intro h; have hzu : z = Item.wd u := by rw [← hj, ← h, hi]
      rw [hzu] at hzt'; simp [SC.Phi.N.lemmaB_inj_aux.isOb] at hzt'
    simp only [P4.region, P4.loc, Item.lo, Item.hi] at hzt' hbd
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 := hpw i j hlt; rw [hi, hj] at h1
      simp only [Item.lo, Item.hi] at h1
      have := (mem_Icc.mp hzt'.2).1; omega
    · have h1 := hpw j i hlt; rw [hi, hj] at h1
      simp only [Item.lo, Item.hi] at h1
      have := (mem_Icc.mp hzt'.2).2
      have hbu := P7.Stretch.bounds_layer hr hg hf (.wd u) hu
      have := hinv.lohi _ hu; simp only [Item.lo, Item.hi] at this hbu; omega
  have hclean : SCB25.cleanBare x.P w u.s u.e := by
    by_contra hnc
    have hOK := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
    obtain ⟨i, hip, hsi, hie⟩ := SCB25.lemmaS_d6 x.P w hOK u.s u.e (by omega) hse (by omega) hnc
    exact Finset.disjoint_left.mp hdisj (mem_Icc.mpr ⟨hsi, hie⟩) hip
  exact ⟨by omega, hse, ht_lt, hdisj, hclean⟩

private theorem stepHist_rev_eq_wordPref :
    ∀ (t : ℕ) (w : Word d t) (k : Fin t),
      stepHist t w k.rev = ⟨k.val, SCB25.wordPref w k.val k.isLt.le⟩
  | 0, _, k => k.elim0
  | t + 1, w, k => by
    by_cases hkt : k.val = t
    · have hrev : k.rev = 0 := by ext; simp [Fin.rev, hkt]
      rw [hrev, stepHist_zero]
      have haux : ∀ (m : ℕ) (hm : m ≤ t + 1), t = m →
          (⟨t, Fin.tail w⟩ : Σ n, Word d n) = ⟨m, SCB25.wordPref w m hm⟩ := by
        rintro _ _ rfl
        refine Sigma.ext rfl (heq_of_eq ?_)
        funext i; simp [SCB25.wordPref, Fin.tail, Fin.succ]
      exact haux k.val k.isLt.le hkt.symm
    · have hlt : k.val < t := by omega
      let k' : Fin t := ⟨k.val, hlt⟩
      have hrev : k.rev = k'.rev.succ := by ext; simp [Fin.rev, k']; omega
      rw [hrev, stepHist_succ, stepHist_rev_eq_wordPref t (Fin.tail w) k']
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i
      simp only [SCB25.wordPref, Fin.tail, Fin.succ, k']
      congr 1; ext; dsimp; omega

/-- On any pivot `j` inside a clean interior span `[s, e]`, all `d` forward slots are occupied in
`x.P.S`, `slotRoot` agrees with `slotAt`, and every non-departure slot belongs to `D6.sides`. -/
theorem clean_slot_full (hw : x.P.live w) {s e j : ℕ}
    (hs : 1 ≤ s) (he : e + 1 ≤ x.t) (hc : SCB25.cleanBare x.P w s e)
    (hj : j ∈ Icc s e) :
    let hjlt : j < x.t := by have := mem_Icc.mp hj; omega
    let J := AH.N.RD8S.slotL (AH.letterAt w ⟨j, hjlt⟩)
    (∀ k : Fin d, ∃ u₀, D4.slotRoot x w j k = some u₀ ∧
      AH.slotAt x.P w ⟨j, hjlt⟩ k = some u₀ ∧
      x.P.GS.Adj (D6.vertex x w j) u₀) ∧
    D4.slotRoot x w j J = some (D6.vertex x w (j + 1)) ∧
    (∀ k : Fin d, k ≠ J → k ∈ D6.sides x w j) := by
  classical
  have hj_mem := mem_Icc.mp hj
  have hjlt : j < x.t := by omega
  intro _ J
  have hbare : (x.P.bareRun w).isSome = true := (SC.KID.bare_path_simple x.P w).1 hw
  have hdeg : x.P.GS.degree (D6.vertex x w j) = d + 1 := hc.1 j hj
  -- bareAt at ⟨j, hjlt⟩
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp
    (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare j hjlt.le)
  have hbs_pref : x.P.bareRun (SCB25.wordPref w j hjlt.le) = some bs := hbs
  have hbareAt : AH.bareAt x.P w ⟨j, hjlt⟩ = some bs := by
    unfold AH.bareAt
    rw [stepHist_rev_eq_wordPref]
    exact hbs_pref
  have hcur : bs.cur = D6.vertex x w j := by
    simp [D6.vertex, SCB25.bareVtx, dif_pos hjlt.le, hbs_pref]
  have hpred : bs.pred = some (D6.vertex x w (j - 1)) := by
    have hjpos : 1 ≤ j := by omega
    cases j with
    | zero => omega
    | succ j' =>
      have hbs' := hbs_pref
      rw [SCB25.wordPref_succ, x.P.bareRun_ext] at hbs'
      obtain ⟨bs0, hbs0, hst⟩ := Option.bind_eq_some_iff.mp hbs'
      obtain ⟨_, _, _, _, rfl⟩ := x.P.bdc_step hst
      simp only [Nat.add_sub_cancel]
      congr 1
      simp [D6.vertex, SCB25.bareVtx, dif_pos (by omega : j' ≤ x.t), hbs0]
  have hpreveq : (if j = 0 then none else some (D6.vertex x w (j - 1))) = bs.pred := by
    rw [if_neg (by omega), hpred]
  have hbp := SCB25.bare_path_props x.P w hbare
  have hv_mem : ∀ k ≤ x.t, D6.vertex x w k ∈ x.P.S := fun k hk => hbp.1 k hk
  have hadj_prev : x.P.GS.Adj (D6.vertex x w j) (D6.vertex x w (j - 1)) := by
    have hba := (hbp.2.1 (j - 1) (by omega)).symm
    rw [Nat.sub_add_cancel (by omega)] at hba
    exact hba
  -- Every neighbour of `v j` in `x.P.GS` other than `v (j - 1)` is hit by some slot `k : Fin d`.
  let nb := (x.P.GS.neighborFinset (D6.vertex x w j)).erase (D6.vertex x w (j - 1))
  have hprev_in : D6.vertex x w (j - 1) ∈ x.P.GS.neighborFinset (D6.vertex x w j) :=
    (x.P.GS.mem_neighborFinset ..).mpr hadj_prev
  have hnb_card : nb.card = d := by
    rw [Finset.card_erase_of_mem hprev_in]
    change x.P.GS.degree (D6.vertex x w j) - 1 = d
    omega
  have hcov : ∀ u ∈ nb, ∃ k : Fin d, x.P.slots (D6.vertex x w j) bs.pred k = some u := by
    intro u hu
    obtain ⟨hne, hadj_gs⟩ := mem_erase.mp hu
    rw [x.P.GS.mem_neighborFinset] at hadj_gs
    have huS : u ∈ x.P.S := hadj_gs.2.2
    have huG : x.P.G.Adj (D6.vertex x w j) u := hadj_gs.1
    refine x.P.slot_cover (D6.vertex x w j) bs.pred u huS huG ?_ ?_ ?_
    · rw [hpred]; exact fun h => hne (Option.some.inj h).symm
    · rw [hpred]; intro h; cases h
    · intro y hy; rw [hpred] at hy; cases hy; exact hadj_prev.1
  -- The image of `Fin d` under `slots` contains `nb` of card `d`, hence every slot is `some` in `nb`!
  have hall_some : ∀ k : Fin d, ∃ u ∈ nb, x.P.slots (D6.vertex x w j) bs.pred k = some u := by
    let occupied := (univ : Finset (Fin d)).filter fun k =>
      (x.P.slots (D6.vertex x w j) bs.pred k).isSome ∧
      (x.P.slots (D6.vertex x w j) bs.pred k).getD (D6.vertex x w j) ∈ nb
    have hsurj : nb ⊆ occupied.image (fun k => (x.P.slots (D6.vertex x w j) bs.pred k).getD (D6.vertex x w j)) := by
      intro u hu
      obtain ⟨k, hk⟩ := hcov u hu
      exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by simp [hk, hu]⟩, by simp [hk]⟩
    have hcard_le : d ≤ occupied.card := by
      calc d = nb.card := hnb_card.symm
        _ ≤ (occupied.image (fun k => (x.P.slots (D6.vertex x w j) bs.pred k).getD (D6.vertex x w j))).card :=
            card_le_card hsurj
        _ ≤ occupied.card := card_image_le
    have hocc_univ : occupied = univ := Finset.eq_univ_of_card occupied (le_antisymm (card_le_univ _) (by simpa using hcard_le))
    intro k
    have hk := (mem_filter.mp (hocc_univ.symm ▸ mem_univ k)).2
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hk.1
    exact ⟨u, by simpa [hu] using hk.2, hu⟩
  -- Slot `J` lands on `v (j + 1)`
  have hJ_slot : x.P.slots (D6.vertex x w j) bs.pred J = some (D6.vertex x w (j + 1)) := by
    obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp
      (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare (j + 1) (by omega))
    have h1 : x.P.bareRun (SCB25.wordPref w (j + 1) (by omega)) = some bs1 := hbs1
    rw [SCB25.wordPref_succ, x.P.bareRun_ext, hbs_pref, Option.bind_some] at h1
    obtain ⟨u, hu, _, _, rfl⟩ := x.P.bdc_step h1
    have hu_eq : u = D6.vertex x w (j + 1) := by
      have h1' : x.P.bareRun (SCB25.wordPref w (j + 1) (by omega)) =
          some { visited := insert u bs.visited, cur := u, pred := some bs.cur } := hbs1
      simp [D6.vertex, SCB25.bareVtx, hjlt, h1']
    rwa [hcur, hu_eq] at hu
  have hslot_props : ∀ k : Fin d, ∃ u₀, D4.slotRoot x w j k = some u₀ ∧
      AH.slotAt x.P w ⟨j, hjlt⟩ k = some u₀ ∧ x.P.GS.Adj (D6.vertex x w j) u₀ := by
    intro k
    obtain ⟨u₀, hu₀, hsk⟩ := hall_some k
    have hadj := (x.P.GS.mem_neighborFinset ..).mp (mem_erase.mp hu₀).2
    have huS : u₀ ∈ x.P.S := hadj.2.2
    refine ⟨u₀, ?_, ?_, hadj⟩
    · simp [D4.slotRoot, D6.vertex] at *
      rw [hpreveq, hsk, Option.bind_some, if_pos huS]
    · simp [AH.slotAt, hbareAt, hcur, hsk]
  have hJ_root : D4.slotRoot x w j J = some (D6.vertex x w (j + 1)) := by
    unfold D4.slotRoot
    change (x.P.slots (D6.vertex x w j) (if j = 0 then none else some (D6.vertex x w (j - 1))) J).bind
      (fun y => if y ∈ x.P.S then some y else none) = some (D6.vertex x w (j + 1))
    rw [hpreveq, hJ_slot, Option.bind_some, if_pos (hv_mem (j + 1) (by omega))]
  refine ⟨hslot_props, hJ_root, fun k hkJ => ?_⟩
  obtain ⟨u₀, hroot, _, hadj⟩ := hslot_props k
  have htr : ∀ i ≤ x.t, trace x w i = some (D6.vertex x w i) := by
    intro i hi
    obtain ⟨bi, hbi⟩ := Option.isSome_iff_exists.mp
      (SCStatic.Tr.bareRun_wpre_isSome x.P w hbare i hi)
    have hbi' : x.P.bareRun (SCB25.wordPref w i hi) = some bi := hbi
    simp [trace, D6.vertex, SCB25.bareVtx, dif_pos hi, hbi']
  have hsk : x.P.slots (D6.vertex x w j) bs.pred k = some u₀ := by
    obtain ⟨u₁, hu₁, hsk₁⟩ := hall_some k
    have hrt1 : D4.slotRoot x w j k = some u₁ := by
      unfold D4.slotRoot
      change (x.P.slots (D6.vertex x w j) (if j = 0 then none else some (D6.vertex x w (j - 1))) k).bind
        (fun y => if y ∈ x.P.S then some y else none) = some u₁
      rw [hpreveq, hsk₁, Option.bind_some, if_pos ((x.P.GS.mem_neighborFinset ..).mp (mem_erase.mp hu₁).2).2.2]
    rw [Option.some.inj (hroot.symm.trans hrt1)]; exact hsk₁
  have hne_prev : D6.previous x w j ≠ some u₀ := by
    rw [D6.previous, if_neg (by omega)]
    intro h
    have heq := Option.some.inj h
    have := (x.P.slot_adj (D6.vertex x w j) bs.pred k u₀ hsk).2
    rw [hpred] at this; exact this (congrArg some heq)
  have hne_next : trace x w (j + 1) ≠ some u₀ := by
    rw [htr (j + 1) (by omega)]
    intro h
    have heq := Option.some.inj h
    exact hkJ (x.P.slot_inj _ _ _ _ _ hsk (heq ▸ hJ_slot))
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, u₀, hroot, hne_prev, hne_next⟩
  · rw [htr j hjlt.le]; rfl
  · simp [D6.departure, AH.slotChron, dif_pos hjlt]; exact Ne.symm hkJ

end CleanAndSlots

/-! ## 3. N2 separation, `pairOK`, and `sameWord_mat_zero` -/

section N2PairOK
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Every interior word of an active ordinary cut (`weight ≠ 1`) has zero N2 comparisons. -/
theorem cut_S_comparisons_zero (hd : 2 ≤ d) {i : D6.Index d x.t} {win : D6.Window d x.t}
    (hi : i = .inl win) {j : ℕ} {s : Fin d}
    (hphys : D6.physical x w i = some (j, s))
    (hw1 : D6.weight x w i (some (j, s)) ≠ 1)
    {b : List (Fin (d + 1))} (hb : b ∈ (D6.cut x w i (some (j, s))).S) :
    b ∈ (D6.tree x w (j, s)).S ∧ D6.comparisons x w i (j, s) b = 0 := by
  subst hi
  simp only [D6.cut, hw1, ↓reduceIte] at hb
  have hb1 := (SCCutsPre.N.cut_bal_aux.mem_balCut_S.mp hb).1
  have hb2 := (mem_filter.mp hb1).1
  obtain ⟨hbT, hstop⟩ := SCCutsPre.N.cut_ext_aux.mem_stopAt_S.mp hb2
  refine ⟨hbT, ?_⟩
  by_cases hnil : b = []
  · subst hnil
    -- If `comparisons > 0` at `[]`, then `markSum ≥ 1`, forcing `weight = 1`.
    by_contra hpos
    have hc1 : (1 : ℝ) ≤ (D6.comparisons x w (.inl win) (j, s) [] : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hpos
    have hms : (1 : ℝ) ≤ D6.markSum x w (.inl win) (j, s) := by
      unfold D6.markSum
      have hterm : (1 : ℝ) ≤ (D6.comparisons x w (.inl win) (j, s) [] : ℝ) * ((d : ℝ)⁻¹) ^ (2 * ([] : List (Fin (d + 1))).length) := by
        simpa using hc1
      exact hterm.trans (Finset.single_le_sum (f := fun b => (D6.comparisons x w (.inl win) (j, s) b : ℝ) * ((d : ℝ)⁻¹) ^ (2 * b.length))
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)) hbT)
    apply hw1
    cases hu : D4.slotRoot x w j s with
    | none => simp [D6.weight, hu]
    | some u =>
      have hVpos : 0 ≤ D6.originalWeight x u :=
        (SCCutsPre.V0c_pos hd x.V x.P.GS x.P.GS_degree_le u).le
      simp only [D6.weight, hu]
      exact min_eq_left (by linarith)
  · have hnotm := hstop b (List.prefix_refl b) hnil
    by_contra hpos
    apply hnotm
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hbT, Nat.pos_of_ne_zero hpos⟩, rfl⟩

private theorem cutC_nodes_extract {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d) (T : Cut V d)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (CompT11.layT (D8.cutC P T))) :
    ∃ b ∈ T.S, CompT11.layLab (D8.cutC P T) z = some (T.lab b) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hcut : D8.cutC P T = T := by simp [D8.cutC]
  rw [hcut] at hz ⊢
  obtain ⟨b, hbS, hwb⟩ := CompT11.nodes_treeOf_t11 T _ [] z hz
  exact ⟨b, hbS, by simp [CompT11.layLab, hwb]⟩

/-- Active interior nodes of two distinct ordinary slots in the same window `[s₀, e₀]` are
distinct, non-adjacent, and have disjoint incident dart sets `incTags`. Moreover, no interior
node of slot 2 equals the issuing vertex of slot 1. -/
theorem O_nodes_disjointNonAdj (hd : 2 ≤ d) (K : PhiConst2)
    {s₀ e₀ j₁ j₂ : ℕ} {s₁ s₂ : Fin d}
    {idx₁ idx₂ : D6.Index d x.t} {win₁ win₂ : D6.Window d x.t}
    (hi₁ : idx₁ = .inl win₁) (hi₂ : idx₂ = .inl win₂)
    (hst₁ : idx₁.st = s₀) (hlen₁ : idx₁.len = e₀ + 1 - s₀)
    (hst₂ : idx₂.st = s₀) (hlen₂ : idx₂.len = e₀ + 1 - s₀)
    (hj₁ : j₁ ∈ Icc s₀ e₀) (hj₂ : j₂ ∈ Icc s₀ e₀) (hjt₁ : j₁ ≤ x.t)
    (hs₁ : s₁ ∈ D6.sides x w j₁) (hs₂ : s₂ ∈ D6.sides x w j₂)
    (hne : (j₁, s₁) ≠ (j₂, s₂))
    (hphys₁ : D6.physical x w idx₁ = some (j₁, s₁))
    (hphys₂ : D6.physical x w idx₂ = some (j₂, s₂))
    {n₁ n₂ : ℕ} (sdef₁ sdef₂ : D8.Deform d)
    {z₁ z₂ : SC.Proj.Pos (d - 1)}
    (hz₁ : z₁ ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w idx₁ n₁) sdef₁))
    (hz₂ : z₂ ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w idx₂ n₂) sdef₂)) :
    let D₁ := D8.slot x w idx₁ n₁
    let D₂ := D8.slot x w idx₂ n₂
    D8.zVD D₁ z₁ ≠ D8.zVD D₂ z₂ ∧
      ¬ x.P.GS.Adj (D8.zVD D₁ z₁) (D8.zVD D₂ z₂) ∧
      Disjoint (SC.Cover.incTags x.P.GS (D8.zVD D₁ z₁)) (SC.Cover.incTags x.P.GS (D8.zVD D₂ z₂)) ∧
      D8.zVD D₂ z₂ ≠ D6.vertex x w j₁ := by
  intro D₁ D₂
  -- Extract interior cut words `b₁, b₂` for `z₁, z₂`
  have extract : ∀ (idx : D6.Index d x.t) (win : D6.Window d x.t) (j : ℕ) (s : Fin d) (n : ℕ)
      (sdef : D8.Deform d) (z : SC.Proj.Pos (d - 1)),
      idx = .inl win → D6.physical x w idx = some (j, s) →
      z ∈ SC.Proj.nodes (D8.layout x K (D8.slot x w idx n) sdef) →
      ∃ b ∈ (D6.tree x w (j, s)).S,
        D6.comparisons x w idx (j, s) b = 0 ∧
        D8.zVD (D8.slot x w idx n) z = (D6.tree x w (j, s)).lab b := by
    intro idx win j s n sdef z hi hphys hz
    have hzT0 : z ∈ SC.Proj.nodes (T0D (D8.slot x w idx n)) := by
      cases sdef with
      | none => exact hz
      | some sv => exact (allPos_shortAt_sub K.bblk sv.1 (T0D (D8.slot x w idx n))).1 hz
    have hw1 : D6.weight x w idx (some (j, s)) ≠ 1 := by
      intro hw1
      have hT0 : SCLevels.truncCut (D6.cut x w idx (some (j, s))) n =
          ⟨∅, {[]}, fun _ => (D4.slotRoot x w j s).getD (D6.vertex x w j)⟩ := by
        simp [D6.cut, hw1, D6.pin, SCLevels.truncCut]
      have hS0 : (D8.slot x w idx n).c.S = ∅ := by
        have hDc : (D8.slot x w idx n).c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w idx (some (j, s))) n) := by
          simp [D8.slot, hphys]
        rw [hDc]; exact cutC_S_empty x hd (by rw [hT0])
      have hleaf : T0D (D8.slot x w idx n) = leaf := by
        unfold T0D CompT11.layT; simp [CompT11.treeOf, hS0]
      rw [hleaf] at hzT0; simp [SC.Proj.nodes] at hzT0
    have hDc : (D8.slot x w idx n).c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w idx (some (j, s))) n) := by
      simp [D8.slot, hphys]
    have hzT0' : z ∈ SC.Proj.nodes (CompT11.layT (D8.cutC x.P (SCLevels.truncCut (D6.cut x w idx (some (j, s))) n))) := by
      simpa [T0D, hDc] using hzT0
    obtain ⟨b, hb_trunc, hlab_eq⟩ := cutC_nodes_extract x.P hd _ hzT0'
    have hb_cut : b ∈ (D6.cut x w idx (some (j, s))).S := (mem_filter.mp hb_trunc).1
    obtain ⟨hbT, hcmp⟩ := cut_S_comparisons_zero x w hd hi hphys hw1 hb_cut
    refine ⟨b, hbT, hcmp, ?_⟩
    have hlab_eq' : CompT11.layLab (D8.slot x w idx n).c z =
        some ((SCLevels.truncCut (D6.cut x w idx (some (j, s))) n).lab b) := by
      simpa [hDc] using hlab_eq
    have hzv : D8.zVD (D8.slot x w idx n) z = (SCLevels.truncCut (D6.cut x w idx (some (j, s))) n).lab b := by
      simp [D8.zVD, hlab_eq']
    rw [hzv]
    have hlab_cut : (D6.cut x w idx (some (j, s))).lab b = (D6.tree x w (j, s)).lab b := by
      subst hi; simp [D6.cut, hw1, SCCutsPre.N.cut_bal_aux.balCut, SCLevels.truncCut,
        SCCutsPre.N.cut_ext_aux.stopAt]
    simpa [SCLevels.truncCut] using hlab_cut
  obtain ⟨b₁, hb₁T, hcmp₁, hlab₁⟩ := extract idx₁ win₁ j₁ s₁ n₁ sdef₁ z₁ hi₁ hphys₁ hz₁
  obtain ⟨b₂, hb₂T, hcmp₂, hlab₂⟩ := extract idx₂ win₂ j₂ s₂ n₂ sdef₂ z₂ hi₂ hphys₂ hz₂
  have hctr₁₂ : (j₂, s₂) ∈ D6.counterparts x w idx₁ (j₁, s₁) := by
    refine mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ?_, mem_univ _⟩, hs₂⟩⟩
    have := mem_Icc.mp hj₂; rw [hst₁, hlen₁]; omega
  have hctr₂₁ : (j₁, s₁) ∈ D6.counterparts x w idx₂ (j₂, s₂) := by
    refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ?_, mem_univ _⟩, hs₁⟩⟩
    have := mem_Icc.mp hj₁; rw [hst₂, hlen₂]; omega
  have hsep : D8.zVD D₁ z₁ ≠ D8.zVD D₂ z₂ ∧ ¬ x.P.GS.Adj (D8.zVD D₁ z₁) (D8.zVD D₂ z₂) := by
    rw [hlab₁, hlab₂]
    have hno : ¬ ((D6.tree x w (j₁, s₁)).lab b₁ = (D6.tree x w (j₂, s₂)).lab b₂ ∨
        x.P.GS.Adj ((D6.tree x w (j₁, s₁)).lab b₁) ((D6.tree x w (j₂, s₂)).lab b₂)) := by
      intro hbad
      rcases le_total b₂.length b₁.length with hle | hle
      · have hpos : 0 < D6.comparisons x w idx₁ (j₁, s₁) b₁ := by
          unfold D6.comparisons
          refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
          refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨(j₂, s₂), hctr₁₂, ?_⟩
          exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_insert_of_mem hb₂T, hle, hbad⟩⟩
        omega
      · have hpos : 0 < D6.comparisons x w idx₂ (j₂, s₂) b₂ := by
          unfold D6.comparisons
          refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
          refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨(j₁, s₁), hctr₂₁, ?_⟩
          exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_insert_of_mem hb₁T, hle,
            hbad.imp Eq.symm (fun h => h.symm)⟩⟩
        omega
    exact not_or.mp hno
  have hdisjQ : Disjoint (SC.Cover.incTags x.P.GS (D8.zVD D₁ z₁))
      (SC.Cover.incTags x.P.GS (D8.zVD D₂ z₂)) := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have h1 := (mem_filter.mp hq₁).2
    have h2 := (mem_filter.mp hq₂).2
    rcases h1.2 with h1' | h1' <;> rcases h2.2 with h2' | h2'
    · exact hsep.1 (h1'.symm.trans h2')
    · exact hsep.2 (by rw [← h1', ← h2']; exact h1.1)
    · exact hsep.2 (by rw [← h1', ← h2']; exact h1.1.symm)
    · exact hsep.1 (h1'.symm.trans h2')
  have hne_piv : D8.zVD D₂ z₂ ≠ D6.vertex x w j₁ := by
    rw [hlab₂]
    intro heq
    have hprot : D6.vertex x w j₁ ∈ D6.protect x w idx₂ := by
      unfold D6.protect
      refine mem_image.mpr ⟨j₁, mem_filter.mpr ⟨mem_Icc.mpr ?_, hjt₁⟩, rfl⟩
      have := mem_Icc.mp hj₁; rw [hst₂, hlen₂]; omega
    have hpos : 0 < D6.comparisons x w idx₂ (j₂, s₂) b₂ := by
      unfold D6.comparisons; dsimp only
      rw [heq, if_pos hprot]; omega
    omega
  exact ⟨hsep.1, hsep.2, hdisjQ, hne_piv⟩

/-- Same-word matrix cross-derivatives between the two slots of a `.CO` word vanish identically. -/
theorem sameWord_mat_zero (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) (hb : 2 ≤ (D6.Grid L p x).bblk)
    {s₀ e₀ j₁ j₂ : ℕ} {s₁ s₂ : Fin d} {u₁ : x.V}
    {idx₁ idx₂ : D6.Index d x.t} {win₁ win₂ : D6.Window d x.t}
    (hi₁ : idx₁ = .inl win₁) (hi₂ : idx₂ = .inl win₂)
    (hst₁ : idx₁.st = s₀) (hlen₁ : idx₁.len = e₀ + 1 - s₀)
    (hst₂ : idx₂.st = s₀) (hlen₂ : idx₂.len = e₀ + 1 - s₀)
    (hj₁ : j₁ ∈ Icc s₀ e₀) (hj₂ : j₂ ∈ Icc s₀ e₀) (hjt₁ : j₁ ≤ x.t)
    (hs₁ : s₁ ∈ D6.sides x w j₁) (hs₂ : s₂ ∈ D6.sides x w j₂)
    (hne : (j₁, s₁) ≠ (j₂, s₂))
    (hphys₁ : D6.physical x w idx₁ = some (j₁, s₁))
    (hphys₂ : D6.physical x w idx₂ = some (j₂, s₂))
    (hroot₁ : D4.slotRoot x w j₁ s₁ = some u₁)
    (hadj₁ : x.P.GS.Adj (D6.vertex x w j₁) u₁)
    {n₁ n₂ : ℕ} (hn₁ : D6.weight x w idx₁ (some (j₁, s₁)) ≠ 1 → 1 ≤ n₁)
    (sdef₁ sdef₂ : D8.Deform d)
    (he₁ : ∀ sp v, sdef₁ = some (sp, v) →
      v = 1 ∧ SCShort.StopRootsOK (D6.Grid L p x).Lblk (D6.Grid L p x).bblk (T0D (D8.slot x w idx₁ n₁)) sp)
    (σ : Finset x.V) {z₁ z₂ : SC.Proj.Pos (d - 1)}
    (hz₁ : z₁ ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w idx₁ n₁) sdef₁))
    (hz₂ : z₂ ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w idx₂ n₂) sdef₂))
    (q₁ : D8.Dart x) {e₀' : D8.Dart x}
    (he₀ : e₀' ∈ SC.Cover.incTags x.P.GS (D8.zVD (D8.slot x w idx₂ n₂) z₂))
    (u : D8.Dart x → ℝ) :
    SCCube.Bmat (fun _ : Unit => nodeField L p x (D8.slot x w idx₁ n₁) sdef₁ σ none z₁) () q₁ e₀' u = 0 := by
  let K := D6.Grid L p x
  let D₁ := D8.slot x w idx₁ n₁
  let D₂ := D8.slot x w idx₂ n₂
  have hw1 : D6.weight x w idx₁ (some (j₁, s₁)) ≠ 1 := by
    intro hw1
    have hT0 : SCLevels.truncCut (D6.cut x w idx₁ (some (j₁, s₁))) n₁ = ⟨∅, {[]}, fun _ => u₁⟩ := by
      simp [D6.cut, hw1, hroot₁, D6.pin, SCLevels.truncCut]
    have hDc : D₁.c = D8.cutC x.P (SCLevels.truncCut (D6.cut x w idx₁ (some (j₁, s₁))) n₁) := by
      simp [D₁, D8.slot, hphys₁]
    have hS0 : D₁.c.S = ∅ := by rw [hDc]; exact cutC_S_empty x hd (by rw [hT0])
    have hleaf : D8.layout x K D₁ sdef₁ = leaf := by
      have h0 : T0D D₁ = leaf := by unfold T0D CompT11.layT; simp [CompT11.treeOf, hS0]
      cases sdef₁ <;> simp [D8.layout, h0, SC.Proj.shortAt]
    rw [hleaf] at hz₁; simp [SC.Proj.nodes] at hz₁
  obtain ⟨hDu₁, hcut₁, _, _, hreal₁⟩ := slot_geom x w hd idx₁ hphys₁ hroot₁ hadj₁ hw1 (hn₁ hw1)
  have hsep := O_nodes_disjointNonAdj x w hd K hi₁ hi₂ hst₁ hlen₁ hst₂ hlen₂ hj₁ hj₂ hjt₁ hs₁ hs₂ hne
    hphys₁ hphys₂ sdef₁ sdef₂ hz₁ hz₂
  rw [Bmat_nodeField_eq L p x hd hK hb hcut₁ sdef₁ he₁ σ none hz₁ q₁ e₀' u]
  have hnotQ : e₀' ∉ SC.Cover.incTags x.P.GS (D8.zVD D₁ z₁) :=
    Finset.disjoint_right.mp hsep.2.2.1 he₀
  have hnotpin : ¬ ∃ γ ∈ D8.terminals x K D₁ sdef₁, D8.occEdgeD D₁ γ = e₀' := by
    rintro ⟨γ, hγ, heq⟩
    have hγL : γ ∈ SC.Proj.leaves (D8.layout x K D₁ sdef₁) := (mem_filter.mp hγ).1
    have hγ_ne : γ ≠ [] := by
      intro hnil; subst hnil
      cases hlay : D8.layout x K D₁ sdef₁ with
      | leaf => rw [hlay] at hz₁; simp [SC.Proj.nodes] at hz₁
      | node c => rw [hlay] at hγL; simp [SC.Proj.leaves] at hγL
    have hpar_mem : γ.dropLast ∈ SC.Proj.nodes (D8.layout x K D₁ sdef₁) := by
      have aux : ∀ {n : ℕ} (t : PTree n) (γ : SC.Proj.Pos n),
          γ ∈ SC.Proj.leaves t → γ ≠ [] → γ.dropLast ∈ SC.Proj.nodes t := by
        intro n t
        induction t with
        | leaf => intro γ hγ hne'; simp [SC.Proj.leaves] at hγ; exact absurd hγ hne'
        | node ch ih =>
          intro γ hγ hne'
          cases γ with
          | nil => exact absurd rfl hne'
          | cons k δ =>
            have hδ := CompT11.N.mem_leaves_node_t11.mp hγ
            obtain ⟨k', δ', heq', hδ'⟩ := hδ
            cases heq'
            cases δ with
            | nil => simp [SC.Proj.nodes]
            | cons k₂ δ₂ =>
              change k :: (k₂ :: δ₂).dropLast ∈ SC.Proj.nodes (node ch)
              rw [CompT11.mem_nodes_cons_t11]
              exact ih k (k₂ :: δ₂) hδ' (by simp)
      exact aux (D8.layout x K D₁ sdef₁) γ hγL hγ_ne
    have hsep_par := O_nodes_disjointNonAdj x w hd K hi₁ hi₂ hst₁ hlen₁ hst₂ hlen₂ hj₁ hj₂ hjt₁ hs₁ hs₂ hne
      hphys₁ hphys₂ sdef₁ sdef₂ hpar_mem hz₂
    have he₀_adj := (mem_filter.mp he₀).2
    have hocc_eq : e₀' = (D8.zVD D₁ γ, D8.zVD D₁ γ.dropLast) := by
      rw [← heq]; simp [D8.occEdgeD, hγ_ne]
    rw [hocc_eq] at he₀_adj
    rcases he₀_adj.2 with h1 | h2
    · -- `D8.zVD D₁ γ = D8.zVD D₂ z₂`, so `D8.zVD D₁ γ.dropLast` is adjacent to `D8.zVD D₂ z₂`
      exact hsep_par.2.1 (h1 ▸ he₀_adj.1.symm)
    · -- `D8.zVD D₁ γ.dropLast = D8.zVD D₂ z₂`
      exact hsep_par.1 h2
  dsimp only [K, D₁] at hnotQ hnotpin
  simp [hnotQ, hnotpin, SCCube.statusAvg]

end N2PairOK

/-! ## 4. Constant physical deliveries across groupings and decorations -/

section Deliveries
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

def wordEmissions (v : WWord d) : Finset ℕ :=
  match v.st with
  | .CP a => {D5.emEnc x w (a.piv, [0])}
  | .CO a b => {D5.emEnc x w (a.piv, [0]), D5.emEnc x w (b.piv, [1])}
  | _ => ∅

def workDeliveries (r : Replay d x.t) : D8.Labels x :=
  ((SC.Phi.words r.work).toFinset.biUnion (wordEmissions x w)).image (decodeLabel x)

private theorem frame_emits_eq {r : Replay d x.t} {B : D4.Block d}
    (hB : ∀ u, B.terminal = .wd u → u.StPos ∧ u.e < x.t)
    {F : D4.Frame d x.t} (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r B)) :
    ((D4.rows F.recd).filterMap D5.emission).toFinset.image (D5.emEnc x w) =
      match B.terminal with
      | .ob .. => ∅
      | .wd u => wordEmissions x w u := by
  obtain ⟨s, _, hf⟩ := List.mem_flatMap.mp hF
  obtain ⟨front, hfront, hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨back, hback, rfl⟩ := List.mem_map.mp hf
  change ((D4.rows (D4.project _ (front ++ back))).filterMap D5.emission).toFinset.image _ = _
  rw [row_project, List.filterMap_append, List.toFinset_append, Finset.image_union]
  have hfront_empty : (front.filterMap D5.emission).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ha)
    obtain ⟨ij, _, hqij⟩ := P5.in_product hfront hq
    unfold D4.stopped at hqij; dsimp only at hqij
    split at hqij
    · obtain ⟨row, _, rfl⟩ := List.mem_map.mp hqij
      simp [D5.emission, D4.annotate] at hqe
    · simp at hqij
  rw [hfront_empty, Finset.image_empty, empty_union]
  unfold D4.terminalRows at hback
  rw [P5.terminal_local] at hback
  cases ht : B.terminal with
  | ob lo hi att =>
    rw [ht] at hback; simp at hback; subst hback; simp
  | wd u =>
    rw [ht] at hback; dsimp only at hback
    obtain ⟨hstpos, hue⟩ := hB u ht
    cases hst : u.st with
    | CD i =>
      rw [hst] at hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      obtain ⟨_, hnm, _⟩ := slot_info L x w _ _ _ _ _ hq
      simp [D5.emission, hnm, wordEmissions, hst]
    | CP a =>
      rw [hst] at hback
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hback
      have hpos := (side_info L x w _ _ _ _ _ hq).2.1
      have hnm : q.2.nm = some ⟨u.hist, u.s, .p, false⟩ := by
        unfold D4.sideMenu at hq; split at hq
        · obtain ⟨l, _, hql⟩ := List.mem_flatMap.mp hq
          exact (slot_info L x w _ _ _ _ _ hql).2.1
        · simp at hq
      simp [D5.emission, hnm, hpos, wordEmissions, hst]
    | CO a b =>
      rw [hst] at hback
      obtain ⟨q₁, hq₁, hm⟩ := List.mem_flatMap.mp hback
      obtain ⟨q₂, hq₂, he⟩ := List.mem_filterMap.mp hm
      split at he
      · cases he
        have hpos₁ := (side_info L x w _ _ _ _ _ hq₁).2.1
        have hpos₂ := (side_info L x w _ _ _ _ _ hq₂).2.1
        have hnm₁ : q₁.2.nm = some ⟨u.hist, u.s, .oA, false⟩ := by
          unfold D4.sideMenu at hq₁; split at hq₁
          · obtain ⟨l, _, hql⟩ := List.mem_flatMap.mp hq₁
            exact (slot_info L x w _ _ _ _ _ hql).2.1
          · simp at hq₁
        have hnm₂ : q₂.2.nm = some ⟨u.hist, u.s, .oB, false⟩ := by
          unfold D4.sideMenu at hq₂; split at hq₂
          · obtain ⟨l, _, hql⟩ := List.mem_flatMap.mp hq₂
            exact (slot_info L x w _ _ _ _ _ hql).2.1
          · simp at hq₂
        simp [D5.emission, hnm₁, hnm₂, hpos₁, hpos₂, wordEmissions, hst]
      · simp at he
    | U1 _ | U2 _ _ | U3 _ _ => rw [hst] at hback; simp at hback

theorem product_get {α β : Type} {xs : List α} {f : α → List β} {ys : List β}
    (h : ys ∈ D4.product (xs.map f)) :
    ∃ hlen : ys.length = xs.length,
      ∀ i : Fin ys.length, ys.get i ∈ f (xs.get ⟨i.val, hlen ▸ i.isLt⟩) := by
  induction xs generalizing ys with
  | nil =>
    simp [D4.product] at h; subst h
    exact ⟨rfl, fun i => Fin.elim0 i⟩
  | cons a xs ih =>
    rw [List.map_cons, D4.product] at h
    obtain ⟨b, hb, h1⟩ := List.mem_flatMap.mp h
    obtain ⟨ys', hys', rfl⟩ := List.mem_map.mp h1
    obtain ⟨hlen, hget⟩ := ih hys'
    refine ⟨by simp [hlen], fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb
    · simpa using hget j

/-- `P7.deliveries x w c` is completely independent of the grouping `bs` and decoration `c`,
depending only on `(x, w, r.work)`. -/
theorem deliveries_eq_const (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hw : x.P.live w) {r : Replay d x.t} (hf : r ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {c : List (Part d x.t)} (hc : c ∈ D4.decorate L p x w (bs.map (D4.restrictTo L.block.g p.R r))) :
    P7.deliveries x w c = workDeliveries x w r := by
  classical
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hinv := (P3.layer_valid p x L w hr hg hf).1
  have hacc := P4.accounts hd p x L w hr hg hf
  have hbd := P7.Stretch.bounds_layer hr hg hf
  have htr := Shuffle.grouped_transfer (by omega : 1 ≤ L.block.g) hinv hacc hbd (List.Subset.refl _) hbs
  have hcl := (P4.grouped_slices (by omega : 1 ≤ L.block.g) hinv hbd hacc
    (ws := []) (xs := r.work) (by simp) (by simp) (P3.Barrier.all_gaps hinv.gap hinv.lohi) hbs).2
  obtain ⟨fs, hfs, hwire0⟩ := List.mem_flatMap.mp hc
  obtain ⟨wired, hwire, he⟩ := List.mem_filterMap.mp hwire0
  dsimp only at he
  split at he
  · cases he
    obtain ⟨hlen1, hget1⟩ := product_get (by simpa [List.map_map, Function.comp_def] using hfs :
      fs ∈ D4.product (bs.map fun B => D4.frames L p x w (D4.restrictTo L.block.g p.R r B)))
    obtain ⟨hlen2, hget2⟩ := product_get hwire
    -- Helper: `emitsAt` of wired frame equals `emitsAt` of original frame `F`
    have hem_wire : ∀ (F G : D4.Frame d x.t),
        G ∈ D4.wire x w (fs.flatMap fun F => D4.declarations L x w F.hist F.recd)
          (fs.flatMap fun F => D4.rows F.recd) F →
        P7.emitsAt x w (D4.emit L x w (D4.matrix wired) G) =
          ((D4.rows F.recd).filterMap D5.emission).toFinset.image (D5.emEnc x w) := by
      intro F G hG
      obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hG
      change (((D4.rows (D4.project F.recd.base qs)).filterMap D5.emission).map (D5.emEnc x w)).toFinset = _
      rw [row_project]
      have hmap : qs.filterMap D5.emission = (D4.rows F.recd).filterMap D5.emission := by
        clear hfs hwire hlen1 hget1 hlen2 hget2 hG
        generalize D4.rows F.recd = rs0 at hqs
        induction rs0 generalizing qs with
        | nil => simp [D4.product] at hqs; subst hqs; rfl
        | cons q0 rs0 ih =>
          rw [List.map_cons, D4.product] at hqs
          obtain ⟨q1, hq1, hrest⟩ := List.mem_flatMap.mp hqs
          obtain ⟨qs', hqs', rfl⟩ := List.mem_map.mp hrest
          have hkeep := arrows_keep x w _ _ q0 q1 hq1
          have heq : D5.emission q1 = D5.emission q0 := by
            simp [D5.emission, hkeep.1, hkeep.2.1]
          simp only [List.filterMap_cons, heq, ih qs' hqs']
      rw [hmap]
      ext z; simp
    unfold P7.deliveries workDeliveries
    congr 1
    ext k
    simp only [P7.sent, mem_biUnion, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨i, hk⟩
      let i' : Fin wired.length := ⟨i.val, by simpa using i.isLt⟩
      let i₁ : Fin fs.length := ⟨i.val, hlen2 ▸ i'.isLt⟩
      let i₀ : Fin bs.length := ⟨i.val, hlen1 ▸ i₁.isLt⟩
      have hcget : (wired.map (D4.emit L x w (D4.matrix wired))).get i =
          D4.emit L x w (D4.matrix wired) (wired.get i') := by simp [i']
      rw [hcget, hem_wire (fs.get i₁) (wired.get i') (hget2 i')] at hk
      have hB := List.get_mem bs i₀
      rw [frame_emits_eq L p x w (fun u hu => by
        have huw : Item.wd u ∈ r.work := group_terminal L.block.g r r.work [] bs hbs (bs.get i₀) hB u hu
        exact ⟨(hinv.pos u (mem_words huw)).2,
          by have := (word_clean L p x w hr hg hw hf huw).2.2.1; omega⟩) (hget1 i₁)] at hk
      cases hterm : (bs.get i₀).terminal with
      | ob lo hi att => rw [hterm] at hk; simp at hk
      | wd u =>
        rw [hterm] at hk
        have huw : Item.wd u ∈ r.work := group_terminal L.block.g r r.work [] bs hbs (bs.get i₀) hB u hterm
        exact ⟨u, mem_words huw, hk⟩
    · rintro ⟨u, huw, hk⟩
      -- Since `wordEmissions x w u` is nonempty, `u.st` is `.CP` or `.CO` (not `.CD`), so `u` is a terminal of some `B ∈ bs`!
      have hu_mem : u ∈ SC.Phi.words (bs.flatMap D4.Block.work) := by rw [htr.free]; exact huw
      have hu_it : Item.wd u ∈ bs.flatMap D4.Block.work := Shuffle.word_mem hu_mem
      obtain ⟨B, hB, huB⟩ := List.mem_flatMap.mp hu_it
      have hnot_str : u ∉ B.stretch := by
        intro hstr
        obtain ⟨j, hj⟩ := (hcl B hB).1 u hstr
        simp [wordEmissions, hj] at hk
      have hterm : B.terminal = .wd u := by
        rcases List.mem_append.mp huB with h1 | h2
        · obtain ⟨v, hv, heq⟩ := List.mem_map.mp h1
          cases heq; exact absurd hv hnot_str
        · exact (List.mem_singleton.mp h2).symm
      obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hB
      let i₁ : Fin fs.length := ⟨i₀.val, hlen1.symm ▸ i₀.isLt⟩
      let i' : Fin wired.length := ⟨i₀.val, hlen2.symm ▸ i₁.isLt⟩
      let i : Fin (wired.map (D4.emit L x w (D4.matrix wired))).length :=
        ⟨i₀.val, by simp [hlen2, hlen1, i₀.isLt]⟩
      refine ⟨i, ?_⟩
      have hcget : (wired.map (D4.emit L x w (D4.matrix wired))).get i =
          D4.emit L x w (D4.matrix wired) (wired.get i') := by simp [i, i']
      rw [hcget, hem_wire (fs.get i₁) (wired.get i') (hget2 i')]
      rw [frame_emits_eq L p x w (fun v hv => by
        have hvw : Item.wd v ∈ r.work := group_terminal L.block.g r r.work [] bs hbs (bs.get i₀) (List.get_mem bs i₀) v hv
        exact ⟨(hinv.pos v (mem_words hvw)).2,
          by have := (word_clean L p x w hr hg hw hf hvw).2.2.1; omega⟩) (hget1 i₁)]
      rw [hterm]; exact hk
  · simp at he

end Deliveries

/-! ## 5. Structural validity of decorated configurations (`decorate_valid_iff`) -/

section StructuralValidity
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Mirror of `P7.Stretch.new_left` for the right endpoint of an obstacle. -/
private theorem new_right (hd : 2 ≤ d) {g t : ℕ} (hg : 2 ≤ g) {a : Replay d t} {r : Move d}
    {y : Item d} (hi : SC.Phi.Inv g a.work) (hn : SC.Phi.Inv g r.work)
    (hr : r ∈ moves g a.work) (hy : y ∈ r.work) (ho : isOb y = true) (ht : y.hi ≤ t) :
    (∃ z ∈ a.work, isOb z = true ∧ y.hi = z.hi) ∨ P4.Has (r.walls g t a.walls) y.hi := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have hv : P3.Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl, by simp, by simp [l]⟩
  have hw := (focus_spec (P3.Coordinates.move_focus (l := l) hr).1).1
  change a.work = _ at hw
  by_cases he : y = r.result
  · subst y
    by_cases hR : (jRE r.events && isOb r.right) = true
    · obtain ⟨hj, hb⟩ := (Bool.and_eq_true ..).mp hR
      exact Or.inl ⟨_, by rw [hw]; simp, hb, (P3.Coordinates.result_move hd hg hi hv hr).1.2.2.2 hj⟩
    right
    have hord : r.hull.1 ≤ r.hull.2 := by
      cases hh : r.result with
      | wd => simp [hh, isOb] at ho
      | ob => exact (P3.Coordinates.hull_ok (l := l) hi hr hn hh).1
    have hr' : r.hull.2 = r.result.hi := by simp only [Move.hull, if_neg hR]
    rw [Move.walls, if_pos ho]
    apply P4.cover_spans _ _ ht
    exact mem_biUnion.mpr ⟨r.hull, List.mem_toFinset.mpr List.mem_cons_self,
      mem_Icc.mpr ⟨hord.trans hr'.le, hr'.symm.le⟩⟩
  · left
    refine ⟨y, ?_, ho, rfl⟩
    rw [hw]
    cases hl : jLE r.events <;> cases hr' : jRE r.events <;>
      simp [Move.work, wrap, hl, hr', he] at hy <;> simp only [List.mem_append, List.mem_cons] <;>
      tauto

private theorem right_paid (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {b : Replay d x.t} (ha : b ∈ P3.layer L p x w n) :
    ∀ y ∈ b.work, isOb y = true → y.hi ≤ x.t →
      y.hi ∈ permanents x.P w ∨ P4.Has b.walls y.hi := by
  induction n generalizing b with
  | zero =>
    have hac := P4.accounts hd p x L w hr hg ha
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    intro y hy ho ht
    let S := insert 0 (insert x.t (permanents x.P w))
    have hp : ∀ i ∈ S, i ≤ x.t := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact Nat.zero_le _
      rcases mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact P3.perm_bound x w _ hi
    have hU : ∀ i ∈ D2.support p.R s ∪ S, i ≤ x.t := fun i h =>
      (mem_union.mp h).elim (P3.support_bound hs i) (hp i)
    change y ∈ (D2.spans L.block.g x.t (D2.support p.R s ∪ S)).map (D2.item p.R s S) at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    have h := P3.mem_spans.mp hu
    have hy' : (D2.item p.R s S u).hi = u.2 := by unfold D2.item; split <;> rfl
    rw [hy']
    rcases mem_union.mp (h.ends hU).2 with hs' | hp'
    · right
      apply P4.Account.paid hac _ hs'
      refine ⟨D2.item p.R s S u, List.mem_map.mpr ⟨u, hu, rfl⟩, P4.at_ob.mpr ⟨ho, ?_⟩⟩
      change u.2 ∈ Icc (D2.item p.R s S u).lo (D2.item p.R s S u).hi
      unfold D2.item
      split <;> exact mem_Icc.mpr ⟨h.ord, le_rfl⟩
    · left
      have he := SCB25.mem_permBare_ends x.P w
      exact (mem_insert.mp hp').elim (fun e => e.symm ▸ he.1)
        (fun h => (mem_insert.mp h).elim (fun e => e.symm ▸ he.2) id)
  | succ n ih =>
    have hn := (P3.layer_valid p x L w hr hg ha).1
    rw [P3.layer_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      intro y hy ho ht
      rcases new_right hd hg (P3.layer_valid p x L w hr hg hb).1 hn hm hy ho ht with
        ⟨z, hz, ho', he⟩ | hpaid
      · rw [he]
        rcases ih hb z hz ho' (he ▸ ht) with h | h
        · exact Or.inl h
        right
        change P4.Has (r.walls L.block.g x.t b.walls) z.hi
        unfold Move.walls
        split
        · obtain ⟨u, hu, hu'⟩ := h
          exact P4.cover_spans _ (mem_biUnion.mpr
            ⟨u, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hu), hu'⟩) (he ▸ ht)
        · exact h
      · exact Or.inr hpaid
    · rw [List.mem_singleton.mp h]
      exact ih hb

/-- An obstacle result of a move always joins an existing obstacle on the left or right. -/
private theorem ob_result_joins {g : ℕ} {a : Replay d x.t} {r : Move d}
    (hm : r ∈ moves g a.work) (ho : isOb r.result = true) :
    (jLE r.events && isOb r.left) = true ∨ (jRE r.events && isOb r.right) = true := by
  have hy := (P3.Coordinates.move_focus (l := ⟨a.work, fun _ _ => 0, []⟩) hm).2.2
  unfold nw at hy
  cases hbr : brOf r.word r.events with
  | none => simp [hbr] at hy
  | some B =>
    rw [hbr, Option.bind_some] at hy
    obtain ⟨hevs, hclean⟩ := brOf_spec hbr
    rw [hevs]
    cases B with
    | fin es wi st mk =>
      simp only [nwBr, Option.some.injEq] at hy
      rw [← hy] at ho; simp [isOb] at ho
    | tp es =>
      simp only [nwBr] at hy
      split at hy
      · right
        have hjR : jRE (brEvs (.tp es)) = true := by simp [brEvs, jRE, isJR]
        have hobR : isOb r.right = true := by
          cases hR : r.right with
          | ob => rfl
          | wd v =>
            rw [hR] at hy; unfold tpNew at hy; dsimp only at hy
            cases hvst : v.st <;> simp [hvst] at hy
            all_goals (rw [← hy] at ho; simp [isOb] at ho)
        simp [hjR, hobR]
      · simp at hy
    | tm es p0 =>
      simp only [nwBr] at hy
      split at hy
      · left
        have hjL : jLE (brEvs (.tm es p0)) = true := by simp [brEvs, jLE, isJL]
        have hobL : isOb r.left = true := by
          cases hL : r.left with
          | ob => rfl
          | wd v =>
            rw [hL] at hy; simp only [tmNew] at hy
            split at hy
            · have hy' := Option.some.inj hy; rw [← hy'] at ho; simp [isOb] at ho
            · simp at hy
        simp [hjL, hobL]
      · simp at hy
    | pair es wi sides rl rr E =>
      simp only [brEvs, brPre] at hclean ⊢
      rw [jLE_clean hclean, jRE_clean hclean]
      simp only [nwBr] at hy
      have hcl : ∀ (jL jR : Bool) (z : Rec d) (mk : Bool) (xs : List (Side d)),
          clNew r.left z mk xs jL jR r.right = some r.result →
          (jL && isOb r.left) = true ∨ (jR && isOb r.right) = true := by
        intro jL jR z mk xs h
        unfold clNew at h
        split at h
        · simp at h
        · split at h
          · rename_i hjo
            rcases Bool.or_eq_true _ _ |>.mp hjo with h1 | h2
            · left; cases jL <;> cases hL : r.left <;> simp [jo, isOb, hL] at h1 ⊢
            · right; cases jR <;> cases hR : r.right <;> simp [jo, isOb, hR] at h2 ⊢
          · obtain ⟨st, _, heq⟩ := Option.map_eq_some_iff.mp h
            rw [← heq] at ho; simp [isOb] at ho
      rcases rl with _ | ⟨p0, i0⟩ <;> rcases rr with _ | ⟨q0, j0⟩ <;>
        rcases E with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, E'⟩⟩⟩ <;> simp [nwPair] at hy
      · rcases hcl _ _ _ _ _ (by simpa [pairNew] using hy) with h | h <;>
          simp [applyRun_j, isExh] at h
      · obtain ⟨o, ho1, hpair⟩ := Option.bind_eq_some_iff.mp hy
        obtain ⟨h1, _⟩ := decRun_R ho1
        rcases hcl _ _ _ _ _ (by simpa [pairNew] using hpair) with hL | hR
        · simp [applyRun_j, isExh] at hL
        · right; simpa [jRE, h1, applyRun_j] using hR
      · obtain ⟨o, ho1, hpair⟩ := Option.bind_eq_some_iff.mp hy
        obtain ⟨h1, _⟩ := decRun_L ho1
        rcases hcl _ _ _ _ _ (by simpa [pairNew] using hpair) with hL | hR
        · left; simpa [jLE, h1, applyRun_j] using hL
        · simp [applyRun_j, isExh] at hR
      · obtain ⟨o1, ho1, h2⟩ := Option.bind_eq_some_iff.mp hy
        obtain ⟨o2, ho2, hpair⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨h1, h1'⟩ := decRun_L ho1
        obtain ⟨k1, k1'⟩ := decRun_R ho2
        rcases hcl _ _ _ _ _ (by simpa [pairNew] using hpair) with hL | hR
        · left; simpa [jLE, h1, k1', applyRun_j] using hL
        · right; simpa [jRE, k1, h1', applyRun_j] using hR

/-- Every paid wall span in `b.walls` contains at least one permanent site. -/
theorem walls_have_perm (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {b : Replay d x.t} (ha : b ∈ P3.layer L p x w n) :
    ∀ z ∈ b.walls, ∃ o ∈ permanents x.P w, z.1 ≤ o ∧ o ≤ z.2 := by
  have hends := SCB25.mem_permBare_ends x.P w
  -- Helper: if every generator in `U` lies in some span contained in `U` carrying a permanent site,
  -- then every merged span of `D2.spans g x.t U` carries a permanent site.
  have hspans_perm : ∀ {U : Finset ℕ}, (∀ i ∈ U, i ≤ x.t) →
      (∀ i ∈ U, ∃ a b : ℕ, i ∈ Icc a b ∧ Icc a b ⊆ U ∧ ∃ o ∈ permanents x.P w, a ≤ o ∧ o ≤ b) →
      ∀ z ∈ D2.spans L.block.g x.t U, ∃ o ∈ permanents x.P w, z.1 ≤ o ∧ o ≤ z.2 := by
    intro U hUt hgen z hz
    have hI := P3.mem_spans.mp hz
    have hz1U : z.1 ∈ U := (hI.ends hUt).1
    obtain ⟨a, b', hiab, habU, o, hoP, hao, hob⟩ := hgen z.1 hz1U
    have hsub : Icc a b' ⊆ D2.closeSet L.block.g x.t U := fun k hk =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hUt k (habU hk))), k, habU hk, k, habU hk,
        le_rfl, le_rfl, by omega⟩
    have hcont := hI.contains (mem_Icc.mpr ⟨le_rfl, hI.ord⟩) hiab hsub
    exact ⟨o, hoP, hcont.1.trans hao, hob.trans hcont.2⟩
  induction n generalizing b with
  | zero =>
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    let S := insert 0 (insert x.t (permanents x.P w))
    have hSeq : S = permanents x.P w := by
      ext k; simp only [S, mem_insert]; exact ⟨fun h => h.elim (· ▸ hends.1) (fun h => h.elim (· ▸ hends.2) id), fun h => Or.inr (Or.inr h)⟩
    have hUt : ∀ i ∈ (D2.fixedSpans L.block.g x.t S (D2.support p.R s)).toFinset.biUnion
        (fun a => if Disjoint (D2.support p.R s) (Icc a.1 a.2) then ∅
          else match witOf L.block.g S a with | some o => Icc (min a.1 o) (max a.2 o) | none => ∅), i ≤ x.t := by
      intro i hi
      obtain ⟨a, ha, hia⟩ := mem_biUnion.mp hi
      have hIa := P3.mem_spans.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
      split at hia
      · simp at hia
      · cases hwit : witOf L.block.g S a with
        | none => rw [hwit] at hia; simp at hia
        | some o =>
          rw [hwit] at hia
          have hoS : o ∈ S := by
            unfold witOf at hwit; split at hwit
            · cases hwit; exact (mem_filter.mp (min'_mem _ _)).1
            · simp at hwit
          have hot : o ≤ x.t := P3.perm_bound x w o (hSeq ▸ hoS)
          have := mem_Icc.mp hia; have := hIa.le; omega
    refine hspans_perm hUt fun i hi => ?_
    obtain ⟨a, ha, hia⟩ := mem_biUnion.mp hi
    split at hia
    · simp at hia
    · rename_i hnd
      cases hwit : witOf L.block.g S a with
      | none => rw [hwit] at hia; simp at hia
      | some o =>
        rw [hwit] at hia
        have hoS : o ∈ S := by
          unfold witOf at hwit; split at hwit
          · cases hwit; exact (mem_filter.mp (min'_mem _ _)).1
          · simp at hwit
        refine ⟨min a.1 o, max a.2 o, hia, fun k hk =>
          mem_biUnion.mpr ⟨a, ha, by rw [if_neg hnd, hwit]; exact hk⟩,
          o, hSeq ▸ hoS, min_le_right _ _, le_max_right _ _⟩
  | succ n ih =>
    have hn := (P3.layer_valid p x L w hr hg ha).1
    have hbd_new := P7.Stretch.bounds_layer hr hg ha
    rw [P3.layer_succ] at ha
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r, j⟩, hj, rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hinv := (P3.layer_valid p x L w hr hg hb).1
      have hbd := P7.Stretch.bounds_layer hr hg hb
      change ∀ z ∈ r.walls L.block.g x.t b.walls, _
      unfold Move.walls
      split
      · rename_i ho
        -- Show every span in `r.hull :: b.walls` carries a perm site OR overlaps an old wall carrying a perm site
        have hord : r.hull.1 ≤ r.hull.2 := by
          cases hres : r.result with
          | wd => simp [hres, isOb] at ho
          | ob => exact (P3.Coordinates.hull_ok (l := ⟨b.work, fun _ _ => 0, []⟩) hinv hm hn hres).1
        have hhull_le : r.hull.2 ≤ x.t := by
          have hres_mem : r.result ∈ r.work := by simp [Move.work, wrap]
          have hres_hi := hbd_new r.result hres_mem
          have hsw := Shuffle.swept_span (a := b) hd hg hinv hm
          exact hsw.sub.2.trans hres_hi
        have hhw : ∀ z ∈ b.walls, z.2 ≤ x.t := fun z hz => by
          have hacc := P4.accounts hd p x L w hr hg hb
          have hordz : z.1 ≤ z.2 := by
            -- every span in `b.walls` is from `D2.spans` or nonempty
            obtain ⟨o, _, h1, h2⟩ := ih hb z hz; exact h1.trans h2
          obtain ⟨y, hy, hyz⟩ := P4.Account.inside hacc z.2 ⟨z, hz, mem_Icc.mpr ⟨hordz, le_rfl⟩⟩
          exact (mem_Icc.mp (P4.at_ob.mp hyz).2).2.trans (hbd y hy)
        have hUt : ∀ i ∈ (r.hull :: b.walls).toFinset.biUnion (fun z => Icc z.1 z.2), i ≤ x.t := by
          intro i hi
          obtain ⟨z, hz, hiz⟩ := mem_biUnion.mp hi
          rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hzw
          · exact (mem_Icc.mp hiz).2.trans hhull_le
          · exact (mem_Icc.mp hiz).2.trans (hhw z hzw)
        -- `r.hull` contains either a permanent site or a point of some `z₀ ∈ b.walls`
        have hhull_ok : (∃ o ∈ permanents x.P w, r.hull.1 ≤ o ∧ o ≤ r.hull.2) ∨
            (∃ z₀ ∈ b.walls, ∃ k, k ∈ Icc r.hull.1 r.hull.2 ∧ k ∈ Icc z₀.1 z₀.2) := by
          have hfocus := (focus_spec (P3.Coordinates.move_focus (l := ⟨b.work, fun _ _ => 0, []⟩) hm).1).1
          change b.work = _ at hfocus
          rcases ob_result_joins x hm ho with hL | hR
          · have hL' := (Bool.and_eq_true ..).mp hL
            have hlmem : r.left ∈ b.work := by rw [hfocus]; simp
            have hh1 : r.hull.1 = r.left.hi := by simp [Move.hull, hL]
            rcases right_paid L p x w hd hr hg hb r.left hlmem hL'.2 (hbd _ hlmem) with hp | ⟨z₀, hz₀, hkz⟩
            · exact Or.inl ⟨r.left.hi, hp, hh1.le, hh1 ▸ hord⟩
            · exact Or.inr ⟨z₀, hz₀, r.left.hi, mem_Icc.mpr ⟨hh1.le, hh1 ▸ hord⟩, hkz⟩
          · have hR' := (Bool.and_eq_true ..).mp hR
            have hrmem : r.right ∈ b.work := by rw [hfocus]; simp
            have hh2 : r.hull.2 = r.right.lo := by simp [Move.hull, hR]
            rcases Stretch.left_paid hd hr hg hb r.right hrmem hR'.2
                ((hinv.lohi _ hrmem).trans (hbd _ hrmem)) with hp | ⟨z₀, hz₀, hkz⟩
            · exact Or.inl ⟨r.right.lo, hp, hh2 ▸ hord, hh2.ge⟩
            · exact Or.inr ⟨z₀, hz₀, r.right.lo, mem_Icc.mpr ⟨hh2 ▸ hord, hh2.ge⟩, hkz⟩
        refine hspans_perm hUt fun i hi => ?_
        obtain ⟨z, hz, hiz⟩ := mem_biUnion.mp hi
        rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl | hzw
        · rcases hhull_ok with ⟨o, hoP, h1, h2⟩ | ⟨z₀, hz₀, k, hkh, hkz⟩
          · exact ⟨r.hull.1, r.hull.2, hiz,
              fun m hm => mem_biUnion.mpr ⟨r.hull, List.mem_toFinset.mpr List.mem_cons_self, hm⟩,
              o, hoP, h1, h2⟩
          · obtain ⟨o, hoP, ho1, ho2⟩ := ih hb z₀ hz₀
            refine ⟨min r.hull.1 z₀.1, max r.hull.2 z₀.2, ?_, ?_, o, hoP,
              min_le_of_right_le ho1, le_max_of_le_right ho2⟩
            · have := mem_Icc.mp hiz; exact mem_Icc.mpr ⟨min_le_of_left_le this.1, le_max_of_le_left this.2⟩
            · intro m hm
              have hm' := mem_Icc.mp hm; have hkh' := mem_Icc.mp hkh; have hkz' := mem_Icc.mp hkz
              by_cases hmk : m ≤ k
              · by_cases h1 : r.hull.1 ≤ m
                · exact mem_biUnion.mpr ⟨r.hull, List.mem_toFinset.mpr List.mem_cons_self,
                    mem_Icc.mpr ⟨h1, hmk.trans hkh'.2⟩⟩
                · exact mem_biUnion.mpr ⟨z₀, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz₀),
                    mem_Icc.mpr ⟨by omega, hmk.trans hkz'.2⟩⟩
              · by_cases h2 : m ≤ r.hull.2
                · exact mem_biUnion.mpr ⟨r.hull, List.mem_toFinset.mpr List.mem_cons_self,
                    mem_Icc.mpr ⟨by omega, h2⟩⟩
                · exact mem_biUnion.mpr ⟨z₀, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz₀),
                    mem_Icc.mpr ⟨by omega, by omega⟩⟩
        · obtain ⟨o, hoP, h1, h2⟩ := ih hb z hzw
          exact ⟨z.1, z.2, hiz,
            fun m hm => mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr (List.mem_cons_of_mem _ hzw), hm⟩,
            o, hoP, h1, h2⟩
      · exact ih hb
    · rw [List.mem_singleton.mp h]
      exact ih hb

/-- Exact provenance of every block `B ∈ bs` inside `r.work`: every stretch word and terminal
arises from a contiguous infix of `r.work`, with no intervening obstacle. -/
theorem group_block_origin {g : ℕ} {r : Replay d x.t}
    (hinv : SC.Phi.Inv g r.work) (hbd : ∀ y ∈ r.work, y.hi ≤ x.t)
    {pre xs : List (Item d)} {ws : List (WWord d)}
    (hwork : r.work = pre ++ ws.map Item.wd ++ xs)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group g r xs ws) :
    ∀ B ∈ bs,
      (∀ v ∈ B.stretch, Item.wd v ∈ r.work) ∧
      (∀ f e att, B.terminal = .ob f e att →
        ∃ lo hi att0 stop, Item.ob lo hi att0 ∈ r.work ∧
          (f, e) ∈ D4.wallSpans g r lo hi stop ∧
          (B.stretch ≠ [] → f = lo) ∧
          (∀ z ∈ r.work, isOb z = true → z.hi + g < B.span.1 ∨ lo ≤ z.lo)) ∧
      (∀ u, B.terminal = .wd u →
        Item.wd u ∈ r.work ∧
        (∀ z ∈ r.work, isOb z = true → z.hi + g < B.span.1 ∨ B.span.2 + g < z.lo)) := by
  have hgap := P3.Barrier.all_gaps hinv.gap hinv.lohi
  induction xs generalizing pre ws bs with
  | nil =>
    rw [D4.group] at hbs
    split at hbs <;> simp at hbs
    subst hbs; simp
  | cons y ys ih =>
    cases y with
    | ob lo hi att0 =>
      rw [D4.group] at hbs
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs
      intro B hB
      rcases List.mem_append.mp hB with h1 | h2
      · have hob_mem : Item.ob lo hi att0 ∈ r.work := by rw [hwork]; simp
        have hws_mem : ∀ v ∈ ws, Item.wd v ∈ r.work := fun v hv => by
          rw [hwork]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hv))
        have hgap_w : (pre ++ ws.map Item.wd ++ Item.ob lo hi att0 :: ys).Pairwise
            (fun a b => a.hi + g < b.lo) := hwork ▸ hgap
        unfold D4.wallBlocks at h1
        split at h1
        · simp at h1
        · rename_i z zs hz
          rcases List.mem_cons.mp h1 with rfl | h1'
          · refine ⟨hws_mem, fun f e att hterm => ?_, fun u hu => by cases hu⟩
            cases hterm
            have hzm : z ∈ D4.wallSpans g r lo hi (!ws.isEmpty) := by simp [hz]
            have hne_f : ws ≠ [] → z.1 = lo := by
              intro hne
              have hne' : (!ws.isEmpty) = true := by cases ws <;> simp at hne ⊢
              have hlo_t : lo ≤ x.t := (hinv.lohi _ hob_mem).trans (hbd _ hob_mem)
              obtain ⟨z', zs', hz', hzl⟩ := Stretch.first_wall r g lo hi hlo_t
              rw [hne'] at hz; rw [hz] at hz'; cases hz'; exact hzl
            refine ⟨lo, hi, att0, !ws.isEmpty, hob_mem, hzm, hne_f, fun ob hob hobo => ?_⟩
            rw [hwork] at hob
            simp only [List.mem_append, List.mem_cons] at hob
            rcases hob with (hpre | hws') | rfl | hys
            · left
              cases hws0 : ws with
              | nil =>
                have hlt := (List.pairwise_append.mp hgap_w).2.2 ob
                  (List.mem_append_left _ hpre) (.ob lo hi att0) List.mem_cons_self
                have hlo_z := (P5.wall_bounds hzm).1
                simp only [Item.lo] at hlt
                simp only [D4.Block.span, hws0, List.head?_nil, Option.map_none, Option.getD_none,
                  D4.sliceItem, Item.lo]
                omega
              | cons v vs =>
                have hv_mem : Item.wd v ∈ ws.map Item.wd := by rw [hws0]; simp
                have hlt := (List.pairwise_append.mp (List.pairwise_append.mp hgap_w).1).2.2
                  ob hpre (.wd v) hv_mem
                simpa [D4.Block.span, hws0, Item.lo] using hlt
            · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hws'
              simp [isOb] at hobo
            · right; exact le_rfl
            · right
              have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hgap_w).2.1).1 ob hys
              have := hinv.lohi _ hob_mem
              simp only [Item.lo, Item.hi] at hlt this ⊢; omega
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1'
            refine ⟨by simp, fun f e att hterm => ?_, fun u' hu' => by cases hu'⟩
            cases hterm
            have hum : u ∈ D4.wallSpans g r lo hi (!ws.isEmpty) := by simp [hz, hu]
            refine ⟨lo, hi, att0, !ws.isEmpty, hob_mem, hum, by simp, fun ob hob hobo => ?_⟩
            rw [hwork] at hob
            simp only [List.mem_append, List.mem_cons] at hob
            rcases hob with hpre_ws | rfl | hys
            · left
              have hlt := (List.pairwise_append.mp hgap_w).2.2 ob (List.mem_append.mpr hpre_ws) (.ob lo hi att0) List.mem_cons_self
              have hlo_u := (P5.wall_bounds hum).1
              simp only [Item.lo] at hlt
              simp only [D4.Block.span, List.head?_nil, Option.map_none, Option.getD_none,
                D4.sliceItem, Item.lo]
              omega
            · right; exact le_rfl
            · right
              have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hgap_w).2.1).1 ob hys
              have := hinv.lohi _ hob_mem
              simp only [Item.lo, Item.hi] at hlt this ⊢; omega
      · have hwork' : r.work = (pre ++ ws.map Item.wd ++ [Item.ob lo hi att0]) ++ [].map Item.wd ++ ys := by
          simp [hwork, List.append_assoc]
        exact ih hwork' hl B h2
    | wd v =>
      rw [D4.group] at hbs
      split at hbs
      · simp at hbs
      have hclose : ∀ bs' ∈ (D4.group g r ys []).map (⟨ws, .wd v⟩ :: ·), ∀ B ∈ bs',
          (∀ w' ∈ B.stretch, Item.wd w' ∈ r.work) ∧
          (∀ f e att, B.terminal = .ob f e att →
            ∃ lo hi att0 stop, Item.ob lo hi att0 ∈ r.work ∧
              (f, e) ∈ D4.wallSpans g r lo hi stop ∧
              (B.stretch ≠ [] → f = lo) ∧
              (∀ z ∈ r.work, isOb z = true → z.hi + g < B.span.1 ∨ lo ≤ z.lo)) ∧
          (∀ u, B.terminal = .wd u →
            Item.wd u ∈ r.work ∧
            (∀ z ∈ r.work, isOb z = true → z.hi + g < B.span.1 ∨ B.span.2 + g < z.lo)) := by
        intro bs' hbs' B hB
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hbs'
        rcases List.mem_cons.mp hB with rfl | hB'
        · have hv_mem : Item.wd v ∈ r.work := by rw [hwork]; simp
          have hws_mem : ∀ w' ∈ ws, Item.wd w' ∈ r.work := fun w' hw' => by
            rw [hwork]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hw'))
          have hgap_w : (pre ++ ws.map Item.wd ++ Item.wd v :: ys).Pairwise
              (fun a b => a.hi + g < b.lo) := hwork ▸ hgap
          refine ⟨hws_mem, (fun _ _ _ h => by cases h), fun u hu => ?_⟩
          cases hu
          refine ⟨hv_mem, fun ob hob hobo => ?_⟩
          rw [hwork] at hob
          simp only [List.mem_append, List.mem_cons] at hob
          rcases hob with (hpre | hws') | rfl | hys
          · left
            cases hws0 : ws with
            | nil =>
              have hlt := (List.pairwise_append.mp hgap_w).2.2 ob
                (List.mem_append_left _ hpre) (.wd v) List.mem_cons_self
              simpa [D4.Block.span, hws0, Item.lo] using hlt
            | cons w0 ws' =>
              have hw0 : Item.wd w0 ∈ ws.map Item.wd := by rw [hws0]; simp
              have hlt := (List.pairwise_append.mp (List.pairwise_append.mp hgap_w).1).2.2
                ob hpre (.wd w0) hw0
              simpa [D4.Block.span, hws0, Item.lo] using hlt
          · obtain ⟨w', _, rfl⟩ := List.mem_map.mp hws'
            simp [isOb] at hobo
          · simp [isOb] at hobo
          · right
            have hlt := (List.pairwise_cons.mp (List.pairwise_append.mp hgap_w).2.1).1 ob hys
            simpa [D4.Block.span, Item.hi] using hlt
        · have hwork' : r.work = (pre ++ ws.map Item.wd ++ [Item.wd v]) ++ [].map Item.wd ++ ys := by
            simp [hwork, List.append_assoc]
          exact ih hwork' hl B hB'
      split at hbs
      · rcases List.mem_append.mp hbs with h1 | h2
        · exact hclose bs h1
        · have hwork' : r.work = pre ++ (ws ++ [v]).map Item.wd ++ ys := by
            simp [hwork, List.append_assoc]
          exact ih hwork' h2
      · exact hclose bs hbs

/-- Every wall block in `D4.group` satisfies `Adv.WallSlice4` unconditionally. -/
theorem wallSlice4_of_block (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (hf : r ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {B : D4.Block d} (hB : B ∈ bs) {f e : ℕ} {att : List (Rec d)}
    (hterm : B.terminal = .ob f e att)
    {I : IRec2 d}
    (hfirst : I.base.first = B.span.1) (hterm_s : I.base.term.s = f) (hterm_e : I.base.term.e = e)
    (hstr : I.base.str = B.stretch.map WWord.toRec) :
    Adv.WallSlice4 L.block (permanents x.P w) I := by
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hinv := (P3.layer_valid p x L w hr hg hf).1
  have hprot := P3.Barrier.layer_protected p x L w hr hg hf
  have hgap := P3.Barrier.all_gaps hinv.gap hinv.lohi
  have hbd := P7.Stretch.bounds_layer hr hg hf
  have hacc := P4.accounts hd p x L w hr hg hf
  obtain ⟨hstr_mem, hob_orig, _⟩ := group_block_origin x hinv hbd (pre := []) (ws := []) (by simp) hbs B hB
  obtain ⟨lo₀, hi, att0, stop, hob_mem, hfe, hstr_lo, hob_sep⟩ := hob_orig f e att hterm
  obtain ⟨hlo_le, hfe_ord, hfe_t⟩ := P5.wall_bounds hfe
  -- Clause 2: `(f, e) ∈ wallSpans g r lo₀ hi stop` contains a permanent site
  have hperm_in : ∃ o ∈ permanents x.P w, f ≤ o ∧ o ≤ e := by
    have hI := P3.mem_spans.mp hfe
    let Y := (r.walls.filter (D4.enclosed (lo₀, hi))).toFinset.biUnion fun z => Icc z.1 z.2
    let S := if stop then insert lo₀ Y else Y
    have hUt : ∀ i ∈ S, i ≤ x.t := by
      have hY : ∀ i ∈ Y, i ≤ x.t := by
        intro i hi'
        obtain ⟨z, hz, hiz⟩ := mem_biUnion.mp hi'
        have hz' := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
        obtain ⟨y, hy, hyz⟩ := P4.Account.inside hacc i ⟨z, hz', hiz⟩
        exact (mem_Icc.mp (P4.at_ob.mp hyz).2).2.trans (hbd y hy)
      intro i hi'; unfold S at hi'; split at hi'
      · rcases mem_insert.mp hi' with rfl | h'
        · exact hlo_le.trans (hfe_ord.trans hfe_t)
        · exact hY i h'
      · exact hY i hi'
    have from_Y : ∀ j ∈ Y, j ∈ Icc f e → ∃ o ∈ permanents x.P w, f ≤ o ∧ o ≤ e := by
      intro j hj hjfe
      obtain ⟨z, hz, hjz⟩ := mem_biUnion.mp hj
      have hzw := (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
      obtain ⟨o, hoP, ho1, ho2⟩ := walls_have_perm L p x w hd hr hg hf z hzw
      have hzsub : Icc z.1 z.2 ⊆ S := fun m hm => by
        have hmY : m ∈ Y := mem_biUnion.mpr ⟨z, hz, hm⟩
        unfold S; split <;> simp [hmY]
      have hzcl : Icc z.1 z.2 ⊆ D2.closeSet L.block.g x.t S := fun m hm =>
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hUt m (hzsub hm))),
          m, hzsub hm, m, hzsub hm, le_rfl, le_rfl, by omega⟩
      have hcont := hI.contains hjfe hjz hzcl
      exact ⟨o, hoP, hcont.1.trans ho1, ho2.trans hcont.2⟩
    have hfS : f ∈ S := (hI.ends hUt).1
    unfold S at hfS
    split at hfS
    · rcases mem_insert.mp hfS with hf_eq | hY
      · rcases Stretch.left_paid hd hr hg hf (.ob lo₀ hi att0) hob_mem rfl
            ((hinv.lohi _ hob_mem).trans (hbd _ hob_mem)) with hloP | ⟨z, hzw, hloz⟩
        · exact ⟨lo₀, hloP, hf_eq.le, hf_eq ▸ hfe_ord⟩
        · have henc : D4.enclosed (lo₀, hi) z = true := decide_eq_true (P4.contains_of_cover
            (by omega) (P4.sep_work hinv) (List.mem_map_of_mem hob_mem)
            (mem_Icc.mpr ⟨le_rfl, hinv.lohi _ hob_mem⟩ : lo₀ ∈ P4.region (P4.loc (.ob lo₀ hi att0)))
            hloz (fun j hj => by
              obtain ⟨v, hv, h⟩ := P4.Account.inside hacc j ⟨z, hzw, hj⟩
              exact P4.has_loc.mpr ⟨v, hv, (P4.at_ob.mp h).2⟩))
          exact from_Y lo₀ (mem_biUnion.mpr ⟨z, List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨hzw, henc⟩), hloz⟩) (mem_Icc.mpr ⟨hf_eq.le, hf_eq ▸ hfe_ord⟩)
      · exact from_Y f hY (mem_Icc.mpr ⟨le_rfl, hfe_ord⟩)
    · exact from_Y f hfS (mem_Icc.mpr ⟨le_rfl, hfe_ord⟩)
  -- Clause 3: every stretch word has `padIv` disjoint from `obsOf g (permanents x.P w)`
  have hstr_disj : ∀ rec ∈ I.base.str,
      Disjoint (padIv L.block.g rec.s rec.e) (obsOf L.block.g (permanents x.P w)) := by
    intro rec hrec
    rw [hstr] at hrec
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hrec
    have hv_mem : Item.wd v ∈ r.work := hstr_mem v hv
    rw [Finset.disjoint_left]
    intro k hk hko
    obtain ⟨o, hoP, hok⟩ := mem_biUnion.mp hko
    obtain ⟨z, hz, hzo⟩ := hprot.holds o (mem_insert_of_mem (mem_insert_of_mem hoP))
    have hzo' := P4.at_ob.mp hzo
    have hpw := List.pairwise_iff_get.mp hgap
    obtain ⟨i, hi'⟩ := List.mem_iff_get.mp hv_mem
    obtain ⟨j, hj'⟩ := List.mem_iff_get.mp hz
    have hij : i ≠ j := by
      intro h; have hzv : z = Item.wd v := by rw [← hj', ← h, hi']
      rw [hzv] at hzo'; simp [isOb] at hzo'
    simp only [padIv, ell0, mem_Icc, P4.region, P4.loc] at hk hok hzo'
    have ho_iv := hzo'.2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 := hpw i j hlt; rw [hi', hj'] at h1
      simp only [Item.hi, Item.lo] at h1 ho_iv; omega
    · have h1 := hpw j i hlt; rw [hi', hj'] at h1
      simp only [Item.hi, Item.lo] at h1 ho_iv; omega
  -- Clause 4: no permanent site lies in `[I.base.first, f)`
  have hno_perm : ∀ o ∈ permanents x.P w, ¬ (I.base.first ≤ o ∧ o < I.base.term.s) := by
    intro o hoP ⟨h1, h2⟩
    rw [hfirst] at h1; rw [hterm_s] at h2
    have hstr_ne : B.stretch ≠ [] := by
      intro hnil
      simp [D4.Block.span, hnil, hterm, Item.lo] at h1; omega
    have hflo : f = lo₀ := hstr_lo hstr_ne
    obtain ⟨z, hz, hzo⟩ := hprot.holds o (mem_insert_of_mem (mem_insert_of_mem hoP))
    have hzo' := P4.at_ob.mp hzo
    simp only [P4.region, P4.loc] at hzo'
    have ho_iv := mem_Icc.mp hzo'.2
    rcases hob_sep z hz hzo'.1 with hleft | hright
    · omega
    · omega
  refine ⟨?_, ?_, hstr_disj, hno_perm⟩
  · rw [hterm_s, hterm_e]; exact hfe_ord
  · rw [hterm_s, hterm_e]; exact hperm_in

/-- Every non-wall block in `D4.group` has padded span disjoint from `obsOf g (permanents x.P w)`. -/
theorem nonwall_obs_disjoint (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (hf : r ∈ finals L p x (permanents x.P w))
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {B : D4.Block d} (hB : B ∈ bs) {u : WWord d} (hterm : B.terminal = .wd u)
    {I : IRec2 d} (hfirst : I.base.first = B.span.1) (hlast : I.base.last = B.span.2) :
    Disjoint (I.base.pad L.block.toV1) (obsOf L.block.g (permanents x.P w)) := by
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hf
  have hinv := (P3.layer_valid p x L w hr hg hf).1
  have hprot := P3.Barrier.layer_protected p x L w hr hg hf
  have hbd := P7.Stretch.bounds_layer hr hg hf
  obtain ⟨_, _, hwd_orig⟩ := group_block_origin x hinv hbd (pre := []) (ws := []) (by simp) hbs B hB
  obtain ⟨_, hob_sep⟩ := hwd_orig u hterm
  rw [Finset.disjoint_left]
  intro k hk hko
  obtain ⟨o, hoP, hok⟩ := mem_biUnion.mp hko
  obtain ⟨z, hz, hzo⟩ := hprot.holds o (mem_insert_of_mem (mem_insert_of_mem hoP))
  have hzo' := P4.at_ob.mp hzo
  simp only [P4.region, P4.loc] at hzo'
  have ho_iv := mem_Icc.mp hzo'.2
  simp only [IRec.pad, hfirst, hlast, padIv, ell0, mem_Icc, PhiConst2.toV1] at hk hok
  rcases hob_sep z hz hzo'.1 with hleft | hright <;> omega

end StructuralValidity

end CritFPTAS.CA1V2J.P7.altAgy
