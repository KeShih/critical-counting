import CritFPTAS.SCV6Defs

/-!
# SC-V6 node `bare_path_decomp`: live bare-path structure, ordinary owners, and counts (`proof/pivots.md:3–8,74–76`, `proof/interpolation.md:91`)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCV6
namespace N

open Finset AH

private structure BareTrack {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    {t : ℕ} (w : Word d t) (bs : BareState V) : Prop where
  cur_mem : bs.cur ∈ bs.visited
  vis_sub : bs.visited ⊆ P.S
  path_eq : (SCGreen.barePath P w).toFinset = bs.visited
  root_pred : bs.pred = none → bs.cur = P.root
  adj_pred : ∀ x, bs.pred = some x → P.G.Adj bs.cur x
  pred_eq : bs.pred = if h : 0 < t then some (AH.pivAt P w ⟨t - 1, by omega⟩) else none
  vis_eq : bs.visited = insert bs.cur ((univ : Finset (Fin t)).image (AH.pivAt P w))
  cur_not_piv : bs.cur ∉ (univ : Finset (Fin t)).image (AH.pivAt P w)
  piv_inj : Function.Injective (AH.pivAt P w)
  at_some : ∀ k : Fin t, ∃ bsk : BareState V,
    AH.bareAt P w k = some bsk ∧
    bsk.cur = AH.pivAt P w k ∧
    (bsk.pred = none → bsk.cur = P.root) ∧
    (∀ x, bsk.pred = some x → P.G.Adj bsk.cur x) ∧
    bsk.pred = (if h : 0 < k.1 then some (AH.pivAt P w ⟨k.1 - 1, by omega⟩) else none) ∧
    P.slots bsk.cur bsk.pred ((AH.letterAt w k).1 (AH.letterAt w k).2) =
      some (if h : k.1 + 1 < t then AH.pivAt P w ⟨k.1 + 1, h⟩ else bs.cur)

private lemma bareStep_eq_some {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    {bs0 bs : BareState V} {ℓ : Letter d} (h : P.bareStep bs0 ℓ = some bs) :
    ∃ u, P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) = some u ∧ u ∈ P.S ∧ u ∉ bs0.visited ∧
      bs = ⟨insert u bs0.visited, u, some bs0.cur⟩ := by
  unfold DirectedProblem.bareStep at h
  cases hs : P.slots bs0.cur bs0.pred (ℓ.1 ℓ.2) with
  | none => simp [hs] at h
  | some u =>
    simp only [hs] at h
    split_ifs at h with hcond
    exact ⟨u, rfl, hcond.1, hcond.2, (Option.some.inj h).symm⟩

private lemma bareTrack_of_bareRun {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) :
    ∀ {t : ℕ} (w : Word d t) (bs : BareState V), P.bareRun w = some bs → BareTrack P w bs
  | 0, w, bs, h => by
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := by simp [DirectedProblem.bareRun]
    rw [h0, Option.some.injEq] at h
    subst h
    refine ⟨Finset.mem_singleton_self _, by simp [P.root_mem], by simp [SCGreen.barePath],
      fun _ => rfl, (fun _ hx => by cases hx), by simp, by simp, by simp,
      fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | t + 1, w, bs, h => by
    have h' : (P.bareRun (Fin.tail w)).bind (fun bs0 => P.bareStep bs0 (w 0)) = some bs := h
    obtain ⟨bs0, hb0, hstep⟩ := Option.bind_eq_some_iff.1 h'
    have ih := bareTrack_of_bareRun P (Fin.tail w) bs0 hb0
    obtain ⟨u, hu, huS, huv, rfl⟩ := bareStep_eq_some P hstep
    have hpiv_last : AH.pivAt P w (Fin.last t) = bs0.cur := by
      unfold AH.pivAt; rw [AH.bareAt_last, hb0]
    have himg : (univ : Finset (Fin (t + 1))).image (AH.pivAt P w) = bs0.visited := by
      rw [ih.vis_eq]
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · exact Or.inl hpiv_last
        · rw [AH.pivAt_castSucc]; exact Or.inr ⟨k', rfl⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, hpiv_last⟩
        · exact ⟨k'.castSucc, AH.pivAt_castSucc P w k'⟩
    have hpiv_inj : Function.Injective (AH.pivAt P w) := by
      intro k₁ k₂
      refine Fin.lastCases ?_ (fun j₁ => ?_) k₁ <;> refine Fin.lastCases ?_ (fun j₂ => ?_) k₂ <;> intro heq
      · rfl
      · rw [hpiv_last, AH.pivAt_castSucc] at heq
        have hnp : ∀ x : Fin t, AH.pivAt P (Fin.tail w) x ≠ bs0.cur := by
          simpa [Finset.mem_image] using ih.cur_not_piv
        exact absurd heq.symm (hnp j₂)
      · rw [hpiv_last, AH.pivAt_castSucc] at heq
        have hnp : ∀ x : Fin t, AH.pivAt P (Fin.tail w) x ≠ bs0.cur := by
          simpa [Finset.mem_image] using ih.cur_not_piv
        exact absurd heq (hnp j₁)
      · rw [AH.pivAt_castSucc, AH.pivAt_castSucc] at heq
        exact congrArg Fin.castSucc (ih.piv_inj heq)
    have hpath : (SCGreen.barePath P w).toFinset = insert u bs0.visited := by
      have hbp : SCGreen.barePath P w = u :: SCGreen.barePath P (Fin.tail w) := by
        simp [SCGreen.barePath, h]
      rw [hbp, List.toFinset_cons, ih.path_eq]
    have hpred_eq : (some bs0.cur : Option V) =
        if h0 : 0 < t + 1 then some (AH.pivAt P w ⟨t + 1 - 1, by omega⟩) else none := by
      rw [dif_pos (Nat.succ_pos t)]
      congr 1
      exact hpiv_last.symm
    refine ⟨Finset.mem_insert_self _ _, Finset.insert_subset_iff.2 ⟨huS, ih.vis_sub⟩,
      hpath, (fun hnone => by cases hnone),
      (fun x hx => by cases hx; exact (P.slot_adj _ _ _ _ hu).1.symm),
      hpred_eq, by rw [himg], (by rw [himg]; exact huv), hpiv_inj, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · refine ⟨bs0, ?_, hpiv_last.symm, ih.root_pred, ih.adj_pred, ?_, ?_⟩
      · rw [AH.bareAt_last, hb0]
      · rw [ih.pred_eq]
        by_cases ht0 : 0 < t
        · rw [dif_pos ht0, dif_pos (by simp; omega)]
          congr 1
          exact (AH.pivAt_castSucc P w ⟨t - 1, by omega⟩).symm
        · rw [dif_neg ht0, dif_neg (by simp; omega)]
      · rw [AH.letterAt_last, dif_neg (by simp)]
        exact hu
    · obtain ⟨bsk, hbak, hcurk, hrootk, hadjk, hpredk, hslotk⟩ := ih.at_some k'
      refine ⟨bsk, ?_, ?_, hrootk, hadjk, ?_, ?_⟩
      · rw [AH.bareAt_castSucc]; exact hbak
      · rw [AH.pivAt_castSucc]; exact hcurk
      · rw [hpredk]
        by_cases hk0 : 0 < k'.1
        · rw [dif_pos hk0, dif_pos (by simp; exact hk0)]
          congr 1
          exact (AH.pivAt_castSucc P w ⟨k'.1 - 1, by omega⟩).symm
        · rw [dif_neg hk0, dif_neg (by simp; omega)]
      · rw [AH.letterAt_castSucc, hslotk]
        congr 1
        have hklt : k'.castSucc.1 + 1 < t + 1 := by simp [k'.2]
        rw [dif_pos hklt]
        by_cases hlt : k'.1 + 1 < t
        · rw [dif_pos hlt]
          exact (AH.pivAt_castSucc P w ⟨k'.1 + 1, hlt⟩).symm
        · rw [dif_neg hlt]
          have hlast : (⟨k'.castSucc.1 + 1, hklt⟩ : Fin (t + 1)) = Fin.last t := by
            ext; simp; omega
          rw [hlast, hpiv_last]

private lemma sideSlot_of_adj_piv {V : Type*} [DecidableEq V] {d t : ℕ}
    (P : DirectedProblem V d) (w : Word d t) (bs : BareState V) (T : BareTrack P w bs)
    (k : Fin t) (u : V) (huS : u ∈ P.S) (hadj : P.G.Adj (AH.pivAt P w k) u)
    (hpred : ∀ h : 0 < k.1, u ≠ AH.pivAt P w ⟨k.1 - 1, by omega⟩)
    (hnext : u ≠ if h : k.1 + 1 < t then AH.pivAt P w ⟨k.1 + 1, h⟩ else bs.cur) :
    ∃ s ∈ AH.sideSlots (AH.letterAt w k), AH.slotAt P w k s = some u := by
  obtain ⟨bsk, hbak, hcurk, hrootk, hadjk, hpredk, hslotk⟩ := T.at_some k
  have hp_ne : bsk.pred ≠ some u := by
    rw [hpredk]
    split_ifs with hk0
    · intro h
      exact hpred hk0 (Option.some.inj h).symm
    · simp
  have hadj' : P.G.Adj bsk.cur u := hcurk.symm ▸ hadj
  obtain ⟨s, hs⟩ := P.slot_cover bsk.cur bsk.pred u huS hadj' hp_ne hrootk hadjk
  have hs_ne : s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2 := by
    intro heq
    rw [heq] at hs
    rw [hslotk] at hs
    exact hnext (Option.some.inj hs).symm
  refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs_ne⟩, ?_⟩
  unfold AH.slotAt
  rw [hbak]
  exact hs

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma sum_path_deg_comp {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∑ k : Fin t, (d + 1 - nPathNb t k) = 2 + t * (d - 1) := by
  cases t with
  | zero => omega
  | succ t' =>
    cases t' with
    | zero =>
      rw [Fin.sum_univ_one]
      have : nPathNb 1 0 = 0 := by simp [nPathNb]
      rw [this]
      omega
    | succ m =>
      have hsplit : ∑ k : Fin (m + 2), (d + 1 - nPathNb (m + 2) k) =
          (d + 1 - nPathNb (m + 2) 0) +
          (d + 1 - nPathNb (m + 2) (Fin.last (m + 1))) +
          ∑ k ∈ (univ : Finset (Fin (m + 2))).filter
            (fun k => 0 < k.1 ∧ k.1 < m + 1), (d + 1 - nPathNb (m + 2) k) := by
        have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hsub : ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))) ⊆ univ := Finset.subset_univ _
        have hs := Finset.sum_sdiff hsub (f := fun k : Fin (m + 2) => d + 1 - nPathNb (m + 2) k)
        have hcomp : (univ : Finset (Fin (m + 2))) \ {0, Fin.last (m + 1)} =
            univ.filter (fun k : Fin (m + 2) => 0 < k.1 ∧ k.1 < m + 1) := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
          omega
        rw [hcomp, Finset.sum_pair h0_ne] at hs
        omega
      have h0 : nPathNb (m + 2) 0 = 1 := by simp [nPathNb]
      have hlast : nPathNb (m + 2) (Fin.last (m + 1)) = 1 := by simp [nPathNb]
      have hmid : ∀ k ∈ (univ : Finset (Fin (m + 2))).filter (fun k => 0 < k.1 ∧ k.1 < m + 1),
          d + 1 - nPathNb (m + 2) k = d - 1 := by
        intro k hk
        have h1 := (Finset.mem_filter.1 hk).2
        have hnb : nPathNb (m + 2) k = 2 := by
          unfold nPathNb
          rw [if_pos h1.1, if_pos (by omega)]
        rw [hnb]; omega
      have hcard : ((univ : Finset (Fin (m + 2))).filter
          (fun k : Fin (m + 2) => 0 < k.1 ∧ k.1 < m + 1)).card = m := by
        have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hcomp : (univ : Finset (Fin (m + 2))) \ {0, Fin.last (m + 1)} =
            univ.filter (fun k : Fin (m + 2) => 0 < k.1 ∧ k.1 < m + 1) := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
          omega
        rw [← hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair h0_ne]
        omega
      rw [hsplit, h0, hlast, Finset.sum_congr rfl hmid, Finset.sum_const, smul_eq_mul, hcard]
      have h1 : d + 1 - 1 = d := by omega
      rw [h1]
      have h2 : (m + 1 + 1) * (d - 1) = m * (d - 1) + 2 * (d - 1) := by ring
      rw [h2]
      omega

/-- Live bare-path decomposition, unique ordinary owners, deficit/chord/bad-pivot counts (`proof/pivots.md:3–8,74–76`, `proof/interpolation.md:91`). -/
theorem bare_path_decomp_proof {d : ℕ} (hd : 2 ≤ d) : BarePathDecompStmt d := by
  intro V _ _ P t ht w hlive
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hlive
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  have T := bareTrack_of_bareRun P w bs hbs
  have hterm : SCInterp.termV P w = bs.cur := by unfold SCInterp.termV; rw [hbs]
  have hvs : (SCGreen.barePath P w).toFinset =
      insert (SCInterp.termV P w) (univ.image (AH.pivAt P w)) := by
    rw [T.path_eq, T.vis_eq, hterm]
  have hvs_sub : (SCGreen.barePath P w).toFinset ⊆ P.S := by
    rw [T.path_eq]; exact T.vis_sub
  have hpiv_mem : ∀ k : Fin t, AH.pivAt P w k ∈ P.S := fun k =>
    hvs_sub (by rw [hvs]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hterm_mem : SCInterp.termV P w ∈ P.S :=
    hvs_sub (by rw [hvs]; exact Finset.mem_insert_self _ _)
  -- Consecutive pivots are adjacent in `P.GS`.
  have hconsec : ∀ k : Fin (t - 1),
      P.GS.Adj (AH.pivAt P w ⟨k.1, by omega⟩) (AH.pivAt P w ⟨k.1 + 1, by omega⟩) := by
    intro k
    have hk : k.1 < t - 1 := k.2
    obtain ⟨bsk, -, hcurk, -, -, -, hslotk⟩ := T.at_some ⟨k.1, by omega⟩
    rw [dif_pos (by dsimp only; omega)] at hslotk
    have hadj := (P.slot_adj _ _ _ _ hslotk).1
    rw [hcurk] at hadj
    exact ⟨hadj, hpiv_mem _, hpiv_mem _⟩
  -- Auxiliary: for every ordinary root `i ∈ ordRoots P w`, unique `(k, s)`.
  have hord_unique : ∀ i ∈ SCInterp.ordRoots P w,
      ∃! k : Fin t, (SCInterp.slotsTo P w k i).card = 1 ∧
        ∀ k' : Fin t, k' ≠ k → SCInterp.slotsTo P w k' i = ∅ := by
    intro i hi
    have hac : SCInterp.addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
    unfold SCInterp.addrCount at hac
    obtain ⟨k, -, hkpos⟩ : ∃ k ∈ (univ : Finset (Fin t)), 0 < (SCInterp.slotsTo P w k i).card := by
      by_contra h
      push Not at h
      have h0 : ∑ k : Fin t, (SCInterp.slotsTo P w k i).card = 0 :=
        Finset.sum_eq_zero fun k _ => Nat.le_zero.1 (h k (Finset.mem_univ k))
      omega
    have hrest0 : ∀ k' : Fin t, k' ≠ k → (SCInterp.slotsTo P w k' i).card = 0 := by
      intro k' hk'
      have hle : (SCInterp.slotsTo P w k i).card + (SCInterp.slotsTo P w k' i).card ≤
          ∑ j : Fin t, (SCInterp.slotsTo P w j i).card := by
        have hsub : ({k, k'} : Finset (Fin t)) ⊆ univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun j => (SCInterp.slotsTo P w j i).card) hsub
        rwa [Finset.sum_pair hk'.symm] at hs
      omega
    have hk1 : (SCInterp.slotsTo P w k i).card = 1 := by
      have hsum : ∑ j : Fin t, (SCInterp.slotsTo P w j i).card = (SCInterp.slotsTo P w k i).card := by
        rw [Finset.sum_eq_single k (fun j _ hj => hrest0 j hj) (fun h => absurd (Finset.mem_univ k) h)]
      omega
    refine ⟨k, ⟨hk1, fun k' hk' => Finset.card_eq_zero.1 (hrest0 k' hk')⟩, ?_⟩
    rintro k' ⟨hk'1, -⟩
    by_contra hne
    have := hrest0 k' hne
    omega
  have hord_owner : ∀ i ∈ SCInterp.ordRoots P w,
      ordOwnerNat P w i < t ∧
      (SCInterp.slotsTo P w (ordOwnerFin P w ht i) i).card = 1 ∧
      (∀ k' : Fin t, k' ≠ ordOwnerFin P w ht i → SCInterp.slotsTo P w k' i = ∅) := by
    intro i hi
    obtain ⟨k, ⟨hk1, hk0⟩, huniq⟩ := hord_unique i hi
    have hex : ∃ k : Fin t, (SCInterp.slotsTo P w k i).card = 1 := ⟨k, hk1⟩
    have hch : hex.choose = k := huniq hex.choose ⟨hex.choose_spec, fun k' hk' => by
      have hc := huniq hex.choose
      -- Use `addrCount = 1` directly
      have hsum : SCInterp.addrCount P w i = 1 := (Finset.mem_filter.1 hi).2.1
      unfold SCInterp.addrCount at hsum
      have hle : (SCInterp.slotsTo P w hex.choose i).card + (SCInterp.slotsTo P w k' i).card ≤
          ∑ j : Fin t, (SCInterp.slotsTo P w j i).card := by
        have hsub : ({hex.choose, k'} : Finset (Fin t)) ⊆ univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset (f := fun j => (SCInterp.slotsTo P w j i).card) hsub
        rwa [Finset.sum_pair hk'.symm] at hs
      rw [hex.choose_spec, hsum] at hle
      exact Finset.card_eq_zero.1 (by omega)⟩
    have hnat : ordOwnerNat P w i = k.1 := by
      unfold ordOwnerNat
      rw [dif_pos hex, hch]
    have hfin : ordOwnerFin P w ht i = k := by
      unfold ordOwnerFin
      rw [dif_pos (by rw [hnat]; exact k.2)]
      ext; exact hnat
    exact ⟨by rw [hnat]; exact k.2, by rw [hfin]; exact hk1, by rw [hfin]; exact hk0⟩
  -- Main conjunction.
  refine ⟨T.piv_inj, by rw [hterm]; exact T.cur_not_piv, hvs, hvs_sub, hconsec, ?_, ?_⟩
  · -- Properties for any `Y' ⊆ ordRoots P w`.
    intro Y' hY'
    have hlt : ∀ i ∈ Y', ordOwnerNat P w i < t := fun i hi => (hord_owner i (hY' hi)).1
    have huniq_slot : ∀ i ∈ Y', ∃! s : Fin d,
        s ∈ AH.sideSlots (AH.letterAt w (ordOwnerFin P w ht i)) ∧
        AH.slotAt P w (ordOwnerFin P w ht i) s = some i := by
      intro i hi
      have hc1 := (hord_owner i (hY' hi)).2.1
      obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hc1
      refine ⟨s, ?_, ?_⟩
      · have hmem : s ∈ SCInterp.slotsTo P w (ordOwnerFin P w ht i) i := by rw [hs]; simp
        exact Finset.mem_filter.1 hmem
      · intro s' hs'
        have hmem : s' ∈ SCInterp.slotsTo P w (ordOwnerFin P w ht i) i := Finset.mem_filter.2 hs'
        rw [hs, Finset.mem_singleton] at hmem
        exact hmem
    -- `ordDeg P w Y' k ≤ d - 1` by injecting `Y'.filter (ordOwnerNat = k)` into `sideSlots`.
    have hordDeg_le : ∀ k : Fin t, ordDeg P w Y' k ≤ d - 1 := by
      intro k
      have hcard_side : (AH.sideSlots (AH.letterAt w k)).card = d - 1 := by
        unfold AH.sideSlots
        have : (univ : Finset (Fin d)).filter (fun s => s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2) =
            univ.erase ((AH.letterAt w k).1 (AH.letterAt w k).2) := by
          ext s; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_side]
      unfold ordDeg
      -- Map each `i` to its unique side slot at `k`.
      have hfin_eq : ∀ i ∈ Y'.filter (fun i => ordOwnerNat P w i = k.1),
          ordOwnerFin P w ht i = k := by
        intro i hi
        have hmem := Finset.mem_filter.1 hi
        unfold ordOwnerFin
        rw [dif_pos (hlt i hmem.1)]
        ext; exact hmem.2
      have hslot_ex : ∀ i ∈ Y'.filter (fun i => ordOwnerNat P w i = k.1),
          ∃ s ∈ AH.sideSlots (AH.letterAt w k), AH.slotAt P w k s = some i := by
        intro i hi
        obtain ⟨s, hs, -⟩ := huniq_slot i (Finset.mem_filter.1 hi).1
        rw [hfin_eq i hi] at hs
        exact ⟨s, hs.1, hs.2⟩
      classical
      let f : V → Fin d := fun i =>
        if h : i ∈ Y'.filter (fun i => ordOwnerNat P w i = k.1) then
          (hslot_ex i h).choose
        else ⟨0, by omega⟩
      refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      · have hi' := Finset.mem_coe.1 hi
        dsimp only [f]; rw [dif_pos hi']
        exact Finset.mem_coe.2 (hslot_ex i hi').choose_spec.1
      · have hi₁' := Finset.mem_coe.1 hi₁
        have hi₂' := Finset.mem_coe.1 hi₂
        dsimp only [f] at heq
        rw [dif_pos hi₁', dif_pos hi₂'] at heq
        have h1 := (hslot_ex i₁ hi₁').choose_spec.2
        have h2 := (hslot_ex i₂ hi₂').choose_spec.2
        rw [heq] at h1
        exact Option.some.inj (h1.symm.trans h2)
    -- Unique adjacency in `vs` for `i ∈ Y'`.
    have hadj_iff : ∀ i ∈ Y', ∀ v ∈ (SCGreen.barePath P w).toFinset,
        P.GS.Adj v i ↔ v = AH.pivAt P w (ordOwnerFin P w ht i) := by
      intro i hi v hv
      have hi_ord : i ∈ SCInterp.ordRoots P w := hY' hi
      have hi_exX : i ∈ SCForest.exX P (SCGreen.barePath P w) := SCInterp.ordRoots_subset P w hi_ord
      have hi_not_vs : i ∉ (SCGreen.barePath P w).toFinset := (Finset.mem_filter.1 hi_exX).2.1
      have hi_S : i ∈ P.S := by
        obtain ⟨u, -, hu⟩ := (Finset.mem_filter.1 hi_exX).2.2
        exact hu.2.2
      have hi_not_term : ¬ P.GS.Adj (SCInterp.termV P w) i := (Finset.mem_filter.1 hi_ord).2.2
      constructor
      · intro hadj
        rw [hvs, Finset.mem_insert] at hv
        rcases hv with rfl | hv_img
        · exact absurd hadj hi_not_term
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv_img
          have hpred_ne : ∀ h : 0 < k.1, i ≠ AH.pivAt P w ⟨k.1 - 1, by omega⟩ := fun h heq => by
            apply hi_not_vs; rw [heq, hvs]
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hnext_ne : i ≠ if h : k.1 + 1 < t then AH.pivAt P w ⟨k.1 + 1, h⟩ else bs.cur := by
            intro heq; apply hi_not_vs; rw [heq, hvs]
            split_ifs
            · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · rw [hterm]; exact Finset.mem_insert_self _ _
          obtain ⟨s, hs_side, hs_at⟩ := sideSlot_of_adj_piv P w bs T k i hi_S hadj.1 hpred_ne hnext_ne
          have hmem : s ∈ SCInterp.slotsTo P w k i := Finset.mem_filter.2 ⟨hs_side, hs_at⟩
          by_contra hne
          have hkne : k ≠ ordOwnerFin P w ht i := fun hk => hne (congrArg _ hk)
          rw [(hord_owner i hi_ord).2.2 k hkne] at hmem
          exact Finset.notMem_empty s hmem
      · rintro rfl
        obtain ⟨s, ⟨-, hs_at⟩, -⟩ := huniq_slot i hi
        obtain ⟨bsk, hbak, hcurk, -⟩ := T.at_some (ordOwnerFin P w ht i)
        unfold AH.slotAt at hs_at
        rw [hbak] at hs_at
        have hadjG := (P.slot_adj _ _ _ _ hs_at).1
        rw [hcurk] at hadjG
        exact ⟨hadjG, hpiv_mem _, hi_S⟩
    -- Partition of all side slots `(k, s)` to bound `excSideSlots` and `∑ pivDeficit`.
    have hside_card_all : (∑ k : Fin t, (AH.sideSlots (AH.letterAt w k)).card) = t * (d - 1) := by
      have h1 : ∀ k : Fin t, (AH.sideSlots (AH.letterAt w k)).card = d - 1 := fun k => by
        unfold AH.sideSlots
        have : (univ : Finset (Fin d)).filter (fun s => s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2) =
            univ.erase ((AH.letterAt w k).1 (AH.letterAt w k).2) := by
          ext s; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp [h1]
    have hord_sum_eq : ∀ Z : Finset V, Z ⊆ SCInterp.ordRoots P w →
        ((univ : Finset (Fin t × Fin d)).filter (fun ks =>
          ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
          ∃ i ∈ Z, AH.slotAt P w ks.1 ks.2 = some i)).card = Z.card := by
      intro Z hZ
      -- Biject `i ∈ Z` with its unique `(ordOwnerFin P w ht i, s)`.
      have hs_ex : ∀ i ∈ Z, ∃ s : Fin d,
          s ∈ AH.sideSlots (AH.letterAt w (ordOwnerFin P w ht i)) ∧
          AH.slotAt P w (ordOwnerFin P w ht i) s = some i := by
        intro i hi
        have hc1 := (hord_owner i (hZ hi)).2.1
        obtain ⟨s, hs⟩ := Finset.card_eq_one.1 hc1
        have hmem : s ∈ SCInterp.slotsTo P w (ordOwnerFin P w ht i) i := by rw [hs]; simp
        exact ⟨s, (Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2⟩
      classical
      let φ : V → Fin t × Fin d := fun i =>
        if h : i ∈ Z then (ordOwnerFin P w ht i, (hs_ex i h).choose)
        else (⟨0, ht⟩, ⟨0, by omega⟩)
      symm
      refine Finset.card_bij (fun i _ => φ i) (fun i hi => ?_) (fun i₁ hi₁ i₂ hi₂ heq => ?_)
        (fun ks hks_mem => ?_)
      · dsimp only [φ]; rw [dif_pos hi]
        have hsp := (hs_ex i hi).choose_spec
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsp.1, i, hi, hsp.2⟩
      · dsimp only [φ] at heq
        rw [dif_pos hi₁, dif_pos hi₂] at heq
        have h1 := (hs_ex i₁ hi₁).choose_spec.2
        have h2 := (hs_ex i₂ hi₂).choose_spec.2
        have hk : ordOwnerFin P w ht i₁ = ordOwnerFin P w ht i₂ := congrArg Prod.fst heq
        have hs : (hs_ex i₁ hi₁).choose = (hs_ex i₂ hi₂).choose := congrArg Prod.snd heq
        rw [hs] at h1
        rw [hk] at h1
        exact Option.some.inj (h1.symm.trans h2)
      · obtain ⟨-, hside, i, hiZ, hsat⟩ := Finset.mem_filter.1 hks_mem
        refine ⟨i, hiZ, ?_⟩
        dsimp only [φ]; rw [dif_pos hiZ]
        have hsp := (hs_ex i hiZ).choose_spec
        have hmem1 : (hs_ex i hiZ).choose ∈ SCInterp.slotsTo P w (ordOwnerFin P w ht i) i :=
          Finset.mem_filter.2 hsp
        have hmem2 : ks.2 ∈ SCInterp.slotsTo P w ks.1 i := Finset.mem_filter.2 ⟨hside, hsat⟩
        have hk2 : ks.1 = ordOwnerFin P w ht i := by
          by_contra hne
          rw [(hord_owner i (hZ hiZ)).2.2 _ hne] at hmem2
          exact Finset.notMem_empty _ hmem2
        obtain ⟨s0, hs0⟩ := Finset.card_eq_one.1 (hord_owner i (hZ hiZ)).2.1
        rw [hs0, Finset.mem_singleton] at hmem1
        rw [hk2, hs0, Finset.mem_singleton] at hmem2
        exact Prod.ext hk2.symm (hmem1.trans hmem2.symm)
    -- Total count of `excSideSlots P w Y'`.
    have hexc_side_eq : (excSideSlots P w Y').card + Y'.card = t * (d - 1) := by
      set All := (univ : Finset (Fin t × Fin d)).filter (fun ks => ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1))
      have hAll_card : All.card = t * (d - 1) := by
        rw [← hside_card_all]
        have : All = (univ.sigma (fun k : Fin t => AH.sideSlots (AH.letterAt w k))).map
            ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
          ext ⟨k, s⟩
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma]
          exact ⟨fun h => ⟨⟨k, s⟩, h, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ => by
            cases Prod.mk.inj heq with | intro h1 h2 => subst h1; subst h2; exact hab⟩
        rw [this, Finset.card_map, Finset.card_sigma]
      have hpart := card_filter_split All
        (fun ks : Fin t × Fin d => ∀ i ∈ Y', AH.slotAt P w ks.1 ks.2 ≠ some i)
      have h1 : All.filter (fun ks => ∀ i ∈ Y', AH.slotAt P w ks.1 ks.2 ≠ some i) = excSideSlots P w Y' := by
        ext ks; simp [All, excSideSlots]
      have h2 : All.filter (fun ks => ¬ ∀ i ∈ Y', AH.slotAt P w ks.1 ks.2 ≠ some i) =
          (univ : Finset (Fin t × Fin d)).filter (fun ks =>
            ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧ ∃ i ∈ Y', AH.slotAt P w ks.1 ks.2 = some i) := by
        ext ks
        simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not, exists_prop]
      rw [h1, h2, hord_sum_eq Y' hY', hAll_card] at hpart
      exact hpart
    have hexc_slots_card : ((univ : Finset (Fin t × Fin d)).filter (fun ks =>
        ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
        ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i)).card =
        ∑ k : Fin t, (SCInterp.excSlots P w k).card := by
      have : (univ : Finset (Fin t × Fin d)).filter (fun ks =>
          ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
          ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i) =
          (univ.sigma (fun k : Fin t => SCInterp.excSlots P w k)).map
            ⟨fun p => (p.1, p.2), fun _ _ h =>
              Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
        ext ⟨k, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
          SCInterp.excSlots]
        exact ⟨fun h => ⟨⟨k, s⟩, h, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ => by
          cases Prod.mk.inj heq with | intro h1 h2 => subst h1; subst h2; exact hab⟩
      rw [this, Finset.card_map, Finset.card_sigma]
    have hexc_side_le : (excSideSlots P w Y').card ≤
        SCInterp.nExc P w + (SCForest.exX P (SCGreen.barePath P w) \ Y').card := by
      have hpart := card_filter_split (excSideSlots P w Y')
        (fun ks : Fin t × Fin d => ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i)
      have h1 : (excSideSlots P w Y').filter
          (fun ks => ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i) =
          (univ : Finset (Fin t × Fin d)).filter (fun ks =>
            ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
            ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i) := by
        ext ks
        simp only [excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i hi => h.2 i (hY' hi)⟩, h.2⟩⟩
      have h2 : (excSideSlots P w Y').filter
          (fun ks => ¬ ∀ i ∈ SCInterp.ordRoots P w, AH.slotAt P w ks.1 ks.2 ≠ some i) =
          (univ : Finset (Fin t × Fin d)).filter (fun ks =>
            ks.2 ∈ AH.sideSlots (AH.letterAt w ks.1) ∧
            ∃ i ∈ SCInterp.ordRoots P w \ Y', AH.slotAt P w ks.1 ks.2 = some i) := by
        ext ks
        simp only [excSideSlots, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
          not_not, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hs, hnotY'⟩, ⟨i, hiord, hsat⟩⟩
          exact ⟨hs, i, ⟨hiord, fun hiY' => hnotY' i hiY' hsat⟩, hsat⟩
        · rintro ⟨hs, i, ⟨hiord, hiNotY'⟩, hsat⟩
          refine ⟨⟨hs, fun j hjY' hsatj => hiNotY' ?_⟩, ⟨i, hiord, hsat⟩⟩
          have : i = j := Option.some.inj (hsat.symm.trans hsatj)
          rwa [this]
      rw [h1, h2, hexc_slots_card, hord_sum_eq (SCInterp.ordRoots P w \ Y') Finset.sdiff_subset] at hpart
      have hsub_sdiff : SCInterp.ordRoots P w \ Y' ⊆ SCForest.exX P (SCGreen.barePath P w) \ Y' :=
        Finset.sdiff_subset_sdiff (SCInterp.ordRoots_subset P w) subset_rfl
      have hcard_sdiff := Finset.card_le_card hsub_sdiff
      unfold SCInterp.nExc
      omega
    -- Sum of `pivDeficit`.
    have hsum_ordDeg : ∑ k : Fin t, ordDeg P w Y' k = Y'.card := by
      unfold ordDeg
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨_, hi, _⟩ => hi, fun hi => ⟨⟨ordOwnerNat P w i, hlt i hi⟩, hi, rfl⟩⟩
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hne (Fin.ext ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
    have hdef_le : ∑ k : Fin t, pivDeficit P w Y' k ≤
        2 + SCInterp.nExc P w + (SCForest.exX P (SCGreen.barePath P w) \ Y').card := by
      have hle_k : ∀ k : Fin t, ordDeg P w Y' k ≤ d + 1 - nPathNb t k := fun k => by
        have hnb : nPathNb t k ≤ 2 := by unfold nPathNb; split_ifs <;> omega
        have := hordDeg_le k
        omega
      have hsum_add : (∑ k : Fin t, pivDeficit P w Y' k) + (∑ k : Fin t, ordDeg P w Y' k) =
          ∑ k : Fin t, (d + 1 - nPathNb t k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold pivDeficit
        exact Nat.sub_add_cancel (hle_k k)
      rw [hsum_ordDeg, sum_path_deg_comp (by omega) ht] at hsum_add
      omega
    -- `pivChords` count `≤ nExc`.
    have hchords_le : (pivChords P w).card ≤ SCInterp.nExc P w := by
      have hslot : ∀ kk ∈ pivChords P w,
          ∃ s ∈ SCInterp.excSlots P w kk.1, AH.slotAt P w kk.1 s = some (AH.pivAt P w kk.2) := by
        intro kk hkk
        obtain ⟨-, hlt12, hadj⟩ := Finset.mem_filter.1 hkk
        have hpred : ∀ h : 0 < kk.1.1, AH.pivAt P w kk.2 ≠ AH.pivAt P w ⟨kk.1.1 - 1, by omega⟩ :=
          fun h heq => by have := T.piv_inj heq; simp [Fin.ext_iff] at this; omega
        have hnext : AH.pivAt P w kk.2 ≠
            if h : kk.1.1 + 1 < t then AH.pivAt P w ⟨kk.1.1 + 1, h⟩ else bs.cur := by
          split_ifs with h
          · intro heq; have := T.piv_inj heq; simp [Fin.ext_iff] at this; omega
          · intro heq; exact T.cur_not_piv (Finset.mem_image.2 ⟨kk.2, Finset.mem_univ _, heq⟩)
        obtain ⟨s, hs_side, hs_at⟩ :=
          sideSlot_of_adj_piv P w bs T kk.1 (AH.pivAt P w kk.2) (hpiv_mem kk.2) hadj.1 hpred hnext
        refine ⟨s, Finset.mem_filter.2 ⟨hs_side, fun i hi hsat => ?_⟩, hs_at⟩
        have heq : AH.pivAt P w kk.2 = i := Option.some.inj (hs_at.symm.trans hsat)
        have hnotvs := (Finset.mem_filter.1 (SCInterp.ordRoots_subset P w hi)).2.1
        apply hnotvs; rw [← heq, hvs]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      classical
      let f : Fin t × Fin t → Σ k : Fin t, Fin d := fun kk =>
        if h : kk ∈ pivChords P w then ⟨kk.1, (hslot kk h).choose⟩ else ⟨⟨0, ht⟩, ⟨0, by omega⟩⟩
      have hcard_le : (pivChords P w).card ≤ (univ.sigma (fun k : Fin t => SCInterp.excSlots P w k)).card := by
        refine Finset.card_le_card_of_injOn f (fun kk hkk => ?_) (fun a ha b hb heq => ?_)
        · have hkk' := Finset.mem_coe.1 hkk
          dsimp only [f]; rw [dif_pos hkk']
          exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hslot kk hkk').choose_spec.1⟩)
        · have ha' := Finset.mem_coe.1 ha
          have hb' := Finset.mem_coe.1 hb
          dsimp only [f] at heq; rw [dif_pos ha', dif_pos hb'] at heq
          have hk1 : a.1 = b.1 := congrArg Sigma.fst heq
          have ha_s := (hslot a ha').choose_spec.2
          have hb_s := (hslot b hb').choose_spec.2
          cases a with | mk a1 a2 =>
          cases b with | mk b1 b2 =>
          dsimp only at hk1 ha_s hb_s heq
          subst hk1
          have hs_eq : (hslot (a1, a2) ha').choose = (hslot (a1, b2) hb').choose := eq_of_heq (Sigma.mk.inj heq).2
          rw [hs_eq] at ha_s
          exact Prod.ext rfl (T.piv_inj (Option.some.inj (ha_s.symm.trans hb_s)))
      rw [Finset.card_sigma] at hcard_le
      unfold SCInterp.nExc
      omega
    -- `termPivEdges` count `≤ 1 + nExc`.
    have hterm_le : (termPivEdges P w).card ≤ 1 + SCInterp.nExc P w := by
      let lastK : Fin t := ⟨t - 1, by omega⟩
      have hsub : termPivEdges P w ⊆ insert lastK ((termPivEdges P w).erase lastK) := fun k hk => by
        by_cases h : k = lastK
        · rw [h]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hk⟩)
      have hslot : ∀ k ∈ (termPivEdges P w).erase lastK,
          ∃ s ∈ SCInterp.excSlots P w k, AH.slotAt P w k s = some (SCInterp.termV P w) := by
        intro k hk
        have hne : k ≠ lastK := (Finset.mem_erase.1 hk).1
        have hadj : P.GS.Adj (SCInterp.termV P w) (AH.pivAt P w k) :=
          (Finset.mem_filter.1 (Finset.mem_erase.1 hk).2).2
        have hlt_k : k.1 + 1 < t := by
          have : k.1 ≠ t - 1 := fun h => hne (Fin.ext h)
          omega
        have hpred : ∀ h : 0 < k.1, SCInterp.termV P w ≠ AH.pivAt P w ⟨k.1 - 1, by omega⟩ :=
          fun h heq => T.cur_not_piv (Finset.mem_image.2 ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, hterm.symm.trans heq |>.symm⟩)
        have hnext : SCInterp.termV P w ≠
            if h : k.1 + 1 < t then AH.pivAt P w ⟨k.1 + 1, h⟩ else bs.cur := by
          rw [dif_pos hlt_k]
          intro heq
          exact T.cur_not_piv (Finset.mem_image.2 ⟨⟨k.1 + 1, hlt_k⟩, Finset.mem_univ _, (hterm.symm.trans heq).symm⟩)
        obtain ⟨s, hs_side, hs_at⟩ :=
          sideSlot_of_adj_piv P w bs T k (SCInterp.termV P w) hterm_mem hadj.1.symm hpred hnext
        refine ⟨s, Finset.mem_filter.2 ⟨hs_side, fun i hi hsat => ?_⟩, hs_at⟩
        have heq : SCInterp.termV P w = i := Option.some.inj (hs_at.symm.trans hsat)
        have hnotvs := (Finset.mem_filter.1 (SCInterp.ordRoots_subset P w hi)).2.1
        apply hnotvs; rw [← heq, hvs]; exact Finset.mem_insert_self _ _
      classical
      let f : Fin t → Σ k : Fin t, Fin d := fun k =>
        if h : k ∈ (termPivEdges P w).erase lastK then ⟨k, (hslot k h).choose⟩ else ⟨⟨0, ht⟩, ⟨0, by omega⟩⟩
      have herase_le : ((termPivEdges P w).erase lastK).card ≤
          (univ.sigma (fun k : Fin t => SCInterp.excSlots P w k)).card := by
        refine Finset.card_le_card_of_injOn f (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
        · have hk' := Finset.mem_coe.1 hk
          dsimp only [f]; rw [dif_pos hk']
          exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hslot k hk').choose_spec.1⟩)
        · have hk₁' := Finset.mem_coe.1 hk₁
          have hk₂' := Finset.mem_coe.1 hk₂
          dsimp only [f] at heq; rw [dif_pos hk₁', dif_pos hk₂'] at heq
          exact congrArg Sigma.fst heq
      rw [Finset.card_sigma] at herase_le
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      unfold SCInterp.nExc
      omega
    -- Bad pivots count `≤ 2 * nExc + (d + 1) * |X \ Y'|`.
    have hbad_le : (univ.filter (fun k : Fin t =>
        (∃ k' : Fin t, (k.1 + 1 < k'.1 ∨ k'.1 + 1 < k.1) ∧
          P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w k')) ∨
        (∃ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', P.GS.Adj (AH.pivAt P w k) v))).card ≤
        2 * SCInterp.nExc P w + (d + 1) * (SCForest.exX P (SCGreen.barePath P w) \ Y').card := by
      set B1 := (pivChords P w).image Prod.fst
      set B2 := (pivChords P w).image Prod.snd
      set B3 := (SCForest.exX P (SCGreen.barePath P w) \ Y').biUnion
        (fun v => (univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v))
      have hsub : univ.filter (fun k : Fin t =>
          (∃ k' : Fin t, (k.1 + 1 < k'.1 ∨ k'.1 + 1 < k.1) ∧
            P.GS.Adj (AH.pivAt P w k) (AH.pivAt P w k')) ∨
          (∃ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', P.GS.Adj (AH.pivAt P w k) v)) ⊆
          B1 ∪ B2 ∪ B3 := by
        intro k hk
        rcases (Finset.mem_filter.1 hk).2 with ⟨k', hlt | hlt, hadj⟩ | ⟨v, hv, hadj⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨(k, k'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hadj⟩, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(k', k), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, hadj.symm⟩, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩⟩)
      have hB1 : B1.card ≤ (pivChords P w).card := Finset.card_image_le
      have hB2 : B2.card ≤ (pivChords P w).card := Finset.card_image_le
      have hB3 : B3.card ≤ (d + 1) * (SCForest.exX P (SCGreen.barePath P w) \ Y').card := by
        calc B3.card
            ≤ ∑ v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y',
                ((univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ SCForest.exX P (SCGreen.barePath P w) \ Y', (d + 1) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hinj : ((univ : Finset (Fin t)).filter (fun k => P.GS.Adj (AH.pivAt P w k) v)).card ≤
                  (P.S.filter (fun u => P.GS.Adj v u)).card :=
                Finset.card_le_card_of_injOn (AH.pivAt P w)
                  (fun k hk => Finset.mem_filter.2 ⟨hpiv_mem k, (Finset.mem_filter.1 hk).2.symm⟩)
                  (fun _ _ _ _ h => T.piv_inj h)
              exact hinj.trans (deg_GS_le P v)
          _ = (SCForest.exX P (SCGreen.barePath P w) \ Y').card * (d + 1) := by simp
          _ = (d + 1) * (SCForest.exX P (SCGreen.barePath P w) \ Y').card := Nat.mul_comm _ _
      have hu1 := Finset.card_union_le (B1 ∪ B2) B3
      have hu2 := Finset.card_union_le B1 B2
      have hle := Finset.card_le_card hsub
      omega
    exact ⟨hlt, hordDeg_le, huniq_slot, hadj_iff, hdef_le, hchords_le, hterm_le, hexc_side_le, hbad_le⟩
  · -- `|dirD| ≤ 1` and `|dirE| ≤ 1` on `ordRoots P w`.
    intro m Qd ρ i hi
    obtain ⟨-, hk1, hk0⟩ := hord_owner i hi
    set k0 := ordOwnerFin P w ht i
    obtain ⟨s0, hs0⟩ := Finset.card_eq_one.1 hk1
    have hD : SCInterp.dirD P Qd w ρ i = SCInterp.dirDs Qd ρ k0 := by
      unfold SCInterp.dirD
      rw [Finset.sum_eq_single k0 (fun k _ hk => by rw [hk0 k hk]; simp)
        (fun h => absurd (Finset.mem_univ k0) h), hk1]
      simp
    have hE : SCInterp.dirE P Qd w ρ i = SCInterp.dirEs Qd w ρ k0 s0 := by
      unfold SCInterp.dirE
      rw [Finset.sum_eq_single k0 (fun k _ hk => by rw [hk0 k hk]; simp)
        (fun h => absurd (Finset.mem_univ k0) h), hs0]
      simp
    rw [hD, hE]
    exact ⟨abs_dirDs_le_one hd Qd ρ k0, abs_dirEs_le_one Qd w ρ k0 s0⟩

end N
end SCV6
end CritFPTAS
