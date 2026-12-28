import CritFPTAS.RD4V4Lib

/-!
# Proof of node `valid_union`, v4 (`RD4V4N_valid_union`; port of the v3 proof `RD4LN_valid_union`, sorry-free)

Source: `packets.md:35`; W-D §3.2 (L2); `SCPhi3Valid.lean:187`; `SCPhi2Place.lean:560–610`.
Reuses `rowsOf_nodup`, `lookupR_of_mem`, `arrowView_carrierWord`, `mem_univ4` (`SCPhi4Valid`),
`pad_nonempty4` (`d6phi4Defs`), `N2.ArrView.exists_row_of_rx` (`d6phi2N_arr2_view`),
and `mem_rowsOf` (`d6phi3Defs`).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-! ### 1. Record support and containment helpers -/

private lemma forbWin_subset_suppWin (r : RowD) : r.forbWin ⊆ r.suppWin := by
  unfold RowD.forbWin RowD.suppWin
  rcases r.alt with _ | ⟨h, _ | _⟩
  · exact Subset.refl _
  · exact Subset.refl _
  · exact Icc_subset_Icc_right (Nat.sub_le _ _)

private lemma forb_subset_wins {d : ℕ} (I : IRec d) : I.forb ⊆ I.wins := by
  unfold IRec.forb IRec.wins
  induction I.rows with
  | nil => exact Subset.refl _
  | cons r rs ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact union_subset_union (forbWin_subset_suppWin r) ih

private lemma marks_subset_pad {d t : ℕ} {K : PhiConst2} {Gn : UnivGen d} (hK : K.Ok)
    (hU : UnivLocal K Gn t) {I : IRec2 d} (hI : I ∈ univ4 K Gn t) :
    I.base.marks ⊆ I.base.pad K.toV1 := by
  intro x hx
  obtain ⟨h1, h2⟩ := hU.1 I hI x hx
  have hg : 6 ≤ K.g := hK.1.1
  simp only [ell0] at h1
  simp only [IRec.pad, padIv, PhiConst2.toV1, ell0, mem_Icc]
  omega

private lemma rowWord_mem_marks {d : ℕ} (I : IRec d) (r : RowD) : I.rowWord r ∈ I.marks := by
  unfold IRec.rowWord
  cases hf : (I.str.zip I.strPiv).find? (fun q => decide (q.1.s ≤ r.pos ∧ r.pos ≤ q.1.e)) with
  | none => exact mem_insert_self _ _
  | some q =>
    have hq := List.mem_of_find?_eq_some hf
    exact mem_insert_of_mem (List.mem_toFinset.mpr (List.of_mem_zip hq).2)

private lemma words_subset_marks {d t : ℕ} {K : PhiConst2} {I : IRec2 d} (hWF : WF4 K t I) :
    I.words ⊆ I.base.marks := by
  intro w hw
  unfold IRec2.words at hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  obtain ⟨r, -, hq⟩ := N2.ArrView.exists_row_of_rx hWF.1 hx
  rw [(hWF.2.2.2.2.2.2.2.2.1 _ hq).2.2.2.2.2.2]
  exact rowWord_mem_marks I.base r

private lemma disjoint_of_siteSet {t : ℕ} {A B : Finset ℕ}
    (h : Disjoint (siteSet t A) (siteSet t B)) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ hxA hxB =>
    Finset.disjoint_left.mp h (mem_image_of_mem _ hxA) (mem_image_of_mem _ hxB)

private lemma pad_subset_supp {d : ℕ} (K : PhiConst) (I : IRec d) : I.pad K ⊆ I.supp K :=
  subset_trans subset_union_left subset_union_left

private lemma wins_subset_supp {d : ℕ} (K : PhiConst) (I : IRec d) : I.wins ⊆ I.supp K :=
  subset_trans subset_union_right subset_union_left

private lemma tgts_subset_supp {d : ℕ} (K : PhiConst) (I : IRec d) : I.tgts ⊆ I.supp K :=
  subset_union_right

/-! ### 2. `arrowView` permutation invariance and `ConvRows` splitting -/

private lemma lookupR_perm {d : ℕ} {rs₁ rs₂ : List (RowX d)} (hp : rs₁.Perm rs₂)
    (hnd : (rs₁.map (·.rid)).Nodup) (r : ℕ) : lookupR rs₁ r = lookupR rs₂ r := by
  have hnd₂ : (rs₂.map (·.rid)).Nodup := (hp.map _).nodup_iff.mp hnd
  cases hl : lookupR rs₁ r with
  | some x =>
    have hx₁ : x ∈ rs₁ := List.mem_of_find?_eq_some hl
    have hxr : x.rid = r := by simpa using List.find?_some hl
    subst hxr
    exact (lookupR_of_mem hnd₂ (hp.subset hx₁)).symm
  | none =>
    symm
    unfold lookupR
    rw [List.find?_eq_none]
    intro x hx₂
    exact List.find?_eq_none.mp hl x (hp.symm.subset hx₂)

private lemma find?_flatMap_eq_of_unique {ι α : Type*} (f : ι → List α) (p : α → Bool)
    {l : List ι} {i : ι} (hi : i ∈ l) (hnd : l.Nodup)
    (hother : ∀ j ∈ l, j ≠ i → (f j).find? p = none) :
    (l.flatMap f).find? p = (f i).find? p := by
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    simp only [List.flatMap_cons, List.find?_append]
    obtain ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    by_cases hai : a = i
    · subst hai
      have hnone : (t.flatMap f).find? p = none := by
        rw [List.find?_eq_none]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := List.mem_flatMap.mp hx
        have hja : j ≠ a := fun h => ha_not (h ▸ hj)
        exact List.find?_eq_none.mp (hother j (List.mem_cons_of_mem _ hj) hja) x hxj
      rw [hnone]
      cases (f a).find? p <;> rfl
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [hother a List.mem_cons_self hai]
      exact ih hit hnd_t (fun j hj hji => hother j (List.mem_cons_of_mem _ hj) hji)

private lemma firstOfWord_perm_blocks {ι : Type*} {d : ℕ} (f : ι → List (RowX d))
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hwd : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x.wd ≠ y.wd) (w : ℕ) :
    firstOfWord (l₁.flatMap f) w = firstOfWord (l₂.flatMap f) w := by
  have hnd₂ : l₂.Nodup := hp.nodup_iff.mp hnd
  by_cases hex : ∃ i ∈ l₁, ∃ x ∈ f i, x.wd = w
  · obtain ⟨i, hi₁, x, hx, hxw⟩ := hex
    have hi₂ : i ∈ l₂ := hp.subset hi₁
    have hother₁ : ∀ j ∈ l₁, j ≠ i → (f j).find? (fun y => decide (y.wd = w)) = none := by
      intro j hj hji
      rw [List.find?_eq_none]
      intro y hy
      simp only [decide_eq_true_eq]
      exact fun hyw => hwd j hj i hi₁ hji y hy x hx (hyw.trans hxw.symm)
    have hother₂ : ∀ j ∈ l₂, j ≠ i → (f j).find? (fun y => decide (y.wd = w)) = none :=
      fun j hj => hother₁ j (hp.symm.subset hj)
    unfold firstOfWord
    rw [find?_flatMap_eq_of_unique f _ hi₁ hnd hother₁,
      find?_flatMap_eq_of_unique f _ hi₂ hnd₂ hother₂]
  · simp only [not_exists, not_and] at hex
    have hnone : ∀ l : List ι, (∀ i ∈ l, i ∈ l₁) → firstOfWord (l.flatMap f) w = none := by
      intro l hl
      unfold firstOfWord
      rw [List.find?_eq_none]
      intro y hy
      obtain ⟨i, hi, hyi⟩ := List.mem_flatMap.mp hy
      simpa using hex i (hl i hi) y hyi
    rw [hnone l₁ (fun _ h => h), hnone l₂ (fun _ h => hp.symm.subset h)]

private lemma arrowView_eq_of_lookup_first {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hl : ∀ r, lookupR rs₁ r = lookupR rs₂ r) (hf : ∀ w, firstOfWord rs₁ w = firstOfWord rs₂ w) :
    arrowView rs₁ = arrowView rs₂ := by
  have hvw : viewWord rs₁ = viewWord rs₂ := by
    funext x; cases x with
    | inl r => simp [viewWord, hl r]
    | inr w => rfl
  unfold arrowView
  rw [hvw]
  congr 1
  · funext w; simp [hf w]
  · funext x; cases x with
    | inl r => simp [hl r]
    | inr _ => rfl
  · funext x; cases x with
    | inl r => simp [hl r]
    | inr _ => rfl

private lemma arrowView_perm_blocks {ι : Type*} {d : ℕ} (f : ι → List (RowX d))
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hrid : ((l₁.flatMap f).map (·.rid)).Nodup)
    (hwd : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x.wd ≠ y.wd) :
    arrowView (l₁.flatMap f) = arrowView (l₂.flatMap f) :=
  arrowView_eq_of_lookup_first (lookupR_perm (hp.flatMap fun _ _ => List.Perm.refl _) hrid)
    (firstOfWord_perm_blocks f hp hnd hwd)

private lemma arrowView_append_comm {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hnd : ((rs₁ ++ rs₂).map (·.rid)).Nodup) (hwd : ∀ x ∈ rs₁, ∀ y ∈ rs₂, x.wd ≠ y.wd) :
    arrowView (rs₁ ++ rs₂) = arrowView (rs₂ ++ rs₁) := by
  refine arrowView_eq_of_lookup_first (lookupR_perm List.perm_append_comm hnd) fun w => ?_
  unfold firstOfWord
  rw [List.find?_append, List.find?_append]
  cases h1 : rs₁.find? (fun x => decide (x.wd = w)) with
  | none => cases rs₂.find? (fun x => decide (x.wd = w)) <;> rfl
  | some x =>
    have hx : x ∈ rs₁ := List.mem_of_find?_eq_some h1
    have hxw : x.wd = w := by simpa using List.find?_some h1
    have h2 : rs₂.find? (fun y => decide (y.wd = w)) = none := by
      rw [List.find?_eq_none]
      intro y hy
      simp only [decide_eq_true_eq]
      exact fun hyw => hwd x hx y hy (hxw.trans hyw.symm)
    rw [h2]; rfl

private lemma carrier_append_left {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hwd : ∀ x ∈ rs₁, ∀ y ∈ rs₂, x.wd ≠ y.wd) {y : RowX d} (hy : y ∈ rs₁) {w : ℕ}
    (hyw : y.wd = w) : (arrowView (rs₁ ++ rs₂)).carrier w = (arrowView rs₁).carrier w := by
  simp only [arrowView]
  congr 1
  unfold firstOfWord
  rw [List.find?_append]
  have hnone : rs₂.find? (fun z => decide (z.wd = w)) = none := by
    rw [List.find?_eq_none]
    intro z hz
    simp only [decide_eq_true_eq]
    exact fun h => hwd y hy z hz (hyw.trans h.symm)
  rw [hnone]
  cases rs₁.find? (fun z => decide (z.wd = w)) <;> rfl

private lemma view_out_mem {d : ℕ} {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup)
    {x : RowX d} (hx : x ∈ rs) : (arrowView rs).out (.inl x.rid) = outOf x := by
  show ((lookupR rs x.rid).map outOf).getD .none = outOf x
  rw [lookupR_of_mem hnd hx]; rfl

private lemma view_word_mem {d : ℕ} {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup)
    {x : RowX d} (hx : x ∈ rs) : (arrowView rs).word (.inl x.rid) = x.wd := by
  show ((lookupR rs x.rid).map (·.wd)).getD 0 = x.wd
  rw [lookupR_of_mem hnd hx]; rfl

private lemma view_copy_mem {d : ℕ} {rs : List (RowX d)} (hnd : (rs.map (·.rid)).Nodup)
    {x : RowX d} (hx : x ∈ rs) : (arrowView rs).copy (.inl x.rid) = x.cp := by
  show ((lookupR rs x.rid).map (·.cp)).getD false = x.cp
  rw [lookupR_of_mem hnd hx]; rfl

private lemma outOf_target_inl {d : ℕ} {x : RowX d} {r' : ℕ ⊕ ℕ}
    (h : (∃ tg, outOf x = Probe2A2.Out.demand tg r') ∨ outOf x = Probe2A2.Out.matrix r') :
    ∃ b, r' = .inl b ∧ x.rcv = some b := by
  cases hout : x.out <;> cases hrcv : x.rcv <;> simp [outOf, hout, hrcv] at h
  all_goals exact ⟨_, h.symm, rfl⟩

/-- The five `ConvRows` clauses evaluated at a single source row `r`. -/
private def ConvAt (A : Probe2A2.ArrowData (ℕ ⊕ ℕ) ℕ ℕ) (r : ℕ ⊕ ℕ) : Prop :=
  (∀ s r', A.out r = .demand (.set s) r' → s ≠ A.ownSet r) ∧
  (∀ s r', A.out r = .demand (.set s) r' → A.word r' = A.setWord s) ∧
  (∀ w r', A.out r = .demand (.stretch w) r' → r' = A.carrier w) ∧
  (∀ r', A.out r = .matrix r' → A.word r' ≠ A.word r) ∧
  (∀ b, A.edge r b → A.copy r = A.copy b)

private lemma convAt_of_out_none {A : Probe2A2.ArrowData (ℕ ⊕ ℕ) ℕ ℕ} {r : ℕ ⊕ ℕ}
    (h : A.out r = .none) : ConvAt A r := by
  refine ⟨fun _ _ hr => by simp [h] at hr, fun _ _ hr => by simp [h] at hr,
    fun _ _ hr => by simp [h] at hr, fun _ hr => by simp [h] at hr, fun _ he => ?_⟩
  rcases he with ⟨_, hr⟩ | hr <;> simp [h] at hr

private lemma convRows_iff_forall_convAt {d : ℕ} {rs : List (RowX d)} :
    ConvRows rs ↔ ∀ x ∈ rs, ConvAt (arrowView rs) (.inl x.rid) := by
  constructor
  · intro h x _
    exact ⟨h.1 _, h.2.1 _, h.2.2.1 _, h.2.2.2.1 _, h.2.2.2.2 _⟩
  · intro h
    have hall : ∀ r, ConvAt (arrowView rs) r := by
      rintro (n | w)
      · cases hl : lookupR rs n with
        | none =>
          exact convAt_of_out_none (by show ((lookupR rs n).map outOf).getD .none = .none; simp [hl])
        | some x =>
          have hx : x ∈ rs := List.mem_of_find?_eq_some hl
          have hxn : x.rid = n := by simpa using List.find?_some hl
          subst hxn
          exact h x hx
      · exact convAt_of_out_none rfl
    exact ⟨fun r => (hall r).1, fun r => (hall r).2.1, fun r => (hall r).2.2.1,
      fun r => (hall r).2.2.2.1, fun r => (hall r).2.2.2.2⟩

private lemma convAt_append_left_iff {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hnd : ((rs₁ ++ rs₂).map (·.rid)).Nodup)
    (hwd : ∀ x ∈ rs₁, ∀ y ∈ rs₂, x.wd ≠ y.wd)
    (hrcv₁ : ∀ x ∈ rs₁, ∀ b, x.rcv = some b → ∃ y ∈ rs₁, y.rid = b)
    {x : RowX d} (hx : x ∈ rs₁) :
    ConvAt (arrowView (rs₁ ++ rs₂)) (.inl x.rid) ↔ ConvAt (arrowView rs₁) (.inl x.rid) := by
  have hnd₁ : (rs₁.map (·.rid)).Nodup := (List.nodup_append.mp (List.map_append ▸ hnd)).1
  have hout : (arrowView (rs₁ ++ rs₂)).out (.inl x.rid) = outOf x :=
    view_out_mem hnd (List.mem_append_left _ hx)
  have hout₁ : (arrowView rs₁).out (.inl x.rid) = outOf x := view_out_mem hnd₁ hx
  have hwx : (arrowView (rs₁ ++ rs₂)).word (.inl x.rid) = x.wd :=
    view_word_mem hnd (List.mem_append_left _ hx)
  have hwx₁ : (arrowView rs₁).word (.inl x.rid) = x.wd := view_word_mem hnd₁ hx
  have hcpx : (arrowView (rs₁ ++ rs₂)).copy (.inl x.rid) = x.cp :=
    view_copy_mem hnd (List.mem_append_left _ hx)
  have hcpx₁ : (arrowView rs₁).copy (.inl x.rid) = x.cp := view_copy_mem hnd₁ hx
  unfold ConvAt
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · -- C2
    simp only [hout, hout₁]
    change (∀ s r', outOf x = .demand (.set s) r' → s ≠ (arrowView (rs₁ ++ rs₂)).word (.inl x.rid)) ↔
      (∀ s r', outOf x = .demand (.set s) r' → s ≠ (arrowView rs₁).word (.inl x.rid))
    rw [hwx, hwx₁]
  · -- Land
    refine forall₂_congr fun s r' => ?_
    rw [hout, hout₁]
    refine imp_congr_right fun hox => ?_
    obtain ⟨b, rfl, hxb⟩ := outOf_target_inl (Or.inl ⟨.set s, hox⟩)
    obtain ⟨y, hy, rfl⟩ := hrcv₁ x hx b hxb
    rw [view_word_mem hnd (List.mem_append_left _ hy), view_word_mem hnd₁ hy]
    rfl
  · -- C3
    refine forall₂_congr fun w r' => ?_
    rw [hout, hout₁]
    refine imp_congr_right fun hox => ?_
    obtain ⟨b, rfl, hxb⟩ := outOf_target_inl (Or.inl ⟨.stretch w, hox⟩)
    obtain ⟨y, hy, rfl⟩ := hrcv₁ x hx b hxb
    constructor
    · intro hh
      have hyw : y.wd = w := by
        have hc := arrowView_carrierWord hnd w
        rw [← hh, view_word_mem hnd (List.mem_append_left _ hy)] at hc
        exact hc
      exact hh.trans (carrier_append_left hwd hy hyw)
    · intro hh
      have hyw : y.wd = w := by
        have hc := arrowView_carrierWord hnd₁ w
        rw [← hh, view_word_mem hnd₁ hy] at hc
        exact hc
      exact hh.trans (carrier_append_left hwd hy hyw).symm
  · -- C4
    refine forall_congr' fun r' => ?_
    rw [hout, hout₁]
    refine imp_congr_right fun hox => ?_
    obtain ⟨b, rfl, hxb⟩ := outOf_target_inl (Or.inr hox)
    obtain ⟨y, hy, rfl⟩ := hrcv₁ x hx b hxb
    rw [view_word_mem hnd (List.mem_append_left _ hy), view_word_mem hnd₁ hy, hwx, hwx₁]
  · -- CopyEdge
    refine forall_congr' fun r' => ?_
    simp only [Probe2A2.ArrowData.edge, hout, hout₁]
    refine imp_congr_right fun hox => ?_
    obtain ⟨b, rfl, hxb⟩ := outOf_target_inl hox
    obtain ⟨y, hy, rfl⟩ := hrcv₁ x hx b hxb
    rw [hcpx, hcpx₁, view_copy_mem hnd (List.mem_append_left _ hy), view_copy_mem hnd₁ hy]

private lemma convRows_append_iff {d : ℕ} {rs₁ rs₂ : List (RowX d)}
    (hnd : ((rs₁ ++ rs₂).map (·.rid)).Nodup)
    (hwd : ∀ x ∈ rs₁, ∀ y ∈ rs₂, x.wd ≠ y.wd)
    (hrcv₁ : ∀ x ∈ rs₁, ∀ b, x.rcv = some b → ∃ y ∈ rs₁, y.rid = b)
    (hrcv₂ : ∀ x ∈ rs₂, ∀ b, x.rcv = some b → ∃ y ∈ rs₂, y.rid = b) :
    ConvRows (rs₁ ++ rs₂) ↔ ConvRows rs₁ ∧ ConvRows rs₂ := by
  have hnd' : ((rs₂ ++ rs₁).map (·.rid)).Nodup :=
    (List.perm_append_comm.map _).nodup_iff.mp hnd
  have hcomm := arrowView_append_comm hnd hwd
  rw [convRows_iff_forall_convAt, convRows_iff_forall_convAt, convRows_iff_forall_convAt]
  constructor
  · intro h
    refine ⟨fun x hx => (convAt_append_left_iff hnd hwd hrcv₁ hx).mp (h x (List.mem_append_left _ hx)),
      fun x hx => ?_⟩
    have h2 := h x (List.mem_append_right _ hx)
    rw [hcomm] at h2
    exact (convAt_append_left_iff hnd' (fun a ha b hb => (hwd b hb a ha).symm) hrcv₂ hx).mp h2
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (convAt_append_left_iff hnd hwd hrcv₁ hx).mpr (h1 x hx)
    · rw [hcomm]
      exact (convAt_append_left_iff hnd' (fun a ha b hb => (hwd b hb a ha).symm) hrcv₂ hx).mpr
        (h2 x hx)

/-! ### 3. Main theorem: `valid_union_proof` -/

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- A5 (L2) locality of validity (`packets.md:35`; W-D §3.2; `K.Ok` gives `g ≥ 1`, so marks lie in pads). -/
theorem valid_union_proof (hK : K.Ok) (hU : UnivLocal K Gn t) : NValidUnion K P X Gn Vl := by
  classical
  intro w ρ η R₁ R₂ hsd
  let π : PcT K P X Gn Vl → IRec2 d := fun x => x.1.1
  let filt := (In4 K P X Gn Vl).toIn2.filt (w, ρ) η.1
  let Pi := (In4 K P X Gn Vl).perm (w, ρ)
  -- Every piece record lies in `univ4 K Gn t` and is `WF4`.
  have hmemU : ∀ x : PcT K P X Gn Vl, π x ∈ univ4 K Gn t := by
    intro x
    have hx1 : x.1.1 ∈ ((In4 K P X Gn Vl).pieceSet4 K t).filter
        (fun I => I.base.cost K.toV1 ≤ K.Hc) := (mem_product.mp x.2).1
    have hx2 : x.1.1 ∈ (In4 K P X Gn Vl).pieceSet4 K t := (mem_filter.mp hx1).1
    exact (mem_filter.mp hx2).1
  have hWF : ∀ x : PcT K P X Gn Vl, WF4 K t (π x) := fun x => (mem_univ4 (hmemU x)).2
  -- Support disjointness at the ℕ level.
  have hsupp : ∀ i ∈ R₁, ∀ j ∈ R₂,
      Disjoint ((π i).base.supp K.toV1) ((π j).base.supp K.toV1) :=
    fun i hi j hj => disjoint_of_siteSet (hsd i hi j hj)
  -- Cross-disjointness facts between `R₁` and `R₂`.
  have hRdisj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨p, hp⟩ := pad_nonempty4 (K := K) (hWF i).2.2.1
    exact Finset.disjoint_left.mp (hsupp i hi₁ i hi₂)
      (pad_subset_supp K.toV1 _ hp) (pad_subset_supp K.toV1 _ hp)
  have hpadX : ∀ i ∈ R₁, ∀ j ∈ R₂,
      Disjoint ((π i).base.pad K.toV1) ((π j).base.pad K.toV1) :=
    fun i hi j hj => (hsupp i hi j hj).mono (pad_subset_supp K.toV1 _) (pad_subset_supp K.toV1 _)
  have hmk_sub : ∀ x : PcT K P X Gn Vl, (π x).base.marks ⊆ (π x).base.supp K.toV1 :=
    fun x => subset_trans (marks_subset_pad hK hU (hmemU x)) (pad_subset_supp K.toV1 _)
  have hfb_sub : ∀ x : PcT K P X Gn Vl, (π x).base.forb ⊆ (π x).base.supp K.toV1 :=
    fun x => subset_trans (forb_subset_wins _) (wins_subset_supp K.toV1 _)
  have hwd_sub : ∀ x : PcT K P X Gn Vl, (π x).words ⊆ (π x).base.supp K.toV1 :=
    fun x => subset_trans (words_subset_marks (hWF x)) (hmk_sub x)
  have hmfX₁₂ : ∀ i ∈ R₁, ∀ j ∈ R₂, Disjoint (π j).base.marks (π i).base.forb :=
    fun i hi j hj => (hsupp i hi j hj).symm.mono (hmk_sub j) (hfb_sub i)
  have hmfX₂₁ : ∀ i ∈ R₁, ∀ j ∈ R₂, Disjoint (π i).base.marks (π j).base.forb :=
    fun i hi j hj => (hsupp i hi j hj).mono (hmk_sub i) (hfb_sub j)
  have hnoArr₁₂ : ∀ i ∈ R₁, ∀ j ∈ R₂, (π j).base.tmark ∉ (π i).base.tgts :=
    fun i hi j hj ht => Finset.disjoint_left.mp (hsupp i hi j hj)
      (tgts_subset_supp K.toV1 _ ht) (hmk_sub j (mem_insert_self _ _))
  have hnoArr₂₁ : ∀ i ∈ R₁, ∀ j ∈ R₂, (π i).base.tmark ∉ (π j).base.tgts :=
    fun i hi j hj ht => Finset.disjoint_left.mp (hsupp i hi j hj)
      (hmk_sub i (mem_insert_self _ _)) (tgts_subset_supp K.toV1 _ ht)
  have htmkX : ∀ i ∈ R₁, ∀ j ∈ R₂, (π i).base.tmark ≠ (π j).base.tmark :=
    fun i hi j hj heq => Finset.disjoint_left.mp (hsupp i hi j hj)
      (hmk_sub i (mem_insert_self _ _)) (heq ▸ hmk_sub j (mem_insert_self _ _))
  have hridX : ∀ i ∈ R₁, ∀ j ∈ R₂, Disjoint (π i).rids.toFinset (π j).rids.toFinset :=
    fun i hi j hj => hU.2 (π i) (hmemU i) (π j) (hmemU j) (hpadX i hi j hj)
  have hwdX : ∀ i ∈ R₁, ∀ j ∈ R₂, Disjoint (π i).words (π j).words :=
    fun i hi j hj => (hsupp i hi j hj).mono (hwd_sub i) (hwd_sub j)
  -- Block permutation `(R₁ ∪ R₂).toList ~ R₁.toList ++ R₂.toList`.
  have hperm : (R₁ ∪ R₂).toList.Perm (R₁.toList ++ R₂.toList) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).mpr fun x => ?_
    · rw [List.nodup_append]
      refine ⟨nodup_toList _, nodup_toList _, fun a ha b hb hab => ?_⟩
      subst hab
      exact Finset.disjoint_left.mp hRdisj (mem_toList.mp ha) (mem_toList.mp hb)
    · simp only [mem_toList, mem_union, List.mem_append]
  -- Helper: Clause 11 on `R` implies receiving rows stay inside `rowsOf π R`.
  have mk_hrcv : ∀ R : Finset (PcT K P X Gn Vl),
      (∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ r' : ℕ, q.2.rcv = some r' →
        ∃ j ∈ R, r' ∈ (π j).rids ∧ q.1.tgt = some (π j).base.tmark) →
      ∀ x ∈ rowsOf π R, ∀ b, x.rcv = some b → ∃ y ∈ rowsOf π R, y.rid = b := by
    intro R h11 x hx b hxb
    obtain ⟨i, hi, hxi⟩ := mem_rowsOf.mp hx
    obtain ⟨r, -, hq⟩ := N2.ArrView.exists_row_of_rx (hWF i).1 hxi
    obtain ⟨j, hj, hbj, -⟩ := h11 i hi (r, x) hq b hxb
    obtain ⟨y, hyj, hyr⟩ := List.mem_map.mp hbj
    exact ⟨y, mem_rowsOf.mpr ⟨j, hj, hyj⟩, hyr⟩
  -- Helper: cross-words of `rowsOf π R₁` and `rowsOf π R₂` are disjoint.
  have hwdRows : ∀ x ∈ rowsOf π R₁, ∀ y ∈ rowsOf π R₂, x.wd ≠ y.wd := by
    intro x hx y hy hxy
    obtain ⟨i, hi, hxi⟩ := mem_rowsOf.mp hx
    obtain ⟨j, hj, hyj⟩ := mem_rowsOf.mp hy
    have hxw : x.wd ∈ (π i).words := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hxi, rfl⟩)
    have hyw : y.wd ∈ (π j).words := List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hyj, rfl⟩)
    exact Finset.disjoint_left.mp (hwdX i hi j hj) hxw (hxy ▸ hyw)
  -- Helper: `arrowView (rowsOf π (R₁ ∪ R₂)) = arrowView (rowsOf π R₁ ++ rowsOf π R₂)` under clauses 7,8,9.
  have hview_eq :
      (∀ i ∈ R₁ ∪ R₂, (π i).rids.Nodup) →
      (∀ i ∈ R₁ ∪ R₂, ∀ j ∈ R₁ ∪ R₂, i ≠ j → Disjoint (π i).rids.toFinset (π j).rids.toFinset) →
      (∀ i ∈ R₁ ∪ R₂, ∀ j ∈ R₁ ∪ R₂, i ≠ j → Disjoint (π i).words (π j).words) →
      arrowView (rowsOf π (R₁ ∪ R₂)) = arrowView (rowsOf π R₁ ++ rowsOf π R₂) := by
    intro h7 h8 h9
    have hrid : ((rowsOf π (R₁ ∪ R₂)).map (·.rid)).Nodup := rowsOf_nodup h7 h8
    have hwdB : ∀ i ∈ (R₁ ∪ R₂).toList, ∀ j ∈ (R₁ ∪ R₂).toList, i ≠ j →
        ∀ x ∈ (π i).rx, ∀ y ∈ (π j).rx, x.wd ≠ y.wd := by
      intro i hi j hj hij x hx y hy hxy
      exact Finset.disjoint_left.mp (h9 i (mem_toList.mp hi) j (mem_toList.mp hj) hij)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
        (hxy ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩))
    have h := arrowView_perm_blocks (fun i => (π i).rx) hperm (nodup_toList _) hrid hwdB
    simpa only [rowsOf, List.flatMap_append] using h
  -- Main equivalence.
  show ValidR4 K π filt Pi (R₁ ∪ R₂) ↔ ValidR4 K π filt Pi R₁ ∧ ValidR4 K π filt Pi R₂
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hself, hobs⟩
    have hsub₁ : R₁ ⊆ R₁ ∪ R₂ := subset_union_left
    have hsub₂ : R₂ ⊆ R₁ ∪ R₂ := subset_union_right
    have h11₁ : ∀ i ∈ R₁, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ r' : ℕ, q.2.rcv = some r' →
        ∃ j ∈ R₁, r' ∈ (π j).rids ∧ q.1.tgt = some (π j).base.tmark := by
      intro i hi q hq r' hr'
      obtain ⟨j, hj, hrj, htj⟩ := h11 i (hsub₁ hi) q hq r' hr'
      rcases mem_union.mp hj with hj₁ | hj₂
      · exact ⟨j, hj₁, hrj, htj⟩
      · exfalso
        have htgt : (π j).base.tmark ∈ (π i).base.tgts := by
          unfold IRec.tgts
          exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htj⟩)
        exact hnoArr₁₂ i hi j hj₂ htgt
    have h11₂ : ∀ i ∈ R₂, ∀ q ∈ (π i).base.rows.zip (π i).rx, ∀ r' : ℕ, q.2.rcv = some r' →
        ∃ j ∈ R₂, r' ∈ (π j).rids ∧ q.1.tgt = some (π j).base.tmark := by
      intro i hi q hq r' hr'
      obtain ⟨j, hj, hrj, htj⟩ := h11 i (hsub₂ hi) q hq r' hr'
      rcases mem_union.mp hj with hj₁ | hj₂
      · exfalso
        have htgt : (π j).base.tmark ∈ (π i).base.tgts := by
          unfold IRec.tgts
          exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htj⟩)
        exact hnoArr₂₁ j hj₁ i hi htgt
      · exact ⟨j, hj₂, hrj, htj⟩
    have hndApp : (((rowsOf π R₁ ++ rowsOf π R₂)).map (·.rid)).Nodup := by
      have hp : (rowsOf π (R₁ ∪ R₂)).Perm (rowsOf π R₁ ++ rowsOf π R₂) := by
        simpa only [rowsOf, List.flatMap_append] using
          hperm.flatMap (f := fun i => (π i).rx) (fun _ _ => List.Perm.refl _)
      exact (hp.map _).nodup_iff.mp (rowsOf_nodup h7 h8)
    have hconvApp : ConvRows (rowsOf π R₁ ++ rowsOf π R₂) := by
      unfold ConvRows at h13 ⊢
      rwa [← hview_eq h7 h8 h9]
    obtain ⟨hc₁, hc₂⟩ :=
      (convRows_append_iff hndApp hwdRows (mk_hrcv R₁ h11₁) (mk_hrcv R₂ h11₂)).mp hconvApp
    refine ⟨⟨⟨fun i hi j hj => h1 i (hsub₁ hi) j (hsub₁ hj),
      fun i hi j hj => h2 i (hsub₁ hi) j (hsub₁ hj),
      fun i hi => h3 i (hsub₁ hi),
      fun i hi a ha => by
        obtain ⟨j, hj, hjm⟩ := h4 i (hsub₁ hi) a ha
        rcases mem_union.mp hj with hj₁ | hj₂
        · exact ⟨j, hj₁, hjm⟩
        · exact absurd (hjm ▸ ha) (hnoArr₁₂ i hi j hj₂),
      fun i hi himp => by
        obtain ⟨j, hj, hjt⟩ := h5 i (hsub₁ hi) himp
        rcases mem_union.mp hj with hj₁ | hj₂
        · exact ⟨j, hj₁, hjt⟩
        · exact absurd hjt (hnoArr₂₁ i hi j hj₂),
      fun i hi j hj => h6 i (hsub₁ hi) j (hsub₁ hj),
      fun i hi => h7 i (hsub₁ hi),
      fun i hi j hj => h8 i (hsub₁ hi) j (hsub₁ hj),
      fun i hi j hj => h9 i (hsub₁ hi) j (hsub₁ hj),
      fun i hi j hj => h10 i (hsub₁ hi) j (hsub₁ hj),
      h11₁,
      fun i hi q hq j hj => h12 i (hsub₁ hi) q hq j (hsub₁ hj),
      hc₁⟩,
      fun i hi => hself i (hsub₁ hi), fun i hi => hobs i (hsub₁ hi)⟩,
      ⟨⟨fun i hi j hj => h1 i (hsub₂ hi) j (hsub₂ hj),
      fun i hi j hj => h2 i (hsub₂ hi) j (hsub₂ hj),
      fun i hi => h3 i (hsub₂ hi),
      fun i hi a ha => by
        obtain ⟨j, hj, hjm⟩ := h4 i (hsub₂ hi) a ha
        rcases mem_union.mp hj with hj₁ | hj₂
        · exact absurd (hjm ▸ ha) (hnoArr₂₁ j hj₁ i hi)
        · exact ⟨j, hj₂, hjm⟩,
      fun i hi himp => by
        obtain ⟨j, hj, hjt⟩ := h5 i (hsub₂ hi) himp
        rcases mem_union.mp hj with hj₁ | hj₂
        · exact absurd hjt (hnoArr₁₂ j hj₁ i hi)
        · exact ⟨j, hj₂, hjt⟩,
      fun i hi j hj => h6 i (hsub₂ hi) j (hsub₂ hj),
      fun i hi => h7 i (hsub₂ hi),
      fun i hi j hj => h8 i (hsub₂ hi) j (hsub₂ hj),
      fun i hi j hj => h9 i (hsub₂ hi) j (hsub₂ hj),
      fun i hi j hj => h10 i (hsub₂ hi) j (hsub₂ hj),
      h11₂,
      fun i hi q hq j hj => h12 i (hsub₂ hi) q hq j (hsub₂ hj),
      hc₂⟩,
      fun i hi => hself i (hsub₂ hi), fun i hi => hobs i (hsub₂ hi)⟩⟩
  · rintro ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, aself, aobs⟩,
      ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩, bself, bobs⟩⟩
    have h7 : ∀ i ∈ R₁ ∪ R₂, (π i).rids.Nodup := by
      intro i hi; rcases mem_union.mp hi with hi | hi; exact a7 i hi; exact b7 i hi
    have h8 : ∀ i ∈ R₁ ∪ R₂, ∀ j ∈ R₁ ∪ R₂, i ≠ j →
        Disjoint (π i).rids.toFinset (π j).rids.toFinset := by
      intro i hi j hj hij
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a8 i hi j hj hij
      · exact hridX i hi j hj
      · exact (hridX j hj i hi).symm
      · exact b8 i hi j hj hij
    have h9 : ∀ i ∈ R₁ ∪ R₂, ∀ j ∈ R₁ ∪ R₂, i ≠ j → Disjoint (π i).words (π j).words := by
      intro i hi j hj hij
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a9 i hi j hj hij
      · exact hwdX i hi j hj
      · exact (hwdX j hj i hi).symm
      · exact b9 i hi j hj hij
    have hndApp : (((rowsOf π R₁ ++ rowsOf π R₂)).map (·.rid)).Nodup := by
      have hp : (rowsOf π (R₁ ∪ R₂)).Perm (rowsOf π R₁ ++ rowsOf π R₂) := by
        simpa only [rowsOf, List.flatMap_append] using
          hperm.flatMap (f := fun i => (π i).rx) (fun _ _ => List.Perm.refl _)
      exact (hp.map _).nodup_iff.mp (rowsOf_nodup h7 h8)
    have hconv : ConvRows (rowsOf π (R₁ ∪ R₂)) := by
      unfold ConvRows
      rw [hview_eq h7 h8 h9]
      exact (convRows_append_iff hndApp hwdRows (mk_hrcv R₁ a11) (mk_hrcv R₂ b11)).mpr ⟨a13, b13⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, h7, h8, h9, ?_, ?_, ?_, hconv⟩, ?_, ?_⟩
    · -- Clause 1: pad disjoint
      intro i hi j hj hij
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a1 i hi j hj hij
      · exact hpadX i hi j hj
      · exact (hpadX j hj i hi).symm
      · exact b1 i hi j hj hij
    · -- Clause 2: marks vs forb
      intro i hi j hj
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a2 i hi j hj
      · exact hmfX₁₂ i hi j hj
      · exact hmfX₂₁ j hj i hi
      · exact b2 i hi j hj
    · -- Clause 3: tgt.isSome
      intro i hi; rcases mem_union.mp hi with hi | hi; exact a3 i hi; exact b3 i hi
    · -- Clause 4: arrow target exists
      intro i hi a ha
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨j, hj, hjm⟩ := a4 i hi a ha; exact ⟨j, mem_union_left _ hj, hjm⟩
      · obtain ⟨j, hj, hjm⟩ := b4 i hi a ha; exact ⟨j, mem_union_right _ hj, hjm⟩
    · -- Clause 5: implicit has incoming arrow
      intro i hi himp
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨j, hj, hjt⟩ := a5 i hi himp; exact ⟨j, mem_union_left _ hj, hjt⟩
      · obtain ⟨j, hj, hjt⟩ := b5 i hi himp; exact ⟨j, mem_union_right _ hj, hjt⟩
    · -- Clause 6: filt
      intro i hi j hj hcond
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a6 i hi j hj hcond
      · exfalso
        rcases hcond with rfl | ht
        · exact Finset.disjoint_left.mp hRdisj hi hj
        · exact hnoArr₁₂ i hi j hj ht
      · exfalso
        rcases hcond with rfl | ht
        · exact Finset.disjoint_left.mp hRdisj hj hi
        · exact hnoArr₂₁ j hj i hi ht
      · exact b6 i hi j hj hcond
    · -- Clause 10: distinct tmark
      intro i hi j hj heq
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a10 i hi j hj heq
      · exact absurd heq (htmkX i hi j hj)
      · exact absurd heq.symm (htmkX j hj i hi)
      · exact b10 i hi j hj heq
    · -- Clause 11: receiving row in target record
      intro i hi q hq r' hr'
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨j, hj, h1, h2⟩ := a11 i hi q hq r' hr'; exact ⟨j, mem_union_left _ hj, h1, h2⟩
      · obtain ⟨j, hj, h1, h2⟩ := b11 i hi q hq r' hr'; exact ⟨j, mem_union_right _ hj, h1, h2⟩
    · -- Clause 12: wall demand iff target is wall
      intro i hi q hq j hj htj
      rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
      · exact a12 i hi q hq j hj htj
      · exfalso
        have htgt : (π j).base.tmark ∈ (π i).base.tgts := by
          unfold IRec.tgts
          exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htj⟩)
        exact hnoArr₁₂ i hi j hj htgt
      · exfalso
        have htgt : (π j).base.tmark ∈ (π i).base.tgts := by
          unfold IRec.tgts
          exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q.1, (List.of_mem_zip hq).1, htj⟩)
        exact hnoArr₂₁ j hj i hi htgt
      · exact b12 i hi q hq j hj htj
    · -- SelfNarrow
      intro i hi; rcases mem_union.mp hi with hi | hi; exact aself i hi; exact bself i hi
    · -- ObsTests4
      intro i hi; rcases mem_union.mp hi with hi | hi; exact aobs i hi; exact bobs i hi

end Inst

end CritFPTAS.RD4V4
