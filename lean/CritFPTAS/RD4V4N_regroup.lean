import CritFPTAS.RD4V4Lib

/-!
# Proof of node `regroup`, v4 (`RD4V4N_regroup`; port of the v3 proof `RD4LN_regroup`, sorry-free)

Source: `packets.md:108`; `SCPhi2Read.lean:86` (`xImpKey`); `SCPhi4Valid.lean:409` (`pdCore`);
`SCPhi2Place.lean:581, 602` (`ValidR2`, `rowsOf_nodup`, `lookupR_of_mem`); `RD4V4Lib` (`wf4_of_pieceSet4`, `name_facts`);
`SCPhi2Read.lean:46` (`IRec2.pad_eq_key`); `d6phi2N_valid_z12_disjoint.lean:31` (`N2.pad_nonempty`).
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-! ### 1. Block-permutation invariance of `arrowView` and image transport of `ValidR4` -/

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

private lemma arrowView_perm_blocks {ι : Type*} {d : ℕ} (f : ι → List (RowX d))
    {l₁ l₂ : List ι} (hp : l₁.Perm l₂) (hnd : l₁.Nodup)
    (hrid : ((l₁.flatMap f).map (·.rid)).Nodup)
    (hwd : ∀ i ∈ l₁, ∀ j ∈ l₁, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x.wd ≠ y.wd) :
    arrowView (l₁.flatMap f) = arrowView (l₂.flatMap f) := by
  have hl := lookupR_perm (hp.flatMap fun _ _ => List.Perm.refl _) hrid
  have hf := firstOfWord_perm_blocks f hp hnd hwd
  have hvw : viewWord (l₁.flatMap f) = viewWord (l₂.flatMap f) := by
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

private lemma nodup_map_of_injOn {α β : Type*} {l : List α} {f : α → β} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨ha, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndt fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
    intro hmem
    obtain ⟨y, hy, hyf⟩ := List.mem_map.mp hmem
    exact ha (hinj y (List.mem_cons_of_mem _ hy) a List.mem_cons_self hyf ▸ hy)

private lemma arrowView_rowsOf_image {ι : Type*} [DecidableEq ι] {d : ℕ} (π : ι → IRec2 d)
    {Rp : Finset ι} (hinj : Set.InjOn π Rp)
    (h1 : ∀ x ∈ Rp, (π x).rids.Nodup)
    (h2 : ∀ x ∈ Rp, ∀ y ∈ Rp, x ≠ y → Disjoint (π x).rids.toFinset (π y).rids.toFinset)
    (h3 : ∀ x ∈ Rp, ∀ y ∈ Rp, x ≠ y → Disjoint (π x).words (π y).words) :
    arrowView (rowsOf π Rp) = arrowView (rowsOf id (Rp.image π)) := by
  have hrow₁ : rowsOf π Rp = (Rp.toList.map π).flatMap (·.rx) := by
    unfold rowsOf
    rw [List.flatMap_map]
  have hrow₂ : rowsOf id (Rp.image π) = (Rp.image π).toList.flatMap (·.rx) := rfl
  have hnd₁ : (Rp.toList.map π).Nodup :=
    nodup_map_of_injOn (Finset.nodup_toList Rp) fun x hx y hy =>
      hinj (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)
  have hnd₂ : (Rp.image π).toList.Nodup := Finset.nodup_toList _
  have hperm : (Rp.toList.map π).Perm (Rp.image π).toList := by
    rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
    intro I
    simp [Finset.mem_image]
  have hrid : (((Rp.toList.map π).flatMap (·.rx)).map (·.rid)).Nodup := by
    rw [← hrow₁]
    exact rowsOf_nodup h1 h2
  have hwd : ∀ I ∈ Rp.toList.map π, ∀ J ∈ Rp.toList.map π, I ≠ J →
      ∀ r₁ ∈ I.rx, ∀ r₂ ∈ J.rx, r₁.wd ≠ r₂.wd := by
    intro I hI J hJ hIJ r₁ hr₁ r₂ hr₂ hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hI
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hJ
    have hxy : x ≠ y := fun h => hIJ (congrArg π h)
    have hd := h3 x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy) hxy
    have h1w : r₁.wd ∈ (π x).words := List.mem_toFinset.mpr (List.mem_map_of_mem hr₁)
    have h2w : r₁.wd ∈ (π y).words := hw ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hr₂)
    exact Finset.disjoint_left.mp hd h1w h2w
  rw [hrow₁, hrow₂]
  exact arrowView_perm_blocks (·.rx) hperm hnd₁ hrid hwd

private lemma validR2_iff_image {ι : Type*} [DecidableEq ι] {d : ℕ} {K : PhiConst2}
    {π : ι → IRec2 d} {filt : IRec2 d → IRec2 d → Prop} {Rp : Finset ι} (hinj : Set.InjOn π Rp) :
    ValidR2 K π filt Rp ↔ ValidR2 K id filt (Rp.image π) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have hconv : ConvRows (rowsOf id (Rp.image π)) := by
      unfold ConvRows at h13 ⊢
      rwa [← arrowView_rowsOf_image π hinj h7 h8 h9]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hconv⟩
    · intro I hI J hJ hIJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h1 x hx y hy fun h => hIJ (congrArg π h)
    · intro I hI J hJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h2 x hx y hy
    · intro I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact h3 x hx
    · intro I hI a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, hm⟩ := h4 x hx a ha
      exact ⟨π y, mem_image_of_mem π hy, hm⟩
    · intro I hI hs
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, ht⟩ := h5 x hx hs
      exact ⟨π y, mem_image_of_mem π hy, ht⟩
    · intro I hI J hJ hor
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h6 x hx y hy (hor.imp (fun h => hinj hx hy h) id)
    · intro I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact h7 x hx
    · intro I hI J hJ hIJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h8 x hx y hy fun h => hIJ (congrArg π h)
    · intro I hI J hJ hIJ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h9 x hx y hy fun h => hIJ (congrArg π h)
    · intro I hI J hJ hm
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact congrArg π (h10 x hx y hy hm)
    · intro I hI q hq r' hr'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, hry, hty⟩ := h11 x hx q hq r' hr'
      exact ⟨π y, mem_image_of_mem π hy, hry, hty⟩
    · intro I hI q hq J hJ ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact h12 x hx q hq y hy ht
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have h7' : ∀ x ∈ Rp, (π x).rids.Nodup := fun x hx => h7 (π x) (mem_image_of_mem π hx)
    have h8' : ∀ x ∈ Rp, ∀ y ∈ Rp, x ≠ y → Disjoint (π x).rids.toFinset (π y).rids.toFinset :=
      fun x hx y hy hxy => h8 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
        (fun h => hxy (hinj hx hy h))
    have h9' : ∀ x ∈ Rp, ∀ y ∈ Rp, x ≠ y → Disjoint (π x).words (π y).words :=
      fun x hx y hy hxy => h9 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
        (fun h => hxy (hinj hx hy h))
    have hconv : ConvRows (rowsOf π Rp) := by
      unfold ConvRows at h13 ⊢
      rwa [arrowView_rowsOf_image π hinj h7' h8' h9']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h7', h8', h9', ?_, ?_, ?_, hconv⟩
    · exact fun x hx y hy hxy => h1 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
        (fun h => hxy (hinj hx hy h))
    · exact fun x hx y hy => h2 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
    · exact fun x hx => h3 (π x) (mem_image_of_mem π hx)
    · intro x hx a ha
      obtain ⟨J, hJ, hm⟩ := h4 (π x) (mem_image_of_mem π hx) a ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact ⟨y, hy, hm⟩
    · intro x hx hs
      obtain ⟨J, hJ, ht⟩ := h5 (π x) (mem_image_of_mem π hx) hs
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact ⟨y, hy, ht⟩
    · exact fun x hx y hy hor => h6 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
        (hor.imp (congrArg π) id)
    · exact fun x hx y hy hm =>
        hinj hx hy (h10 (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy) hm)
    · intro x hx q hq r' hr'
      obtain ⟨J, hJ, hrJ, htJ⟩ := h11 (π x) (mem_image_of_mem π hx) q hq r' hr'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hJ
      exact ⟨y, hy, hrJ, htJ⟩
    · exact fun x hx q hq y hy ht =>
        h12 (π x) (mem_image_of_mem π hx) q hq (π y) (mem_image_of_mem π hy) ht

private lemma validR4_iff_image {ι : Type*} [DecidableEq ι] {d : ℕ} {K : PhiConst2}
    {π : ι → IRec2 d} {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ} {Rp : Finset ι}
    (hinj : Set.InjOn π Rp) :
    ValidR4 K π filt Pi Rp ↔ ValidR4 K id filt Pi (Rp.image π) := by
  refine and_congr (validR2_iff_image hinj) (and_congr ?_ ?_)
  · constructor
    · intro h I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact h x hx
    · exact fun h x hx => h (π x) (mem_image_of_mem π hx)
  · constructor
    · intro h I hI
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hI
      exact h x hx
    · exact fun h x hx => h (π x) (mem_image_of_mem π hx)

/-! ### 2. Generic fiber-product regrouping lemma -/

open Classical in
private lemma prod_sum_fiber {α β R : Type*} [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (U : Finset α) (φ : α → β) (w : α → R) (S : Finset β) :
    (∏ b ∈ S, ∑ a ∈ U.filter (fun a => φ a = b), w a) =
      ∑ T ∈ U.powerset.filter (fun T : Finset α => Set.InjOn φ (T : Set α) ∧ T.image φ = S),
        ∏ a ∈ T, w a := by
  classical
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun f _ => S.attach.image fun b => f b.1 b.2) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_pi] at hf
    have hfa : ∀ b : {b // b ∈ S}, f b.1 b.2 ∈ U ∧ φ (f b.1 b.2) = b.1 :=
      fun b => Finset.mem_filter.mp (hf b.1 b.2)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
      exact (hfa b).1
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨b₁, -, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨b₂, -, rfl⟩ := Finset.mem_image.mp ha₂
      have hb : b₁ = b₂ := Subtype.ext ((hfa b₁).2.symm.trans (heq.trans (hfa b₂).2))
      subst hb
      rfl
    · ext b
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩
        rw [(hfa ⟨b', hb'⟩).2]
        exact hb'
      · intro hb
        exact ⟨f b hb, ⟨b, hb, rfl⟩, (hfa ⟨b, hb⟩).2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_pi] at hf₁ hf₂
    funext b hb
    have h1 : f₁ b hb ∈ S.attach.image fun x => f₁ x.1 x.2 :=
      Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩
    rw [heq] at h1
    obtain ⟨⟨b', hb'⟩, -, h2⟩ := Finset.mem_image.mp h1
    have hφ1 : φ (f₁ b hb) = b := (Finset.mem_filter.mp (hf₁ b hb)).2
    have hφ2 : φ (f₂ b' hb') = b' := (Finset.mem_filter.mp (hf₂ b' hb')).2
    have hbb : b' = b := hφ2.symm.trans ((congrArg φ h2).trans hφ1)
    subst hbb
    exact h2.symm
  · intro T hT
    obtain ⟨hTU, hinj, him⟩ := Finset.mem_filter.mp hT
    rw [Finset.mem_powerset] at hTU
    have hex : ∀ b ∈ S, ∃ a ∈ T, φ a = b := fun b hb => Finset.mem_image.mp (him.symm ▸ hb)
    refine ⟨fun b hb => Classical.choose (hex b hb), ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro b hb
      obtain ⟨haT, hφ⟩ := Classical.choose_spec (hex b hb)
      exact Finset.mem_filter.mpr ⟨hTU haT, hφ⟩
    · ext a
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact (Classical.choose_spec (hex b hb)).1
      · intro haT
        have hbS : φ a ∈ S := him ▸ Finset.mem_image_of_mem φ haT
        obtain ⟨hcT, hcφ⟩ := Classical.choose_spec (hex (φ a) hbS)
        exact ⟨φ a, hbS, hinj hcT haT hcφ⟩
  · intro f hf
    rw [Finset.mem_pi] at hf
    symm
    refine Finset.prod_image fun b₁ _ b₂ _ heq => ?_
    have h1 : φ (f b₁.1 b₁.2) = b₁.1 := (Finset.mem_filter.mp (hf b₁.1 b₁.2)).2
    have h2 : φ (f b₂.1 b₂.2) = b₂.1 := (Finset.mem_filter.mp (hf b₂.1 b₂.2)).2
    exact Subtype.ext (h1.symm.trans ((congrArg φ heq).trans h2))

/-! ### 3. Main proof of `regroup` -/

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

private lemma wf_of_pieceSet {I : IRec2 d} (hI : I ∈ (In4 K P X Gn Vl).pieceSet4 K t) :
    WF4 K t I :=
  wf4_of_pieceSet4 hI

private lemma wf_of_nameRecR {J : IRec2 d} (hJ : J ∈ (In4 K P X Gn Vl).nameRecR4 K t) :
    WF2 K t J :=
  (name_facts (nameSet4_of_nameRecR4 hJ)).2.2.2.1

private lemma forbidsR_iff_forbidsKey {I J : IRec2 d} (hJ : J ∈ (In4 K P X Gn Vl).nameRecR4 K t) :
    ForbidsR K.toV1 I.base J.base ↔ ForbidsKey K I.base (J.key K) := by
  have hWF := wf_of_nameRecR K P X Gn Vl hJ
  unfold ForbidsR ForbidsKey
  rw [IRec2.pad_eq_key K J hWF.2.1]
  rfl

private lemma permForbR_iff_key {obs : Finset ℕ} {J : IRec2 d}
    (hJ : J ∈ (In4 K P X Gn Vl).nameRecR4 K t) :
    PermForbR K.toV1 obs J.base ↔ ¬ Disjoint (J.key K).padPos obs := by
  have hWF := wf_of_nameRecR K P X Gn Vl hJ
  unfold PermForbR
  rw [IRec2.pad_eq_key K J hWF.2.1]

/-- D5 (`packets.md:108`; `SCPhi2Read.lean:86`). -/
theorem regroup_proof : NRegroup K P X Gn Vl := by
  classical
  intro p η a
  let P0 : Finset (IRec2 d) := ((In4 K P X Gn Vl).pieceSet4 K t).filter fun I =>
    I.base.cost K.toV1 ≤ K.Hc
  let D0 : Finset (IRec2 d) := (In4 K P X Gn Vl).nameRecR4 K t
  let filt : IRec2 d → IRec2 d → Prop := (In4 K P X Gn Vl).toIn2.filt p η
  let Pi : Finset ℕ := (In4 K P X Gn Vl).perm p
  let obs : Finset ℕ := (In4 K P X Gn Vl).obs4 K p
  let π : PcT K P X Gn Vl → IRec2 d := fun x => x.1.1
  let wR : IRec2 d → ℕ → RPol := fun I b => (In4 K P X Gn Vl).toIn2.wRet K p I b η a
  let xImp : NameKey d → RPol := fun k => (In4 K P X Gn Vl).xImpKey4 K t p η a k
  let DValid : Finset (IRec2 d) → Finset (IRec2 d) → Prop := fun R D =>
    (D : Set (IRec2 d)).Pairwise (fun J₁ J₂ => Disjoint (J₁.base.pad K.toV1) (J₂.base.pad K.toV1)) ∧
    ∀ J ∈ D, ¬ (PermForbR K.toV1 obs J.base ∨ ∃ I ∈ R, ForbidsR K.toV1 I.base J.base)
  let NValid : Finset (IRec2 d) → Finset (NmT K P X Gn Vl) → Prop := fun R Np =>
    (Np : Set (NmT K P X Gn Vl)).Pairwise (fun n₁ n₂ => Disjoint n₁.1.padPos n₂.1.padPos) ∧
    ∀ n ∈ Np, ¬ (¬ Disjoint n.1.padPos obs ∨ ∃ I ∈ R, ForbidsKey K I.base n.1)
  let toNm : Finset (IRec2 d) → Finset (NmT K P X Gn Vl) := fun D =>
    univ.filter fun n => n.1 ∈ D.image (IRec2.key K)
  have hmem_pieceSetR : ∀ {I : IRec2 d} {b : ℕ}, I ∈ P0 → b ∈ range (K.Hc + 1) →
      (I, b) ∈ (In4 K P X Gn Vl).pieceSetR4 K t := by
    intro I b hI hb
    unfold PhiIn4.pieceSetR4
    rw [Finset.mem_product]
    refine ⟨?_, hb⟩
    rw [Finset.mem_filter] at hI ⊢
    exact hI
  have hfst_pieceSetR : ∀ x : PcT K P X Gn Vl, x.1.1 ∈ P0 := by
    intro x
    have hx := x.2
    unfold PhiIn4.pieceSetR4 at hx
    have h1 := (Finset.mem_product.mp hx).1
    rw [Finset.mem_filter] at h1 ⊢
    exact h1
  have hsnd_pieceSetR : ∀ x : PcT K P X Gn Vl, x.1.2 ∈ range (K.Hc + 1) := by
    intro x
    have hx := x.2
    unfold PhiIn4.pieceSetR4 at hx
    exact (Finset.mem_product.mp hx).2
  -- Step 1: `ValidR4` on `PcT` forces injectivity of `π` (equal records have overlapping nonempty pads).
  have hRp_inj : ∀ Rp : Finset (PcT K P X Gn Vl),
      ValidR4 K π filt Pi Rp → Set.InjOn π (Rp : Set (PcT K P X Gn Vl)) := by
    intro Rp hV x hx y hy hxy
    by_contra hne
    have hd := hV.1.1 x hx y hy hne
    have hxP : x.1.1 ∈ (In4 K P X Gn Vl).pieceSet4 K t :=
      (Finset.mem_filter.mp (hfst_pieceSetR x)).1
    obtain ⟨z, hz⟩ := pad_nonempty4 (K := K) (wf_of_pieceSet K P X Gn Vl hxP).2.2.1
    exact Finset.disjoint_left.mp hd hz (hxy ▸ hz)
  -- Step 2: `DValid` on `D ⊆ D0` splits into key-injectivity and `NValid` on `toNm D`.
  have htoNm_iff : ∀ {D : Finset (IRec2 d)}, D ⊆ D0 → ∀ Np : Finset (NmT K P X Gn Vl),
      D.image (IRec2.key K) = Np.image Subtype.val ↔ toNm D = Np := by
    intro D hD Np
    constructor
    · intro heq
      ext n
      simp only [toNm, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq, Finset.mem_image]
      exact ⟨fun ⟨m, hm, hmn⟩ => Subtype.ext hmn ▸ hm, fun hn => ⟨n, hn, rfl⟩⟩
    · intro heq
      ext k
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨J, hJD, rfl⟩
        have hkN : J.key K ∈ (In4 K P X Gn Vl).nameSetR4 K t :=
          Finset.mem_image_of_mem _ (hD hJD)
        refine ⟨⟨J.key K, hkN⟩, ?_, rfl⟩
        rw [← heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hJD⟩
      · rintro ⟨n, hn, rfl⟩
        rw [← heq] at hn
        exact Finset.mem_image.mp (Finset.mem_filter.mp hn).2
  have hDValid_iff : ∀ (R : Finset (IRec2 d)) {D : Finset (IRec2 d)}, D ⊆ D0 →
      (DValid R D ↔ Set.InjOn (IRec2.key K) (D : Set (IRec2 d)) ∧ NValid R (toNm D)) := by
    intro R D hD
    constructor
    · rintro ⟨hpair, hforb⟩
      have hinj : Set.InjOn (IRec2.key K) (D : Set (IRec2 d)) := by
        intro J₁ hJ₁ J₂ hJ₂ hk
        by_contra hne
        have hd : Disjoint (J₁.base.pad K.toV1) (J₂.base.pad K.toV1) := hpair hJ₁ hJ₂ hne
        have hWF₁ := wf_of_nameRecR K P X Gn Vl (hD hJ₁)
        have hWF₂ := wf_of_nameRecR K P X Gn Vl (hD hJ₂)
        rw [IRec2.pad_eq_key K J₁ hWF₁.2.1, IRec2.pad_eq_key K J₂ hWF₂.2.1, hk] at hd
        obtain ⟨z, hz⟩ := N2.pad_nonempty hWF₂
        rw [IRec2.pad_eq_key K J₂ hWF₂.2.1] at hz
        exact Finset.disjoint_left.mp hd hz hz
      refine ⟨hinj, ?_, ?_⟩
      · intro n₁ hn₁ n₂ hn₂ hne
        obtain ⟨J₁, hJ₁, hk₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hn₁).2
        obtain ⟨J₂, hJ₂, hk₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hn₂).2
        have hJne : J₁ ≠ J₂ := fun h => hne (Subtype.ext (hk₁.symm.trans ((congrArg _ h).trans hk₂)))
        have hd : Disjoint (J₁.base.pad K.toV1) (J₂.base.pad K.toV1) := hpair hJ₁ hJ₂ hJne
        rw [IRec2.pad_eq_key K J₁ (wf_of_nameRecR K P X Gn Vl (hD hJ₁)).2.1,
          IRec2.pad_eq_key K J₂ (wf_of_nameRecR K P X Gn Vl (hD hJ₂)).2.1, hk₁, hk₂] at hd
        exact hd
      · intro n hn
        obtain ⟨J, hJ, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hn).2
        have hf := hforb J hJ
        rw [permForbR_iff_key K P X Gn Vl (hD hJ)] at hf
        intro hbad
        apply hf
        rcases hbad with hperm | ⟨I, hIR, hfk⟩
        · exact Or.inl (hk.symm ▸ hperm)
        · exact Or.inr ⟨I, hIR, (forbidsR_iff_forbidsKey K P X Gn Vl (hD hJ)).mpr (hk.symm ▸ hfk)⟩
    · rintro ⟨hinj, hpair, hforb⟩
      refine ⟨?_, ?_⟩
      · intro J₁ hJ₁ J₂ hJ₂ hne
        let n₁ : NmT K P X Gn Vl := ⟨J₁.key K, Finset.mem_image_of_mem _ (hD hJ₁)⟩
        let n₂ : NmT K P X Gn Vl := ⟨J₂.key K, Finset.mem_image_of_mem _ (hD hJ₂)⟩
        have hn₁ : n₁ ∈ toNm D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hJ₁⟩
        have hn₂ : n₂ ∈ toNm D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hJ₂⟩
        have hne' : n₁ ≠ n₂ := fun h => hne (hinj hJ₁ hJ₂ (congrArg Subtype.val h))
        have hd : Disjoint n₁.1.padPos n₂.1.padPos := hpair hn₁ hn₂ hne'
        rwa [IRec2.pad_eq_key K J₁ (wf_of_nameRecR K P X Gn Vl (hD hJ₁)).2.1,
          IRec2.pad_eq_key K J₂ (wf_of_nameRecR K P X Gn Vl (hD hJ₂)).2.1]
      · intro J hJ
        let n : NmT K P X Gn Vl := ⟨J.key K, Finset.mem_image_of_mem _ (hD hJ)⟩
        have hn : n ∈ toNm D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hJ⟩
        have hf := hforb n hn
        rw [permForbR_iff_key K P X Gn Vl (hD hJ)]
        intro hbad
        apply hf
        rcases hbad with hperm | ⟨I, hIR, hfr⟩
        · exact Or.inl hperm
        · exact Or.inr ⟨I, hIR, (forbidsR_iff_forbidsKey K P X Gn Vl (hD hJ)).mp hfr⟩
  -- Step 3: Name regrouping at a fixed record set `R`.
  have hNameRegroup : ∀ R : Finset (IRec2 d),
      (∑ Np ∈ (univ : Finset (Finset (NmT K P X Gn Vl))).filter (NValid R),
          ∏ n ∈ Np, xImp n.1) =
        ∑ D ∈ D0.powerset.filter (DValid R), ∏ J ∈ D, wR J 0 := by
    intro R
    have hprod : ∀ Np : Finset (NmT K P X Gn Vl),
        (∏ n ∈ Np, xImp n.1) =
          ∑ D ∈ D0.powerset.filter
            (fun D : Finset (IRec2 d) => Set.InjOn (IRec2.key K) (D : Set (IRec2 d)) ∧ toNm D = Np),
            ∏ J ∈ D, wR J 0 := by
      intro Np
      have h1 : (∏ n ∈ Np, xImp n.1) =
          ∏ k ∈ Np.image Subtype.val, ∑ J ∈ D0.filter (fun J => J.key K = k), wR J 0 := by
        rw [Finset.prod_image (fun x _ y _ h => Subtype.ext h)]
        refine Finset.prod_congr rfl fun n _ => ?_
        show (In4 K P X Gn Vl).xImpKey4 K t p η a n.1 = _
        unfold PhiIn4.xImpKey4
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext J
        simp [D0]
      rw [h1, prod_sum_fiber D0 (IRec2.key K) (fun J => wR J 0) (Np.image Subtype.val)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact and_congr_right fun hD => and_congr_right fun _ => htoNm_iff hD Np
    rw [Finset.sum_congr rfl fun Np _ => hprod Np, Finset.sum_filter]
    have hfib : (∑ Np : Finset (NmT K P X Gn Vl),
        if NValid R Np then
          ∑ D ∈ D0.powerset.filter
            (fun D : Finset (IRec2 d) => Set.InjOn (IRec2.key K) (D : Set (IRec2 d)) ∧ toNm D = Np),
            ∏ J ∈ D, wR J 0
        else 0) =
        ∑ Np ∈ (univ : Finset (Finset (NmT K P X Gn Vl))),
          ∑ D ∈ (D0.powerset.filter (DValid R)).filter (fun D => toNm D = Np),
            ∏ J ∈ D, wR J 0 := by
      refine Finset.sum_congr rfl fun Np _ => ?_
      split_ifs with hN
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext D
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hD, hinj, hto⟩
          exact ⟨⟨hD, (hDValid_iff R hD).mpr ⟨hinj, hto.symm ▸ hN⟩⟩, hto⟩
        · rintro ⟨⟨hD, hDV⟩, hto⟩
          exact ⟨hD, ((hDValid_iff R hD).mp hDV).1, hto⟩
      · symm
        refine Finset.sum_eq_zero fun D hD => ?_
        obtain ⟨hD1, hto⟩ := Finset.mem_filter.mp hD
        obtain ⟨hDsub, hDV⟩ := Finset.mem_filter.mp hD1
        rw [Finset.mem_powerset] at hDsub
        exact absurd (hto ▸ ((hDValid_iff R hDsub).mp hDV).2) hN
    rw [hfib]
    convert Finset.sum_fiberwise_of_maps_to (f := fun D => ∏ J ∈ D, wR J 0)
      (g := toNm) (fun _ _ => Finset.mem_univ _)
  -- Step 4: Piece regrouping at a fixed record set `R ⊆ P0`.
  have hPieceRegroup : ∀ {R : Finset (IRec2 d)}, R ⊆ P0 →
      (∑ Rp ∈ (univ : Finset (Finset (PcT K P X Gn Vl))).filter
          (fun Rp : Finset (PcT K P X Gn Vl) =>
            Set.InjOn π (Rp : Set (PcT K P X Gn Vl)) ∧ Rp.image π = R),
          ∏ x ∈ Rp, wR x.1.1 x.1.2) =
        ∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), wR I b := by
    intro R hR
    symm
    have hfib : (∏ I ∈ R, ∑ b ∈ range (K.Hc + 1), wR I b) =
        ∏ I ∈ R, ∑ x ∈ (univ : Finset (PcT K P X Gn Vl)).filter (fun x => π x = I),
          wR x.1.1 x.1.2 := by
      refine Finset.prod_congr rfl fun I hI => ?_
      have hIP0 : I ∈ P0 := hR hI
      refine Finset.sum_bij
        (fun b hb => (⟨(I, b), hmem_pieceSetR hIP0 hb⟩ : PcT K P X Gn Vl))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro b₁ _ b₂ _ heq
        exact congrArg (fun x : PcT K P X Gn Vl => x.1.2) heq
      · intro x hx
        have hxI : x.1.1 = I := (Finset.mem_filter.mp hx).2
        have hxb : x.1.2 ∈ range (K.Hc + 1) := hsnd_pieceSetR x
        refine ⟨x.1.2, hxb, ?_⟩
        apply Subtype.ext
        exact Prod.ext hxI.symm rfl
    rw [hfib, prod_sum_fiber (univ : Finset (PcT K P X Gn Vl)) π (fun x => wR x.1.1 x.1.2) R]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext Rp
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ,
      true_and]
  -- Step 5: Assemble RHS → LHS via fiberwise summation over `R = Rp.image π`.
  let PVal : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl) → Prop :=
    ((In4 K P X Gn Vl).pdCore K t p η a).PValid
  let WPl : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl) → RPol :=
    ((In4 K P X Gn Vl).pdCore K t p η a).wPl
  have hRHS0 :
      (∑ 𝔭 ∈ univ.filter ((In4 K P X Gn Vl).pdCore K t p η a).PValid,
          ((In4 K P X Gn Vl).pdCore K t p η a).wPl 𝔭) =
        ∑ Rp : Finset (PcT K P X Gn Vl), ∑ Np : Finset (NmT K P X Gn Vl),
          if PVal (Rp, Np) then WPl (Rp, Np) else 0 := by
    calc (∑ 𝔭 ∈ univ.filter ((In4 K P X Gn Vl).pdCore K t p η a).PValid,
            ((In4 K P X Gn Vl).pdCore K t p η a).wPl 𝔭)
        = ∑ 𝔭 : Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl),
            if PVal 𝔭 then WPl 𝔭 else 0 :=
          (Finset.sum_filter _ _).trans (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl)
      _ = ∑ Rp : Finset (PcT K P X Gn Vl), ∑ Np : Finset (NmT K P X Gn Vl),
            if PVal (Rp, Np) then WPl (Rp, Np) else 0 := Fintype.sum_prod_type _
  have hRHS1 :
      (∑ Rp : Finset (PcT K P X Gn Vl), ∑ Np : Finset (NmT K P X Gn Vl),
          if PVal (Rp, Np) then WPl (Rp, Np) else 0) =
        ∑ Rp ∈ (univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi),
          (∏ x ∈ Rp, wR x.1.1 x.1.2) *
            ∑ Np ∈ (univ : Finset (Finset (NmT K P X Gn Vl))).filter (NValid (Rp.image π)),
              ∏ n ∈ Np, xImp n.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Rp _ => ?_
    have hPV : ∀ Np : Finset (NmT K P X Gn Vl),
        PVal (Rp, Np) ↔ ValidR4 K π filt Pi Rp ∧ NValid (Rp.image π) Np := by
      intro Np
      show ValidR4 K π filt Pi Rp ∧
          ((Np : Set (NmT K P X Gn Vl)).Pairwise fun n n' => Disjoint n.1.padPos n'.1.padPos) ∧
          (∀ n ∈ Np, ¬ (¬ Disjoint n.1.padPos obs ∨ ∃ x ∈ Rp, ForbidsKey K x.1.1.base n.1)) ↔
        ValidR4 K π filt Pi Rp ∧ NValid (Rp.image π) Np
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      refine forall₂_congr fun n _ => not_congr (or_congr_right ?_)
      constructor
      · rintro ⟨x, hx, hf⟩
        exact ⟨π x, Finset.mem_image_of_mem π hx, hf⟩
      · rintro ⟨I, hI, hf⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hI
        exact ⟨x, hx, hf⟩
    by_cases hV : ValidR4 K π filt Pi Rp
    · rw [if_pos hV, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Np _ => ?_
      rw [if_congr (hPV Np) rfl rfl]
      by_cases hN : NValid (Rp.image π) Np
      · rw [if_pos ⟨hV, hN⟩, if_pos hN]; rfl
      · rw [if_neg (fun h => hN h.2), if_neg hN]
    · rw [if_neg hV]
      refine Finset.sum_eq_zero fun Np _ => ?_
      rw [if_neg (fun h => hV ((hPV Np).mp h).1)]
  have hRHS2 :
      (∑ Rp ∈ (univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi),
          (∏ x ∈ Rp, wR x.1.1 x.1.2) *
            ∑ Np ∈ (univ : Finset (Finset (NmT K P X Gn Vl))).filter (NValid (Rp.image π)),
              ∏ n ∈ Np, xImp n.1) =
        ∑ R ∈ P0.powerset,
          ∑ Rp ∈ ((univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi)).filter
              (fun Rp => Rp.image π = R),
            (∏ x ∈ Rp, wR x.1.1 x.1.2) *
              ∑ D ∈ D0.powerset.filter (DValid R), ∏ J ∈ D, wR J 0 := by
    have hmap : ∀ Rp ∈ (univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi),
        Rp.image π ∈ P0.powerset := by
      intro Rp _
      rw [Finset.mem_powerset]
      intro I hI
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hI
      exact hfst_pieceSetR x
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr (by ext; simp) fun Rp hRp => ?_
    have him : Rp.image π = R := (Finset.mem_filter.mp hRp).2
    rw [hNameRegroup (Rp.image π), him]
  have hRHS3 :
      (∑ R ∈ P0.powerset,
          ∑ Rp ∈ ((univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi)).filter
              (fun Rp => Rp.image π = R),
            (∏ x ∈ Rp, wR x.1.1 x.1.2) *
              ∑ D ∈ D0.powerset.filter (DValid R), ∏ J ∈ D, wR J 0) =
        phiPolyR K P X Gn Vl p η a := by
    unfold phiPolyR
    refine Finset.sum_congr (by congr 1) fun R hR => ?_
    have hRsub : R ⊆ P0 := Finset.mem_powerset.mp hR
    rw [← Finset.sum_mul]
    by_cases hVR : ValidR4 K id filt Pi R
    · have hfil : ((univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi)).filter
          (fun Rp => Rp.image π = R) =
          (univ : Finset (Finset (PcT K P X Gn Vl))).filter
            (fun Rp : Finset (PcT K P X Gn Vl) =>
              Set.InjOn π (Rp : Set (PcT K P X Gn Vl)) ∧ Rp.image π = R) := by
        ext Rp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hV, him⟩
          exact ⟨hRp_inj Rp hV, him⟩
        · rintro ⟨hinj, him⟩
          exact ⟨(validR4_iff_image hinj).mpr (him.symm ▸ hVR), him⟩
      rw [hfil, hPieceRegroup hRsub, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr (by congr 1) fun D _ => ?_
      by_cases hDV : DValid R D
      · have hPV : PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η)
            ((In4 K P X Gn Vl).perm p) R D := ⟨hVR, hDV.1, hDV.2⟩
        rw [if_pos hDV]
        exact (if_pos hPV).symm
      · have hnotPV : ¬ PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η)
            ((In4 K P X Gn Vl).perm p) R D := fun h => hDV ⟨h.2.1, h.2.2⟩
        rw [if_neg hDV]
        exact (if_neg hnotPV).symm
    · have hempty : ((univ : Finset (Finset (PcT K P X Gn Vl))).filter (ValidR4 K π filt Pi)).filter
          (fun Rp => Rp.image π = R) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Rp hRp
        obtain ⟨hV, him⟩ := Finset.mem_filter.mp hRp
        have hV' := (Finset.mem_filter.mp hV).2
        exact hVR (him ▸ (validR4_iff_image (hRp_inj Rp hV')).mp hV')
      rw [hempty, Finset.sum_empty, zero_mul]
      symm
      refine Finset.sum_eq_zero fun D _ => ?_
      have hnotPV : ¬ PValidR4 K id id ((In4 K P X Gn Vl).toIn2.filt p η)
          ((In4 K P X Gn Vl).perm p) R D := fun h => hVR h.1
      exact if_neg hnotPV
  exact (hRHS0.trans (hRHS1.trans (hRHS2.trans hRHS3))).symm

end Inst

end CritFPTAS.RD4V4
