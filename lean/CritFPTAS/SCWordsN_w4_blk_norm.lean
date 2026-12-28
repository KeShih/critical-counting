import CritFPTAS.SCWordsCat
import CritFPTAS.snanFinal

/-!
# SC-WORDS node proof: W4-BLK-NORM (`w4_blk_norm`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:344`; source: `proof/words.md:45`.
Reused: `SCAn.Poisson.{hcΩ, hcWt, hcAgree, hcWt_pos, hcAgree_equiv, hc_conn, isUnit_poissonOp_add_meanProj,
poissonOp_apply, meanProj_apply, condExp_apply, mem_cls, mem_indepSets_iff, norm_poissonSolve_le,
hc_poissonConst_uniform}` (`SCAnPoisson`, `snanFinal`), `Cat.*` (`SCWordsCat`).
-/

namespace CritFPTAS.SC.Words

open Finset CritFPTAS.SCAn.Poisson CritFPTAS.SC.Words.Cat

/-- A block has at most `L * d + 2` sites (`SCWordsN_w4_osc.lean:22`). -/
private theorem blk_card_le (d m L a : ℕ) : (blkSites d m L a).card ≤ L * d + 2 := by
  have hsub : blkSites d m L a ⊆
      (Ico (a + 1 - L) (a + 1) ×ˢ range d) ∪ ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)) := by
    intro v hv
    simp only [blkSites, mem_filter] at hv
    obtain ⟨hv, h1, h2⟩ := hv
    unfold catSites at hv
    rw [mem_union] at hv ⊢
    rcases hv with hv | hv
    · left
      rw [mem_product] at hv ⊢
      exact ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hv.2⟩
    · right
      split_ifs at hv
      · exact hv
      · simp at hv
  calc (blkSites d m L a).card ≤ _ := card_le_card hsub
    _ ≤ (Ico (a + 1 - L) (a + 1) ×ˢ range d).card +
        ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)).card := card_union_le _ _
    _ ≤ L * d + 2 := by
        rw [card_product, card_range, Nat.card_Ico]
        have h2 : ({(0, d), (m - 1, d + 1)} : Finset (ℕ × ℕ)).card ≤ 2 := card_le_two
        have h3 : a + 1 - (a + 1 - L) ≤ L := by omega
        have h4 : (a + 1 - (a + 1 - L)) * d ≤ L * d := Nat.mul_le_mul_right d h3
        omega

section BlockSlice

variable {d m : ℕ} {D : Finset (ℕ × ℕ)} (L a : ℕ) (I₀ : CatΩ d m D)

/-- Free block sites not blocked by the exterior `I₀ \ B`. -/
private def sliceSites : Finset (ℕ × ℕ) :=
  (blkSites d m L a ∩ catFree d m D).filter fun v =>
    ∀ w ∈ I₀.1 \ blkSites d m L a, ¬ (catGraph d m).Adj v w

/-- Embed an interior configuration on `sliceSites` into `CatΩ` by adjoining the exterior `I₀ \ B`. -/
private def sliceEmbed (K : hcΩ (catGraph d m) (sliceSites L a I₀)) : CatΩ d m D :=
  ⟨K.1 ∪ (I₀.1 \ blkSites d m L a), by
    obtain ⟨hKS, hKI⟩ := (mem_indepSets_iff (catGraph d m)).1 K.2
    obtain ⟨hI₀S, hI₀I⟩ := (mem_indepSets_iff (catGraph d m)).1 I₀.2
    refine (mem_indepSets_iff (catGraph d m)).2 ⟨union_subset ?_ (sdiff_subset.trans hI₀S), ?_⟩
    · intro v hv
      exact (mem_inter.mp (mem_filter.mp (hKS hv)).1).2
    · intro x hx y hy hadj
      rcases mem_union.mp hx with hxK | hxτ <;> rcases mem_union.mp hy with hyK | hyτ
      · exact hKI x hxK y hyK hadj
      · exact (mem_filter.mp (hKS hxK)).2 y hyτ hadj
      · exact (mem_filter.mp (hKS hyK)).2 x hxτ hadj.symm
      · exact hI₀I x (mem_sdiff.mp hxτ).1 y (mem_sdiff.mp hyτ).1 hadj⟩

private theorem sliceSites_subset_blk : sliceSites L a I₀ ⊆ blkSites d m L a := fun _ hv =>
  (mem_inter.mp (mem_filter.mp hv).1).1

private theorem sliceEmbed_disjoint (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    Disjoint K.1 (I₀.1 \ blkSites d m L a) := by
  have hKB : K.1 ⊆ blkSites d m L a :=
    ((mem_indepSets_iff (catGraph d m)).1 K.2).1.trans (sliceSites_subset_blk L a I₀)
  exact disjoint_left.mpr fun v hvK hvτ => (mem_sdiff.mp hvτ).2 (hKB hvK)

private theorem sliceEmbed_sdiff_blk (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    (sliceEmbed L a I₀ K).1 \ blkSites d m L a = I₀.1 \ blkSites d m L a := by
  have hKB : K.1 ⊆ blkSites d m L a :=
    ((mem_indepSets_iff (catGraph d m)).1 K.2).1.trans (sliceSites_subset_blk L a I₀)
  ext v
  simp only [sliceEmbed, mem_sdiff, mem_union]
  constructor
  · rintro ⟨hvK | hvτ, hvB⟩
    · exact absurd (hKB hvK) hvB
    · exact hvτ
  · intro hvτ
    exact ⟨Or.inr hvτ, hvτ.2⟩

private theorem sliceEmbed_inter_blk (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    (sliceEmbed L a I₀ K).1 ∩ blkSites d m L a = K.1 := by
  have hKB : K.1 ⊆ blkSites d m L a :=
    ((mem_indepSets_iff (catGraph d m)).1 K.2).1.trans (sliceSites_subset_blk L a I₀)
  ext v
  simp only [sliceEmbed, mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hvK | ⟨-, hvB'⟩, hvB⟩
    · exact hvK
    · exact absurd hvB hvB'
  · intro hvK
    exact ⟨Or.inl hvK, hKB hvK⟩

private theorem sliceEmbed_inj : Function.Injective (sliceEmbed L a I₀) := by
  intro K₁ K₂ h
  apply Subtype.ext
  have := congrArg (fun J : CatΩ d m D => J.1 ∩ blkSites d m L a) h
  simpa only [sliceEmbed_inter_blk] using this

/-- Project any configuration agreeing with `I₀` off `B` into `hcΩ (catGraph d m) (sliceSites L a I₀)`. -/
private def sliceProj (J : CatΩ d m D) (hJ : blkAgree d m D L a I₀ J) :
    hcΩ (catGraph d m) (sliceSites L a I₀) :=
  ⟨J.1 ∩ blkSites d m L a, by
    obtain ⟨hJS, hJI⟩ := (mem_indepSets_iff (catGraph d m)).1 J.2
    refine (mem_indepSets_iff (catGraph d m)).2 ⟨?_, fun x hx y hy =>
      hJI x (mem_inter.mp hx).1 y (mem_inter.mp hy).1⟩
    intro v hv
    obtain ⟨hvJ, hvB⟩ := mem_inter.mp hv
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hvB, hJS hvJ⟩, fun w hw => ?_⟩
    have hw' : w ∈ J.1 \ blkSites d m L a := hJ ▸ hw
    exact hJI v hvJ w (mem_sdiff.mp hw').1⟩

private theorem sliceEmbed_sliceProj (J : CatΩ d m D) (hJ : blkAgree d m D L a I₀ J) :
    sliceEmbed L a I₀ (sliceProj L a I₀ J hJ) = J := by
  apply Subtype.ext
  show (J.1 ∩ blkSites d m L a) ∪ (I₀.1 \ blkSites d m L a) = J.1
  rw [hJ, union_comm]
  exact sdiff_union_inter J.1 (blkSites d m L a)

private theorem sliceEmbed_wt (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    catWt d m D (sliceEmbed L a I₀ K) =
      (∏ v ∈ I₀.1 \ blkSites d m L a, catLam d v) *
        hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) K := by
  unfold catWt hcWt sliceEmbed
  rw [prod_union (sliceEmbed_disjoint L a I₀ K), mul_comm]

private theorem cls_blkAgree_eq_image (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    cls (blkAgree d m D L) a (sliceEmbed L a I₀ K) = univ.image (sliceEmbed L a I₀) := by
  ext J
  simp only [mem_cls, mem_image, mem_univ, true_and]
  constructor
  · intro hJ
    have hI₀J : blkAgree d m D L a I₀ J := by
      unfold blkAgree at hJ ⊢
      rw [← sliceEmbed_sdiff_blk L a I₀ K, hJ]
    exact ⟨sliceProj L a I₀ J hI₀J, sliceEmbed_sliceProj L a I₀ J hI₀J⟩
  · rintro ⟨K', rfl⟩
    unfold blkAgree
    rw [sliceEmbed_sdiff_blk, sliceEmbed_sdiff_blk]

private theorem catPB_sliceEmbed (hd : 2 ≤ d) (g : CatΩ d m D → ℝ)
    (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    catPB d m D L a g (sliceEmbed L a I₀ K) =
      meanProj (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
        (fun x => g (sliceEmbed L a I₀ x)) K := by
  set W : ℝ := ∏ v ∈ I₀.1 \ blkSites d m L a, catLam d v
  have hW : W ≠ 0 := (prod_pos fun v _ => catLam_pos hd v).ne'
  unfold catPB
  rw [condExp_apply, meanProj_apply, cls_blkAgree_eq_image]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [sum_image (fun x _ y _ h => sliceEmbed_inj L a I₀ h),
      sum_image (fun x _ y _ h => sliceEmbed_inj L a I₀ h)]
  simp_rw [sliceEmbed_wt L a I₀, mul_assoc]
  rw [← mul_sum, ← mul_sum, mul_inv]
  calc (W⁻¹ * (∑ x, hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x)⁻¹) *
        (W * ∑ x, hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x *
          g (sliceEmbed L a I₀ x))
      = (W⁻¹ * W) * ((∑ x, hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x)⁻¹ *
          ∑ x, hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x *
            g (sliceEmbed L a I₀ x)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hW, one_mul]

private theorem cls_hcAgree_eq_image {v : ℕ × ℕ} (hv : v ∈ sliceSites L a I₀)
    (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    cls (hcAgree (catGraph d m) (catFree d m D)) v (sliceEmbed L a I₀ K) =
      (cls (hcAgree (catGraph d m) (sliceSites L a I₀)) v K).image (sliceEmbed L a I₀) := by
  have hvB : v ∈ blkSites d m L a := sliceSites_subset_blk L a I₀ hv
  have hvτ : v ∉ I₀.1 \ blkSites d m L a := fun h => (mem_sdiff.mp h).2 hvB
  have herase : ∀ K' : hcΩ (catGraph d m) (sliceSites L a I₀),
      (sliceEmbed L a I₀ K').1.erase v = K'.1.erase v ∪ (I₀.1 \ blkSites d m L a) := fun K' => by
    show (K'.1 ∪ (I₀.1 \ blkSites d m L a)).erase v = _
    rw [erase_union_distrib, erase_eq_of_notMem hvτ]
  ext J
  simp only [mem_cls, mem_image]
  constructor
  · intro hJ
    have hI₀J : blkAgree d m D L a I₀ J := by
      unfold blkAgree
      rw [← sliceEmbed_sdiff_blk L a I₀ K]
      ext x
      simp only [mem_sdiff]
      constructor <;> rintro ⟨hx, hxB⟩
      · have hxv : x ≠ v := fun h => hxB (h ▸ hvB)
        have h1 : x ∈ (sliceEmbed L a I₀ K).1.erase v := mem_erase.mpr ⟨hxv, hx⟩
        rw [hJ] at h1
        exact ⟨(mem_erase.mp h1).2, hxB⟩
      · have hxv : x ≠ v := fun h => hxB (h ▸ hvB)
        have h1 : x ∈ J.1.erase v := mem_erase.mpr ⟨hxv, hx⟩
        rw [← hJ] at h1
        exact ⟨(mem_erase.mp h1).2, hxB⟩
    set K' := sliceProj L a I₀ J hI₀J
    have hK'eq : sliceEmbed L a I₀ K' = J := sliceEmbed_sliceProj L a I₀ J hI₀J
    refine ⟨K', ?_, hK'eq⟩
    unfold hcAgree at hJ ⊢
    rw [← hK'eq, herase K, herase K'] at hJ
    have hKB : K.1.erase v ⊆ blkSites d m L a :=
      (erase_subset _ _).trans
        (((mem_indepSets_iff (catGraph d m)).1 K.2).1.trans (sliceSites_subset_blk L a I₀))
    have hK'B : K'.1.erase v ⊆ blkSites d m L a :=
      (erase_subset _ _).trans
        (((mem_indepSets_iff (catGraph d m)).1 K'.2).1.trans (sliceSites_subset_blk L a I₀))
    ext x
    constructor <;> intro hx
    · have h1 : x ∈ K'.1.erase v ∪ (I₀.1 \ blkSites d m L a) := hJ ▸ mem_union_left _ hx
      rcases mem_union.mp h1 with hx' | hxτ
      · exact hx'
      · exact absurd (hKB hx) (mem_sdiff.mp hxτ).2
    · have h1 : x ∈ K.1.erase v ∪ (I₀.1 \ blkSites d m L a) := hJ.symm ▸ mem_union_left _ hx
      rcases mem_union.mp h1 with hx' | hxτ
      · exact hx'
      · exact absurd (hK'B hx) (mem_sdiff.mp hxτ).2
  · rintro ⟨K', hKK', rfl⟩
    unfold hcAgree at hKK' ⊢
    rw [herase K, herase K', hKK']

private theorem catP_sliceEmbed_mem (hd : 2 ≤ d) {v : ℕ × ℕ} (hv : v ∈ sliceSites L a I₀)
    (g : CatΩ d m D → ℝ) (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    catP d m D v g (sliceEmbed L a I₀ K) =
      condExp (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
        (hcAgree (catGraph d m) (sliceSites L a I₀)) v (fun x => g (sliceEmbed L a I₀ x)) K := by
  set W : ℝ := ∏ v ∈ I₀.1 \ blkSites d m L a, catLam d v
  have hW : W ≠ 0 := (prod_pos fun w _ => catLam_pos hd w).ne'
  unfold catP
  rw [condExp_apply, condExp_apply, cls_hcAgree_eq_image L a I₀ hv K]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [sum_image (fun x _ y _ h => sliceEmbed_inj L a I₀ h),
      sum_image (fun x _ y _ h => sliceEmbed_inj L a I₀ h)]
  simp_rw [sliceEmbed_wt L a I₀, mul_assoc]
  rw [← mul_sum, ← mul_sum, mul_inv]
  calc (W⁻¹ * (∑ x ∈ cls (hcAgree (catGraph d m) (sliceSites L a I₀)) v K,
          hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x)⁻¹) *
        (W * ∑ x ∈ cls (hcAgree (catGraph d m) (sliceSites L a I₀)) v K,
          hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x *
            g (sliceEmbed L a I₀ x))
      = (W⁻¹ * W) * ((∑ x ∈ cls (hcAgree (catGraph d m) (sliceSites L a I₀)) v K,
            hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x)⁻¹ *
          ∑ x ∈ cls (hcAgree (catGraph d m) (sliceSites L a I₀)) v K,
            hcWt (catGraph d m) (sliceSites L a I₀) (catLam d) x *
              g (sliceEmbed L a I₀ x)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hW, one_mul]

private theorem catP_sliceEmbed_not_mem (hd : 2 ≤ d) {v : ℕ × ℕ}
    (hv : v ∈ blkSites d m L a ∩ catFree d m D) (hvS : v ∉ sliceSites L a I₀)
    (g : CatΩ d m D → ℝ) (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    catP d m D v g (sliceEmbed L a I₀ K) = g (sliceEmbed L a I₀ K) := by
  have hblock : ∃ w ∈ I₀.1 \ blkSites d m L a, (catGraph d m).Adj v w := by
    by_contra h
    push Not at h
    exact hvS (mem_filter.mpr ⟨hv, h⟩)
  obtain ⟨w, hwτ, hvw⟩ := hblock
  have hvB : v ∈ blkSites d m L a := (mem_inter.mp hv).1
  have hwv : w ≠ v := fun h => (mem_sdiff.mp hwτ).2 (h ▸ hvB)
  have hwK : w ∈ (sliceEmbed L a I₀ K).1 := mem_union_right _ hwτ
  have hvNotK : v ∉ (sliceEmbed L a I₀ K).1 := fun hvK =>
    ((mem_indepSets_iff (catGraph d m)).1 (sliceEmbed L a I₀ K).2).2 v hvK w hwK hvw
  have hcls : cls (hcAgree (catGraph d m) (catFree d m D)) v (sliceEmbed L a I₀ K) =
      {sliceEmbed L a I₀ K} := by
    ext J
    simp only [mem_cls, mem_singleton]
    constructor
    · intro hJ
      have hwJ : w ∈ J.1 := by
        have h1 : w ∈ (sliceEmbed L a I₀ K).1.erase v := mem_erase.mpr ⟨hwv, hwK⟩
        rw [hJ] at h1
        exact (mem_erase.mp h1).2
      have hvNotJ : v ∉ J.1 := fun hvJ =>
        ((mem_indepSets_iff (catGraph d m)).1 J.2).2 v hvJ w hwJ hvw
      apply Subtype.ext
      rw [← erase_eq_of_notMem hvNotJ, ← hJ, erase_eq_of_notMem hvNotK]
    · rintro rfl; rfl
  have hpos : catWt d m D (sliceEmbed L a I₀ K) ≠ 0 :=
    (hcWt_pos (catGraph d m) (fun x _ => catLam_pos hd x) _).ne'
  unfold catP
  rw [condExp_apply, hcls, sum_singleton, sum_singleton]
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- The slice operator `Σ_{v ∈ S_τ} (I − P_v) + Π` on `hcΩ (catGraph d m) (sliceSites L a I₀)`. -/
private noncomputable def sliceOp :
    (hcΩ (catGraph d m) (sliceSites L a I₀) → ℝ) →ₗ[ℝ]
      (hcΩ (catGraph d m) (sliceSites L a I₀) → ℝ) :=
  poissonOp (𝕜 := ℝ) (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
      (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀) +
    meanProj (𝕜 := ℝ) (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))

/-- Restricting `blkOp` to the exterior class of `I₀` recovers `sliceOp`. -/
private theorem blkOp_sliceEmbed (hd : 2 ≤ d) (g : CatΩ d m D → ℝ)
    (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    blkOp d m D L a g (sliceEmbed L a I₀ K) =
      sliceOp L a I₀ (fun x => g (sliceEmbed L a I₀ x)) K := by
  have hsub : sliceSites L a I₀ ⊆ blkSites d m L a ∩ catFree d m D := filter_subset _ _
  have hsum : ∑ v ∈ blkSites d m L a ∩ catFree d m D,
        (g (sliceEmbed L a I₀ K) - catP d m D v g (sliceEmbed L a I₀ K)) =
      ∑ v ∈ sliceSites L a I₀,
        (g (sliceEmbed L a I₀ K) -
          condExp (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
            (hcAgree (catGraph d m) (sliceSites L a I₀)) v
            (fun x => g (sliceEmbed L a I₀ x)) K) := by
    rw [← sum_subset hsub (fun v hv hvS => by rw [catP_sliceEmbed_not_mem L a I₀ hd hv hvS, sub_self])]
    exact sum_congr rfl fun v hv => by rw [catP_sliceEmbed_mem L a I₀ hd hv]
  rw [sliceOp, LinearMap.add_apply, Pi.add_apply, poissonOp_apply]
  simp only [blkOp, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.id_apply, Finset.sum_apply, Pi.sub_apply]
  rw [hsum, catPB_sliceEmbed L a I₀ hd g K]

end BlockSlice

private theorem isUnit_blkOp {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    IsUnit (blkOp d m D L a) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  funext I₀
  have hU : IsUnit (sliceOp L a I₀) :=
    isUnit_poissonOp_add_meanProj
      (hcWt_pos (catGraph d m) (fun v _ => catLam_pos hd v))
      (fun v _ => hcAgree_equiv (catGraph d m) (sliceSites L a I₀) v)
      (hc_conn (catGraph d m) (sliceSites L a I₀))
  have hzero : sliceOp L a I₀ (fun x => g (sliceEmbed L a I₀ x)) = 0 := by
    funext K
    rw [← blkOp_sliceEmbed L a I₀ hd g K, hg]
    rfl
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot'] at hU
  have hfun : (fun x => g (sliceEmbed L a I₀ x)) = 0 := hU _ hzero
  have hK₀ : sliceEmbed L a I₀ (sliceProj L a I₀ I₀ rfl) = I₀ :=
    sliceEmbed_sliceProj L a I₀ I₀ rfl
  have hval := congrFun hfun (sliceProj L a I₀ I₀ rfl)
  simpa only [hK₀, Pi.zero_apply] using hval

/-- Restricting `blkSolve` to the exterior class of `I₀` recovers `poissonSolve` on `sliceSites`. -/
private theorem blkSolve_sliceEmbed {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (I₀ : CatΩ d m D) (u : CatΩ d m D → ℝ) (K : hcΩ (catGraph d m) (sliceSites L a I₀)) :
    blkSolve d m D L a u (sliceEmbed L a I₀ K) =
      poissonSolve (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
        (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀)
        (fun x => u (sliceEmbed L a I₀ x)) K := by
  set g := blkSolve d m D L a u
  have hbg : blkOp d m D L a g = u := by
    have h1 := Ring.mul_inverse_cancel (blkOp d m D L a) (isUnit_blkOp hd D L a)
    simpa [g, blkSolve] using LinearMap.congr_fun h1 u
  have hTU : IsUnit (sliceOp L a I₀) :=
    isUnit_poissonOp_add_meanProj
      (hcWt_pos (catGraph d m) (fun v _ => catLam_pos hd v))
      (fun v _ => hcAgree_equiv (catGraph d m) (sliceSites L a I₀) v)
      (hc_conn (catGraph d m) (sliceSites L a I₀))
  have hTg : sliceOp L a I₀ (fun x => g (sliceEmbed L a I₀ x)) =
      fun x => u (sliceEmbed L a I₀ x) := by
    funext x
    rw [← blkOp_sliceEmbed L a I₀ hd g x, hbg]
  have hinv := LinearMap.congr_fun (Ring.inverse_mul_cancel (sliceOp L a I₀) hTU)
    (fun x => g (sliceEmbed L a I₀ x))
  change Ring.inverse (sliceOp L a I₀) (sliceOp L a I₀ (fun x => g (sliceEmbed L a I₀ x))) =
    (fun x => g (sliceEmbed L a I₀ x)) at hinv
  rw [hTg] at hinv
  exact congrFun hinv.symm K

/-- **W4-BLK-NORM** (`CritFPTAS/SCWordsNodes.lean:344`, `proof/words.md:45`). -/
theorem w4_blk_norm_proof {d : ℕ} (hd : 2 ≤ d) (L : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (m : ℕ) (D : Finset (ℕ × ℕ)) (a : ℕ) (u : Cat.CatΩ d m D → ℝ),
      ‖Cat.blkSolve d m D L a u‖ ≤ Cb * ‖u‖ := by
  set Λ : Finset ℝ := {lamc d, 1 / ((d : ℝ) - 1)}
  obtain ⟨Cb, hCb, hUnif⟩ := hc_poissonConst_uniform (𝕜 := ℝ) Λ (L * d + 2)
  refine ⟨Cb, hCb, fun m D a u => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCb (norm_nonneg u))]
  intro I₀
  set K₀ := sliceProj L a I₀ I₀ rfl
  have hK₀ : sliceEmbed L a I₀ K₀ = I₀ := sliceEmbed_sliceProj L a I₀ I₀ rfl
  have hcard : (sliceSites L a I₀).card ≤ L * d + 2 :=
    (card_le_card (sliceSites_subset_blk L a I₀)).trans (blk_card_le d m L a)
  have hlam : ∀ v ∈ sliceSites L a I₀, catLam d v ∈ Λ := by
    intro v _
    unfold catLam
    split_ifs <;> simp [Λ]
  have hconst : poissonConst (𝕜 := ℝ)
      (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
      (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀) ≤ Cb :=
    hUnif (ℕ × ℕ) (catGraph d m) (sliceSites L a I₀) (catLam d) hcard hlam
  have hnu : ‖fun x => u (sliceEmbed L a I₀ x)‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun x => norm_le_pi_norm u (sliceEmbed L a I₀ x)
  calc ‖blkSolve d m D L a u I₀‖
      = ‖blkSolve d m D L a u (sliceEmbed L a I₀ K₀)‖ := by rw [hK₀]
    _ = ‖poissonSolve (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
          (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀)
          (fun x => u (sliceEmbed L a I₀ x)) K₀‖ := by rw [blkSolve_sliceEmbed hd D L a I₀ u K₀]
    _ ≤ ‖poissonSolve (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
          (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀)
          (fun x => u (sliceEmbed L a I₀ x))‖ := norm_le_pi_norm _ K₀
    _ ≤ poissonConst (𝕜 := ℝ)
          (hcWt (catGraph d m) (sliceSites L a I₀) (catLam d))
          (hcAgree (catGraph d m) (sliceSites L a I₀)) (sliceSites L a I₀) *
          ‖fun x => u (sliceEmbed L a I₀ x)‖ := norm_poissonSolve_le _ _ _ _
    _ ≤ Cb * ‖fun x => u (sliceEmbed L a I₀ x)‖ :=
          mul_le_mul_of_nonneg_right hconst (norm_nonneg _)
    _ ≤ Cb * ‖u‖ := mul_le_mul_of_nonneg_left hnu hCb

end CritFPTAS.SC.Words
