import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-PB-FAR (`w4_pb_far`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:259`; source: `proof/words.md:43`.
Reused: `SCAn.Poisson.{condExp_apply, cls, mem_cls, hcWt_pos, mem_indepSets_iff, gExt}`, `Cat.catLam_pos`.
-/

namespace CritFPTAS.SC.Words

open Finset

/-- Asymmetric case of `w4_pb_far`: `I.1 = insert z J.1` with `z ∉ J.1`. -/
private theorem w4_pb_far_aux {d m : ℕ} {D : Finset (ℕ × ℕ)} (hd : 2 ≤ d) (L a : ℕ)
    (f : Cat.CatΩ d m D → ℝ) {K : ℝ} (hf : Cat.LipLe f K)
    (I J : Cat.CatΩ d m D) (z : ℕ × ℕ) (hIeq : I.1 = insert z J.1) (hzJ : z ∉ J.1)
    (hzB : z ∉ Cat.blkSites d m L a)
    (hfar : ∀ b ∈ Cat.blkSites d m L a, ¬ (Cat.catGraph d m).Adj z b) :
    |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ K := by
  have hzI : z ∈ I.1 := hIeq ▸ mem_insert_self z J.1
  obtain ⟨hIS, hII⟩ := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 I.2
  have hzS : z ∈ Cat.catFree d m D := hIS hzI
  have hμ : ∀ X : Cat.CatΩ d m D, 0 < Cat.catWt d m D X := fun X =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun v _ => Cat.catLam_pos hd v) X
  -- Every member of the `J`-class avoids `z`.
  have hzJ' : ∀ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J, z ∉ J'.1 := by
    intro J' hJ' hzmem
    have hJ'eq : J.1 \ Cat.blkSites d m L a = J'.1 \ Cat.blkSites d m L a :=
      SCAn.Poisson.mem_cls.mp hJ'
    have : z ∈ J.1 \ Cat.blkSites d m L a := hJ'eq ▸ mem_sdiff.mpr ⟨hzmem, hzB⟩
    exact hzJ (mem_sdiff.mp this).1
  -- Inserting `z` into any member of the `J`-class yields a valid configuration.
  have hins_mem : ∀ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
      insert z J'.1 ∈ CritFPTAS.indepSets (Cat.catGraph d m) (Cat.catFree d m D) := by
    intro J' hJ'
    obtain ⟨hJ'S, hJ'I⟩ := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 J'.2
    have hJ'eq : J.1 \ Cat.blkSites d m L a = J'.1 \ Cat.blkSites d m L a :=
      SCAn.Poisson.mem_cls.mp hJ'
    have hznbr : ∀ w ∈ J'.1, ¬ (Cat.catGraph d m).Adj z w := by
      intro w hw
      by_cases hwB : w ∈ Cat.blkSites d m L a
      · exact hfar w hwB
      · have hwJ : w ∈ J.1 := (mem_sdiff.mp (hJ'eq ▸ mem_sdiff.mpr ⟨hw, hwB⟩)).1
        exact hII z hzI w (hIeq ▸ mem_insert_of_mem hwJ)
    refine (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).2 ⟨insert_subset hzS hJ'S, ?_⟩
    intro u hu v hv hadj
    rcases mem_insert.mp hu with rfl | hu'
    · rcases mem_insert.mp hv with rfl | hv'
      · exact (Cat.catGraph d m).irrefl hadj
      · exact hznbr v hv' hadj
    · rcases mem_insert.mp hv with rfl | hv'
      · exact hznbr u hu' hadj.symm
      · exact hJ'I u hu' v hv' hadj
  -- Bijection `J' ↦ insert z J'` from the `J`-class onto the `I`-class.
  let ψ : ∀ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J, Cat.CatΩ d m D :=
    fun J' hJ' => ⟨insert z J'.1, hins_mem J' hJ'⟩
  have hψ_mem : ∀ J' (hJ' : J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J),
      ψ J' hJ' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I := by
    intro J' hJ'
    rw [SCAn.Poisson.mem_cls]
    show I.1 \ Cat.blkSites d m L a = insert z J'.1 \ Cat.blkSites d m L a
    have hJ'eq : J.1 \ Cat.blkSites d m L a = J'.1 \ Cat.blkSites d m L a :=
      SCAn.Poisson.mem_cls.mp hJ'
    ext x
    by_cases hxz : x = z
    · subst hxz; simp [hIeq, hzB]
    · have h1 := congrArg (fun s => x ∈ s) hJ'eq
      simp only [mem_sdiff] at h1
      simp [hIeq, hxz, h1]
  have hψ_inj : ∀ J1 (h1 : J1 ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J)
      J2 (h2 : J2 ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J),
      ψ J1 h1 = ψ J2 h2 → J1 = J2 := by
    intro J1 h1 J2 h2 heq
    have hval : insert z J1.1 = insert z J2.1 := congrArg Subtype.val heq
    apply Subtype.ext
    have e1 := congrArg (fun s => s.erase z) hval
    rwa [erase_insert (hzJ' J1 h1), erase_insert (hzJ' J2 h2)] at e1
  have hψ_surj : ∀ I' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I,
      ∃ J', ∃ (hJ' : J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J), ψ J' hJ' = I' := by
    intro I' hI'
    have hI'eq : I.1 \ Cat.blkSites d m L a = I'.1 \ Cat.blkSites d m L a :=
      SCAn.Poisson.mem_cls.mp hI'
    have hzI' : z ∈ I'.1 := (mem_sdiff.mp (hI'eq ▸ mem_sdiff.mpr ⟨hzI, hzB⟩)).1
    obtain ⟨hI'S, hI'I⟩ := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 I'.2
    have her_mem : I'.1.erase z ∈ CritFPTAS.indepSets (Cat.catGraph d m) (Cat.catFree d m D) :=
      (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).2
        ⟨(erase_subset z I'.1).trans hI'S,
          fun u hu v hv => hI'I u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)⟩
    let J' : Cat.CatΩ d m D := ⟨I'.1.erase z, her_mem⟩
    have hJ' : J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J := by
      rw [SCAn.Poisson.mem_cls]
      show J.1 \ Cat.blkSites d m L a = I'.1.erase z \ Cat.blkSites d m L a
      ext x
      by_cases hxz : x = z
      · subst hxz; simp [hzJ]
      · have h1 := congrArg (fun s => x ∈ s) hI'eq
        simp only [mem_sdiff] at h1
        simp only [hIeq, mem_insert, hxz, false_or] at h1
        simp [mem_sdiff, mem_erase, hxz, h1]
    exact ⟨J', hJ', Subtype.ext (insert_erase hzI')⟩
  -- Weight scales by `c = catLam d z > 0` under `ψ`.
  set c : ℝ := Cat.catLam d z
  have hc : 0 < c := Cat.catLam_pos hd z
  have hwt_ψ : ∀ J' (hJ' : J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J),
      Cat.catWt d m D (ψ J' hJ') = c * Cat.catWt d m D J' := by
    intro J' hJ'
    unfold Cat.catWt SCAn.Poisson.hcWt
    exact prod_insert (hzJ' J' hJ')
  -- Transport denominator and numerator sums from the `I`-class to the `J`-class.
  have hZ : ∑ I' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, Cat.catWt d m D I' =
      c * ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J, Cat.catWt d m D J' := by
    rw [mul_sum]
    exact (sum_bij ψ hψ_mem hψ_inj hψ_surj (fun J' hJ' => (hwt_ψ J' hJ').symm)).symm
  have hN : ∑ I' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, Cat.catWt d m D I' * f I' =
      c * ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
        Cat.catWt d m D J' * SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) := by
    rw [mul_sum]
    refine (sum_bij ψ hψ_mem hψ_inj hψ_surj (fun J' hJ' => ?_)).symm
    rw [hwt_ψ J' hJ']
    have hg : SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) = f (ψ J' hJ') := by
      simp [SCAn.Poisson.gExt, hins_mem J' hJ', ψ]
    rw [hg]
    ring
  -- Express `P_B f I - P_B f J` as a `catWt`-average of one-flip differences.
  set ZJ : ℝ := ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J, Cat.catWt d m D J'
  have hZJ : 0 < ZJ := sum_pos (fun J' _ => hμ J') ⟨J, SCAn.Poisson.mem_cls.mpr rfl⟩
  have hdiff : Cat.catPB d m D L a f I - Cat.catPB d m D L a f J =
      (∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
        Cat.catWt d m D J' *
          (SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) - f J')) / ZJ := by
    unfold Cat.catPB
    rw [SCAn.Poisson.condExp_apply, SCAn.Poisson.condExp_apply]
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [hZ, hN]
    have hcne : c ≠ 0 := hc.ne'
    have hZJne : ZJ ≠ 0 := hZJ.ne'
    simp only [mul_sub, sum_sub_distrib]
    change (c * ZJ)⁻¹ * (c * _) - ZJ⁻¹ * _ = _ / ZJ
    field_simp
  -- Each paired difference is bounded by `K` via `LipLe f K`.
  have hlip : ∀ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
      |SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) - f J'| ≤ K := by
    intro J' hJ'
    have hg : SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) = f (ψ J' hJ') := by
      simp [SCAn.Poisson.gExt, hins_mem J' hJ', ψ]
    rw [hg]
    refine hf (ψ J' hJ') J' ?_
    have hsub : (ψ J' hJ').1 \ J'.1 ∪ J'.1 \ (ψ J' hJ').1 ⊆ {z} := by
      intro x hx
      rw [mem_singleton]
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        rcases mem_insert.mp hx1 with rfl | hx1'
        · rfl
        · exact absurd hx1' hx2
      · obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
        exact absurd (mem_insert_of_mem hx1) hx2
    calc _ ≤ ({z} : Finset (ℕ × ℕ)).card := card_le_card hsub
      _ = 1 := card_singleton z
  rw [hdiff, abs_div, abs_of_pos hZJ, div_le_iff₀ hZJ]
  calc |∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
        Cat.catWt d m D J' *
          (SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) - f J')|
      ≤ ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
        |Cat.catWt d m D J' *
          (SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) - f J')| :=
        abs_sum_le_sum_abs _ _
    _ = ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J,
        Cat.catWt d m D J' *
          |SCAn.Poisson.gExt (Cat.catGraph d m) f (insert z J'.1) - f J'| :=
        sum_congr rfl (fun J' _ => by rw [abs_mul, abs_of_pos (hμ J')])
    _ ≤ ∑ J' ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a J, Cat.catWt d m D J' * K :=
        sum_le_sum (fun J' hJ' => mul_le_mul_of_nonneg_left (hlip J' hJ') (hμ J').le)
    _ = K * ZJ := by rw [← sum_mul, mul_comm]

/-- **W4-PB-FAR** (`CritFPTAS/SCWordsNodes.lean:259`, `proof/words.md:43`). -/
theorem w4_pb_far_proof {d m : ℕ} {D : Finset (ℕ × ℕ)} (hd : 2 ≤ d) (L a : ℕ)
    (f : Cat.CatΩ d m D → ℝ) {K : ℝ} (hf : Cat.LipLe f K) (I J : Cat.CatΩ d m D) (z : ℕ × ℕ)
    (hIJ : I.1 \ J.1 ∪ J.1 \ I.1 = {z}) (hz : z ∉ Cat.blkSites d m L a)
    (hfar : ∀ b ∈ Cat.blkSites d m L a, ¬ (Cat.catGraph d m).Adj z b) :
    |Cat.catPB d m D L a f I - Cat.catPB d m D L a f J| ≤ K := by
  have hmem : z ∈ I.1 \ J.1 ∪ J.1 \ I.1 := hIJ ▸ mem_singleton_self z
  have hsub : ∀ x, x ∈ I.1 \ J.1 ∪ J.1 \ I.1 → x = z := fun x hx =>
    mem_singleton.mp (hIJ ▸ hx)
  rcases mem_union.mp hmem with h1 | h2
  · obtain ⟨hzI, hzJ⟩ := mem_sdiff.mp h1
    have hIeq : I.1 = insert z J.1 := by
      ext x
      simp only [mem_insert]
      constructor
      · intro hxI
        by_cases hxJ : x ∈ J.1
        · exact Or.inr hxJ
        · exact Or.inl (hsub x (mem_union_left _ (mem_sdiff.mpr ⟨hxI, hxJ⟩)))
      · rintro (rfl | hxJ)
        · exact hzI
        · by_contra hxI
          exact hzJ ((hsub x (mem_union_right _ (mem_sdiff.mpr ⟨hxJ, hxI⟩))) ▸ hxJ)
    exact w4_pb_far_aux hd L a f hf I J z hIeq hzJ hz hfar
  · obtain ⟨hzJ, hzI⟩ := mem_sdiff.mp h2
    have hJeq : J.1 = insert z I.1 := by
      ext x
      simp only [mem_insert]
      constructor
      · intro hxJ
        by_cases hxI : x ∈ I.1
        · exact Or.inr hxI
        · exact Or.inl (hsub x (mem_union_right _ (mem_sdiff.mpr ⟨hxJ, hxI⟩)))
      · rintro (rfl | hxI)
        · exact hzJ
        · by_contra hxJ
          exact hzI ((hsub x (mem_union_left _ (mem_sdiff.mpr ⟨hxI, hxJ⟩))) ▸ hxI)
    rw [abs_sub_comm]
    exact w4_pb_far_aux hd L a f hf J I z hJeq hzI hz hfar

end CritFPTAS.SC.Words
