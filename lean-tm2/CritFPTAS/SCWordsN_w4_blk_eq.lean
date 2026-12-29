import CritFPTAS.SCWordsCat

/-!
# SC-WORDS node proof: W4-BLK-EQ (`w4_blk_eq`)

Frozen statement: `CritFPTAS/SCWordsNodes.lean:332`; source: `proof/words.md:45`.
Reused: `CritFPTAS.SCAn.Poisson.{hcWt_pos, hcAgree_equiv, sum_mul_sub_condExp, condExp_apply,
cls, mem_cls, mem_indepSets_iff}`, `CritFPTAS.SC.Words.Cat.{catLam_pos, condExp_idem}`,
Mathlib `LinearMap.isUnit_iff_ker_eq_bot`, `Ring.mul_inverse_cancel`.
-/

namespace CritFPTAS.SC.Words

open Finset

private theorem blkAgree_equiv (d m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    Equivalence (Cat.blkAgree d m D L a) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private theorem blkAgree_of_hcAgree {d m : ℕ} {D : Finset (ℕ × ℕ)} {L a : ℕ} {v : ℕ × ℕ}
    (hv : v ∈ Cat.blkSites d m L a) {I J : Cat.CatΩ d m D}
    (h : SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D) v I J) :
    Cat.blkAgree d m D L a I J := by
  unfold Cat.blkAgree
  unfold SCAn.Poisson.hcAgree at h
  ext z
  simp only [mem_sdiff]
  constructor
  · rintro ⟨hzI, hzB⟩
    have hzv : z ≠ v := fun heq => hzB (heq ▸ hv)
    have h1 : z ∈ I.1.erase v := mem_erase.mpr ⟨hzv, hzI⟩
    rw [h] at h1
    exact ⟨(mem_erase.mp h1).2, hzB⟩
  · rintro ⟨hzJ, hzB⟩
    have hzv : z ≠ v := fun heq => hzB (heq ▸ hv)
    have h1 : z ∈ J.1.erase v := mem_erase.mpr ⟨hzv, hzJ⟩
    rw [← h] at h1
    exact ⟨(mem_erase.mp h1).2, hzB⟩

private theorem catPB_sub_catP {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    {v : ℕ × ℕ} (hv : v ∈ Cat.blkSites d m L a) (g : Cat.CatΩ d m D → ℝ) :
    Cat.catPB d m D L a (g - Cat.catP d m D v g) = 0 := by
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun w _ => Cat.catLam_pos hd w) I
  have hBeq := blkAgree_equiv d m D L a
  funext I
  unfold Cat.catPB
  rw [SCAn.Poisson.condExp_apply]
  simp only [RCLike.ofReal_real_eq_id, id, Pi.zero_apply, Pi.sub_apply]
  suffices hsum : ∑ J ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I,
      Cat.catWt d m D J * (g J - Cat.catP d m D v g J) = 0 by
    rw [hsum, mul_zero]
  have hf : ∀ x y, SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D) v x y →
      (if Cat.blkAgree d m D L a I x then (1 : ℝ) else 0) =
        (if Cat.blkAgree d m D L a I y then (1 : ℝ) else 0) := by
    intro x y hxy
    have hB := blkAgree_of_hcAgree hv hxy
    simp only [show Cat.blkAgree d m D L a I x ↔ Cat.blkAgree d m D L a I y from
      ⟨fun h => hBeq.trans h hB, fun h => hBeq.trans h (hBeq.symm hB)⟩]
  have horth := SCAn.Poisson.sum_mul_sub_condExp (𝕜 := ℝ) hμ
    (SCAn.Poisson.hcAgree_equiv (Cat.catGraph d m) (Cat.catFree d m D) v)
    (fun J => if Cat.blkAgree d m D L a I J then (1 : ℝ) else 0) g hf
  rw [SCAn.Poisson.cls, Finset.sum_filter]
  convert horth using 1
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : Cat.blkAgree d m D L a I J
  · simp [h, Cat.catP]
  · simp [h]

private theorem catPB_sum_sub_catP {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (g : Cat.CatΩ d m D → ℝ) :
    Cat.catPB d m D L a
      (∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D, (g - Cat.catP d m D v g)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun v hv => catPB_sub_catP hd D L a (mem_inter.mp hv).1 g

private theorem blk_conn {d m : ℕ} {D : Finset (ℕ × ℕ)} {L a : ℕ} {I J : Cat.CatΩ d m D}
    (hIJ : Cat.blkAgree d m D L a I J) :
    Relation.ReflTransGen
      (fun x y => ∃ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
        SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D) v x y) I J := by
  set B := Cat.blkSites d m L a
  set S := B ∩ Cat.catFree d m D
  set R : Cat.CatΩ d m D → Cat.CatΩ d m D → Prop := fun x y =>
    ∃ v ∈ S, SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D) v x y
  obtain ⟨hIF, hII⟩ := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 I.2
  have hMm : I.1 \ B ∈ CritFPTAS.indepSets (Cat.catGraph d m) (Cat.catFree d m D) :=
    (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).2
      ⟨sdiff_subset.trans hIF,
       fun p hp q hq => hII p (sdiff_subset hp) q (sdiff_subset hq)⟩
  set M : Cat.CatΩ d m D := ⟨I.1 \ B, hMm⟩
  have key : ∀ n : ℕ, ∀ x : Cat.CatΩ d m D, x.1 \ B = I.1 \ B → (x.1 ∩ B).card = n →
      Relation.ReflTransGen R x M ∧ Relation.ReflTransGen R M x := by
    intro n
    induction n with
    | zero =>
      intro x hx hn
      have hxe : x = M := by
        apply Subtype.ext
        show x.1 = I.1 \ B
        rw [← hx]
        ext z
        simp only [mem_sdiff, iff_self_and]
        intro hz hzB
        have : z ∈ x.1 ∩ B := mem_inter.mpr ⟨hz, hzB⟩
        rw [card_eq_zero.mp hn] at this
        exact notMem_empty z this
      subst hxe
      exact ⟨.refl, .refl⟩
    | succ k ih =>
      intro x hx hn
      obtain ⟨v, hv⟩ : (x.1 ∩ B).Nonempty := card_pos.mp (by omega)
      obtain ⟨hvx, hvB⟩ := mem_inter.mp hv
      obtain ⟨hxF, hxI⟩ := (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).1 x.2
      have hvS : v ∈ S := mem_inter.mpr ⟨hvB, hxF hvx⟩
      have hx'm : x.1.erase v ∈ CritFPTAS.indepSets (Cat.catGraph d m) (Cat.catFree d m D) :=
        (SCAn.Poisson.mem_indepSets_iff (Cat.catGraph d m)).2
          ⟨(erase_subset v x.1).trans hxF,
           fun p hp q hq => hxI p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)⟩
      let x' : Cat.CatΩ d m D := ⟨x.1.erase v, hx'm⟩
      have hx'B : x'.1 \ B = I.1 \ B := by
        rw [← hx]
        ext z
        simp only [x', mem_sdiff, mem_erase]
        exact ⟨fun ⟨⟨_, hz⟩, hB⟩ => ⟨hz, hB⟩, fun ⟨hz, hB⟩ => ⟨⟨fun h => hB (h ▸ hvB), hz⟩, hB⟩⟩
      have hcard : (x'.1 ∩ B).card = k := by
        have heq : x'.1 ∩ B = (x.1 ∩ B).erase v := by
          ext z; simp only [x', mem_inter, mem_erase]; tauto
        rw [heq, card_erase_of_mem hv, hn]; rfl
      have hR1 : R x x' := ⟨v, hvS, by simp [SCAn.Poisson.hcAgree, x']⟩
      have hR2 : R x' x := ⟨v, hvS, by simp [SCAn.Poisson.hcAgree, x']⟩
      obtain ⟨h1, h2⟩ := ih x' hx'B hcard
      exact ⟨.head hR1 h1, h2.tail hR2⟩
  exact (key _ I rfl rfl).1.trans (key _ J hIJ.symm rfl).2

private theorem const_on_blk_of_sum_eq_zero {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    {g : Cat.CatΩ d m D → ℝ}
    (hg : ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D, (g - Cat.catP d m D v g) = 0)
    {I J : Cat.CatΩ d m D} (hIJ : Cat.blkAgree d m D L a I J) : g I = g J := by
  have hμ : ∀ ω, 0 < Cat.catWt d m D ω := fun ω =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun w _ => Cat.catLam_pos hd w) ω
  have hPc : ∀ v, ∀ x y, SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D) v x y →
      Cat.catP d m D v g x = Cat.catP d m D v g y := by
    intro v x y hxy
    have hcl : SCAn.Poisson.cls (SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D)) v x =
        SCAn.Poisson.cls (SCAn.Poisson.hcAgree (Cat.catGraph d m) (Cat.catFree d m D)) v y := by
      ext z
      simp only [SCAn.Poisson.mem_cls]
      have heq := SCAn.Poisson.hcAgree_equiv (Cat.catGraph d m) (Cat.catFree d m D) v
      exact ⟨fun h => heq.trans (heq.symm hxy) h, fun h => heq.trans hxy h⟩
    unfold Cat.catP
    rw [SCAn.Poisson.condExp_apply, SCAn.Poisson.condExp_apply, hcl]
  have hener : ∀ v, ∑ ω, Cat.catWt d m D ω * g ω * (g ω - Cat.catP d m D v g ω) =
      ∑ ω, Cat.catWt d m D ω * (g ω - Cat.catP d m D v g ω) ^ 2 := by
    intro v
    have horth := SCAn.Poisson.sum_mul_sub_condExp (𝕜 := ℝ) hμ
      (SCAn.Poisson.hcAgree_equiv (Cat.catGraph d m) (Cat.catFree d m D) v)
      (Cat.catP d m D v g) g (hPc v)
    have hsplit : ∑ ω, Cat.catWt d m D ω * g ω * (g ω - Cat.catP d m D v g ω) =
        ∑ ω, Cat.catWt d m D ω * (g ω - Cat.catP d m D v g ω) ^ 2 +
        ∑ ω, Cat.catWt d m D ω * Cat.catP d m D v g ω * (g ω - Cat.catP d m D v g ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    rw [hsplit]
    simpa [Cat.catP] using horth
  have htot : ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      ∑ ω, Cat.catWt d m D ω * (g ω - Cat.catP d m D v g ω) ^ 2 = 0 := by
    have h0 : ∑ ω, Cat.catWt d m D ω * g ω *
        (∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D, (g - Cat.catP d m D v g)) ω = 0 := by
      rw [hg]; simp
    simp_rw [Finset.sum_apply, Pi.sub_apply, Finset.mul_sum] at h0
    rw [Finset.sum_comm] at h0
    rw [Finset.sum_congr rfl fun v _ => hener v] at h0
    exact h0
  have hzero : ∀ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      ∀ ω, g ω = Cat.catP d m D v g ω := by
    intro v hv ω
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Finset.sum_nonneg fun ω _ =>
      mul_nonneg (hμ ω).le (sq_nonneg _))).1 htot v hv
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ =>
      mul_nonneg (hμ ω).le (sq_nonneg _))).1 h1 ω (Finset.mem_univ _)
    have h3 : (g ω - Cat.catP d m D v g ω) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (hμ ω).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
  have hconn := blk_conn hIJ
  clear hIJ
  induction hconn with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨v, hv, hsv⟩ := hbc
    rw [ih, hzero v hv, hzero v hv _, hPc v _ _ hsv]

private theorem isUnit_blkOp {d m : ℕ} (hd : 2 ≤ d) (D : Finset (ℕ × ℕ)) (L a : ℕ) :
    IsUnit (Cat.blkOp d m D L a) := by
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun w _ => Cat.catLam_pos hd w) I
  have hBeq := blkAgree_equiv d m D L a
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hsum_add : (∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      (g - Cat.catP d m D v g)) + Cat.catPB d m D L a g = 0 := by
    simpa [Cat.blkOp, LinearMap.add_apply, LinearMap.sum_apply] using hg
  have hPB0 : Cat.catPB d m D L a g = 0 := by
    have h1 := congrArg (Cat.catPB d m D L a) hsum_add
    rw [map_add, map_zero, catPB_sum_sub_catP hd D L a g, zero_add] at h1
    have hidem : Cat.catPB d m D L a (Cat.catPB d m D L a g) = Cat.catPB d m D L a g :=
      Cat.condExp_idem hμ hBeq g
    rwa [hidem] at h1
  have hT0 : ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      (g - Cat.catP d m D v g) = 0 := by
    rwa [hPB0, add_zero] at hsum_add
  funext I
  have hconst : ∀ J ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, g J = g I :=
    fun J hJ => (const_on_blk_of_sum_eq_zero hd D L a hT0 (SCAn.Poisson.mem_cls.mp hJ)).symm
  have h0 : Cat.catPB d m D L a g I = 0 := by rw [hPB0]; rfl
  unfold Cat.catPB at h0
  rw [SCAn.Poisson.condExp_apply] at h0
  simp only [RCLike.ofReal_real_eq_id, id] at h0
  have hsum : ∑ J ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, Cat.catWt d m D J * g J =
      (∑ J ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, Cat.catWt d m D J) * g I := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun J hJ => by rw [hconst J hJ]
  rw [hsum, ← mul_assoc] at h0
  have hpos : (0 : ℝ) < ∑ J ∈ SCAn.Poisson.cls (Cat.blkAgree d m D L) a I, Cat.catWt d m D J :=
    Finset.sum_pos (fun J _ => hμ J) ⟨I, SCAn.Poisson.mem_cls.mpr rfl⟩
  rw [inv_mul_cancel₀ hpos.ne', one_mul] at h0
  exact h0

/-- **W4-BLK-EQ** (`CritFPTAS/SCWordsNodes.lean:332`, `proof/words.md:45`). -/
theorem w4_blk_eq_proof {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (L a : ℕ)
    (u : Cat.CatΩ d m D → ℝ) (hu : Cat.catPB d m D L a u = 0) :
    ∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
        (Cat.blkSolve d m D L a u - Cat.catP d m D v (Cat.blkSolve d m D L a u)) = u := by
  have hμ : ∀ I, 0 < Cat.catWt d m D I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d m) (fun w _ => Cat.catLam_pos hd w) I
  have hU := isUnit_blkOp (m := m) hd D L a
  set g := Cat.blkSolve d m D L a u with hgdef
  have hOp : Cat.blkOp d m D L a g = u := by
    have hmul := Ring.mul_inverse_cancel (Cat.blkOp d m D L a) hU
    have e := LinearMap.congr_fun hmul u
    simpa [Cat.blkSolve, hgdef] using e
  have hsum_add : (∑ v ∈ Cat.blkSites d m L a ∩ Cat.catFree d m D,
      (g - Cat.catP d m D v g)) + Cat.catPB d m D L a g = u := by
    simpa [Cat.blkOp, LinearMap.add_apply, LinearMap.sum_apply] using hOp
  have hPB0 : Cat.catPB d m D L a g = 0 := by
    have h1 := congrArg (Cat.catPB d m D L a) hsum_add
    rw [map_add, hu, catPB_sum_sub_catP hd D L a g, zero_add] at h1
    have hidem : Cat.catPB d m D L a (Cat.catPB d m D L a g) = Cat.catPB d m D L a g :=
      Cat.condExp_idem hμ (blkAgree_equiv d m D L a) g
    rwa [hidem] at h1
  rwa [hPB0, add_zero] at hsum_add

end CritFPTAS.SC.Words
