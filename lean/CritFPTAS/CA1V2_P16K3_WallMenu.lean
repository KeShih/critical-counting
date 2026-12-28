import CritFPTAS.CA1V2_P16K3_WallSites
import CritFPTAS.CA1V2_P16K3_WallUniversal

/-! # Counting restricted histories at a fixed permanent site

All three endpoints and the entire restricted support lie in one interval
about the anchor. The source and the list of event blocks are charged on
their images, so no factor for extensions of a code appears.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open P16
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 600000

structure Code (d t : ℕ) where
  lo : ℕ
  mark : ℕ
  hi : ℕ
  slot : Fin d
  src : Source d t
  es : List (List (Ev d))

variable {d t g R π k T G : ℕ} {δ q : ℝ}

def Fits (g R π k T G : ℕ) (z : Code d t) : Prop :=
  z.lo ≤ z.mark ∧ z.mark ≤ π ∧ π ≤ z.hi ∧
  z.hi + 1 - z.lo ≤ 100*(g+1)*k + T + G ∧
  z.src ∈ D2.sources d t ∧ D2.support R z.src ⊆ Icc z.lo z.hi ∧
  altCodex2.degree R z.src = k ∧ z.es.length ≤ 2*k ∧
  ((z.es.flatMap id).map Spread.lengthE).sum ≤ 100*(g+1)*k + 2*T ∧
  ∀ e ∈ z.es, ∃ (L : Item d) (w : WWord d) (B : Item d), e ∈ coreEvs g L w B

def cap (d g k T G : ℕ) (δ q : ℝ) : ℝ :=
  let N := 100*(g+1)*k + T + G
  ((2*N+1 : ℕ) : ℝ)^3 * (d : ℝ) *
    (2 * (Spread.sourceRate d / δ)^(2*k) * (1+δ)^(2*N+1)) *
    (Spread.univRoute d q ^ (2*k) * (q⁻¹)^(100*(g+1)*k+2*T))

theorem menu (hr : 1 ≤ R) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hq : 0 < q) (hq' : q < 1)
    (Z : Finset (Code d t)) (hz : ∀ z ∈ Z, Fits g R π k T G z) :
    (Z.card : ℝ) ≤ cap d g k T G δ q := by
  let N := 100*(g+1)*k + T + G
  let U := Icc (π-N) (π+N)
  let S := Z.image Code.src
  let A := Z.image Code.es
  have hu : U.card ≤ 2*N+1 := by unfold U; rw [Nat.card_Icc]; omega
  have hsub (z : Code d t) (h : z ∈ Z) : Icc z.lo z.hi ⊆ U := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hz z h
    change z.hi + 1 - z.lo ≤ N at h₄
    intro i hi
    rw [mem_Icc] at hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hs : (S.card : ℝ) ≤ 2 * (Spread.sourceRate d / δ)^(2*k) * (1+δ)^(2*N+1) := by
    refine (Spread.source_sparse hr hδ hδ' (k := k) U (A := S) ?_).trans ?_
    · intro s hs₀
      obtain ⟨z,h,rfl⟩ := mem_image.mp hs₀
      obtain ⟨_,_,_,_,hm,hc,hk,_⟩ := hz z h
      exact ⟨hm,hk.le,hc.trans (hsub z h)⟩
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) hu) (by unfold Spread.sourceRate; positivity)
  have ha : (A.card : ℝ) ≤
      Spread.univRoute d q ^ (2*k) * (q⁻¹)^(100*(g+1)*k+2*T) := by
    refine Spread.bounded_events (g := g) hq hq' _ _ A ?_
    intro es hs₀
    obtain ⟨z,h,rfl⟩ := mem_image.mp hs₀
    obtain ⟨_,_,_,_,_,_,_,he⟩ := hz z h
    exact he
  let pack := fun z : Code d t => (((((z.lo,z.mark),z.hi),z.slot),z.src),z.es)
  have hinj : Function.Injective pack := by
    rintro ⟨a,b,c,i,s,e⟩ ⟨a',b',c',i',s',e'⟩ he
    simp only [pack,Prod.mk.injEq] at he
    obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := he
    rfl
  have hn : Z.card ≤ (((((U ×ˢ U) ×ˢ U) ×ˢ (univ : Finset (Fin d))) ×ˢ S) ×ˢ A).card := by
    refine card_le_card_of_injOn pack ?_ hinj.injOn
    intro z h
    obtain ⟨h₁,h₂,h₃,_⟩ := hz z h
    have hm := hsub z h
    have hl : z.lo ∈ U := hm (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have hj : z.mark ∈ U := hm (mem_Icc.mpr ⟨h₁,by omega⟩)
    have hh : z.hi ∈ U := hm (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_product.mpr ⟨hl,hj⟩,hh⟩,mem_univ _⟩,mem_image_of_mem Code.src h⟩,
      mem_image_of_mem Code.es h⟩
  have hc : Z.card ≤ (2*N+1)^3 * d * S.card * A.card := by
    simp only [card_product,card_univ,Fintype.card_fin] at hn
    refine hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)))
    simpa only [pow_succ,pow_zero,one_mul] using (Nat.pow_le_pow_left hu 3)
  have hc' : (Z.card : ℝ) ≤ ((2*N+1 : ℕ) : ℝ)^3 * (d : ℝ) * S.card * A.card := by
    exact_mod_cast hc
  unfold cap
  refine hc'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
    ha (Nat.cast_nonneg _) ?_)
  unfold Spread.sourceRate
  positivity


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
