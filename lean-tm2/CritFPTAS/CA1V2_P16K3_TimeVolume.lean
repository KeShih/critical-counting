import CritFPTAS.CA1V2_P16K3_TimeMode

/-! Count the modes at fixed decay indices. Both reception positions
are counted at their receiver. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset SC.Phi
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

private def portTag : Port → ℕ × ℕ
  | .none => (0,0)
  | .main p => (1,p)
  | .test p => (2,p)
  | .shift b => (3,b)

private def portSpace (G m : ℕ) :=
  range 4 ×ˢ range ((1+G)*(1+m))

private def chTag : RowCh → ℕ
  | .fore => 0
  | .phys => 1
  | .aux => 2
  | .mat => 3
  | .stop => 4

private def termTag : CTerm → ℕ
  | .static => 0
  | .u2lo => 1
  | _ => 2

private def tags (b : Mode) :=
  (chTag b.ch,b.alt.map Prod.snd,termTag b.term,b.R,b.T,b.a,portTag b.first,portTag b.last)

private def tagSpace (G m : ℕ) :=
  range 4 ×ˢ (univ : Finset (Option Bool)) ×ˢ range 3 ×ˢ range (1+m) ×ˢ
    range (1+m) ×ˢ range (1+m) ×ˢ portSpace G m ×ˢ portSpace G m

theorem Mode.volume (S : Finset Mode) (hv : ∀ b ∈ S, b.Valid) (k l G m a t : ℕ) :
    ((S.filter fun b => b.code = (k,l,G,m,a,t)).card : ℝ) ≤
      576 * (1+(G:ℝ))^2 * (1+(m:ℝ))^5 := by
  have port_inj : Function.Injective portTag := by
    intro a b he
    cases a <;> cases b <;> simp_all [portTag]
  have port_mem {p : Port} {G m : ℕ} (hp : p.Valid G m) :
      portTag p ∈ portSpace G m := by
    cases p <;> simp only [Port.Valid] at hp <;>
      simp [portTag,portSpace,Nat.add_mul,Nat.mul_add] <;> omega
  have ch_inj : Function.Injective chTag := by
    intro a b he
    cases a <;> cases b <;> simp_all [chTag]
  have term_inj {x y : Mode} (hx : x.Valid) (hy : y.Valid)
      (he : termTag x.term = termTag y.term)
      (hd : MatJoint.uDepth x.term = MatJoint.uDepth y.term) : x.term = y.term := by
    rcases hx.terms with h | h | ⟨i,h⟩ <;>
      rcases hy.terms with g | g | ⟨j,g⟩ <;>
      simp_all [termTag,MatJoint.uDepth]
  have alt_inj {x y : Option (ℕ × Bool)}
      (he : x.map Prod.snd = y.map Prod.snd)
      (ha : (x.map Prod.fst).getD 0 = (y.map Prod.fst).getD 0) : x = y := by
    rcases x with _ | ⟨i,b⟩ <;> rcases y with _ | ⟨j,c⟩ <;> simp_all
  have tags_inj {x y : Mode} (hx : x.Valid) (hy : y.Valid)
      (hc : x.code = y.code) (he : tags x = tags y) : x = y := by
    simp only [Mode.code,Prod.mk.injEq] at hc
    simp only [tags,Prod.mk.injEq] at he
    obtain ⟨hk,hl,hG,_,ha,hd⟩ := hc
    obtain ⟨hch,hs,ht,hR,hT,ha',hf,hl'⟩ := he
    have h1 : x.k = y.k := by have := hx.pos; have := hy.pos; omega
    have h2 := ch_inj hch
    have h3 := alt_inj hs ha
    have h4 := term_inj hx hy ht hd
    have h5 := port_inj hf
    have h6 := port_inj hl'
    cases x; cases y
    simp only at h1 hl hG hR hT ha' h2 h3 h4 h5 h6
    simp only [h1,hl,hG,hR,hT,ha',h2,h3,h4,h5,h6]
  have tag_mem {x : Mode} (hx : x.Valid) : tags x ∈ tagSpace x.G x.m := by
    have hch : chTag x.ch < 4 := by
      have hn := hx.chan
      cases h : x.ch <;> simp_all [chTag]
    have ht : termTag x.term < 3 := by cases x.term <;> simp [termTag]
    have hl := hx.left
    have hr := hx.right
    simp only [tags,tagSpace,mem_product,mem_range,mem_univ]
    refine ⟨hch,trivial,ht,?_,?_,?_,port_mem hx.fst,port_mem hx.snd⟩ <;>
      unfold Mode.m <;> omega
  let U := S.filter fun b => b.code = (k,l,G,m,a,t)
  have hh : U.card ≤ (tagSpace G m).card := by
    refine card_le_card_of_injOn tags ?_ ?_
    · intro x hx
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      simp only [Mode.code,Prod.mk.injEq] at h2
      rw [← h2.2.2.1,← h2.2.2.2.1]
      exact tag_mem (hv x h1)
    · intro x hx y hy he
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      obtain ⟨h3,h4⟩ := mem_filter.mp hy
      exact tags_inj (hv _ h1) (hv _ h3) (h2.trans h4.symm) he
  refine (Nat.cast_le (α:=ℝ) |>.mpr hh).trans_eq ?_
  simp only [tagSpace,portSpace,card_product,card_range,card_univ,Fintype.card_option,Fintype.card_bool]
  push_cast
  ring

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
