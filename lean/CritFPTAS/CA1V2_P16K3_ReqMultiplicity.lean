import CritFPTAS.CA1V2_P16K3_ReqRoutes
import CritFPTAS.CA1V2_P16K3_MatCount

/-! Multiplicity of a displayed full label in an unwired matrix slot. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRich
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 altAgy
open SC.Words ConcreteC Probe2Layout Probe2Layout.PTree MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {d : ℕ} (x : Instc d)

theorem display_card (L : Plan d) (w : Word d x.t) (wd j : ℕ)
    (name : Option (TieName d)) (s : Fin d) (idx : D6.Index d x.t) (ρ : ℕ)
    (ℓ : ShortLabel (d-1)) (A : Finset (D4.Inc d))
    (ha : ∀ q ∈ A, q ∈ D4.atSlot L x w wd j name s ∧ q.1.ch = .mat ∧
      q.1.term = .z4 ∧ q.1.rho = ρ ∧
      ∃ recd, displays x ⟨w,recd,q,idx⟩ ℓ) :
    A.card ≤ (2*(d+1)) * (2*(d+1)+1) * 2 := by
  let D := D8.slot x w idx ρ
  let z := (ℓ.routes[0]?.bind (D8.arm x D)).getD []
  let γ := (ℓ.routes[1]?.bind (D8.arm x D)).getD z
  let f := fun y : (ℕ × ℕ) × Bool => D4.annotate wd name
    (MatJoint.specify L (prototypes x j s z γ y.1)
      ((switch ℓ).map (fun i => (i, y.2))) .z4 ρ)
  have hin : A ⊆ (pairings x z γ ×ˢ (univ : Finset Bool)).image f := by
    intro q hq
    obtain ⟨hs,hm,ht,hr,r,hd⟩ := ha q hq
    obtain ⟨io,hio,_,he⟩ := slot_code x hs hm
    change (ℓ.routes[0]?.bind (D8.arm x (D8.slot x w idx q.1.rho)) = some (D4.mainLeg q.1)) ∧
      (ℓ.routes[1]?.bind (D8.arm x (D8.slot x w idx q.1.rho)) = q.1.legs[1]?) ∧
      switch ℓ = q.1.alt.map Prod.fst at hd
    rw [hr] at hd
    have hz : z = D4.mainLeg q.1 := by
      unfold z D
      rw [hd.1]
      rfl
    have hg : γ = D4.testLeg q.1 := by
      unfold γ D
      rw [hd.2.1,hz]
      rfl
    have hb : ∃ b : Bool, (switch ℓ).map (fun i => (i,b)) = q.1.alt := by
      rw [hd.2.2]
      cases q.1.alt with
      | none => exact ⟨false,rfl⟩
      | some p => exact ⟨p.2,rfl⟩
    obtain ⟨b,hb⟩ := hb
    refine mem_image.mpr ⟨(io,b),mem_product.mpr ⟨?_,mem_univ _⟩,?_⟩
    · rw [hg,hz]
      exact hio
    · dsimp only [f]
      rw [hg,hz,hb,←ht,←hr]
      exact he.symm
  refine (card_le_card hin).trans (card_image_le.trans ?_)
  rw [card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 (pairings_card x z γ)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRich
