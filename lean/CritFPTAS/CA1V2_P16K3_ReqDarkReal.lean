import CritFPTAS.CA1V2_P16K3_ReqDarkProject
import CritFPTAS.CA1V2_P16K3_ReqMatTail
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}


private theorem zip_unit {X Y : Type*} (f : X → Y → ℝ)
    (hf : ∀ x y, f x y = 1) (l : List X) (r : List Y) : (List.zipWith f l r).prod = 1 := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    cases r with
    | nil => simp
    | cons y r => simp [hf,ih]

private theorem omit_zero {α : Type*} [DecidableEq α] {k : ℕ} (u : Fin (k+1) → α) :
    univ.image (fun i : Fin k => u i.succ) = (univ.erase 0).image u := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i.succ,mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩,hi⟩
  · intro hy
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    cases i using Fin.cases with
    | zero => exact False.elim ((mem_erase.mp hi).1 rfl)
    | succ i => exact mem_image.mpr ⟨i,mem_univ _,he⟩

theorem raw_core_at {L : Plan d} {x : Instc d} {w : Word d x.t}
    {I : Part d x.t} {q : D4.Inc d} (hs : rawSlot L x w I q) :
    ReqRole.core (clip q) = P7K.S2w.unw q := by
  have hn := (raw_data hs).2.2.1
  obtain ⟨r,i,j,k,l,n,u,w0,e⟩ := q
  change u = none at hn
  subst u
  rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))

variable {γ : CanonComp d x.t} {b : Pick d x.t}

theorem PlacedRoot.support (hz : P₀ γ b) :
    compWeight (partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η α₀))
      (fun _ _ => 1) γ ≠ 0 := by
  unfold compWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro u hu
  rw [nodeWeight]
  refine mul_ne_zero (hz.pos _ (mem_image_of_mem _ hu)) ?_
  refine Ne.symm (ne_of_lt ?_)
  rw [zip_unit _ (by intro q o; cases o <;> rfl)]
  exact zero_lt_one

include hx hw in
theorem realized (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .mat) (hc : Cluster.Linked adj (encode γ)) :
    MatTail.Realized hd Q ε h p x w η a (ringTail γ b) (P7K.S2w.unw b.row) := by
  obtain ⟨k,u,hk,h0,hi,he,hs⟩ := matrix_orbit hd Q ε h p x w η a v G hx hw hz hj hc
  let l := fun i : Fin k => u i.succ
  refine ⟨k,l,hk,fun _ _ e => Fin.succ_injective _ (hi e),(omit_zero u).trans he,?_⟩
  have ht : MatTail.put (u 0) l = u := by
    funext i
    cases i using Fin.cases <;> rfl
  choose q hq hm using (fun i => (hs i).2.1)
  refine ⟨γ,u 0,q,hz.self,⟨v,_,_,PlacedRoot.support hd Q ε h p x w η a v G hz⟩,?_,?_⟩
  · have he := hq 0
    rw [h0,root_row hd Q ε h p x w η a v G hz hj.1] at he
    rw [←Option.some.inj he]
    exact raw_core_at (hz.terminal hj.1).2
  · rw [ht]
    exact fun i => ⟨(hs i).1,hq i,hm i,(hs i).2.2⟩

include hx hw in
theorem matrix_rings_from_tails (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (U : Finset (D4.Inc d)) (hY : ∀ y ∈ D, ∀ q, y.row = some q → ReqRole.core q ∈ U)
    (ht : ∀ q : ↥U, ∀ T : Finset (Finset A₀), (∀ Y ∈ T, Y ⊆ D ∧
      MatTail.Realized hd Q ε h p x w η a Y q.val) →
      ∑ Y ∈ T, ∏ y ∈ Y, W y * Real.exp (A y) ≤ 1) :
    MatrixRings hd Q ε h p x w W A S z 1 := by
  intro T hT hT' r q k l g c he
  obtain ⟨β,hβ⟩ := hT'
  have hb := hz β (hT hβ)
  have hq : q ∈ U := by
    have hbare : P7K.S2w.unw (z β).row = q := (he β hβ).2.1
    rw [← hbare,← raw_core_at (hb.terminal (hj β (hT hβ)).1).2]
    exact hY _ (hdm β (hT hβ) (root_in hd Q ε h p x w η a v G hb)) _
      (root_row hd Q ε h p x w η a v G hb (hj β (hT hβ)).1)
  refine ht ⟨q,hq⟩ _ ?_
  intro Y hY'
  obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hY'
  have hy := hT hγ
  refine ⟨(ringTail_sub γ (z γ)).trans (sdiff_subset.trans (hdm γ hy)),?_⟩
  have hv := realized hd Q ε h p x w η a v G hx hw (hz γ hy) (hj γ hy) (hc γ hy)
  have hbare : P7K.S2w.unw (z γ).row = q := (he γ hγ).2.1
  rw [hbare] at hv
  exact hv
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
