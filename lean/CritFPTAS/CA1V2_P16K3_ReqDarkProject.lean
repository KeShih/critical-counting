import CritFPTAS.CA1V2_P16K3_ReqDarkRing

/-! Take the projection onto a matrix ring. The selected matrix
role is charged separately, so it is absent from the remaining product. -/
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


private theorem attached_except_root {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (R : α → α → Prop) (w a : α → ℝ)
    (S : Finset β) (branch : β → Finset α) (X : β → ℝ)
    (B : Finset α) (root : α)
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hl : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hi : Set.InjOn branch (S : Set β)) (hr : root ∉ B) (hB : B ⊆ D)
    (hX : ∀ γ ∈ S, X γ ≤ ∏ y ∈ branch γ, w y)
    (hS : ∀ γ ∈ S, branch γ ⊆ D ∧ B ⊆ branch γ ∧
      Attached R (insert root B) (branch γ \ B)) :
    ∑ γ ∈ S, X γ ≤ Real.exp (a root) * ∏ y ∈ B, w y * Real.exp (a y) := by
  have hinj : Set.InjOn (fun γ => branch γ \ B) (S : Set β) := by
    intro γ hγ δ hδ he
    exact hi hγ hδ ((sdiff_union_of_subset (hS γ hγ).2.1).symm.trans
      ((congrArg (· ∪ B) he).trans (sdiff_union_of_subset (hS δ hδ).2.1)))
  have hrest := attached_sum D R w a (insert root B) (S.image fun γ => branch γ \ B)
    hw hl (by
      intro V hV
      obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hV
      exact ⟨sdiff_subset.trans (hS γ hγ).1,(hS γ hγ).2.2⟩)
  rw [sum_image hinj,sum_insert hr,Real.exp_add] at hrest
  rw [prod_mul_distrib, ←Real.exp_sum, mul_comm (∏ y ∈ B, w y), ←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hrest (prod_nonneg fun y hy => hw y (hB hy)))
  rw [sum_mul]
  exact sum_le_sum fun γ hγ => (hX γ hγ).trans_eq (prod_sdiff (hS γ hγ).2.1).symm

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
local notation "L₁" => (fun γ => K₀ (Pick.entry (z γ)))
local notation "P₁" => (ReqWord.padB hd ε)
local notation "H₁" => (fun γ => ReqRole.header (F₀ (Pick.home (z γ))))
local notation "D₁" => (fun γ => grades (Pick.home (z γ)))
variable {γ γ' : CanonComp d x.t} {b c : Pick d x.t} {r : ReqRead.Kernel.Atom d}
  {j k l g : ℕ}
local notation "U₂" => (fun γ => P7K.S2w.unw (Pick.row (z γ)))
local notation "B₂" => (matrixAllowance hd ε)
variable {q : D4.Inc d} {C : ℝ}

local notation "Y₁" => (fun γ => ringTail γ (z γ))
local notation "Y₂" => (fun B => ∏ y ∈ B, W y * Real.exp (A y))

include hx in
theorem matrix_root (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .mat)
    (hA : A (primary b.owner) ≤ σ₀ * (receiverSize (primary b.owner):ℝ))
    (he : P7K.S2w.unw b.row = q) (hg : grades b.home = (k,l,g)) :
    Real.exp (A (primary b.owner)) ≤ matrixAllowance hd ε (P₁ k l g) q.1 := by
  have ha := forecast_actual hd Q ε h p x w η a v G hz hj.1 rfl hg
  have hv := primary_span hd Q ε h p x w hx ha
  rw [show F₀ b.home = b.owner from hz.canon _ hz.mem,markPad,ha.degree,ha.cont,ha.gap] at hv
  rw [matrixAllowance,Real.exp_le_exp,←he]
  refine hA.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_)
    (div_nonneg (D0.small_pos hd h).le (by norm_num)))
  rw [receiverSize,root_row hd Q ε h p x w η a v G hz hj.1,Option.map_some,Option.getD_some]
  have hne : (clip b.row).1.ch ≠ .fore := by
    change b.row.1.ch ≠ .fore
    rw [hj.2]
    decide
  have hdep : ReqRead.depth (clip b.row).1 = b.row.1.rho := by
    change ReqRead.depth (clip b.row).1 = (clip b.row).1.rho
    rw [ReqRead.depth, show (clip b.row).1.term = .z4 from hz.change]
  rw [if_neg hne,hdep]
  change 1 + _ + _ + (MatJoint.length b.row.1 + b.row.1.suppWin.card + _) ≤
    1 + 2 * P₁ k l g + 2 * MatJoint.length b.row.1 + b.row.1.suppWin.card + b.row.1.rho
  omega

def MatrixRings (C : ℝ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∀ r q k l g b,
    (∀ γ ∈ T, L₁ γ = r ∧ U₂ γ = q ∧ D₁ γ = (k,l,g) ∧ H₁ γ = b) →
    ∑ Y ∈ T.image Y₁, Y₂ Y ≤ C


include hx hw in
theorem matrix_header_fibre (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ))
    {c : ReqRole.Header d x.t}
    (he : ∀ γ ∈ S, L₁ γ = r ∧ U₂ γ = q ∧ D₁ γ = (k,l,g) ∧ H₁ γ = c)
    {Y : Finset A₀} (hY : Y ∈ S.image Y₁) :
    ∑ γ ∈ S.filter (fun γ => Y₁ γ = Y), X₁ γ ≤ B₂ (P₁ k l g) q.1 * Y₂ Y := by
  obtain ⟨β,hβ,rfl⟩ := mem_image.mp hY
  have hsub : Y₁ β ⊆ D :=
    (ringTail_sub β (z β)).trans (sdiff_subset.trans (hdm β hβ))
  have hi := matrix_load_inj hd Q ε h p x w η a v G hx hw S z hz hj he
  have hroot := matrix_root hd Q ε h p x w η a v G hx A (hz β hβ) (hj β hβ)
    (hA _ (hdm β hβ (root_in hd Q ε h p x w η a v G (hz β hβ))))
    (he β hβ).2.1 (he β hβ).2.2.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hroot
    (prod_nonneg fun y hy => mul_nonneg (hn y (hsub hy)) (Real.exp_pos _).le))
  refine attached_except_root D R W A _ (fun γ => load γ (z γ)) X₁ _ _ hn hl
    (hi.mono (show (↑(S.filter (fun γ => Y₁ γ = Y₁ β)) : Set Y₀) ⊆ (S : Set Y₀)
      from fun _ hh => (mem_filter.mp hh).1))
    (ringTail_root β (z β)) hsub ?_ ?_
  · intro γ hγ
    have hγ' := (mem_filter.mp hγ).1
    exact other_prod hd Q ε h p x w η a v G hx hw W (hz γ hγ') (hf γ hγ')
  · intro γ hγ
    obtain ⟨hm,heq⟩ := mem_filter.mp hγ
    have hp := matrix_primary_eq hd Q ε h p x w η a v G hx hw S z hz hj he hm hβ heq
    have hu := matrix_root_in hd Q ε h p x w η a v G (hz γ hm) (hj γ hm)
    change primary (z γ).owner = primary (z β).owner at hp
    change ringTail γ (z γ) = ringTail β (z β) at heq
    rw [← heq,← hp]
    refine ⟨sdiff_subset.trans (hdm γ hm),ringTail_sub γ (z γ),?_⟩
    rw [ringTail_diff hu,←ringSet_decomp hu]
    exact matrix_attached hd Q ε h p x w η a v G hx hw R
      (hz γ hm) (hj γ hm) (hc γ hm) (hr γ hm)

include hx hw in
theorem matrix_headers_of_rings (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ))
    (hy : MatrixRings hd Q ε h p x w W A S z C) :
    MatrixHeaders hd Q ε h p x w η a S z C := by
  intro T hT hn' r q k l g c he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hy T hT hn' r q k l g c he)
    (show 0 ≤ B₂ (P₁ k l g) q.1 from (Real.exp_pos _).le))
  rw [←sum_fiberwise_of_maps_to (s := T) (t := T.image Y₁) (g := Y₁) (f := X₁)
    (fun γ hγ => mem_image_of_mem _ hγ),mul_sum]
  exact sum_le_sum fun Y hY => matrix_header_fibre hd Q ε h p x w η a v G hx hw
    D R W A T z hn hl (fun γ hh => hz γ (hT hh)) (fun γ hh => hj γ (hT hh))
    (fun γ hh => hc γ (hT hh)) (fun γ hh => hdm γ (hT hh))
    (fun γ hh => hr γ (hT hh)) (fun γ hh => hf γ (hT hh)) hA he hY

include hx hw in
theorem matrix_by_rings (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ))
    (hs : SampleGood hd Q ε h p x η) (ht : ν₀ ≤ gradesCap hd ε h)
    (hC : 0 ≤ C) (hy : MatrixRings hd Q ε h p x w W A (matrices x S z) z C) :
    MatBudget hd Q ε h p x w η a α₀ (matrices x S z) z
      (C * gradesPrice hd ε h * ν₀) := by
  have hT (γ) (hγ : γ ∈ matrices x S z) : γ ∈ S := (mem_filter.mp hγ).1
  exact matrix_by_headers hd Q ε h p x w η a v G hx hw S z hC hz hs ht
    (matrix_headers_of_rings hd Q ε h p x w η a v G hx hw D R W A (matrices x S z) z hn hl
      (fun γ hh => hz γ (hT γ hh)) (fun _ hh => (mem_filter.mp hh).2)
      (fun γ hh => hc γ (hT γ hh)) (fun γ hh => hdm γ (hT γ hh))
      (fun γ hh => hr γ (hT γ hh)) (fun γ hh => hf γ (hT γ hh)) hA hy)
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
