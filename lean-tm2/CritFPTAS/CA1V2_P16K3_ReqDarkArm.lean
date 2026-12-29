import CritFPTAS.CA1V2_P16K3_ReqDarkPaths
import CritFPTAS.CA1V2_P16K3_ReqDarkReal
import CritFPTAS.CA1V2_P16K3_ReqRolePinned
import CritFPTAS.CA1V2_P16K3_ReqRoleSample
import CritFPTAS.CA1V2_P16K3_ReqDarkScalarRoot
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

variable {V : (ReqRole.Atom d x.t) → ℝ} {f : (ReqRole.Atom d x.t) → Part d x.t}
  {k : ℕ} {C : Fin (k+1) → Mode.Coupon} {r : Fin (k+1)}
  {N : Finset (Fin (k+1) → (ReqRole.Atom d x.t))} {F : Finset (CanonComp d x.t)} {U : Finset (D4.Inc d)}
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η α₀)
local notation "P₁" => (ReqFine.rates hd ε h)
local notation "Q₁" => (ReqRole.quote hd Q ε h p x w η a v)
local notation "W₁" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "V₁" => (ReqFine.C0 hd ε h)

include hx hw in
theorem arm_pinned (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ))
    (hs : SampleGood hd Q ε h p x η)
    (he : ∀ y ∈ D, Eligible L₀ p x w W₁ (f y) y ∧ V y = Q₁ (f y) y)
    (hV : ∀ y ∈ D, W y ≤ V y)
    (hU : ∀ y ∈ D, ∀ q, y.row = some q → ReqRole.core q ∈ U)
    {H : Header d x.t} {n l g : ℕ} {q : D4.Inc d}
    (hu : ∀ γ ∈ S, P7K.S2w.unw (z γ).row = q)
    (hg : ∀ γ ∈ S, grades (z γ).home = (n,l,g))
    (hh : ∀ γ ∈ S, ReqRole.header (F₀ (z γ).home) = H)
    (hF : ∀ γ ∈ F, P₀ γ (z γ))
    (hp : ∀ γ ∈ S, ∃ u ∈ N, RootPath D R F γ (z γ) r u ∧
      Fibre.Recorded L₀ x w (Function.update f (u 0) (z γ).home) C r u) :
    ∑ γ ∈ S, X₁ γ ≤ armAllowance hd ε (ReqWord.padB hd ε n l g) q *
      ((∏ i ∈ univ.erase 0, (C i).M.treeFee P₁ ν₀ V₁) *
      ∑ ℓ ∈ (Fibre.labels N U).filter (fun ℓ => (ℓ 0).val = q),
        ∏ i ∈ univ.erase 0, ReqFine.μ hd ε h (ℓ i).val *
          ReqFine.vtx hd Q ε h p x w η (ℓ i).val) := by
  let : Inhabited A₀ := ⟨⟨0,0,none,none⟩⟩
  choose! u hu' hp' hr using hp
  refine (arm_paths_sum hd Q ε h p x w η a v G hx hw D R W A S z hn hl hz hj hdm hf hA
    hu hg hp').trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have hsub : S.image u ⊆ N := by
    intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    exact hu' γ hγ
  have hm : S.image u ⊆ ArrowForest.menu D (fun _ => True)
      (spine ((Cluster.blocks adj (F.image encode)).filter fun B => ¬wall B) False) k r := by
    intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    exact (hp' γ hγ).2.1
  have hc : ∀ y ∈ S.image u, ∃ I, Fibre.Recorded L₀ x w (Function.update f (y 0) I) C r y := by
    intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    exact ⟨_,hr γ hγ⟩
  refine Fibre.pinned_tree hd Q ε h p x w η hx hw (fun γ hγ => (hF γ hγ).self)
    hm hc a v hs (H := H) hsub hU ?_ ?_ he hn hV hA
  · intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    rw [(hp' γ hγ).1,← hh γ hγ,show F₀ (z γ).home = (z γ).owner from
      (hz γ hγ).canon _ (hz γ hγ).mem]
    rfl
  · intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    rw [(hp' γ hγ).1]
    exact ⟨_,root_row hd Q ε h p x w η a v G (hz γ hγ) (hj γ hγ).1,
      (raw_core_at ((hz γ hγ).terminal (hj γ hγ).1).2).trans (hu γ hγ)⟩

include hx hw in
theorem arm_samples (hF : ∀ γ ∈ F, P₀ γ (z γ))
    (hN : ∀ y ∈ N, ∃ γ ∈ F, RootPath D R F γ (z γ) r y ∧
      Fibre.Recorded L₀ x w (Function.update f (y 0) (z γ).home) C r y)
    (ℓ : Fin (k+1) → ↥U) (hℓ : ℓ ∈ Fibre.labels N U) :
    ∃ u, Fibre.Sample L₀ x w C r False u (fun i => (ℓ i).val) := by
  obtain ⟨u,hu,he⟩ := Fibre.mem_labels.mp hℓ
  obtain ⟨γ,_,hp,hr⟩ := hN u hu
  exact ⟨u,Fibre.sample hd Q ε h p x w η hx hw F
    (fun γ hγ => ⟨(hF γ hγ).self,a,v,H₀,fun _ _ => 1,
      PlacedRoot.support hd Q ε h p x w η a v G (hF γ hγ)⟩)
    ((path_menu (D := D) (u := u) (S := F) (r := r)
      (mark := fun _ => True)).mp hp.2.1).2.2.2 hr he⟩

include hx hw in
theorem arm_exists (hF : ∀ γ ∈ S, P₀ γ (z γ))
    (he : ∀ y ∈ D, Eligible L₀ p x w W₁ (f y) y)
    {γ : Y₀} (hγ : γ ∈ S)
    (hj : (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hc : Cluster.Linked adj (encode γ))
    (hdm : encode γ ⊆ D)
    (hr : ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y) :
    ∃ k : ℕ, ∃ r : Fin (k+1), ∃ C : Fin (k+1) → Mode.Coupon, ∃ u : Fin (k+1) → A₀,
      RootPath D R S γ (z γ) r u ∧ (∀ i, (C i).Valid P₁) ∧
      Fibre.Recorded L₀ x w (Function.update f (u 0) (z γ).home) C r u ∧
      First (C 0).M (z γ).home (z γ).row (CgZ4 hd ε) := by
  obtain ⟨k,r,u,hp⟩ := path_exists hd Q ε h p x w η a v G hx hw D R S
    (hF γ hγ) hc hdm hr hγ
  have hsp := ((path_menu (D := D) (u := u) (S := S) (r := r)
    (mark := fun _ => True)).mp hp.2.1).2.2.2
  obtain ⟨_,_,q,hq,_⟩ := spine_shape hd Q ε h p x w η hx hw S
    (fun γ hγ => (hF γ hγ).self) hsp
  have hr' := PlacedRoot.prepare hd Q ε h p x w η a v α₀ G hx.1 (hF γ hγ)
    hj.1 hj.2 P₁ rfl rfl f hp.1 (by
      intro i _
      obtain ⟨⟨c,hc,hi⟩,_,ha⟩ := he _ (hdm (hp.2.2.2 (mem_image_of_mem u (mem_univ i))))
      refine ⟨c,hc,hi,?_,ha⟩
      have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
        (List.ne_nil_of_mem hi)).1
      exact fun e => Option.some_ne_none _ ((hq i).2.symm.trans ((row_empty hdc hi ha).mpr e)))
  obtain ⟨C,hC⟩ := record_root hd Q ε h p x w η hx hw S
    (fun γ hγ => ⟨(hF γ hγ).self,a,v,H₀,fun _ _ => 1,
      PlacedRoot.support hd Q ε h p x w η a v G (hF γ hγ)⟩)
    hsp hr'
  exact ⟨k,r,C,u,hp,hC⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
