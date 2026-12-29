import CritFPTAS.CA1V2_P16K3_ReqDarkPick
import CritFPTAS.CA1V2_P16K3_ReqRolePath
import CritFPTAS.CA1V2_P16K3_ReqRoleOrbit
import CritFPTAS.CA1V2_P16K3_ReqForeRole

/-! A selected terminal forecast is a sink. All other roles of a connected
component can therefore be summed by the incoming scalar budget. -/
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

def ScalarRole (b : ReqRole.Atom d t) : Prop :=
  ∃ q, b.row = some q ∧ D4.demand q.1 = true

theorem sink_attached {B : Finset (ReqRole.Atom d t)} (r : B)
    (R : ReqRole.Atom d t → ReqRole.Atom d t → Prop)
    {π : B → B} (hp : Follows π) (hs : ∀ y, ¬sends r.val y)
    (hr : ∀ v : B, v ∉ periodicPts π → R v.val (π v).val) :
    Attached R {r.val} (B \ {r.val}) := by
  have he : π r = r := Classical.byContradiction fun h => hs _ (hp.edge r h)
  have ho : Orbit π (0 : Fin 1) (fun _ => r) := by
    refine ⟨fun i j _ => by omega,fun _ => he,fun i => ?_⟩
    exact ⟨fun _ => Fin.zero_le _,fun _ => mk_mem_periodicPts (show 0 < 1 by decide) he⟩
  have hf := orbit_attached R hp.reaches ho hr
  simpa using hf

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

theorem root_in (hz : P₀ γ b) : primary b.owner ∈ encode γ :=
  mem_biUnion.mpr ⟨_,hz.mem,primary_mem _⟩

theorem root_row (hz : P₀ γ b) (he : b.stop = none) :
    (primary b.owner).row = some (clip b.row) := by
  have hr := (single_role L₀ p (hz.terminal he).1).2
  rw [show F₀ b.home = b.owner from hz.canon b.owner hz.mem] at hr
  exact hr

include hx hw in
theorem forecast_attached (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .fore)
    (hc : Cluster.Linked adj (encode γ))
    (hr : ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y) :
    Attached R {primary b.owner} (encode γ \ {primary b.owner}) := by
  have hu := root_in hd Q ε h p x w η a v G hz
  obtain ⟨π,hπ⟩ := exists_follows hc (fun i j k hi hk => Subtype.ext
    (receiver_unique hd Q ε h x w η hx hw hz.self j.property k.property hi hk))
  have hsk := ReqFore.atom_sink hd Q ε h p x w η hx hw hz.self hu
    (root_row hd Q ε h p x w η a v G hz hj.1) hj.2
  refine sink_attached (B := encode γ) ⟨_,hu⟩ R hπ hsk ?_
  intro y hy
  have he : π y ≠ y := fun h => hy (mk_mem_periodicPts (show 0 < 1 by decide) h)
  exact hr y.val y.property _ (π y).property (hπ.edge y he)
    (nonperiodic_scalar hd Q ε h p x w η hx hw hz.self (Cluster.Closed.refl _)
      hπ.next hπ.edge y hy)

include hx hw in
theorem other_prod (hz : P₀ γ b)
    (hf : ∀ u ∈ γ.image Prod.fst, u ≠ b.owner → T₀ u * W₀ (b.part u) ≤ W (primary u)) :
    O₀ γ b ≤ ∏ y ∈ encode γ \ {primary b.owner}, W y := by
  have hi : Set.InjOn primary (↑(γ.image Prod.fst) : Set (CanonPart d x.t)) :=
    fun _ hu _ hv he => mark_inj hd Q ε h x w η hx hw hz.self hu hv
      (congrArg ReqRole.Atom.mark he)
  have he : encode γ \ {primary b.owner} = ((γ.image Prod.fst).erase b.owner).image primary := by
    rw [primary_image hd Q ε h p x w η a v α₀ G hz]
    ext y
    simp only [mem_sdiff,mem_singleton,mem_image,mem_erase]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hne⟩
      exact ⟨u,⟨fun h => hne (congrArg primary h),hu⟩,rfl⟩
    · rintro ⟨u,⟨hne,hu⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,fun h => hne (hi (mem_image.mpr hu) hz.mem h)⟩
  rw [he,prod_image (fun _ hu _ hv he => hi (mem_erase.mp hu).2 (mem_erase.mp hv).2 he)]
  exact prod_le_prod₀ (fun _ _ => mul_nonneg (Real.exp_pos _).le (plain_nn ..))
    (fun u hu => hf u (mem_erase.mp hu).2 (mem_erase.mp hu).1)

include hx hw in
theorem forecast_trees (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .fore)
    (hc : ∀ γ ∈ S, Cluster.Linked adj (encode γ))
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hr : ∀ γ ∈ S, ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (r : A₀) (he : ∀ γ ∈ S, U₁ γ = r) :
    (∑ γ ∈ S, X₁ γ) ≤ Real.exp (A r) := by
  let l := fun γ : Y₀ => encode γ \ {r}
  have hsub (γ) (hγ : γ ∈ S) : {r} ⊆ encode γ := by
    rw [← he γ hγ]
    exact singleton_subset_iff.mpr (root_in hd Q ε h p x w η a v G (hz γ hγ))
  have hi : Set.InjOn l (S : Set Y₀) := by
    intro γ hγ δ hδ heq
    apply ReqRole.injective hd Q ε h p x w η hx hw (hz γ hγ).self (hz δ hδ).self
    exact (sdiff_union_of_subset (hsub γ hγ)).symm.trans
      ((congrArg (· ∪ {r}) heq).trans (sdiff_union_of_subset (hsub δ hδ)))
  have hsum := attached_sum D R W A {r} (S.image l) hn hl (by
    intro U hU
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hU
    refine ⟨sdiff_subset.trans (hdm γ hγ),?_⟩
    dsimp only [l]
    rw [← he γ hγ]
    exact forecast_attached hd Q ε h p x w η a v G hx hw R (hz γ hγ) (hj γ hγ)
      (hc γ hγ) (hr γ hγ))
  rw [sum_image hi,sum_singleton] at hsum
  refine le_trans (sum_le_sum fun γ hγ => ?_) hsum
  dsimp only [l]
  rw [← he γ hγ]
  exact other_prod hd Q ε h p x w η a v G hx hw W (hz γ hγ) (hf γ hγ)

theorem forecast_row (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .fore) :
    b.row = Joint.foreLabel b.home.recd.base.tmark b.home.recd.base.tmark none
      b.home.recd.base.tslot .z4 b.row.1.rho := by
  obtain ⟨c,hc,hmem⟩ := hz.placed
  have hu : b.home ∈ c := hmem b.owner hz.mem
  have hd' := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hu)).1
  have hq : b.row ∈ ReqLayout.back b.home := by rw [(hz.terminal hj.1).1]; simp
  obtain ⟨hp,hs,hn,_⟩ := raw_data (hz.terminal hj.1).2
  have hw' := (ReqRole.back_fields hd' hu hq).2
  obtain ⟨s,hs'⟩ := ReqFore.real_menu hc hu (List.mem_of_mem_drop hq) hj.2
  have he := (Joint.bucket_fore (mem_filter.mp hs').1 hj.2).1
  have hs'' : b.row.1.slot = some s.val := congrArg (fun y => y.1.slot) he
  have es : s = b.home.recd.base.tslot := Fin.ext (Option.some.inj (hs''.symm.trans hs))
  exact he.trans (by rw [es,show b.row.1.pos = _ from hp,show b.row.2.nm = _ from hn,
    hw',hz.change])

theorem forecast_fields (hz : P₀ γ b)
    (hj : b.stop = none ∧ b.row.1.ch = .fore) :
    b.row.1.suppWin.card = 0 ∧ b.row.1.traj = 0 ∧ b.row.1.kappa = 1 + b.row.1.rho := by
  rw [forecast_row hd Q ε h p x w η a v G hz hj]
  refine ⟨rfl,rfl,?_⟩
  simp [RowD.kappa,Joint.foreLabel,D4.annotate,D4.vacant]
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
