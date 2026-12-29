import CritFPTAS.CA1V2_P16K3_ReqDarkProject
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


open private attached_except_root from CritFPTAS.CA1V2_P16K3_ReqDarkProject

def armAllowance (hd : 2 ≤ d) (ε : ℝ) (P : ℕ) (q : D4.Inc d) :=
  Real.exp (D0.small hd ε / 65536 * (10 + 2 * (P:ℝ) +
    8 * ((D4.mainLeg q.1).length - 1 : ℕ) + 8 * q.1.suppWin.card + 4 * q.1.rho))

def RootPath (D : Finset (ReqRole.Atom d t)) (R : ReqRole.Atom d t → ReqRole.Atom d t → Prop)
    (S : Finset (CanonComp d t)) (γ : CanonComp d t) (b : Pick d t) {k : ℕ}
    (r : Fin (k+1)) (u : Fin (k+1) → ReqRole.Atom d t) : Prop :=
  u 0 = primary b.owner ∧
  u ∈ ArrowForest.menu D (fun _ => True) (spine ((Cluster.blocks adj (S.image encode)).filter
    fun B => ¬wall B) False) k r ∧
  Attached R (univ.image u) (encode γ \ univ.image u) ∧ univ.image u ⊆ encode γ


theorem path_menu {D : Finset (ReqRole.Atom d t)} {mark : ReqRole.Atom d t → Prop}
    {S : Finset (CanonComp d t)} {k : ℕ} {r : Fin (k+1)} {u : Fin (k+1) → ReqRole.Atom d t} :
    u ∈ ArrowForest.menu D mark (spine ((Cluster.blocks adj (S.image encode)).filter
        fun B => ¬wall B) False) k r ↔ (∀ i, u i ∈ D) ∧ Injective u ∧ mark (u 0) ∧
      spine ((Cluster.blocks adj (S.image encode)).filter fun B => ¬wall B) False k r u := by
  rw [ArrowForest.menu,mem_filter,Fintype.mem_piFinset]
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

theorem PlacedRoot.no_wall (hz : P₀ γ b) : ¬wall (encode γ) := by
  intro hh
  obtain ⟨n,hn,hw⟩ := (wall_iff γ).mp hh
  have hn' := mem_image_of_mem (s := γ) Prod.fst hn
  have he := hz.kind _ hn'
  change (F₀ (b.part n.1)).core.recd.base.tkind = .D at he
  rw [hz.canon _ hn',hw] at he
  contradiction

include hx hw in
theorem path_exists (hz : P₀ γ b) (hc : Cluster.Linked adj (encode γ))
    (hdm : encode γ ⊆ D)
    (hr : ∀ u ∈ encode γ, ∀ y ∈ encode γ, sends u y → ScalarRole u → R u y)
    (hmem : γ ∈ S) :
    ∃ k : ℕ, ∃ r : Fin (k+1), ∃ u : Fin (k+1) → A₀, RootPath D R S γ b r u := by
  obtain ⟨π,hπ⟩ := exists_follows hc (fun i j k hi hk => Subtype.ext
    (receiver_unique hd Q ε h x w η hx hw hz.self j.property k.property hi hk))
  let y : ↥(encode γ) := ⟨_,root_in hd Q ε h p x w η a v G hz⟩
  obtain ⟨k,r,u,ho,he⟩ := first_repeat hπ.reaches y
  have hB : encode γ ∈ (Cluster.blocks adj (S.image encode)).filter (fun B => ¬wall B) :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨encode γ,mem_image_of_mem _ hmem,mem_filter.mpr
      ⟨mem_powerset.mpr Subset.rfl,Cluster.Closed.refl _,hc⟩⟩,
      PlacedRoot.no_wall hd Q ε h p x w η a v G hz⟩
  refine ⟨k,r,(fun i => (u i).val),congrArg Subtype.val he,?_,?_,?_⟩
  · exact path_menu.mpr ⟨fun i => hdm (u i).property,
      fun _ _ e => ho.inj (Subtype.ext e),True.intro,_,hB,π,hπ,u,ho,rfl,False.elim⟩
  · refine orbit_attached R hπ.reaches ho ?_
    intro z hy
    have hne : π z ≠ z := fun h => hy (mk_mem_periodicPts (show 0 < 1 by decide) h)
    exact hr z.val z.property _ (π z).property (hπ.edge z hne)
      (nonperiodic_scalar hd Q ε h p x w η hx hw hz.self (Cluster.Closed.refl _)
        hπ.next hπ.edge z hy)
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (u i).property

include hx in
theorem arm_root (hz : P₀ γ b) (hj : b.stop = none ∧ D4.demand b.row.1)
    (hA : A (primary b.owner) ≤ σ₀ * (receiverSize (primary b.owner):ℝ))
    {q : D4.Inc d} {n l g : ℕ} (he : P7K.S2w.unw b.row = q)
    (hg : grades b.home = (n,l,g)) :
    Real.exp (A (primary b.owner)) ≤ armAllowance hd ε (ReqWord.padB hd ε n l g) q := by
  have ha := forecast_actual hd Q ε h p x w η a v G hz hj.1 rfl hg
  have hv := primary_span hd Q ε h p x w hx ha
  rw [show F₀ b.home = b.owner from hz.canon _ hz.mem,markPad,ha.degree,ha.cont,ha.gap] at hv
  have hde : D4.demand (P7K.S2w.unw b.row).1 := hj.2
  obtain ⟨_,_,hl,_⟩ := P7K.S1.C1c.atSlot_demand (hz.terminal hj.1).2 hde
  change b.row.1.legs = _ at hl
  have hm : MatJoint.length (clip b.row).1 ≤ 2 * ((D4.mainLeg b.row.1).length - 1) := by
    change MatJoint.length b.row.1 ≤ _
    have hleg : D4.testLeg b.row.1 = D4.mainLeg b.row.1 := by simp [D4.testLeg,hl]
    rw [MatJoint.length,hleg,two_mul]
    exact Nat.sub_le _ _
  have hdep : ReqRead.depth (clip b.row).1 = b.row.1.rho := by
    change ReqRead.depth (clip b.row).1 = (clip b.row).1.rho
    rw [ReqRead.depth, show (clip b.row).1.term = .z4 from hz.change]
  have hne : (clip b.row).1.ch ≠ .fore := by
    change b.row.1.ch ≠ .fore
    intro hn
    have := hj.2
    simp [D4.demand,hn] at this
  rw [armAllowance,Real.exp_le_exp,←he]
  refine hA.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (D0.small_pos hd h).le (by norm_num)))
  rw [receiverSize,root_row hd Q ε h p x w η a v G hz hj.1,Option.map_some,Option.getD_some,
    if_neg hne,hdep]
  change _ ≤ 10 + 2 * ((ReqWord.padB hd ε n l g):ℝ) +
    8 * ((D4.mainLeg b.row.1).length - 1 : ℕ) + 8 * b.row.1.suppWin.card + 4 * b.row.1.rho
  have heq : (clip b.row).1.suppWin.card = b.row.1.suppWin.card := rfl
  rw [heq]
  norm_cast
  omega

variable {k : ℕ} {r : Fin (k+1)}

include hx hw in
theorem arm_path_others (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ)) (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    {F : Finset Y₀} {seq₁ : Fin (k+1) → A₀}
    (hp : ∀ γ ∈ S, RootPath D R F γ (z γ) r seq₁)
    (hs : S.Nonempty) :
    ∑ γ ∈ S, X₁ γ ≤
      Real.exp (A (seq₁ 0)) * ∏ i ∈ univ.erase 0, W (seq₁ i) * Real.exp (A (seq₁ i)) := by
  obtain ⟨β,hβ⟩ := hs
  have hi : Injective seq₁ := ((path_menu (u := seq₁) (D := D) (mark := fun _ => True) (S := F) (r := r)).mp (hp β hβ).2.1).2.1
  let B := (univ.erase 0).image seq₁
  have hB : insert (seq₁ 0) B = univ.image seq₁ := by
    unfold B
    rw [← image_insert,insert_erase (mem_univ _)]
  have hy : seq₁ 0 ∉ B := by
    intro hy
    obtain ⟨i,hi',he⟩ := mem_image.mp hy
    exact (mem_erase.mp hi').1 (hi he)
  have hy' : B ⊆ univ.image seq₁ := image_subset_image (erase_subset _ _)
  have hsub (γ) (hγ : γ ∈ S) : {seq₁ 0} ⊆ encode γ :=
    singleton_subset_iff.mpr ((hp γ hγ).2.2.2 (mem_image_of_mem _ (mem_univ _)))
  let l := fun γ : Y₀ => encode γ \ {seq₁ 0}
  have hinj : Set.InjOn l (S : Set Y₀) := by
    intro γ hγ δ hδ heq
    apply ReqRole.injective hd Q ε h p x w η hx hw (hz γ hγ).self (hz δ hδ).self
    exact (sdiff_union_of_subset (hsub γ hγ)).symm.trans
      ((congrArg (· ∪ {seq₁ 0}) heq).trans (sdiff_union_of_subset (hsub δ hδ)))
  have hbound := attached_except_root D R W A S l X₁ B (seq₁ 0) hn hl hinj hy
    (hy'.trans ((hp β hβ).2.2.2.trans (hdm β hβ))) (by
      intro γ hγ
      dsimp only [l]
      rw [(hp γ hγ).1]
      exact other_prod hd Q ε h p x w η a v G hx hw W (hz γ hγ) (hf γ hγ)) (by
      intro γ hγ
      refine ⟨sdiff_subset.trans (hdm γ hγ),?_,?_⟩
      · intro y hm
        refine mem_sdiff.mpr ⟨(hp γ hγ).2.2.2 (hy' hm),?_⟩
        intro he
        exact hy ((mem_singleton.mp he) ▸ hm)
      · have he : l γ \ B = encode γ \ insert (seq₁ 0) B := by
          ext y
          simp only [l,mem_sdiff,mem_singleton,mem_insert,not_or]
          tauto
        rw [he,hB]
        exact (hp γ hγ).2.2.1)
  unfold B at hbound
  rw [prod_image hi.injOn] at hbound
  exact hbound

include hx hw in
theorem arm_paths_sum (hn : ∀ y ∈ D, 0 ≤ W y)
    (hl : ∀ y, ∑ u ∈ D.filter (fun u => R u y), W u * Real.exp (A u) ≤ A y)
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ D4.demand (z γ).row.1)
    (hdm : ∀ γ ∈ S, encode γ ⊆ D)
    (hf : ∀ γ ∈ S, ∀ u ∈ γ.image Prod.fst, u ≠ (z γ).owner →
      T₀ u * W₀ ((z γ).part u) ≤ W (primary u))
    (hA : ∀ y ∈ D, A y ≤ σ₀ * (receiverSize y:ℝ))
    {F : Finset Y₀} {n l g : ℕ} {q : D4.Inc d}
    (hu : ∀ γ ∈ S, P7K.S2w.unw (z γ).row = q)
    (hg : ∀ γ ∈ S, grades (z γ).home = (n,l,g))
    {f : Y₀ → Fin (k+1) → A₀} (hp : ∀ γ ∈ S, RootPath D R F γ (z γ) r (f γ)) :
    ∑ γ ∈ S, X₁ γ ≤ armAllowance hd ε (ReqWord.padB hd ε n l g) q *
      ∑ u ∈ S.image f, ∏ i ∈ univ.erase 0, W (u i) * Real.exp (A (u i)) := by
  rw [←sum_fiberwise_of_maps_to (s := S) (t := S.image f) (g := f) (f := X₁)
    (fun γ hγ => mem_image_of_mem _ hγ),mul_sum]
  refine sum_le_sum fun u hU => ?_
  obtain ⟨β,hβ,rfl⟩ := mem_image.mp hU
  let T := S.filter (fun γ => f γ = f β)
  have hs : T ⊆ S := filter_subset _ _
  have ht (γ) (hγ : γ ∈ T) : RootPath D R F γ (z γ) r (f β) :=
    (mem_filter.mp hγ).2 ▸ hp γ (hs hγ)
  have hroot := arm_root hd Q ε h p x w η a v G hx A (hz β hβ) (hj β hβ)
    (hA _ (hdm β hβ (root_in hd Q ε h p x w η a v G (hz β hβ)))) (hu β hβ) (hg β hβ)
  rw [←(hp β hβ).1] at hroot
  exact (arm_path_others hd Q ε h p x w η a v G hx hw D R W A T z hn hl
    (fun γ hy => hz γ (hs hy)) (fun γ hy => hdm γ (hs hy)) (fun γ hy => hf γ (hs hy))
    ht ⟨β,mem_filter.mpr ⟨hβ,rfl⟩⟩).trans
      (mul_le_mul_of_nonneg_right hroot (prod_nonneg fun i _ =>
        mul_nonneg (hn _ (((path_menu (u := f β) (D := D) (mark := fun _ => True) (S := F) (r := r)).mp (hp β hβ).2.1).1 i)) (Real.exp_pos _).le))
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
