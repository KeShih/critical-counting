import CritFPTAS.CA1V2_P16K3_ReqRep

/-! # Canonical time components of a purely required occurrence

An active row points to its own part. The resulting components depend
only on the intersections of time sites. The loop records activity only,
without assuming that an actual delivery to the same part is possible.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqSelf
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open scoped Classical
open altAgy altAgyR2 altAgy.W2
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (r : PlacedReq hd Q ε h p x w)
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "u₀" => (canonPart L₀ p)
local notation "Γ₀" => (CanonComp d x.t)

def loop : ChoiceMap hd Q ε h p x w r := fun i q =>
  if A₀ ((r.1.1.2.get i).recd,(D4.rows (r.1.1.2.get i).recd).get q) then some i else none

def stamp (u : CanonPart d x.t) : CanonNode d x.t :=
  (u,(List.finRange (D4.rows u.core.recd).length).map fun q =>
    if A₀ (u.core.recd,(D4.rows u.core.recd).get q) then some u else none)

local notation "f₀" => (loop hd Q ε h p x w η r)
local notation "M₀" => (mkNode hd Q ε h p x w r f₀)
local notation "ρ₀" => (mkComp hd Q ε h p x w r f₀)
local notation "R₀" => (partReach hd Q ε h p x w r f₀)
local notation "E₀" => (eqClass hd Q ε h p x w r f₀)
local notation "s₀" => (stamp hd Q ε h p x w η)

def goodSelf (γ : Γ₀) := ∃ r : PlacedReq hd Q ε h p x w,
  γ ∈ mkComp hd Q ε h p x w r (loop hd Q ε h p x w η r)
local notation "G₀" => (goodSelf hd Q ε h p x w η)

theorem valid : ValidChoice hd Q ε h p x w η r f₀ := by
  intro i q
  unfold loop
  split
  · next ha => exact ⟨fun _ => ha,fun _ => rfl⟩
  · next ha => exact ⟨fun h => by contradiction,fun h => (ha h).elim⟩

theorem unique {f : ChoiceMap hd Q ε h p x w r}
    (hf : ValidChoice hd Q ε h p x w η r f)
    (hs : ∀ i q j, f i q = some j → i = j) : f = f₀ := by
  funext i q
  have hi := hf i q
  unfold loop
  cases hq : f i q with
  | none =>
    exact Eq.symm (if_neg (fun h => by have := hi.mpr h; simp [hq] at this))
  | some j =>

    rw [if_pos (hi.mp (by simp [hq])),hs i q _ hq]

theorem node (i : Fin r.1.1.2.length) : M₀ i = s₀ (u₀ (r.1.1.2.get i)) := by
  unfold mkNode stamp
  refine Prod.ext rfl ?_
  dsimp only
  refine List.map_congr_left (fun q _ => ?_)
  unfold loop
  have hmap {α β : Type} (f : α → β) (P : Prop) [Decidable P] (a : α) :
      Option.map f (if P then some a else none) = if P then some (f a) else none := by
    by_cases hp : P
    · rw [if_pos hp,if_pos hp] <;> rfl
    · rw [if_neg hp,if_neg hp] <;> rfl
  exact hmap (fun j : Fin r.1.1.2.length => u₀ (r.1.1.2.get j))
    (A₀ ((r.1.1.2.get i).recd,(D4.rows (r.1.1.2.get i).recd).get q)) i

theorem good (γ : Γ₀) (hγ : γ ∈ ρ₀) : G₀ γ := ⟨r,hγ⟩

theorem all {γ : Γ₀} (hγ : G₀ γ) : γ ∈ allReqComps hd Q ε h p x w η := by
  obtain ⟨r,hr⟩ := hγ
  exact (mem_allReqComps_iff hd Q ε h p x w η γ).mpr
    ⟨r,_,valid hd Q ε h p x w η r,hr⟩

theorem stamped {γ : Γ₀} (hγ : G₀ γ) {e} (he : e ∈ γ) : e = s₀ e.1 := by
  obtain ⟨r,hr⟩ := hγ
  obtain ⟨k,_,rfl⟩ := mem_image.mp hr
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact node hd Q ε h p x w η r i

theorem stamp_eq {γ : Γ₀} (hγ : G₀ γ) : γ = (γ.image Prod.fst).image s₀ := by
  ext e
  constructor
  · intro he
    exact mem_image.mpr ⟨_,mem_image_of_mem Prod.fst he,(stamped hd Q ε h p x w η hγ he).symm⟩
  · intro he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rwa [← stamped hd Q ε h p x w η hγ hz]

theorem injective : Set.InjOn (fun γ : Γ₀ => γ.image Prod.fst) {γ | G₀ γ} := by
  intro γ hγ γ' hγ' he
  exact (stamp_eq hd Q ε h p x w η hγ).trans
    ((congrArg (fun s : Finset (CanonPart d x.t) => s.image s₀) he).trans
      (stamp_eq hd Q ε h p x w η hγ').symm)

theorem adjacency (i j : Fin r.1.1.2.length) :
    partAdj hd Q ε h p x w r f₀ i j ↔
      ¬Disjoint (Fibre.sites L₀ (r.1.1.2.get i)) (Fibre.sites L₀ (r.1.1.2.get j)) := by
  refine ⟨fun hadj => ?_,Or.inl⟩
  rcases hadj with hadj | hadj
  · exact hadj
  have hs (i j : Fin r.1.1.2.length) (q) (h : f₀ i q = some j) : i = j := by
    unfold loop at h
    split at h
    · exact Option.some.inj h
    contradiction
  have he : i = j := by
    rcases hadj with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact hs i j q hq
    exact (hs j i q hq).symm
  subst j
  exact not_disjoint_iff.mpr (by obtain ⟨s,h⟩ := sites_nonempty L₀ (r.1.1.2.get i); exact ⟨s,h,h⟩)

include hx in
theorem slice (γ : Γ₀) (hγ : γ ∈ ρ₀) :
    let c := r.1.1.2.filter (ReqRep.keep L₀ p γ)
    γ.Nonempty ∧ c ≠ [] ∧ W2.PureReq L₀ p x c ∧
      (c.map u₀).toFinset = γ.image Prod.fst := by
  have hdj := ReqRep.disjoint_filter hd Q ε h p x w hx r f₀ γ hγ
  refine ⟨?_,?_,ReqRep.pure_filter L₀ p x r.1.1.2 _ r.2 hdj,
    ReqRep.filter_canon hd Q ε h p x w r f₀ γ hγ⟩
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
    exact ⟨M₀ k,mem_image_of_mem M₀ (mem_filter.mpr ⟨mem_univ k,
      partReach_refl hd Q ε h p x w r f₀ k⟩)⟩
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨r.1.1.2.get_mem k,
      (ReqRep.keep_iff hd Q ε h p x w hx r f₀ k k).mpr
        (partReach_refl hd Q ε h p x w r f₀ k)⟩)

theorem self_slot {γ : Γ₀} (hγ : G₀ γ) {e} (he : e ∈ γ)
    (q : Fin (D4.rows e.1.core.recd).length) :
    e.2[q.val]? = some (if A₀ (e.1.core.recd,(D4.rows e.1.core.recd).get q)
      then some e.1 else none) := by
  have hs : e.2 = (s₀ e.1).2 := congrArg Prod.snd (stamped hd Q ε h p x w η hγ he)
  have hlt : q.val < (List.finRange (D4.rows e.1.core.recd).length).length := by simp
  rw [hs]
  simp only [stamp,List.getElem?_map,List.getElem?_eq_getElem hlt,List.getElem_finRange,
    Option.map_some,Fin.cast_mk,Fin.eta]

open private ReqRep.nonopt from CritFPTAS.CA1V2_P16K3_ReqRep
open ReqRep
include hx in
theorem site_connected
    (γ : CanonComp d x.t) (hγ : γ ∈ ρ₀)
    :
    P16K.LinkConnected hd Q ε h x w (r.1.1.2.filter (ReqRep.keep L₀ p γ)) := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
  let c := r.1.1.2.filter (ReqRep.keep L₀ p ((E₀ k).image M₀))
  have mem (i : Fin r.1.1.2.length) (hi : R₀ k i) : r.1.1.2.get i ∈ c :=
    List.mem_filter.mpr ⟨r.1.1.2.get_mem i, (ReqRep.keep_iff hd Q ε h p x w hx r f₀ k i).mpr hi⟩
  have index (I : Part d x.t) (hI : I ∈ c) : ∃ i, R₀ k i ∧ r.1.1.2.get i = I := by
    obtain ⟨hI,hi⟩ := List.mem_filter.mp hI
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    exact ⟨i,(ReqRep.keep_iff hd Q ε h p x w hx r f₀ k i).mp hi,rfl⟩
  intro a b hp ha hb
  obtain ⟨A,hA⟩ := List.exists_mem_of_ne_nil a ha
  obtain ⟨B,hB⟩ := List.exists_mem_of_ne_nil b hb
  obtain ⟨i,hki,rfl⟩ := index A (hp.symm.subset (List.mem_append_left _ hA))
  obtain ⟨j,hkj,rfl⟩ := index B (hp.symm.subset (List.mem_append_right _ hB))
  rw [P16K.P1.linked_iff]
  have key : ∀ l, R₀ i l → r.1.1.2.get l ∈ a ∨
      ∃ I ∈ a, ∃ J ∈ b, P16K.P1.LinkP hd Q ε h x w I J := by
    intro l hil
    induction hil with
    | refl => exact Or.inl hA
    | @tail l l' hil hll' ih =>
      rcases ih with hl | hex
      · have hkl := partReach_trans hd Q ε h p x w r f₀ hki hil
        have hkl' : R₀ k l' := Relation.ReflTransGen.tail hkl hll'
        rcases List.mem_append.mp (hp.subset (mem l' hkl')) with h1 | h2
        · exact Or.inl h1
        refine Or.inr ⟨_,hl,_,h2,?_⟩
        exact Or.inl (P16K.P1.sites_sub_sites' ((adjacency hd Q ε h p x w η r l l').mp hll'))
      · exact Or.inr hex
  have hij := partReach_trans hd Q ε h p x w r f₀ (partReach_symm hd Q ε h p x w r f₀ hki) hkj
  rcases key j hij with h1 | hex
  · exact ⟨_,h1,_,hB,P16K.P1.linkP_refl hd Q ε h x w _⟩
  · exact hex

include hx hw in
theorem project
    (γ : CanonComp d x.t) (hγ : γ ∈ ρ₀)
    :
    ∃ j : P16K.Comp hd Q ε h p x w,
      let c := (D8.placements L₀ p x w).get j.1
      (c.map (canonPart L₀ p)).toFinset = γ.image Prod.fst ∧ W2.PureReq L₀ p x c ∧
      List.Forall₂ (W2.PartEquiv L₀ p) (r.1.1.2.filter (ReqRep.keep L₀ p γ)) c ∧
      (r.1.1.2.filter (ReqRep.keep L₀ p γ)).map (canonPart L₀ p) = c.map (canonPart L₀ p) := by
  obtain ⟨a,ha,he,hc,hp⟩ := ReqRep.project hd Q ε h p x w hx hw r f₀ γ hγ
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  let c := r.1.1.2.filter (ReqRep.keep L₀ p γ)
  have hfn : List.Forall₂ (altAgy.PartEquiv L₀ p x w) c (c.map (P21.Transport.part a)) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun I hi => (he I hi).1.toSites
  have hne : c ≠ [] := by
    unfold c
    obtain ⟨k,_,rfl⟩ := mem_image.mp hγ
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨r.1.1.2.get_mem k,
      (ReqRep.keep_iff hd Q ε h p x w hx r f₀ k k).mpr (partReach_refl hd Q ε h p x w r f₀ k)⟩)
  have hi : P16K.IsComp hd Q ε h p x w ((D8.placements L₀ p x w).get j) := by
    rw [hj]
    apply P16K.P1.isComp_of_forall₂ hd Q ε h x w p hfn
    exact ⟨hne, ReqRep.nonopt L₀ p x c ((pureReq_of_forall2_sites hfn).mpr hp) hne,
      site_connected hd Q ε h p x w η hx r γ hγ⟩
  refine ⟨⟨j,hi⟩,?_⟩
  dsimp only
  rw [hj]
  refine ⟨hc,hp,?_,?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun I hi => (he I hi).1
  · rw [List.map_map]
    exact List.map_congr_left fun I hi => (he I hi).2

include hx hw in
theorem rep {γ : Γ₀} (hγ : G₀ γ) :
    ∃ j : P16K.Comp hd Q ε h p x w,
      let c := (D8.placements L₀ p x w).get j.1
      (c.map u₀).toFinset = γ.image Prod.fst ∧ W2.PureReq L₀ p x c := by
  obtain ⟨r,hγ⟩ := hγ
  obtain ⟨j,hc,hp,_⟩ := project hd Q ε h p x w η hx hw r γ hγ
  exact ⟨j,hc,hp⟩



end CritFPTAS.CA1V2J.P16.P16K3.ReqSelf
end
