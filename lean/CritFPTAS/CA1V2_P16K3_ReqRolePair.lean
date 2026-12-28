import CritFPTAS.CA1V2_P16K3_ReqRoleEdges
import CritFPTAS.CA1V2_P16K3_TrimMarks

/-! A main component with no singleton labels has a wall or two distinct
terminal roles with the same mark that cannot form a two-cycle. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX Principal.Mixed
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d t m : ℕ}

def wall (B : Finset (Atom d t)) : Prop :=
  ∃ a ∈ B, ∃ u, a.hdr = some u ∧ u.kind = .wall

def pair (B : Finset (Atom d t)) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a.mark = b.mark ∧ ¬ (sends a b ∧ sends b a)

theorem wall_iff (γ : CanonComp d t) :
    wall (encode γ) ↔ ∃ nd ∈ γ, nd.1.core.recd.base.tkind = .wall := by
  constructor
  · rintro ⟨a,ha,k,hk,hw⟩
    obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
    obtain ⟨nd,hn,rfl⟩ := mem_image.mp hu
    rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
    · obtain rfl := Option.some.inj (show some (header nd.1) = some k from hk)
      exact ⟨nd,hn,hw⟩
    · contradiction
  · rintro ⟨nd,hn,hw⟩
    exact ⟨_,mem_biUnion.mpr ⟨_,mem_image_of_mem Prod.fst hn,primary_mem _⟩,_,rfl,hw⟩

theorem len_two {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)} {I : Part d x.t}
    (hc : c ∈ D4.decorate L p x w hs) (hI : I ∈ c) :
    (ReqLayout.back I).length = 2 ↔ I.recd.base.tkind = .O := by
  have h := congrArg List.length (back_names hc hI)
  rw [List.length_map] at h
  rw [h,(ReqScalar.row_parts hc hI).2.1]
  cases D4.terminal I.hist with
  | ob => simp [names,D4.kind]
  | wd u => cases he : u.st <;> simp [names,D4.kind,he,kindOf]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
include hx hw

theorem wall_row {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {a : Atom d x.t} (ha : a ∈ encode γ) :
    (∃ u, a.hdr = some u ∧ u.kind = .wall) ↔ a.row = none := by
  obtain ⟨u,hu,ha⟩ := mem_biUnion.mp ha
  obtain ⟨j,idx,_,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  rw [← hj] at hu
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  have hc := ReqLayout.decorated hd Q ε h p x w hx j
  rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
  · rw [row_empty hc hI (primary_mem _)]
    change (∃ u, some (header (canonPart (plan hd Q ε h) p I)) = some u ∧ u.kind = .wall) ↔ _
    exact ⟨fun ⟨u,h,k⟩ => by cases Option.some.inj h; exact k,fun h => ⟨_,rfl,h⟩⟩
  · change (∃ u, none = some (u : Header d x.t) ∧ u.kind = .wall) ↔ some (clip q) = none
    simp

theorem wall_block {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {B : Finset (Atom d x.t)} (hb : B ⊆ encode γ) :
    wall B ↔ ∃ a ∈ B, a.row = none := by
  constructor
  · rintro ⟨a,ha,hk⟩
    exact ⟨a,ha,(wall_row hd Q ε h p x w η hx hw hγ (hb ha)).mp hk⟩
  · rintro ⟨a,ha,hk⟩
    exact ⟨a,ha,(wall_row hd Q ε h p x w η hx hw hγ (hb ha)).mpr hk⟩

theorem wall_rows {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ) :
    wall (encode γ) ↔ ∃ a ∈ encode γ, a.row = none :=
  wall_block hd Q ε h p x w η hx hw hγ Subset.rfl

theorem o_pair {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    {nd : CanonNode d x.t} (hn : nd ∈ γ)
    (hO : nd.1.core.recd.base.tkind = .O) : pair (encode γ) := by
  have hu : nd.1 ∈ γ.image Prod.fst := mem_image_of_mem Prod.fst hn
  have hl : (back nd.1).length = 2 := by
    obtain ⟨j,idx,_,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
    rw [← hj] at hu
    obtain ⟨I,hI,hI'⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    rw [← hI'] at hO ⊢
    exact (len_two (ReqLayout.decorated hd Q ε h p x w hx j) hI).mpr hO
  have hi : 1 < (back nd.1).length := by omega
  let q := (back nd.1)[1]'hi
  have ha : primary nd.1 ∈ encode γ :=
    mem_biUnion.mpr ⟨_,hu,primary_mem _⟩
  have hb : secondary nd.1 q ∈ encode γ :=
    mem_biUnion.mpr ⟨_,hu,mem_atoms.mpr (.inr ⟨q,List.getElem?_eq_getElem hi,rfl⟩)⟩
  have he : primary nd.1 ≠ secondary nd.1 q := by
    intro he
    have hf : some (header nd.1) = none := congrArg Atom.hdr he
    contradiction
  exact ⟨_,ha,_,hb,he,rfl,no_two_cycle hd Q ε h x w η hx hw hγ ha hb rfl he⟩

theorem wall_or_pair (γ : CanonComp d x.t) (hm : γ ∈ allReqComps hd Q ε h p x w η)
    (hg : ReqSelf.goodSelf hd Q ε h p x w η γ) (hmain : Trim.main γ) (hsing : compSingles x w γ = ∅) :
    wall (encode γ) ∨ pair (encode γ) := by
  obtain ⟨nd,hn,hk|hk⟩ := Trim.wall_or_O hd Q ε h p x w η hx.1 γ hm hmain hsing
  · exact .inl ((wall_iff γ).mpr ⟨nd,hn,hk⟩)
  · exact .inr (o_pair hd Q ε h p x w η hx hw hg hn hk)

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
