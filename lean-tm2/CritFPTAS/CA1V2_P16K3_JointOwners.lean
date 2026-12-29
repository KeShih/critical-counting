import CritFPTAS.CA1V2_P16K3_JointOrdered
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! The fixed template supplies the owner of each terminal row,
including the history, the terminal time and the pivots. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 ReqLayout P7K.S1
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t : ℕ}

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)

local notation "B₀" => (suffixes hd Q ε h p x w)
local notation "A₀" => (sites hd Q ε h p x w)

local notation "M₀" => (Joint.menus hd Q ε h p x w)
local notation "P₀" => (pick hd Q ε h p x w)
local notation "V₀" => (leaf hd Q ε h p x w)

def choices (ref : Ω₀) : Finset (Fin (M₀ ref).length × Inc d) :=
  univ.biUnion fun i => (V₀ ref i).image (Prod.mk i)

theorem mem_choices (ref : Ω₀) (i : Fin (M₀ ref).length) (q : Inc d) :
    (i,q) ∈ choices hd Q ε h p x w ref ↔ q ∈ V₀ ref i := by
  simp [choices]

def owners (ref : Ω₀) : List (IRec2 d) :=
  (A₀ ref).flatMap fun z => List.replicate (leafMenus L₀ x w z).length
    (D4.project (skeleton p.R z.1 z.2) [])
def entries (γ : Ω₀) : List (P7.Entry d) :=
  (c₀ γ).flatMap fun I => (back I).map (Prod.mk I.recd)
local notation "O₀" => (owners hd Q ε h p x w)
local notation "E₀" => (entries hd Q ε h p x w)

theorem owners_length (ref : Ω₀) : (O₀ ref).length = (M₀ ref).length := by
  simp only [owners,Joint.menus,List.length_flatMap,List.length_replicate]

def owner (ref : Ω₀) (i : Fin (M₀ ref).length) : IRec2 d :=
  (O₀ ref)[i.val]'(by rw [owners_length]; exact i.isLt)
local notation "I₀" => (owner hd Q ε h p x w)

def compatible (J : IRec2 d) (e : P7.Entry d) : Prop :=
  e.1.base.term = J.base.term ∧ e.1.base.tmark = J.base.tmark ∧
    e.1.base.strPiv = J.base.strPiv

theorem owner_blocks {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} {hs : List (Replay d x.t)} {I : Part d x.t}
    (hc : c ∈ decorate L p x w hs) (hI : I ∈ c) :
    List.Forall₂ compatible (List.replicate (leafMenus L x w (site I)).length
       (D4.project (skeleton p.R I.hist I.recd.base.tslot) []))
      ((back I).map (Prod.mk I.recd)) := by
  have he : (leafMenus L x w (site I)).length = (back I).length :=
    (at_leaves L x w (offered_mem hc hI)).length_eq.trans (List.length_map ..)
  rw [he]
  have hh : ∀ q : Inc d,
      compatible (D4.project (skeleton p.R I.hist I.recd.base.tslot) []) (I.recd,q) := by
    obtain ⟨fs,ws,hf,hw,_,rfl⟩ := mem_decorate.mp hc
    obtain ⟨W,hW,rfl⟩ := List.mem_map.mp hI
    obtain ⟨F,hF,hW⟩ := P7K.S3w.forall₂_mem hw hW
    obtain ⟨r,_,hF⟩ := P7K.S3w.forall₂_mem hf hF
    obtain ⟨s,_,fr,_,b,_,rfl⟩ := mem_frames.mp hF
    obtain ⟨qs,_,rfl⟩ := mem_wire.mp hW
    exact fun _ => ⟨rfl,rfl,rfl⟩
  induction back I with
  | nil => exact .nil
  | cons q l ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons (hh q) ih

theorem owners_rel {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) :
    List.Forall₂ compatible (O₀ ref) (E₀ γ) := by
  unfold owners
  rw [← sites_eq hd Q ε h p x w hx ht]
  have step : ∀ a : List (Part d x.t), a ⊆ c₀ γ →
      List.Forall₂ compatible
        ((a.map site).flatMap fun z => List.replicate (leafMenus L₀ x w z).length
          (D4.project (skeleton p.R z.1 z.2) []))
        (a.flatMap fun I => (back I).map (Prod.mk I.recd)) := by
    intro a
    induction a with
    | nil => exact fun _ => .nil
    | cons I l ih =>
      intro hsub
      exact List.rel_append
        (owner_blocks (decorated hd Q ε h p x w hx γ) (hsub List.mem_cons_self))
        (ih fun _ hI => hsub (List.mem_cons_of_mem _ hI))
  exact step _ (List.Subset.refl _)

theorem pick_entries {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) :
    List.ofFn (P₀ ref γ) = (E₀ γ).map (fun e => plain e.2) := by
  rw [pick_rows hd Q ε h p x w hx ht]
  simp only [entries,List.map_flatMap,List.map_map,Function.comp_def]

theorem owner_at {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) (i : Fin (M₀ ref).length)
    (hi : i.val < (E₀ γ).length) :
    compatible (I₀ ref i) ((E₀ γ)[i.val]) ∧
      P₀ ref γ i = plain ((E₀ γ)[i.val]).2 := by
  have hown : i.val < (O₀ ref).length := by rw [owners_length]; exact i.isLt
  refine ⟨forall₂_getElem (owners_rel hd Q ε h p x w hx ht) (i := i.val) hown,?_⟩
  have aux : ∀ a b : List (Inc d), a = b → ∀ j, (hj : j < a.length) → (hj' : j < b.length) →
      a[j] = b[j] := by
    rintro a _ rfl
    exact fun _ _ _ => rfl
  have he := aux _ _ (pick_entries hd Q ε h p x w hx ht) i.val
    (by rw [List.length_ofFn]; exact i.isLt)
    (by rw [List.length_map]; exact hi)
  rw [List.getElem_ofFn,List.getElem_map] at he
  exact he

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
