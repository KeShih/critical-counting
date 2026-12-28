import CritFPTAS.CA1V2_P16K3_JointMenu

/-! Ordered terminal choices for a fixed template. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Joint
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open scoped Classical
open D4 ReqLayout
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {d m : ℕ}

section Leaves
variable (L : Plan d) (x : Instc d) (w : Word d x.t)

def bucket (b : List (D4.Inc d)) : Finset (Inc d) := (b.map offered).toFinset

def leafMenus (z : Replay d x.t × Fin d) : List (Finset (Inc d)) :=
  match terminal z.1 with
  | .ob .. => []
  | .wd u =>
    match u.st with
    | .CD i => [bucket (atSlot L x w i i none z.2)]
    | .CP a => [bucket (sideMenu L x w z.1 u .p a)]
    | .CO a b => [bucket (sideMenu L x w z.1 u .oA a),bucket (sideMenu L x w z.1 u .oB b)]
    | _ => []

theorem at_leaves {z : Replay d x.t × Fin d} {l : List (Inc d)}
    (hl : l ∈ options L x w z) :
    List.Forall₂ (fun b q => q ∈ b) (leafMenus L x w z) l := by
  have keep {a : Inc d} {s : List (Inc d)} (ha : a ∈ s) : offered a ∈ bucket s :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
  unfold terminalRows at hb
  unfold leafMenus
  cases ht : terminal z.1 with
  | ob => rw [ht] at hb; rw [List.mem_singleton.mp hb]; exact .nil
  | wd u =>
    rw [ht] at hb
    dsimp only at hb ⊢
    cases hs : u.st <;> rw [hs] at hb <;> dsimp only at hb ⊢ <;> try contradiction
    all_goals first
      | obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb; exact .cons (keep hq) .nil
      | obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp hb
        split at he
        · cases he
          exact .cons (keep hq) (.cons (keep hy) .nil)
        · contradiction
end Leaves
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (w : Word d x.t) (hx : OK (plan hd Q ε h).K ε p x)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "Ω₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : Ω₀ => List.get C₀ (Subtype.val γ))
local notation "τ₀" => (ReqLayout.template hd Q ε h p x w hx)

local notation "B₀" => (suffixes hd Q ε h p x w)
local notation "A₀" => (sites hd Q ε h p x w)

def menus (ref : Ω₀) := (A₀ ref).flatMap (leafMenus L₀ x w)
local notation "M₀" => (Joint.menus hd Q ε h p x w)
def leaf (ref : Ω₀) (i : Fin (M₀ ref).length) := (M₀ ref).get i
def pick (ref γ : Ω₀) (i : Fin (M₀ ref).length) : Inc d :=
  if hi : i.val < ((B₀ γ).flatten).length then (B₀ γ).flatten[i.val]
  else D4.annotate 0 none (D4.vacant 0 (⟨0,by omega⟩ : Fin d) .fore)
local notation "P₀" => (pick hd Q ε h p x w)
local notation "V₀" => (leaf hd Q ε h p x w)

include hx in
theorem sizes (γ : Ω₀) :
    (B₀ γ).map List.length = (A₀ γ).map (fun z => (leafMenus L₀ x w z).length) := by
  unfold suffixes sites
  rw [List.map_map,List.map_map]
  refine List.map_congr_left fun I hI => ?_
  exact (at_leaves L₀ x w (offered_mem (decorated hd Q ε h p x w hx γ) hI)).length_eq.symm

theorem menus_rel {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) :
    List.Forall₂ (fun b q => q ∈ b) (M₀ ref) (B₀ γ).flatten := by
  unfold Joint.menus
  rw [← sites_eq hd Q ε h p x w hx ht]
  have step : ∀ a : List (Part d x.t), a ⊆ c₀ γ →
      List.Forall₂ (fun b q => q ∈ b)
        ((a.map site).flatMap (leafMenus L₀ x w)) (a.map plainTail).flatten := by
    intro a
    induction a with
    | nil => exact fun _ => .nil
    | cons I l ih =>
      intro hsub
      exact List.rel_append
        (at_leaves L₀ x w (offered_mem (decorated hd Q ε h p x w hx γ) (hsub List.mem_cons_self)))
        (ih fun _ hI => hsub (List.mem_cons_of_mem _ hI))
  exact step _ (List.Subset.refl _)

theorem pick_rows {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) :
    List.ofFn (P₀ ref γ) = ((c₀ γ).flatMap back).map plain := by
  have hf : (B₀ γ).flatten = ((c₀ γ).flatMap back).map plain := by
    rw [List.map_flatMap,List.flatMap_def]
    rfl
  rw [← hf]
  have hn := (menus_rel hd Q ε h p x w hx ht).length_eq
  refine List.ext_getElem ((List.length_ofFn ..).trans hn) ?_
  intro i _ hi
  rw [List.getElem_ofFn]
  exact dif_pos hi

theorem pick_eq {γ β ref : Ω₀} (ht : τ₀ γ = τ₀ ref) (ht' : τ₀ β = τ₀ ref)
    (he : P₀ ref γ = P₀ ref β) : B₀ γ = B₀ β := by
  have hs : (B₀ γ).map List.length = (B₀ β).map List.length := by
    rw [sizes hd Q ε h p x w hx γ,sizes hd Q ε h p x w hx β,
      sites_eq hd Q ε h p x w hx (ht.trans ht'.symm)]
  have hf : (B₀ γ).flatten = (B₀ β).flatten := by
    have ha := congrArg List.ofFn he
    rw [pick_rows hd Q ε h p x w hx ht,pick_rows hd Q ε h p x w hx ht'] at ha
    rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.flatMap_def] at ha
    exact ha
  have restore {a b : List (List (Inc d))} (hs : a.map List.length = b.map List.length)
      (hf : a.flatten = b.flatten) : a = b := by
    induction a generalizing b with
    | nil => cases b <;> first | rfl | contradiction
    | cons x xs ih =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        obtain ⟨hl,hs⟩ := List.cons.inj hs
        rw [List.flatten_cons,List.flatten_cons] at hf
        obtain ⟨h,hf⟩ := List.append_inj hf hl
        exact congrArg₂ List.cons h (ih hs hf)
  exact restore hs hf

include hx in
theorem menus_length (hw : x.P.live w) (ref : Ω₀) :
    (M₀ ref).length ≤ 4 * P4cx.degree hd Q ε h p x w ref := by
  have he := congrArg List.length (pick_rows hd Q ε h p x w hx (γ := ref) (ref := ref) rfl)
  simp only [List.length_ofFn,List.length_map] at he
  rw [he]
  exact le_trans (Nat.le_add_left _ _) (ReqLayout.rows_bound hd Q ε h p x w hx hw ref)

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
