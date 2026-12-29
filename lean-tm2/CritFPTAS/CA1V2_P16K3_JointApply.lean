import CritFPTAS.CA1V2_P16K3_JointOwners
import CritFPTAS.CA1V2_P16K3_ReqLayout

/-! Read the actual terminal choices at their template positions. -/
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

local notation "O₀" => (owners hd Q ε h p x w)
local notation "E₀" => (entries hd Q ε h p x w)

local notation "I₀" => (owner hd Q ε h p x w)

theorem pick_mem {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) (i : Fin (M₀ ref).length) :
    P₀ ref γ i ∈ V₀ ref i := by
  have aux (a : List (Finset (Inc d))) (b : List (Inc d)) (z : Inc d)
      (he : List.Forall₂ (fun s q => q ∈ s) a b) (j : Fin a.length) :
      (if h : j.val < b.length then b[j.val] else z) ∈ a.get j := by
    rw [dif_pos (show j.val < b.length from he.length_eq ▸ j.isLt),List.get_eq_getElem]
    exact P7K.S1.forall₂_getElem he (i := j.val) j.isLt
  exact aux (M₀ ref) (B₀ γ).flatten
    (D4.annotate 0 none (D4.vacant 0 (⟨0,by omega⟩ : Fin d) .fore))
    (menus_rel hd Q ε h p x w hx ht) i

theorem owner_prod {γ ref : Ω₀} (ht : τ₀ γ = τ₀ ref) (F : IRec2 d → Inc d → ℝ)
    (hf : ∀ (I J : IRec2 d) (q : Inc d), I.base.term = J.base.term → I.base.tmark = J.base.tmark →
      I.base.strPiv = J.base.strPiv → F I q = F J (plain q)) :
    ((E₀ γ).map (fun e => F e.1 e.2)).prod = ∏ i, F (I₀ ref i) (P₀ ref γ i) := by
  have hl := (owners_rel hd Q ε h p x w hx ht).length_eq
  rw [owners_length] at hl
  have aux {n : ℕ} (l : List (P7.Entry d)) (o : Fin n → IRec2 d)
      (r : Fin n → Inc d) (hl : n = l.length)
      (hr : ∀ i : Fin n, ∀ hi : i.val < l.length, compatible (o i) l[i.val] ∧
        r i = plain l[i.val].2) :
      (l.map (fun e => F e.1 e.2)).prod = ∏ i, F (o i) (r i) := by
    have he : l.map (fun e => F e.1 e.2) = List.ofFn (fun i => F (o i) (r i)) := by
      refine List.ext_getElem (by rw [List.length_map,List.length_ofFn,hl]) ?_
      intro i hi hi'
      rw [List.length_map] at hi
      rw [List.length_ofFn] at hi'
      rw [List.getElem_map,List.getElem_ofFn]
      obtain ⟨⟨ha,hb,hc⟩,hp⟩ := hr ⟨i,hi'⟩ hi
      rw [hp]
      exact hf l[i].1 (o ⟨i,hi'⟩) l[i].2 ha hb hc
    rw [he,Fin.prod_ofFn]
  exact aux (E₀ γ) (I₀ ref) (P₀ ref γ) hl (owner_at hd Q ε h p x w hx ht)

end CritFPTAS.CA1V2J.P16.P16K3.Joint
end
