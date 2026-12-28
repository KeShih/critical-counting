import CritFPTAS.CA1V2_P16K3_ReqSelf
import CritFPTAS.CA1V2_P16K3_ReqSelfQuiet

/-! # A directional required time component without a retained copy has a Z4 row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open altAgy altAgyR2 altAgy.W2 P7K ReqSelf
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 4096

variable {d m t : ℕ}

def unmarkedD (γ : CanonComp d t) :=
  ∀ e ∈ γ, e.1.core.recd.base.tkind = .D ∧ ∀ k, partKeep e.1 k = []

def hasZ4 (γ : CanonComp d t) :=
  ∃ e ∈ γ, ∃ q ∈ D4.rows e.1.core.recd, q.1.term = .z4

theorem emissions_D {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) (hk : I.recd.base.tkind = .D) :
    emissions x I = [] := by
  have hd := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  refine List.filterMap_eq_nil_iff.mpr (fun q hq => ?_)
  rw [D5.emission,ReqRead.D_unnamed hd hi hk hq]
  rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)

theorem must_read (j : P16K.Comp hd Q ε h p x w) {γ : CanonComp d x.t}
    (he : (((D8.placements L₀ p x w).get j.1).map (canonPart L₀ p)).toFinset = γ.image Prod.fst)
    (hD : unmarkedD γ) : hasZ4 γ := by
  by_contra hno
  refine j.2.2.1 (fun I hi => ?_)
  have hu : canonPart L₀ p I ∈ γ.image Prod.fst := by
    rw [←he]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  obtain ⟨e,he,hu'⟩ := mem_image.mp hu
  have hm := hD e he
  rw [hu'] at hm
  refine ⟨hm.1,List.isEmpty_iff.mpr (emissions_D (List.get_mem _ _) hi hm.1),hm.2,?_⟩
  intro q hq hterm
  exact hno ⟨e,he,q,by rw [hu']; exact hq,hterm⟩

include hx hw in
theorem has_row {γ : CanonComp d x.t} (hγ : goodSelf hd Q ε h p x w η γ) (hD : unmarkedD γ) :
    hasZ4 γ := by
  obtain ⟨j,he,_⟩ := rep hd Q ε h p x w η hx hw hγ
  exact must_read hd Q ε h p x w j he hD

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
