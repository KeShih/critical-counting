import CritFPTAS.CA1V2_P16K3_ReqDark
import CritFPTAS.CA1V2_P16K3_ReqSelfPrice

/-! A positive component removed from the retained family has an active Z4 row. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m t : ℕ}

theorem unmarked_iff (γ : CanonComp d t) : unmarkedD γ ↔ ¬ Trim.main γ := by
  constructor
  · intro hd h
    obtain ⟨e,he,hk | ⟨k,hk⟩⟩ := h
    · exact hk (hd e he).1
    · exact hk ((hd e he).2 k)
  · intro hm e he
    exact ⟨Classical.byContradiction fun hk => hm ⟨e,he,Or.inl hk⟩,
      fun k => Classical.byContradiction fun hk => hm ⟨e,he,Or.inr ⟨k,hk⟩⟩⟩

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
  (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
  (G : Finset (CanonPart d x.t))
local notation "L₀" => (plan hd Q ε h)
local notation "A₀" => (P7.Active L₀ p x w hd (P7.Matrix.env L₀ p x η (P7.Matrix.initial L₀ p x)))
local notation "W₀" => (partW hd Q ε h p x w η a v H)
local notation "E₀" => (selfEdge hd Q ε h p x w G)
local notation "P₀" => (selfPaid hd Q ε h p x w η a v H G)
local notation "S₀" => (stamp hd Q ε h p x w η)

theorem node_live {u : CanonPart d x.t} (hnode : nodeWeight W₀ E₀ (S₀ u) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ D4.rows u.core.recd) (hz : q.1.term = .z4) :
    A₀ (u.core.recd,q) ∧ E₀ (u.core.recd,q) u ≠ 0 := by
  rw [self_node hd Q ε h p x w η] at hnode
  have hu := left_ne_zero_of_mul hnode
  have ha : A₀ (u.core.recd,q) := by
    unfold partW at hu
    split at hu
    · next hm => exact (active_iff hd Q ε h p x w η (hm q hq).1).mpr hz
    · exact (hu rfl).elim
  refine ⟨ha,fun he => ?_⟩
  apply right_ne_zero_of_mul hnode
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hq
  exact prod_eq_zero (mem_univ j) (by dsimp only; rw [if_pos ha,he])

theorem paid_node {γ : CanonComp d x.t} (hp : P₀ γ ≠ 0) :
    goodSelf hd Q ε h p x w η γ ∧ ∀ e ∈ γ, nodeWeight W₀ E₀ (S₀ e.1) ≠ 0 := by
  unfold selfPaid at hp
  split at hp
  · rename_i hγ
    refine ⟨hγ,fun e he => ?_⟩
    unfold W2Dom.paid at hp
    split at hp
    · have hn : nodeWeight W₀ E₀ e ≠ 0 := fun hz =>
        right_ne_zero_of_mul hp (prod_eq_zero he hz)
      rwa [stamped hd Q ε h p x w η hγ he] at hn
    · exact (hp rfl).elim
  · exact (hp rfl).elim

include hx hw in
theorem paid_active {γ : CanonComp d x.t} (hp : P₀ γ ≠ 0) (hdark : ¬ Trim.main γ) :
    ∃ e ∈ γ, ∃ q ∈ D4.rows e.1.core.recd, q.1.term = .z4 ∧
      A₀ (e.1.core.recd,q) ∧ E₀ (e.1.core.recd,q) e.1 ≠ 0 := by
  obtain ⟨hγ,hn⟩ := paid_node hd Q ε h p x w η a v H G hp
  obtain ⟨e,he,q,hq,hz⟩ := has_row hd Q ε h p x w η hx hw hγ ((unmarked_iff γ).mpr hdark)
  exact ⟨e,he,q,hq,hz,node_live hd Q ε h p x w η a v H G (hn e he) hq hz⟩


include hx hw in
theorem paid_target {γ : CanonComp d x.t} (hp : P₀ γ ≠ 0) (hdark : ¬ Trim.main γ) :
    ∃ e ∈ γ, ∃ q ∈ D4.rows e.1.core.recd, q.1.term = .z4 ∧
      A₀ (e.1.core.recd,q) ∧ ∃ u ∈ G, ReqRich.edgeW hd Q ε h p x w (e.1.core.recd,q) u ≠ 0 := by
  obtain ⟨e,he,q,hq,hz,ha,hE⟩ := paid_active hd Q ε h p x w η hx hw a v H G hp hdark
  refine ⟨e,he,q,hq,hz,ha,?_⟩
  by_contra! hzero
  apply hE
  rw [selfEdge,if_pos rfl,sum_eq_zero hzero,min_eq_left (edgeCap_nn ..)]

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
