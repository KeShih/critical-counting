import CritFPTAS.CA1V2_P16K3_ReqRoleSize
import CritFPTAS.CA1V2_P16K3_ReqRolePortSum
import CritFPTAS.CA1V2_P16K3_ReqRoleRewire

/-! # Incoming scalar mass at one receiving role

A fixed socket determines the geometric test. Its declaration bit and
the fixed receiving row restore the clipped sending row from its core.
This prevents recounting different witnesses for the same contact. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open altAgy altAgy.W2 ReqLand D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {p : Par}
    (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (M : Mode) (S : Finset (Atom d x.t)) (q : Atom d x.t → D4.Inc d)
    (W : Atom d x.t → ℝ) (z : Atom d x.t) (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ u ∈ S, Supported x w (q u) ∧ M.Shape (plan hd Q ε h) x w (q u) ∧
      D4.demand (q u).1 = true)
    (hfibre : ∀ r ∈ S.image q, (∑ u ∈ S with q u = r, W u) ≤ K * nominal d M.m)
    (hmem : ∀ u ∈ S, u.row = some (q u) ∧ sends u z ∧
      ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ u ∈ encode γ ∧ z ∈ encode γ)
local notation "L₀" => (plan hd Q ε h)
set_option quotPrecheck false in
local notation "D₀" => ((L₀).block.Dc + 1 : ℕ)
local notation "C₀" => (g4 d D₀ (extPrice d))
local notation "A₀" => (K * (C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m)))
include hx hw hK hS hfibre hmem

/-- A receiver with a row uses one declaration bit per socket. -/
theorem nonwall_sum {y : D4.Inc d} (hrow : z.row = some y) :
    ∑ u ∈ S, W u ≤ ((16 * receiverSize z : ℕ) : ℝ) * A₀ := by
  let A := typedSockets (receiverSize z)
  let gate (a : Socket × Bool) (r : D4.Inc d) :=
    a.1.touch x w D₀ r y ∧ r = rewire (core r) (core y) a.2
  have hmem' (u) (hu : u ∈ S) : ∃ a ∈ A, gate a (q u) := by
    obtain ⟨hq,he,γ,hγ,hu',hz⟩ := hmem u hu
    obtain ⟨b,hb⟩ := encoded_socket hd Q ε h p x w η hx hw hγ hu' hz he hq hrow
    obtain ⟨hm,hs⟩ := receiverSize_bounds hrow
    exact ⟨(b,declBit (q u)),typedSockets_mem hm hs hb.valid hb.width _,hb.touch,
      wired_eq hd Q ε h p x w η hx hw hγ hu' hz hq hrow (fun _ => he)⟩
  have hinj (a) (_ : a ∈ A) : Set.InjOn core {r | gate a r} := by
    intro r hr s hs he
    exact hr.2.trans ((congrArg (fun t => rewire t (core y) a.2) he).trans hs.2.symm)
  have hbare : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  refine (sum_ports hd ε h hbare M S q W A gate K hK hS hfibre hmem' hinj
    (fun a _ => Or.inr ⟨y,a.1,fun _ hh => hh.1⟩)).trans ?_
  have hc : 0 ≤ C₀ := (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (typedSockets_card (receiverSize_pos z)))
    (mul_nonneg hK (mul_nonneg hc (Real.exp_pos _).le))

/-- The two branches use the same receiving size. The coefficient only
depends on the degree and the chosen contact radius. -/
theorem incoming_sum :
    ∑ u ∈ S, W u ≤
      (((16 + 2 * P25.Volume.cap d (L₀).block.Dc) * receiverSize z : ℕ) : ℝ) * A₀ := by
  have hc : 0 ≤ C₀ := (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  have ha : 0 ≤ A₀ := mul_nonneg hK (mul_nonneg hc (Real.exp_pos _).le)
  cases hrow : z.row with
  | none =>
    refine (wall_sum hd Q ε h x w η hx hw M S q W z K hK hS hfibre hmem hrow).trans ?_
    apply mul_le_mul_of_nonneg_right _ ha
    apply Nat.cast_le.mpr
    simp only [receiverSize,hrow,Option.map_none,Option.getD_none,Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | some y =>
    refine (nonwall_sum hd Q ε h x w η hx hw M S q W z K hK hS hfibre hmem hrow).trans ?_
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))) ha

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
end
