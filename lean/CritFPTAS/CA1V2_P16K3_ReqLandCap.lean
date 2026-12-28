import CritFPTAS.CA1V2_P16K3_ReqParts
import CritFPTAS.CA1V2_P16K3_ReqLandRole
import CritFPTAS.CA1V2_P16K3_ReqCap
import CritFPTAS.CA1V2_P16K3_ReqMatPorts

/-! # Full-depth support of required role labels

The endpoint filter allows a leg to stop one edge early. Instead, use
the original depth evaluations of each nonzero row. The output and
test lengths both satisfy the past cap before omitting any pin.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P22.K.A2.CX ConcreteC
open ReqMatPorts ReqRole
open ConcreteCA1.L (CmT)
open private ReqMatPorts.change_zero ReqMatPorts.too_shallow ReqMatPorts.length_low
  from CritFPTAS.CA1V2_P16K3_ReqMatPorts
open private SCShort.mx_shortAt_le from CritFPTAS.SCShortN_z7_first
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
    {c : List (Part d x.t)} {I : Part d x.t} {q : D4.Inc d} {u : Atom d x.t}

theorem scalar_shallow (η : D6.Sample L p x) (J : IRec2 d) (r : RowD)
    (h : r.ch = .phys ∨ r.ch = .aux) (e : RowX d) (idx : D6.Index d x.t)
    (n : ℕ) (hn : n < (D4.mainLeg r).length - 2) (b : D8.Deform d) :
    unitAtDepth L p x w η J r idx n b = 0 := by
  have ht : (D8.T0D (D8.slot x w idx n)).mx ≤ 1 + n :=
    P7.tree_height x ⟨w,J,({r with rho := n},e),idx⟩
  have height : (D8.layout x (D6.Grid L p x) (D8.slot x w idx n) b).mx ≤ 1 + n := by
    cases b with
    | none => exact ht
    | some g => exact (SCShort.mx_shortAt_le _ _ g.1).trans ht
  rcases h with h|h <;> simp only [unitAtDepth,h]
  all_goals
    refine sum_eq_zero fun z hz => if_neg ?_
    intro ha
    have hl := altAgyR2.arm_length_eq x _ ha
    have hm := (S1.D1.length_lt_mx hz).trans_le height
    omega

theorem depth_cap (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ)
    (hch : q.1.ch = .mat ∨ q.1.ch = .phys ∨ q.1.ch = .aux)
    (hf : unitFixedRow L p x w hd η (I.recd,q) ≠ 0)
    (hc : q.1.term = .z4 → ∃ A, unitChange L p x η (P7.ask x w hd (I.recd,q)) A v ≠ 0)
    {idx : D6.Index d x.t} (hi : D6.index x I.recd q = some idx)
    (hp : q.1.pos = altAgyR2.posOf x idx)
    (N : ℕ) (ht : N ≤ D4.lowRange L q.1)
    (zero : ∀ n, n < N → ∀ b, unitAtDepth L p x w η I.recd q.1 idx n b = 0) :
    (N : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos := by
  let rp := D6.actual x w L (D6.observed x L p η).status
  let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos
  let S := (min (rp.F.R idx : ℕ∞) H).toNat
  let ρ := D6.cap x w L rp idx
  have hρ : (ρ : ℕ∞) ≤ H := by
    unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
    refine (ENat.natCast_toNat_le_self _).trans ?_
    cases hphys : D6.physical x w idx with
    | none =>
      have hR : rp.F.R idx = 0 := by
        change SCTransport.rIdx d (D6.weight x w idx (D6.physical x w idx)) = 0
        simp [hphys,D6.weight,SCTransport.rIdx]
      rw [hR,Nat.cast_zero]
      exact (min_le_left _ _).trans bot_le
    | some l =>
      have hpos : rp.F.pos idx = q.1.pos := by
        change ((D6.physical x w idx).map Prod.fst).getD idx.st = _
        rw [hphys,hp,(altAgyR2.d6_physical_pos_eq_posOf x w idx hphys).1]
        rfl
      rw [hpos]
      exact (min_le_right _ _).trans (min_le_left _ _)
  by_contra! hlt
  have h₁ : ρ < N := by exact_mod_cast hρ.trans_lt hlt
  by_cases hz : q.1.term = .z4
  · have hact : P7.Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x))
          (I.recd,q) := by
      by_contra hn
      exact hf (by simp [unitFixedRow,hi,hz,hn])
    have hr : q.1.rho = ρ := by
      have hr := hact.2.2.1
      simp only [P7.ask,hi,Option.getD_some] at hr
      exact hr
    apply ReqMatPorts.change_zero η hd v hi _ (hc hz)
    rw [hr]
    exact zero ρ h₁
  have hS : (S : ℕ∞) ≤ H := (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
  have h₂ : S < N := by exact_mod_cast hS.trans_lt hlt
  have h1 := zero ρ h₁ none
  have h2 := zero S h₂ none
  have hbefore : unitBefore L p x w η I.recd q.1 idx ≠ 0 := by
    intro he
    exact hf (by simp [unitFixedRow,hi,hz,he])
  let g := SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
  let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
  have he := u2_zero (fun n => unitAtDepth L p x w η I.recd q.1 idx n none)
    ρ S ℓ (D4.lowRange L q.1) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) h1 h2 q.1.term
  apply hbefore
  rcases hch with hm|hm|hm <;> simp only [unitBefore,hm]
  all_goals
    split
    · split
      · exact h1
      · rfl
    · exact he

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ)
local notation "L₀" => (plan hd Q ε h)

/-- Matrix tests and outputs use the same cap before selecting a geometric prefix.
A demand row can use the stronger cap with allowance one. -/
theorem row_capHi (hr : 1 ≤ p.R) {c : List (Part d x.t)} {I : Part d x.t}
    (hc : c ∈ D8.placements L₀ p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hf : unitFixedRow L₀ p x w hd η (I.recd,q) ≠ 0)
    (hz : q.1.term = .z4 → ∃ A, unitChange L₀ p x η (P7.ask x w hd (I.recd,q)) A v ≠ 0) :
    let H := Geo3.capHi x.P.GS (D6.vertex x w) CmT q.1.pos
    q.1.pos < x.t ∧
    (q.1.ch = .mat → ∀ out, (((leg out q.1).length - 3 : ℕ) : ℕ∞) ≤ H) ∧
    (D4.demand q.1 → (((D4.mainLeg q.1).length - 2 : ℕ) : ℕ∞) ≤ H) := by
  have he : (I.recd,q) ∈ P7.ordered x c := List.mem_flatMap.mpr
    ⟨I,hi,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  refine ⟨ReqRead.entry_lt hd Q ε h p x w c hr hc he,?_⟩
  cases hidx : D6.index x I.recd q with
  | none => exact (hf (by simp [unitFixedRow,hidx])).elim
  | some idx =>
    have hp := (ReqRead.valid_index hd Q ε h p x w c hr hc he hidx).2
    have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
    constructor
    · intro hm out
      obtain ⟨wd,nm,s,q₀,h₀,hs⟩ := row_shape hc hi hq (by rw [hm]; simp)
      have hsh := Geo.LegShape.of_eq x w (Geo.atSlot_shape x w h₀).1 hs.legs hs.matIO hs.ch
      exact depth_cap hd η v (Or.inl hm) hf hz hidx hp _ (ReqMatPorts.length_low hM h₀ hs hm out)
        (fun n => ReqMatPorts.too_shallow η I.recd q.1 hm hsh q.2 idx n out)
    · intro hde
      have hch : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hde
      have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hi)
      obtain ⟨s,A,hA,hl⟩ := (ReqRead.demand_geometry hdv.1 hi hq hde).1
      have hmain : D4.mainLeg q.1 = A.map vEnc := by rw [D4.mainLeg,hl]; rfl
      obtain ⟨_,_,_,_,hnd⟩ := S1.C1c.arms_spec x w hA
      exact depth_cap hd η v (Or.inr hch) hf hz hidx hp _
        (P2cx.leg_le_threshold hM hdv.2 hi hq hnd hmain)
        (scalar_shallow η I.recd q.1 hch q.2 idx)

/-- Terminal-role version, including clipped names and erased witnesses. -/
theorem role_capHi (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ) (hr : 1 ≤ p.R)
    {c : List (Part d x.t)} {I : Part d x.t} {u : Atom d x.t}
    (hc : c ∈ D8.placements L₀ p x w) (hi : I ∈ c)
    (hp : ReqRead.partW hd Q ε h p x w η a v H (canonPart L₀ p I) ≠ 0)
    (hu : u ∈ ReqRole.atoms (canonPart L₀ p I)) (hq : u.row = some q) :
    let hiCap := Geo3.capHi x.P.GS (D6.vertex x w) CmT q.1.pos
    q.1.pos < x.t ∧ q.1.ch ≠ .stop ∧
    (q.1.ch = .mat → ∀ out, (((leg out q.1).length - 3 : ℕ) : ℕ∞) ≤ hiCap) ∧
    (D4.demand q.1 → (((D4.mainLeg q.1).length - 2 : ℕ) : ℕ∞) ≤ hiCap) := by
  obtain ⟨q₀,hq₀,rfl⟩ := row_of_atom hu hq
  have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hi)
  have hstop := (back_fields hdv.1 hi hq₀).1
  have hr₀ : q₀ ∈ D4.rows I.recd := List.mem_of_mem_drop hq₀
  obtain ⟨hf,hz⟩ := ReqRead.partW_live hd Q ε h p x w η a v H hp q₀ hr₀
  obtain ⟨ht,hmat,hsc⟩ := row_capHi hd Q ε h p x w η v hr hc hi hr₀ hf hz
  exact ⟨ht,hstop,hmat,hsc⟩
end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
