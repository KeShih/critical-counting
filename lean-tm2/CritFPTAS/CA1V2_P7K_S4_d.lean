import CritFPTAS.CA1V2_P7K_S4_a

/-!
# CA-1 v2, P7K, Step 4 (piece 4d, auxiliary half). An auxiliary row is `(ρ_q − 1)` times a
factor that does not read the phase `φ_q`

The only phase read of an auxiliary row is `(ρ q − 1) · B q q` in `D8.output .aux`
(CA1V2_D8.lean:213), with `q = D4.undart x (r.phase.getD 0)`; the matrix `B` reads the cube, the
heat-bath values read the spins and statuses. Every term, change, B22 face and level split of the
row is linear in `D8.atDepth` (`endpoint_scale`, `termVal_u2_homog`). Hence changing `φ_q` to `a`
multiplies the row by `(ρ(a) − 1)/(ρ_q − 1)` (`rowValue_aux_scale`), which is the auxiliary half of
`HeatBathCentering` (`heatBathCentering_aux`; projection.md:176: "Each auxiliary output has a
centered input `ρ_q − 1` with coefficient omitting the phase").
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Aux
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem observed_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D6.observed x L p (phaseTo L p x qd a η).1 = D6.observed x L p η.1 := rfl

theorem cube_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D8.cube L p x (phaseTo L p x qd a η) = D8.cube L p x η := rfl

theorem status_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (i : D6.Index d x.t) :
    D8.status L p x w (phaseTo L p x qd a η) i = D8.status L p x w η i := rfl

theorem first_phaseTo (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) :
    D8.first L p x w (phaseTo L p x qd a η) = D8.first L p x w η := rfl

theorem output_aux_scale (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {r : RowD}
    (hr : r.ch = .aux) (hq : D4.undart x (r.phase.getD 0) = qd) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x (phaseTo L p x qd a η) r D pins z pm R * (D8.phase L p x η qd - 1) =
      (D8.phase L p x (phaseTo L p x qd a η) qd - 1) * D8.output L p x η r D pins z pm R := by
  unfold D8.output
  simp only [hr, hq, cube_phaseTo]
  ring

theorem endpoint_scale (r : RowD) {K' K : Option ℕ → ℂ} {c c' : ℂ}
    (hK : ∀ g, K' g * c = c' * K g) :
    D8.endpoint x w r K' * c = c' * D8.endpoint x w r K := by
  unfold D8.endpoint
  split
  · exact hK none
  · dsimp only
    split_ifs
    · linear_combination hK _ - hK none
    · linear_combination -(hK _) + hK none
    · ring

theorem atDepth_aux_scale (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) {r : RowD}
    (hr : r.ch = .aux) (hq : D4.undart x (r.phase.getD 0) = qd)
    (I : IRec2 d) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x w (phaseTo L p x qd a η) I r i n s * (D8.phase L p x η qd - 1) =
      (D8.phase L p x (phaseTo L p x qd a η) qd - 1) * D8.atDepth L p x w η I r i n s := by
  unfold D8.atDepth
  simp only [hr, observed_phaseTo, status_phaseTo]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · exact endpoint_scale x w r (fun g => output_aux_scale L p x qd a η hr hq _ _ _ _ _)
  · ring

theorem termVal_u2_homog (A : ℕ → ℂ) (k : ℂ) (ρ S ℓ N R : ℕ) (t : CTerm) :
    (SC.KID.RowSplitKind.u2 (fun n => k * A n) ρ S ℓ N R).termVal 0 t =
      k * (SC.KID.RowSplitKind.u2 A ρ S ℓ N R).termVal 0 t := by
  cases t <;> simp only [SC.KID.RowSplitKind.termVal] <;> (try split_ifs) <;> ring

theorem termVal_u2_scale {A' A : ℕ → ℂ} {c c' : ℂ} (hA : ∀ n, A' n * c = c' * A n)
    (ρ S ℓ N R : ℕ) (t : CTerm) :
    (SC.KID.RowSplitKind.u2 A' ρ S ℓ N R).termVal 0 t * c =
      c' * (SC.KID.RowSplitKind.u2 A ρ S ℓ N R).termVal 0 t := by
  have h1 : (SC.KID.RowSplitKind.u2 A' ρ S ℓ N R).termVal 0 t * c =
      (SC.KID.RowSplitKind.u2 (fun n => c * A' n) ρ S ℓ N R).termVal 0 t := by
    rw [termVal_u2_homog, mul_comm]
  have h2 : (fun n => c * A' n) = fun n => c' * A n := funext fun n => by rw [mul_comm]; exact hA n
  rw [h1, h2, termVal_u2_homog]

/-- The short-row branch of `D8.before` (CA1V2_D8.lean:362) with the depth values `A` abstracted. -/
def beforeWith (η : Ω L p x) (r : RowD) (i : D6.Index d x.t) (A : ℕ → ℂ) : ℂ :=
  let rp := D6.actual x w L (D6.observed x L p η.1).status
  let R := rp.F.R i
  let ρ := D6.cap x w L rp i
  if rp.short i then
    if r.term = .static then A ρ else 0
  else
    let S := (min (R : ℕ∞) (Geo3.capHi x.P.GS (D6.vertex x w) L.Cm r.pos)).toNat
    let g := SCStops.gOf 3 (r.traj + (r.alt.map Prod.fst).getD 0)
    let N := D4.lowRange L r
    let ℓ := D8.first L p x w η i g R (g + L.block.Dc)
    let k := SC.KID.RowSplitKind.u2 A ρ S ℓ N R
    match r.term with
    | .u2hi j => if N ≤ j ∧ j < R then k.termVal 0 r.term else 0
    | _ => k.termVal 0 r.term

theorem before_eq (η : Ω L p x) (I : IRec2 d) {r : RowD} (hr : r.ch = .aux)
    (i : D6.Index d x.t) :
    D8.before L p x w η I r i =
      beforeWith L p x w η r i (fun n => D8.atDepth L p x w η I r i n none) := by
  unfold D8.before beforeWith
  simp only [hr]
  split
  · rfl
  · cases r.term <;> rfl

theorem before_phase_eq (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hr : r.ch = .aux) (i : D6.Index d x.t) :
    D8.before L p x w (phaseTo L p x qd a η) I r i =
      beforeWith L p x w η r i
        (fun n => D8.atDepth L p x w (phaseTo L p x qd a η) I r i n none) := by
  rw [before_eq L p x w _ I hr i]
  rfl

theorem beforeWith_scale (η : Ω L p x) (r : RowD) (i : D6.Index d x.t) {A' A : ℕ → ℂ}
    {c c' : ℂ} (hA : ∀ n, A' n * c = c' * A n) :
    beforeWith L p x w η r i A' * c = c' * beforeWith L p x w η r i A := by
  unfold beforeWith
  dsimp only
  split_ifs
  · exact hA _
  · ring
  · split
    · split_ifs
      · exact termVal_u2_scale hA _ _ _ _ _ _
      · ring
    · exact termVal_u2_scale hA _ _ _ _ _ _

theorem rowValue_aux_scale (qd : D8.Dart x) (a : ℝ) (η : Ω L p x) (e : List (Part d x.t))
    (I : IRec2 d) {q : D4.Inc d} (hr : q.1.ch = .aux) (hq : D4.undart x (q.1.phase.getD 0) = qd) :
    rowValue L p x w e (I, q) (phaseTo L p x qd a η) * (D8.phase L p x η qd - 1) =
      (D8.phase L p x (phaseTo L p x qd a η) qd - 1) * rowValue L p x w e (I, q) η := by
  have hA := atDepth_aux_scale L p x w qd a η hr hq
  unfold rowValue P7.averagedRow
  split
  · ring
  · rename_i i _
    simp only
    suffices hlaw : P7.lawRow L p x w (phaseTo L p x qd a η) I i q (P7.deliveries x w e) 1 *
        (D8.phase L p x η qd - 1) = (D8.phase L p x (phaseTo L p x qd a η) qd - 1) *
          P7.lawRow L p x w η I i q (P7.deliveries x w e) 1 by
      linear_combination D8.multiplier x w q * hlaw
    unfold P7.lawRow
    split_ifs with h1 h2 h3 h3
    · unfold P7.meanChange
      split_ifs
      · rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        unfold D8.change
        linear_combination (↑(D8.stoppedProb L x ⟨w, I, q, i⟩ (P7.deliveries x w e) B) : ℂ) *
          (hA I i q.1.rho _ - hA I i q.1.rho none)
      · ring
    · exact absurd h2 h3
    · exact absurd h3 h2
    · ring
    · rw [before_phase_eq L p x w qd a η I hr i, before_eq L p x w η I hr i]
      exact beforeWith_scale L p x w η q.1 i (fun n => hA I i n none)

end Aux

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

theorem phase_inj {e e' : D8.Dart x} (h : D4.phase e = D4.phase e') : e = e' := by
  simp only [D4.phase, Prod.mk.injEq, List.cons.injEq, and_true] at h
  exact Prod.ext h.1 (vEnc_inj x h.2)

/-- **4d, auxiliary half (proved).** -/
theorem heatBathCentering_aux : OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ e, PreOf hd Q ε h p x w e →
      ∀ I q qd, Uncov L₀ x w e I q (D4.phase qd) → ∀ (η : Ω L₀ p x) (a : ℝ),
        (Hid2.phases (D6.Grid L₀ p x) (D6.hidden x L₀ p).toV2 η.1 qd - 1) *
            rowValue L₀ p x w e (I.recd, q) (phaseTo L₀ p x qd a η) =
          (Hid2.phaseVal a - 1) * rowValue L₀ p x w e (I.recd, q) η := by
  intro _ w _ e _ I q qd hU η a
  obtain ⟨-, -, -, htag, -⟩ := hU
  have hch : q.1.ch = .aux := by
    unfold D4.tagOf at htag
    split at htag
    · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
      simp [D4.phase, D4.physical] at hn
    · assumption
    · cases htag
  have hq : D4.undart x (q.1.phase.getD 0) = qd := by
    unfold D4.tagOf at htag
    rw [hch] at htag
    obtain ⟨n, hn, hn'⟩ := Option.map_eq_some_iff.mp htag
    rw [hn, Option.getD_some]
    exact phase_inj x hn'
  have hs := rowValue_aux_scale L₀ p x w qd a η e I.recd hch hq
  have hpa : D8.phase L₀ p x (phaseTo L₀ p x qd a η) qd = Hid2.phaseVal a := by
    simp only [D8.phase, phaseTo, SC.KID.withPhase, Hid2.phases, Function.update_self]
  rw [hpa] at hs
  change (D8.phase L₀ p x η qd - 1) * _ = _
  linear_combination hs

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
