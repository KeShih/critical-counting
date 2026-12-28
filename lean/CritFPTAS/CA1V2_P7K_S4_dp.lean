import CritFPTAS.CA1V2_P7K_S4_dp_Heat
import CritFPTAS.CA1V2_P7K_S4_d

/-!
# CA-1 v2, P7K, Step 4 (piece 4d). The heat-bath centering of an uncovered demand row

**Physical half** (`heatBathCentering_phys`): for an uncovered physical demand at `y` and a sample
`η` in the pairing context (`PairCtx`, frozen in CA1V2_P7K_S4_I.lean at Revision 6),

    spinLaw σ · rowValue(η) + spinLaw (σ ∪ {y}) · rowValue(σ ↦ σ ∪ {y}) = 0.

The flip `σ ↦ σ ∪ {y}` (`flipTo`) changes only the original spin set: the redraw, the statuses,
the cube, the phases, the first retained levels and the actual D6 split are unchanged (`rfl`).
A physical row reads the spins only through `D8.heat` inside `D8.output .phys`
(`SCCube.k8Rt`, linear in the heat), summed over the layout nodes whose arm is the main leg; such a
node is labelled by the site `y` (S4_a `zVD_of_arm`, S4_shape `pre_shape`). Every term, change,
B22 face and level split of the row is linear in `D8.atDepth` (the scale lemmas of
CA1V2_P7K_S4_d.lean), so the pairing reduces to the node identity `heat_pair`
(CA1V2_P7K_S4_dp_Heat.lean; projection.md:175–177: "each physical output has a centered input
`D_z` with coefficient omitting its spin").

**Auxiliary half**: `heatBathCentering_aux` (CA1V2_P7K_S4_d.lean).

`heatBathCentering_proof : HeatBathCentering hd Q ε h p x` combines the two halves.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4.DP
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## 1. The flip leaves everything but the original spin set unchanged -/

section Flip
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem observed_flip_spin (σ : Finset x.V) (η : Ω L p x) :
    (D6.observed x L p (flipTo L p x σ η).1).spin = σ := rfl

theorem status_flip (σ : Finset x.V) (η : Ω L p x) (i : D6.Index d x.t) :
    D8.status L p x w (flipTo L p x σ η) i = D8.status L p x w η i := rfl

theorem output_flip (σ : Finset x.V) (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x (flipTo L p x σ η) r D pins z pm R = D8.output L p x η r D pins z pm R := rfl

end Flip

/-! ## 2. A physical row is linear in its heat values -/

section Lin
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The physical output `R̃ = R⁰ ∏ L_q` is linear in `R⁰` (`SCCube.k8Rt`). -/
theorem output_phys_scale (η : Ω L p x) {r : RowD} (hr : r.ch = .phys) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    {R0 R1 : (D8.Dart x → Bool) → ℂ} {c c' : ℂ} (h : R1 pm * c = c' * R0 pm) :
    D8.output L p x η r D pins z pm R1 * c = c' * D8.output L p x η r D pins z pm R0 := by
  unfold D8.output
  simp only [hr, SCCube.k8Rt]
  rw [mul_right_comm, h, mul_assoc]

/-- A physical row at one depth and deformation: the flip scales it as soon as it scales every
heat value at a node whose arm is the main leg. -/
theorem atDepth_phys_scale (σ1 : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hr : r.ch = .phys) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d) {c c' : ℂ}
    (h : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) s),
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) → ∀ g,
        D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) σ1 g z
            (D8.status L p x w η i) * c =
          c' * D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) η.1.1 g z
            (D8.status L p x w η i)) :
    D8.atDepth L p x w (flipTo L p x σ1 η) I r i n s * c = c' * D8.atDepth L p x w η I r i n s := by
  unfold D8.atDepth
  simp only [hr, observed_flip_spin, status_flip, output_flip]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  split_ifs with harm
  · exact S4.endpoint_scale x w r fun g => output_phys_scale L p x η hr _ _ z _ (h z hz harm g)
  · ring

/-- The short-row branch of `D8.before` for a physical row (as S4_d `before_eq`). -/
theorem before_eq_phys (η : Ω L p x) (I : IRec2 d) {r : RowD} (hr : r.ch = .phys)
    (i : D6.Index d x.t) :
    D8.before L p x w η I r i =
      S4.beforeWith L p x w η r i (fun n => D8.atDepth L p x w η I r i n none) := by
  unfold D8.before S4.beforeWith
  simp only [hr]
  split
  · rfl
  · cases r.term <;> rfl

theorem before_flip_eq (σ1 : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hr : r.ch = .phys) (i : D6.Index d x.t) :
    D8.before L p x w (flipTo L p x σ1 η) I r i =
      S4.beforeWith L p x w η r i
        (fun n => D8.atDepth L p x w (flipTo L p x σ1 η) I r i n none) := by
  rw [before_eq_phys L p x w _ I hr i]
  rfl

/-- **A physical row is linear in its depth values** (the terms, the changes of the (Z4) law and
the level splits only read the statuses, the redraw and the stopping law). -/
theorem rowValue_phys_scale (σ1 : Finset x.V) (η : Ω L p x) (e : List (Part d x.t))
    (I : IRec2 d) {q : D4.Inc d} (hr : q.1.ch = .phys) {c c' : ℂ}
    (hA0 : ∀ i n, D8.atDepth L p x w (flipTo L p x σ1 η) I q.1 i n none * c =
      c' * D8.atDepth L p x w η I q.1 i n none)
    (hAB : ∀ i B, D8.atDepth L p x w (flipTo L p x σ1 η) I q.1 i q.1.rho
        (some (D8.stopped L x ⟨w, I, q, i⟩ B, 1)) * c =
      c' * D8.atDepth L p x w η I q.1 i q.1.rho (some (D8.stopped L x ⟨w, I, q, i⟩ B, 1))) :
    rowValue L p x w e (I, q) (flipTo L p x σ1 η) * c = c' * rowValue L p x w e (I, q) η := by
  unfold rowValue P7.averagedRow
  split
  · ring
  · rename_i i _
    simp only
    suffices hlaw : P7.lawRow L p x w (flipTo L p x σ1 η) I i q (P7.deliveries x w e) 1 * c =
        c' * P7.lawRow L p x w η I i q (P7.deliveries x w e) 1 by
      linear_combination D8.multiplier x w q * hlaw
    unfold P7.lawRow
    split_ifs with h1 h2 h3 h3
    · unfold P7.meanChange
      split_ifs
      · rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        unfold D8.change
        linear_combination (↑(D8.stoppedProb L x ⟨w, I, q, i⟩ (P7.deliveries x w e) B) : ℂ) *
          (hAB i B - hA0 i q.1.rho)
      · ring
    · exact absurd h2 h3
    · exact absurd h3 h2
    · ring
    · rw [before_flip_eq L p x w σ1 η I hr i, before_eq_phys L p x w η I hr i]
      exact S4.beforeWith_scale L p x w η q.1 i (fun n => hA0 i n)

end Lin

/-! ## 3. The physical half of `HeatBathCentering` -/

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- **4d, physical half (proved).** -/
theorem heatBathCentering_phys : OK (L₀).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ e, PreOf hd Q ε h p x w e →
      ∀ I q y, Uncov L₀ x w e I q (D4.physical y) → ∀ η : Ω L₀ p x, PairCtx L₀ p x y η.1 →
        (Hid2.spinLaw x.P η.1.1 : ℂ) * rowValue L₀ p x w e (I.recd, q) η +
          (Hid2.spinLaw x.P (insert y η.1.1) : ℂ) *
            rowValue L₀ p x w e (I.recd, q) (flipTo L₀ p x (insert y η.1.1) η) = 0 := by
  intro _ w hw e he I q y hU η hctx
  have hK : (D6.Grid L₀ p x).Ok := (P6.grid hd Q ε h p x).2.1
  have hb : 2 ≤ (D6.Grid L₀ p x).bblk := (ConcreteCA1.L.blocks_pos d (D0.small hd ε)).2
  obtain ⟨hI, hq, hdem, htag, -⟩ := hU
  -- the row is a physical output: its main leg is a route ending at its site `y`
  obtain ⟨r, -, bs, -, hpre⟩ := he
  obtain ⟨i', s', path, -, hsite, hlegs, -⟩ := pre_shape _ p x w hpre hI hq hdem
  have hch : q.1.ch = .phys := by
    unfold D4.tagOf at htag
    split at htag
    · assumption
    · obtain ⟨n, -, hn⟩ := Option.map_eq_some_iff.mp htag
      simp [D4.phase, D4.physical] at hn
    · cases htag
  have hy : path.getLast?.getD x.P.root = y := by
    unfold D4.tagOf at htag
    simp only [hch, hsite, Option.map_some, Option.some.injEq, ConcreteC.vDec_vEnc, D4.physical,
      Prod.mk.injEq, and_true] at htag
    exact htag
  have hleg : D4.mainLeg q.1 = path.map vEnc := by
    simp [D4.mainLeg, hlegs]
  -- a node whose arm is the main leg carries the site `y`
  have hnode : ∀ (D : D8.SlotD x.V d) (z : SC.Proj.Pos (d - 1)),
      D8.arm x D z = some (D4.mainLeg q.1) → D8.zVD D z = y := by
    intro D z harm
    rw [hleg] at harm
    have hne : path ≠ [] := by
      rintro rfl
      unfold D8.arm SCShort.armOf at harm
      dsimp only at harm
      split at harm <;> simp at harm
    rw [zVD_of_arm x hne harm, hy]
  -- the node identity at every depth and deformation of the row
  have hpair : ∀ (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d),
      (∀ sp v, s = some (sp, v) →
        v = 1 ∧ SCShort.StopRootsOK (D6.Grid L₀ p x).Lblk (D6.Grid L₀ p x).bblk
          (D8.T0D (D8.slot x w i n)) sp) →
      D8.atDepth L₀ p x w (flipTo L₀ p x (insert y η.1.1) η) I.recd q.1 i n s *
          (Hid2.spinLaw x.P (insert y η.1.1) : ℂ) =
        -(Hid2.spinLaw x.P η.1.1 : ℂ) * D8.atDepth L₀ p x w η I.recd q.1 i n s := by
    intro i n s hs
    exact atDepth_phys_scale L₀ p x w (insert y η.1.1) η I.recd hch i n s
      fun z hz harm g => heat_pair L₀ p x w hd hK hb hw s hs η hctx hz (hnode _ z harm) g
  have hscale := rowValue_phys_scale L₀ p x w (insert y η.1.1) η e I.recd hch
    (fun i n => hpair i n none fun sp v h0 => by cases h0)
    (fun i B => hpair i q.1.rho _ fun sp v h0 => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
      exact ⟨rfl, P7.altAgy.stopRootsOK_stopped L₀ x ⟨w, I.recd, q, i⟩ B⟩)
  linear_combination hscale

end Piece

end CritFPTAS.CA1V2J.P7K.S4.DP

namespace CritFPTAS.CA1V2J.P7K.S4
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

variable {d m : ℕ}

section Piece
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

/-- **4d (`heat_bath_centering`) proved**: the physical half (`DP.heatBathCentering_phys`) and the
auxiliary half (`heatBathCentering_aux`, CA1V2_P7K_S4_d.lean). -/
theorem heatBathCentering_proof : HeatBathCentering hd Q ε h p x := by
  intro hx w hw e he
  exact ⟨DP.heatBathCentering_phys hd Q ε h p x hx w hw e he,
    heatBathCentering_aux hd Q ε h p x hx w hw e he⟩

end Piece

end CritFPTAS.CA1V2J.P7K.S4
end
