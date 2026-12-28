import CritFPTAS.CA1V2_P16K3_TimeForm
import CritFPTAS.CA1V2_P16K3_TimeArc
import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.CA1V2_P16K3_TimeGeom

/-! The same bound applies to a chain ending at a forecast and to a
chain that enters a scalar or matrix cycle. All lengths come from the
chosen mode, including the receiving depths. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open Arrow SCGen TimeGeo
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {d m n : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "N₀" => (Fin.last n)

theorem spine_sq (hw : (x.P.bareRun w).isSome) {E₀ : ℝ} (hZE : graphZ x w ≤ 2 * E₀)
    (ℓ₀ : ↥(labelMenu L₀ x w)) (r : Fin (n+1)) (b : Fin (n+1) → Mode) (hs : Shape r b)
    (J : Diagram (Fin (n+1)) ↥(labelMenu L₀ x w)) (hJ : J.Pos) (hπ : J.π = ArrowForest.step r)
    (hSlot : ∀ i, Slot hd Q ε h p x w η (b i) (J.μ i))
    (hfore : (b N₀).ch = .fore →
      ∑ l, J.μ N₀ l * (J.A N₀ l l)^2 ≤ D0.Time.foreSq hd ε h * E₀)
    (he : ∀ i, (b i).ch ≠ .fore → ∀ l l', 0 < J.A i l l' →
      0 < J.μ i l ∧ 0 < J.μ (J.π i) l' ∧ J.A i l l' ≤ 1 ∧
      (target b r i).Contact x w ((D0.layout hd ε).Dc + 1) l.val.1.val (sendArm x l.val) l'.val) :
    ∑ j : Fin x.t, (∑ z ∈ univ.filter (fun z : ↥(labelMenu L₀ x w) => z.val.1 = j),
      J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      (D0.Time.geomPrice hd ε h ^ (n+1))^2 *
        Real.exp (-(95 * D0.beta hd ε) * ∑ i, ((b i).m:ℝ))^2 * E₀ := by
  let π₀ := fun i : ↥(labelMenu L₀ x w) => i.val.1
  have hU : 0 ≤ ∑ i, ((b i).m:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ha (i) (hn : (b i).ch ≠ .fore) :
      Arc x w ((D0.layout hd ε).Dc + 1) (D0.Time.extPrice d) (b i).sendLen (target b r i).depth
        π₀ π₀ (J.μ i) (J.μ (J.π i)) (J.A i) := by
    have hz : (target b r i).Legal (b (J.π i)) := by rw [hπ]; exact hs.legal i hn
    exact (hSlot i).arc hw (hSlot (J.π i)) hn hz (hJ.2 i) (he i hn)
  rcases hs.cycle with ⟨rfl,hf⟩ | hc
  · have hE : 0 ≤ E₀ := by linarith only [graphZ_nn hd x w,hZE]
    refine le_trans ?_ (D0.Time.fore_bound hd ε h n hU hE)
    refine g5_forecast (D := ((D0.layout hd ε).Dc + 1)) (K := D0.Time.extPrice d) (p := π₀)
      hd hw hJ ℓ₀ hπ (fun i => (b i).m) (fun i => (target b N₀ i).depth) ?_
      (hs.forecast _ hf).1 ((hSlot N₀).forecast hf) (hfore hf)
    intro i hi
    rw [← hs.send i (hs.path i hi).2]
    exact ha i (hs.path i hi).1
  · have hn (i) : (b i).ch ≠ .fore := by
      rcases lt_or_ge i r with hi | hi
      · exact (hs.path i hi).1
      rcases hc with hsc | ⟨_,hmat⟩
      · exact (hsc i hi).1
      · rw [hmat i hi]; decide
    refine le_trans ?_ (D0.Time.pair_bound hd ε h n hU (graphZ_nn hd x w) hZE)
    refine g5_ring (p := π₀) hd hw hJ ℓ₀ hπ
      (fun i => (b i).m) (fun i => (b i).sendLen) (fun i => (target b r i).depth)
      (fun i => (b i).outLen) (fun i => ha i (hn i)) ?_ ?_
      (fun i hi => hs.send i (hs.path i hi).2) ?_ (fun i _ => hs.span i) ?_
    · intro i
      have h₁ := (hs.valid i).left
      have h₂ := (hs.valid i).right
      unfold Mode.sendLen Mode.m
      split <;> omega
    · intro i
      rw [hπ]
      have hv := hs.valid (ArrowForest.step r i)
      have hz : (target b r i).Valid (b (ArrowForest.step r i)).G
          (b (ArrowForest.step r i)).m := by
        unfold target Mode.incoming
        split
        · exact hv.snd
        · exact hv.fst
      generalize target b r i = z at hz ⊢
      cases z <;> simp only [Port.Valid,Port.depth] at hz ⊢ <;> first | exact hz | exact Nat.zero_le _
    · intro i hi
      rcases hc with hsc | ⟨_,hmat⟩
      · have hnext : r ≤ J.π i := (mem_filter.mp
          (ArrowForest.step_closed J r hπ i (show i ∈ ArrowForest.cycle r from
            mem_filter.mpr ⟨mem_univ _,hi⟩))).2
        rw [Mode.outLen,if_neg (hsc _ hnext).2]
        exact Nat.zero_le _
      · rw [hπ]
        exact hs.reception i (hmat i hi)
    · intro heq
      rcases hc with hsc | ⟨hlt,_⟩
      · exact hs.send _ (hsc r le_rfl).2
      · exact (hlt.ne heq).elim

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
