import CritFPTAS.CA1V2_P16K3_TimeGroup
import CritFPTAS.CA1V2_P16K3_TimeDiagram
import CritFPTAS.CA1V2_P16K3_TimeSlotPay
import CritFPTAS.CA1V2_P16K3_TimeSpine
import CritFPTAS.CA1V2_P16K3_ArrowForeMeasure
import CritFPTAS.CA1V2_P16K3_ArrowProfile

/-! # Projecting real orbits at fixed time mode

The incidence prices are projected along the labels of the actual orbits.
No injectivity of isolated row labels is needed. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeMode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K altAgy altAgy.W2
open Arrow ArrowForest P16K2Skeptic.DartCX P7K
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d t m n : ℕ}
open P16K.P3acx NormCX CritFPTAS.SCGen
set_option maxHeartbeats 1800000
set_option quotPrecheck false
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
  (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "a₀" => (inflationAt hd Q ε h)
local notation "ω₀" => (D0.Time.speed hd ε)
local notation "P₀" => (profileDegree hd ε h (frontMass hd ε h))
local notation "Λ₀" => (↥(labelMenu L₀ x w))
local notation "f₀" => (ForeBound.f hd Q ε h p x w η)
local notation "V₀" => (ForeBound.V hd Q ε h p x w η)
local notation "μ₀" => (ForeBound.μ hd Q ε h p x w η)
local notation "E₀" => (scoreEOf hd Q ε h p x
  (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) w η a)

private theorem fore_on_cell
    {G : Finset (Finset (CanonPart d x.t))}
    (hG : ∀ B ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I)
    {r : Fin (n+1)} {u : Fin (n+1) → CanonPart d x.t}
    (hu : Spine G n r u)
    {b : Fin (n+1) → Mode} (l : Fin (n+1) → Λ₀)
    (hc : Covers x w ((L₀).block.Dc+1) r b u (fun i => (l i).val))
    (hn : ∀ i q, Terminal (u i).core.recd q →
      unitFixedRow L₀ p x w hd η ((u i).core.recd,q) ≠ 0)
    (i : Fin (n+1)) (he : (b i).ch = .fore) :
    (b i).alt = none ∧ (b i).term = .static ∧ 0 < f₀ (l i) := by
  obtain ⟨B,hB,hmem⟩ := hu.block
  obtain ⟨c,hctx,ho,hcl,_,_⟩ := hG B hB
  obtain ⟨I,hI,hi⟩ := List.mem_map.mp (List.mem_toFinset.mp (hcl.1 (hmem i)))
  obtain ⟨q,hq⟩ := (hctx.unique_terminal ho hI).exists
  have ht : Terminal (u i).core.recd q := by rw [← hi]; exact hq
  have hqz := (ho _ hI).2.2.2 q hq.1
  have hm := hc.matchesAt i
  have hqt : S2w.unw q = (l i).val.2.2 := hm.labels.2.2 q ht
  have hfl : (l i).val.2.2.1.ch = .fore := hm.chan.trans he
  have hch : q.1.ch = .fore := by rw [← hqt] at hfl; exact hfl
  have hz : (l i).val.2.2.1.term ≠ .z4 := by rw [← hqt]; exact hqz
  refine ⟨hm.alt.symm.trans (ForeBound.fore_alt (l i) hfl hz),(hc.forecast i he).2,?_⟩
  let e := ((u i).core.recd,q)
  have hp : 0 < rebate x M₀ e := by
    unfold rebate
    split
    · exact inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)
    · exact zero_lt_one
  have hr : 0 < rowMajor hd Q ε h p x w η M₀ e :=
    mul_pos (norm_pos_iff.mpr (hn _ _ ht)) hp
  have hf := ForeBound.fore_major hd Q ε h p x w η e (l i) hqt hch hqz
  refine lt_of_le_of_ne (ForeBound.f_nn hd Q ε h p x w η (l i)) ?_
  intro hz
  rw [← hz,mul_zero] at hf
  exact (mul_pos (Real.exp_pos _) hr).not_ge hf

theorem cover_modes
    (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hTube : ν₀ * P₀ ≤ 1/2)
    (q₀ : ℝ) (hq₀ : 1 ≤ q₀) (hq₁ : q₀ ≤ Real.exp (s₀ / 128))
    (G : Finset (Finset (CanonPart d x.t)))
    (hG : ∀ B ∈ G, ∃ c, Arrow.Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B ∧
      ∀ I ∈ c, EmptySource L₀ p x I) :
    ∃ (mode : ∀ k : ℕ, Fin (k+1) → (Fin (k+1) → CanonPart d x.t) → Fin (k+1) → Mode)
      (M : ∀ k : ℕ, Fin (k+1) → Fin (k+1) → Finset Mode),
      (∀ k ∈ range (G.biUnion id).card, ∀ r j,
        ∀ u ∈ menu (G.biUnion id) (pivotAt j) (Spine G) k r,
          ∀ i, mode k r u i ∈ M k r i) ∧
      (∀ k ∈ range (G.biUnion id).card, ∀ r i, ∀ b ∈ M k r i, b.Valid) ∧
      (∀ k ∈ range (G.biUnion id).card, ∀ r, ∀ b ∈ Fintype.piFinset (M k r),
        ∑ j : Fin x.t, (∑ u ∈
          (menu (G.biUnion id) (pivotAt j) (Spine G) k r).filter (fun u => mode k r u = b),
            Real.exp (ω₀ * (timeRadius hd ε (u 0) : ℝ)) *
              ∏ i, dartWeight hd Q ε h p x w η M₀ q₀ a₀ (u i)) ^ 2 ≤
                (∏ i, price hd ε h (b i))^2 * E₀) := by
  let W := dartWeight hd Q ε h p x w η M₀ q₀ a₀
  have hact (u : CanonPart d x.t) (hu : W u ≠ 0) (q : D4.Inc d)
      (hq : Terminal u.core.recd q) :
      unitFixedRow L₀ p x w hd η (u.core.recd,q) ≠ 0 := by
    have hn : major hd Q ε h p x w η M₀ u ≠ 0 := by
      intro hz
      exact hu (by simp [W,dartWeight,hz])
    exact major_active hd Q ε h p x w η M₀ hn hq.1
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have hZE : graphZ x w ≤ 2 * E₀ :=
    (altAgyR2.zN5_le_scoreB26 hd Q ε h p x w hw η a).trans
      (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
  have hE : 0 ≤ E₀ := by linarith only [hZE,graphZ_nn hd x w]
  refine group_modes hd Q ε h p x w η hr hw G hG W ω₀ (price hd ε h) E₀ hE hact ?_
  intro k r b S lab hne hS hc hn
  let U := univ.biUnion S
  obtain ⟨u₀,hu₀⟩ := hne
  have hsp (u) (hu : u ∈ U) : Spine G k r u := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
    exact (hS _ _ hj).2
  have hf (u) (hu : u ∈ U) :=
    fore_on_cell hd Q ε h p x w η hG (hsp _ hu) (lab u) (hc _ hu) (hn _ hu)
  have hfore (i) (hi : (b i).ch = .fore) :
      (b i).alt = none ∧ (b i).term = .static :=
    ⟨(hf _ hu₀ i hi).1,(hf _ hu₀ i hi).2.1⟩
  obtain ⟨J,hJ,hπ,hSlot,hfJ,he,hprod⟩ :=
    diagram_exists hd Q ε h p x w η G hG r b U ⟨u₀,hu₀⟩ lab hsp hc hn f₀ V₀ μ₀
      (ForeBound.V_nn hd Q ε h p x w η) (ForeBound.μ_nonneg hd Q ε h p x w η)
      (fun S l hl => by rw [ForeBound.μ,if_neg hl]) (ForeBound.μ_apply hd Q ε h p x w η)
      (ForeBound.μ_mass hd Q ε h p x w η)
      (ForeBound.μ_moment hd Q ε h p x w η a (by omega) hw)
      (fun _ hu i hi => (hf _ hu i hi).2.2)
  let ℓ₀ := lab u₀ 0
  have hgeo := spine_sq hd Q ε h p x w η hw hZE ℓ₀ r b (hc _ hu₀).toShape
    J hJ hπ hSlot hfJ he
  have hmem (j : Fin x.t) (u) (hu : u ∈ S j) : u ∈ U :=
    mem_biUnion.mpr ⟨j,mem_univ _,hu⟩
  have hm (j) (u) (hu : u ∈ S j) := (hc _ (hmem _ _ hu)).matchesAt
  have hW : ∀ v, 0 ≤ W v := dartWeight_nonneg hd Q ε h p x w η M₀ q₀ a₀
    (Multi.Signal.divisor_pos hd Q ε h p x w η) hq₀
  refine le_trans ?_ (slotPrice_prod hd ε h b hE)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgeo (sq_nonneg _))
  refine wire_profile_sq hd hr hg G hG J hJ ℓ₀ r hπ (fun l => l.val.1)
    (fun i _ => (b i).G) (fun _ l => l.val.2.2) S hS lab ?_ ε ω₀ W hW
    (fun i => slotPrice hd ε h (b i)) (fun i => slotPrice_nn hd ε h _) ?_
  · intro j u hu i
    have hmi := hm _ _ hu i
    exact ⟨hmi.labels.1,hmi.gap,hmi.labels.2.2⟩
  · intro j ℓ hℓ i q _
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hℓ
    exact slot_pay hd Q ε h p x w η hr ht hw hs hTube q₀ hq₀ hq₁ G hG J hJ b hfore
      (S j) (fun z hz => (hS j z hz).2) lab (hm j) f₀
      (ForeBound.fore_major hd Q ε h p x w η) (lab u) i (hprod _ (hmem j u hu) i) q

end CritFPTAS.CA1V2J.P16.P16K3.TimeMode
end
