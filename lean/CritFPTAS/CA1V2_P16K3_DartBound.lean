import CritFPTAS.CA1V2_P16K3_DartTilt
/-! Charge optional matrix cycles using both physical leg lengths. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K2Skeptic.DartCX ArrowForest ConcreteC P7K.S2w MatJoint
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d m k t : ℕ}


variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (M : Fin (x.t+1) → ℝ)
    (G : Finset (Finset (CanonPart d x.t))) (q : ℝ)
    (D : Finset (CanonPart d x.t)) (a : CanonPart d x.t → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "V₀" => (dartWeight hd Q ε h p x w η M q a)
local notation "T₀" => (matMenu hd Q ε h x w D)
local notation "β₀" => (Real.log d / 1048576)
theorem psiLoad_matrix
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (Ku B τ : ℝ) (hu : 0 ≤ Ku) (hB : 0 ≤ B)
    (ht : 0 ≤ τ) (ht' : τ < 1)
    (hcap : capacity d (B * aggregate hd ε Ku 0) ≤ τ ^ 2)
    (hrow : ∀ e : D4.Inc d, e.1.ch = .mat → e.2.out = .mat →
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd e), V₀ u) ≤ B * rowValue hd ε Ku 0 e.1) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inr z) ^ 2) ≤
      dartRate d ((L₀).block.Dc + 1) (B * aggregate hd ε Ku 0) τ β₀ * graphZ x w := by
  let P := B * aggregate hd ε Ku 0
  let v (e : D4.Inc d) := B * rowValue hd ε Ku 0 e.1
  have hv (e) : 0 ≤ v e := mul_nonneg hB (rowValue_nn hd ε Ku 0 hu le_rfl _)
  have hp : 0 ≤ P := mul_nonneg hB (aggregate_nn hd ε h Ku 0 hu le_rfl)
  have hc := capacity_nn hd hp
  have hs (e) (he : e ∈ T₀) : e.1.ch = .mat ∧
      ∃ s, e ∈ D4.atSlot L₀ x w e.1.pos e.1.pos none s := (mem_filter.mp he).2
  have hb := growth_pos hd
  refine psiLoad_raw hd Q ε h p x w η M G q D a R hw hm hq hG hR hload hD
    P (26 * β₀) (128 * β₀) β₀ τ hp (by positivity) hb ht ht' (by linarith only [hb])
    v hv ?_ (skew d v) (loadPrice d P) (capacity d P)
    (fun out t => skew_nn d v out t (hv t)) (loadPrice_nn d hp)
    (loadPrice_sum hd hp _) ?_ (fun t => (skew_product d v t).le) ?_ ?_
  · intro e he j
    exact hrow (matRestore j e) (hs _ he).1 rfl
  · refine (mul_le_mul hcap hcap hc (sq_nonneg _)).trans_eq ?_
    ring
  · intro out r b hb
    exact raw_wide hd ε h Ku hu out hw r b hb T₀ hs B hB v
      (fun _ _ => le_rfl) (fun e _ => hv e)
  · intro out n r b hb
    exact raw_fixed hd ε h Ku hu out hw n r b hb T₀ hs B hB v (fun _ _ => le_rfl)

/-- An input-independent upper bound on the effective row mass. -/
def dartLimit (d N : ℕ) (Z : ℝ) :=
  min 1 (min ((1 / 2 : ℝ) ^ 2 / (1 + |capacity d 1|))
    (Z / (1 + |dartRate d N 1 (1/2) (Real.log d / 1048576)|)))

theorem dartLimit_pos (d N : ℕ) {Z : ℝ} (hz : 0 < Z) : 0 < dartLimit d N Z := by
  unfold dartLimit
  positivity

theorem dartLimit_spec (d N : ℕ) {P Z : ℝ} (hp : 0 ≤ P) (hl : P ≤ dartLimit d N Z) :
    capacity d P ≤ (1 / 2 : ℝ) ^ 2 ∧ dartRate d N P (1/2) (Real.log d / 1048576) ≤ Z := by
  obtain ⟨hp1,hs⟩ := le_min_iff.mp hl
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hs
  have hm (t : ℝ) : t ≤ 1 + |t| :=
    (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  have hp3 : P ^ 3 ≤ P :=
    (pow_le_pow_of_le_one hp hp1 (by decide : 1 ≤ 3)).trans_eq (pow_one _)
  constructor
  · refine le_trans ?_ ((le_div_iff₀ (by positivity : 0 < 1 + |capacity d 1|)).mp hs₁)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hm _) hp)
    unfold capacity loadPrice
    ring
  · refine le_trans ?_ ((le_div_iff₀ (by positivity :
      0 < 1 + |dartRate d N 1 (1/2) (Real.log d / 1048576)|)).mp hs₂)
    refine le_trans (le_of_eq ?_) (mul_le_mul hp3 (hm _) (by
      have hi := inPrice_nn d 0
      have hz := countPrice_nn d N 0 0
      unfold dartRate
      positivity) hp)
    unfold dartRate
    ring

theorem psiLoad_matrix_le
    (R : CanonPart d x.t → CanonPart d x.t → Prop)
    (hw : x.P.live w) (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ B ∈ G, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧
      Cluster.Closed adj (records L₀ p c) B ∧ Cluster.Linked adj B)
    (hR : ∀ B ∈ G, ∀ u ∈ B, ∀ v ∈ B, Parent u v → Scalar u → R u v)
    (hload : ∀ v, ∑ u ∈ D.filter (fun u => R u v), V₀ u ≤ a v)
    (hD : ∀ B ∈ G, B ⊆ D)
    (Ku B Z : ℝ) (hu : 0 ≤ Ku) (hB : 0 ≤ B)
    (hl : B * aggregate hd ε Ku 0 ≤ dartLimit d ((D0.layout hd ε).Dc + 1) Z)
    (hrow : ∀ e : D4.Inc d, e.1.ch = .mat → e.2.out = .mat →
      (∑ u ∈ D.filter (fun u => Terminal u.core.recd e), V₀ u) ≤ B * rowValue hd ε Ku 0 e.1) :
    (∑ z, psiLoad hd Q ε h x G (major hd Q ε h p x w η M) q (Sum.inr z) ^ 2) ≤
      Z * graphZ x w := by
  obtain ⟨hc,hr⟩ := dartLimit_spec _ _
    (mul_nonneg hB (aggregate_nn hd ε h Ku 0 hu le_rfl)) hl
  exact (psiLoad_matrix hd Q ε h p x w η M G q D a R hw hm hq hG hR hload hD
    Ku B (1/2) hu hB (by norm_num) (by norm_num) hc hrow).trans
    (mul_le_mul_of_nonneg_right hr (graphZ_nn hd x w))

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
