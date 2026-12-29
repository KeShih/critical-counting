import CritFPTAS.CA1V2_P16K3_Norm_cx_Prices
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Switch

/-!
# Eliminating the dart square in the normalized assembly

This is a separate route to the same KbdGoal, via P16K3. In B20 the
predictable class has no matrix rows. All other components can be
assigned to occupied times, using a discount on those times alone.
Their exponential tilt still counts the full site support.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Normalized
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K3 P16K3.NormCX
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (f : Predict.Units hd Q ε h p x) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "T₀" => (cutOptF hd Q ε h p x w)
local notation "D₀" => (cutOptQ hd Q ε h p x w)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "S₀" => (V2CX.Markers.sys F₀ (V2CX.occupied hd Q ε h p x w))
local notation "C₀" => (predOptComps hd Q ε h p x w)
local notation "E₀" => (scoreEOf hd Q ε h p x f w η a)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "I₀" => (Fin (x.t + 1))

lemma split_sites (c : Γ) : F₀ c = (T₀ c).image Sum.inl ∪ (D₀ c).image Sum.inr :=
  footprint'_eq_union L₀ x c.1.1.2

lemma time_mem (c : Γ) (i : I₀) : Sum.inl i ∈ F₀ c ↔ i ∈ T₀ c := by
  rw [split_sites]
  simp

lemma pred_sites {c : Γ} (hc : c ∈ C₀) : F₀ c = (T₀ c).image Sum.inl := by
  rw [split_sites,cutOptQ_eq_empty_of_length_one hd Q ε h p x w c (mem_filter.mp hc).2.1,
    image_empty,union_empty]

/-- The normalized dart load vanishes for any weights and any tilt. -/
theorem predictable_dart_zero (δ : ℝ) (R : Γ → ℝ) (q : D8.Dart x) :
    (S₀).load δ R C₀ (Sum.inr q) = 0 := by
  apply sum_eq_zero
  intro c hc
  have hm : Sum.inr q ∈ F₀ c := (mem_filter.mp hc).2
  rw [pred_sites hd Q ε h p x w (mem_filter.mp hc).1] at hm
  simp at hm

theorem predictable_square :
    predictableSq hd Q ε h p x w η a =
      (V2CX.Markers.sys T₀ (cutOptF_nonempty hd Q ε h p x w)).Qsum δ₀ R₀ C₀ := by
  rw [predictableSq,SCCube.PlacementSys.Qsum,Fintype.sum_sum_type]
  simp only [predictable_dart_zero hd Q ε h p x w,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,add_zero]
  refine sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  unfold SCCube.PlacementSys.load
  refine sum_congr ?_ fun c hc => ?_
  · ext c
    change c ∈ (C₀).filter (fun c => Sum.inl i ∈ F₀ c) ↔ c ∈ (C₀).filter (fun c => i ∈ T₀ c)
    simp only [mem_filter,time_mem]
  · change Real.exp (δ₀ * (F₀ c).card) * R₀ c = Real.exp (δ₀ * (T₀ c).card) * R₀ c
    rw [pred_sites hd Q ε h p x w (mem_filter.mp hc).1,card_image_of_injective _ Sum.inl_injective]

def extend (X : I₀ → ℝ) : Site' x → ℝ := Sum.elim X (fun _ => 0)

def timeWeight (X : I₀ → ℝ) (c : Γ) : ℝ :=
  Real.exp (-(∑ i ∈ T₀ c, X i)) * (Real.exp (δ₀ * (F₀ c).card) * R₀ c)

theorem discount (X : I₀ → ℝ) (c : Γ) :
    Split.discounted F₀ R₀ δ₀ (extend x X) c = timeWeight hd Q ε h p x w η a X c := by
  have ht : ∑ i ∈ F₀ c, extend x X i = ∑ i ∈ T₀ c, X i := by
    rw [split_sites,sum_union (by simp [Finset.disjoint_left]),sum_image
      (show Set.InjOn Sum.inl _ from Sum.inl_injective.injOn),sum_image
      (show Set.InjOn Sum.inr _ from Sum.inr_injective.injOn)]
    simp [extend]
  rw [Split.discounted,ht]
  rfl

def timeErrors (X : I₀ → ℝ) (k : Γ → I₀) (i : I₀) : ℝ :=
  ∑ c ∈ (univ \ C₀).filter (fun c => k c = i), timeWeight hd Q ε h p x w η a X c

theorem log_eq (X : I₀ → ℝ) (k : Γ → I₀) :
    (∑ i, Real.log (1 + errorsAt hd Q ε h p x w η a (extend x X)
      (fun c => Sum.inl (k c)) i)) =
      ∑ i, Real.log (1 + timeErrors hd Q ε h p x w η a X k i) := by
  rw [Fintype.sum_sum_type]
  simp [timeErrors,errorsAt,discount]

/-- The remaining real inequality contains only time loads and time discounts.
A component always has at least one admissible representative. -/
def Prices : Prop :=
  ∃ X : I₀ → ℝ, (∀ i, 0 ≤ X i) ∧ ∃ k : Γ → I₀, (∀ c, k c ∈ T₀ c) ∧
    SCCube.b20C δ₀ * (V2CX.Markers.sys T₀ (cutOptF_nonempty hd Q ε h p x w)).Qsum δ₀ R₀ C₀ +
      (∑ i, X i) + ∑ i, Real.log (1 + timeErrors hd Q ε h p x w η a X k i) ≤
        (τ₀).χ * E₀ / 8

theorem representatives : ∃ k : Γ → I₀, ∀ c, k c ∈ T₀ c := by
  choose k hk using (fun c => cutOptF_nonempty hd Q ε h p x w c)
  exact ⟨k,hk⟩

theorem grouped (hp : Prices hd Q ε h p x f w η a) :
    GroupedPrices hd Q ε h p x f w η a := by
  obtain ⟨X,hX,k,hk,hb⟩ := hp
  refine ⟨extend x X,?_,fun c => Sum.inl (k c),fun c => (time_mem hd Q ε h p x w _ _).mpr (hk c),?_⟩
  · rintro (i|q)
    · exact hX _
    · exact le_rfl
  · rw [predictable_square,log_eq,Fintype.sum_sum_type]
    simpa only [extend,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero] using hb

/-- Replace only the gas test in the P16K3 assembly. -/
def TimeTest : Prop :=
  ∀ b : Word d x.t, x.P.live b → maskBare x.P x.n x.T b ≠ 0 → FreeSite (L₀).block.g x b →
    ∀ y : D6.Sample L₀ p x, y.1 ∈ indepSets x.P.G x.P.S → ∀ A : D7.Cover L₀ p x,
      Prices hd Q ε h p x f b y A

theorem gas_test (hp : TimeTest hd Q ε h p x f) : GasTest hd Q ε h p x f := by
  intro b hb hm hf y hy A
  exact Or.inr (Or.inr (grouped hd Q ε h p x f b y A (hp b hb hm hf y hy A)))

def PricesAt : Prop :=
  (L₀).block.g < x.t → x.t < x.P.S.card →
  (∃ b : Word d x.t, x.P.live b ∧ maskBare x.P x.n x.T b ≠ 0) →
  ∀ v ∈ InterpLog.tube (L₀).K.rv, ∃ g : Predict.Units hd Q ε h p x,
    IssueTest hd Q ε h p x (enriched hd Q ε h p x g) ∧
    TimeTest hd Q ε h p x (enriched hd Q ε h p x g) ∧
    JointTest hd Q ε h p x (enriched hd Q ε h p x g) v

theorem endpoint (hp : PricesAt hd Q ε h p x) :
    EndpointPrices hd Q ε h p x := by
  intro ht hn hm v hv
  obtain ⟨g,hi,ho,hj⟩ := hp ht hn hm v hv
  exact ⟨g,hi,gas_test hd Q ε h p x _ ho,hj⟩

theorem kbdGoal_of_time
    (h3 : ∀ {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε), P16K2.T3 hd ε h)
    (hp : ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x → PricesAt hd Q ε h p x) :
    P16.KbdGoal :=
  P16K3.kbdGoal_of_normCore fun hd Q ε h p x hx =>
    P16K3.normCoreInterior_of_prices_cx hd Q ε h p x hx (h3 hd ε h)
      (endpoint hd Q ε h p x (hp hd Q ε h p x hx))

end CritFPTAS.CA1V2J.P16.P16K2Skeptic.DartCX.Normalized
end
