import CritFPTAS.CA1V2_P16K3_TimePairs
import CritFPTAS.CA1V2_P16K3_TimeColumns
import CritFPTAS.CA1V2_P16K3_ArrowG5Pair
import CritFPTAS.CA1V2_P16K3_ArrowSpineFore

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d D r s : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ Γ : Type} [Fintype Λ] [Fintype Γ] {μ : Λ → ℝ} {ν : Γ → ℝ}
  {p : Λ → Fin x.t} {q : Γ → Fin x.t} {a : Λ → List x.V} {b : Γ → List x.V}
  {A : Λ → Γ → ℝ}
local notation "X₀" => (P2cx.backbone x w)
local notation "Z₀" => (graphZ x w)
local notation "C₀" => (1 + |K|)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))

open ArrowForest SCGen
local notation "δ₀" => (c1G7 gammaT)
variable {k : ℕ} [DecidableEq Λ]
variable {J : Diagram (Fin (k+1)) Λ} {b₀ : Fin (k+1)}
  {M R T O : Fin (k+1) → ℕ}
local notation "U₀" => (∑ i, (M i : ℝ))
local notation "C₁" => (g3first d D K * (1+2*U₀)^4)
local notation "N₀" => (Fin.last k)

omit [DecidableEq Λ] in
theorem PairPrice.relax (hd : 2 ≤ d) {F : Λ → ℝ}
    (h : PairPrice hd x w D K r s p μ F)
    {U : ℝ} {m : ℕ} (hr : (r:ℝ) ≤ U) (hs : (s:ℝ) ≤ U)
    (hm : m ≤ 2 * max r s) :
    (∑ i, μ i * F i ≤ g3first d D K * (1+2*U)^4 * Z₀) ∧
    (∑ j, (∑ i ∈ univ.filter (fun i => p i = j), μ i * F i)^2 ≤
      g3second hd D K * H₀ (2 * δ₀ * m) * Z₀) := by
  have hz := graphZ_nn hd x w
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hr,hs]) _) (g3first_nn _ _ _)) hz),
    h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (dneg_anti (log_pos_of_two_le hd).le ?_) (g3second_nn hd D K)) hz)⟩
  have hh : (m:ℝ) ≤ 2 * (max r s : ℕ) := by exact_mod_cast hm
  have hc : 0 ≤ δ₀ := by unfold c1G7; positivity
  unfold g3rate
  linarith only [mul_le_mul_of_nonneg_left hh hc]

theorem g4_weight (hd : 2 ≤ d) (D : ℕ) (K : ℝ) :
    1 + |K| ≤ g4 d D K := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine le_trans ?_ (le_max_right _ _)
  exact (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ 4 by norm_num)).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd1 (n := D + 1))).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _)))

omit [DecidableEq Λ] in
theorem Arc.piv (hd : 2 ≤ d) (h : Arc x w D K r s p q μ ν A) (j : Fin x.t) :
    ∑ i ∈ univ.filter (fun i => p i = j), μ i ≤ K₀ := by
  cases h with
  | un ha _ _ => exact (ha.piv j).trans (g4_weight hd _ _)
  | sh ha _ _ _ _ _ => exact (ha.piv j).trans (g4_weight hd _ _)

omit [DecidableEq Λ] in
private theorem retain_edge (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (hπ : J.π = ArrowForest.step b₀)
    (ha : ∀ i, Arc x w D K (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i, R i ≤ M i) (ht : ∀ i, T i ≤ M (J.π i))
    (ho : ∀ i, b₀ ≤ i → O (J.π i) ≤ T i)
    (hm : ∀ i, b₀ ≤ i → M i ≤ R i + O i)
    (hl : b₀ = Fin.last k → R b₀ = M b₀) :
    ∃ F, Retained J b₀ F ∧
      (∑ i, J.μ b₀ i * F i ≤ C₁ * Z₀) ∧
      (∑ j, (∑ i ∈ univ.filter (fun i => p i = j), J.μ b₀ i * F i)^2 ≤
        g3second hd D K * H₀ (2 * δ₀ * M b₀) * Z₀) := by
  have hs (i) : (M i : ℝ) ≤ U₀ :=
    single_le_sum (f:=fun j => (M j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hR (i) : (R i : ℝ) ≤ U₀ := (Nat.cast_le.mpr (hr i)).trans (hs i)
  have hT (i) : (T i : ℝ) ≤ U₀ := (Nat.cast_le.mpr (ht i)).trans (hs _)
  have hb : J.π N₀ = b₀ := by simp [hπ,ArrowForest.step]
  by_cases h : b₀ = N₀
  · have he := ha b₀
    rw [show J.π b₀ = b₀ by rw [h,hb,h]] at he
    have h0 : ((0:ℕ):ℝ) ≤ U₀ := by simp only [Nat.cast_zero]; positivity
    refine ⟨fun y => J.A b₀ y y,by rw [Retained,if_pos h],?_⟩
    exact (he.loop_price hd hw (hJ.2 b₀)).relax hd (hR _) h0 (by have := hl h; omega)
  have hx := ho N₀ (Fin.le_last _)
  rw [hb] at hx
  have hy := hm b₀ le_rfl
  by_cases hL : M b₀ ≤ 2 * R b₀
  · refine ⟨outTest J b₀,by rw [Retained,if_neg h]; exact Or.inl rfl,?_⟩
    exact ((ha b₀).price hd hw (hJ.2 b₀)).relax hd (hR _) (hT _) (by omega)
  · have he := ha N₀
    rw [hb] at he
    refine ⟨inTest J,by rw [Retained,if_neg h]; exact Or.inr rfl,?_⟩
    exact (he.back_price hd hw (hJ.2 _) (by omega)).relax hd (hT _) (hR _) (by omega)

theorem g5_ring (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step b₀) (M R T O : Fin (k+1) → ℕ)
    (ha : ∀ i, Arc x w D K (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i, R i ≤ M i) (ht : ∀ i, T i ≤ M (J.π i))
    (hp : ∀ i < b₀, R i = M i)
    (ho : ∀ i, b₀ ≤ i → O (J.π i) ≤ T i)
    (hm : ∀ i, b₀ ≤ i → M i ≤ R i + O i)
    (hl : b₀ = Fin.last k → R b₀ = M b₀) :
    ∑ j, (∑ z ∈ univ.filter (fun z => p z = j),
      J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      ((K₀^5)^(k+1))^2 * (g3first d D K * (1+2*(∑ i, (M i:ℝ)))^4 + g3second hd D K) *
      H₀ (gammaT * δ₀ / 2 * ∑ i, (M i:ℝ)) * Z₀ := by
  obtain ⟨F,hF,htot,hpair⟩ := retain_edge hd hw hJ hπ ha hr ht ho hm hl
  let b₁ : Fin (k+1) := ⟨b₀.val - 1,by omega⟩
  obtain ⟨S,hS,hcard⟩ := (ha b₁).support hd hw
  have pred (i) (hi : i < b₀) (he : J.π i = b₀) : i = b₁ := by
    rw [hπ,ArrowForest.step,dif_pos (show i.val < k by omega)] at he
    apply Fin.ext
    have hix := congrArg Fin.val he
    change i.val + 1 = b₀.val at hix
    change i.val = b₀.val - 1
    omega
  have hγ := gammaG1_pos_le (show 1 ≤ CmT by decide)
  have hδ : 0 < δ₀ := by unfold c1G7; exact div_pos (pow_pos gammaT_pos _) (by norm_num)
  have hδγ : 4 * δ₀ ≤ gammaT := by norm_num [c1G7,gammaT,CmT]
  have hC := g4_ge d D K
  have hc : 0 ≤ K₀ := le_trans (by norm_num) hC
  refine g5_of_pair J hJ ℓ₀ b₀ hπ p (log_pos_of_two_le hd).le gammaT_pos hγ.2 hδ hδγ hC
    (mul_nonneg (g3first_nn _ _ _) (by positivity))
    (g3second_nn hd D K) (graphZ_nn hd x w)
    (fun i => (M i:ℝ)) (fun i => (T i:ℝ))
    (fun i => (R i:ℝ)) (fun i => (O i:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ S ?_ ?_
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ F hF htot hpair
  · intro i hi
    rw [← hp i hi]
    exact (ha i).fwd hd hw (hJ.2 _)
  · intro i _
    exact (ha i).bwd hd hw (hJ.2 _)
  · intro i _ _
    exact (ha i).le_one
  · intro i hi he y z h₁ h₂ h₃
    rw [pred i hi he] at h₁ h₃ he
    exact hS y z h₁ (by rw [he]; exact h₂) h₃
  · intro i hi he y
    rw [pred i hi he]
    exact hcard y
  · intro i hi
    exact_mod_cast hm i (mem_filter.mp hi).2
  · intro i _
    exact (ha i).fwd hd hw (hJ.2 _)
  · intro i hi y
    refine ((ha i).bwd hd hw (hJ.2 _) y).trans (mul_le_mul_of_nonneg_left
      (dneg_anti (log_pos_of_two_le hd).le ?_) hc)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ho i (mem_filter.mp hi).2)) gammaT_pos.le
  · intro i _ y z
    exact ((ha i).le_one y z).trans (le_trans (by norm_num) hC)
  · intro i
    exact (ha i).piv hd

theorem g5_forecast (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hπ : J.π = ArrowForest.step (Fin.last k)) (M T : Fin (k+1) → ℕ)
    (ha : ∀ i, i < Fin.last k →
      Arc x w D K (M i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (hm : M (Fin.last k) = 0)
    (hpiv : ∀ j, ∑ z ∈ univ.filter (fun z => p z = j), J.μ (Fin.last k) z ≤ 1)
    {Z : ℝ} (hfore : ∑ z, J.μ (Fin.last k) z * (J.A (Fin.last k) z z)^2 ≤ Z) :
    ∑ j, (∑ z ∈ univ.filter (fun z => p z = j),
      J.μ 0 z * (J.pin 0 z).massOn ℓ₀ univ)^2 ≤
      K₀ * ((K₀ * K₀)^k * H₀ (gammaT * ∑ i, (M i:ℝ)) * Z) := by
  have hC : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hc := zero_le_one.trans hC
  rw [Fin.sum_univ_castSucc,hm,Nat.cast_zero,add_zero]
  refine g5_fore hc hc hc J hJ ℓ₀ hπ p (fun i => (M i.castSucc:ℝ))
    ?_ ?_ hfore ?_
  · intro i
    exact (ha _ (Fin.castSucc_lt_last i)).fwd hd hw (hJ.2 _)
  · intro i y
    have hu := (ha _ (Fin.castSucc_lt_last i)).bwd hd hw (hJ.2 _) y
    rw [show J.π i.castSucc = i.succ by
      rw [hπ,ArrowForest.step,dif_pos (show i.castSucc.val < k from i.isLt)]; rfl] at hu
    exact hu.trans (mul_le_of_le_one_right hc (dneg_le_one (log_pos_of_two_le hd).le
      (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))))
  · intro j
    rcases (Fin.le_last (0:Fin (k+1))).eq_or_lt with hi|hi
    · rw [hi]
      exact (hpiv _).trans hC
    · exact (ha _ hi).piv hd j
end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
