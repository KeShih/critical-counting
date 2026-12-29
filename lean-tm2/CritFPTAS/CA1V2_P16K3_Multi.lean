import CritFPTAS.CA1V2_P16K3_Principal
import CritFPTAS.CA1V2_P16K3_ELog
import CritFPTAS.CA1V2_P16K3_ETiltCap

/-! Keep the sign of every multi-part component without a numerical or
N16 correction. The tilted loads of these components are squared. Their
complement still uses the three single-part logarithmic bounds and a fourth
bound for the multi-part components with corrections. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Multi
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx P16K.V2CX NormCX
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

private theorem sq_union {ι γ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq γ]
    (S : SCCube.PlacementSys ι γ) (δ : ℝ) (r : γ → ℝ)
    (P C : Finset γ) (hpc : Disjoint P C) :
    S.Qsum δ r (P ∪ C) ≤ 4 / 3 * S.Qsum δ r P + 4 * S.Qsum δ r C := by
  unfold SCCube.PlacementSys.Qsum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he : S.load δ r (P ∪ C) i = S.load δ r P i + S.load δ r C i := by
    unfold SCCube.PlacementSys.load
    rw [filter_union, sum_union (hpc.mono (filter_subset _ _) (filter_subset _ _))]
  rw [he]
  nlinarith only [sq_nonneg (S.load δ r P i - 3 * S.load δ r C i)]

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "δ₀" => (δK hd ε h)
local notation "W₀" => (Word d x.t)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)

def cleanSet (w : W₀) : Finset (CutOptComp hd Q ε h p x w) :=
  (multiOptComps hd Q ε h p x w).filter (fun c => ¬ V2CX.correction hd Q ε h p x w c)

def dirtySet (w : W₀) : Finset (CutOptComp hd Q ε h p x w) :=
  (multiOptComps hd Q ε h p x w).filter (V2CX.correction hd Q ε h p x w)

local notation "C₀" => (cleanSet hd Q ε h p x)
local notation "D₀" => (dirtySet hd Q ε h p x)

/-- Inside a multi-part component only the row tests can detect corrections. -/
theorem correction_iff (w : W₀) (c : CutOptComp hd Q ε h p x w)
    (hc : c ∈ multiOptComps hd Q ε h p x w) :
    V2CX.correction hd Q ε h p x w c ↔ V2CX.numerical hd Q ε h p x w c ∨
      ∃ I ∈ c.1.1.2, ∃ q ∈ D4.rows I.recd, ∃ j, q.1.term = .n16E j := by
  have he : c ∉ n16EOptComps hd Q ε h p x w := by
    intro hn
    have h1 := (mem_filter.mp hn).2.1
    have h2 := (mem_filter.mp hc).2
    omega
  simp only [V2CX.correction, he, false_or]

theorem mem_dirty_iff (w : W₀) (c : CutOptComp hd Q ε h p x w) :
    c ∈ D₀ w ↔ c ∈ multiOptComps hd Q ε h p x w ∧
      (V2CX.numerical hd Q ε h p x w c ∨
        ∃ I ∈ c.1.1.2, ∃ q ∈ D4.rows I.recd, ∃ j, q.1.term = .n16E j) := by
  rw [dirtySet, mem_filter]
  exact and_congr_right (correction_iff hd Q ε h p x w c)

theorem clean_subset (w : W₀) : C₀ w ⊆ shortOrMultiOptComps hd Q ε h p x w :=
  fun _ hc => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp (mem_filter.mp hc).1).2⟩

variable (f : Predict.Units hd Q ε h p x)
local notation "E₀" => (scoreEOf hd Q ε h p x f)

/-- Keep signs on a specified family. The same filter is used in
the unrestricted linear sum and the discounted remainder. -/
def retained (errFamily : ∀ w : Word d x.t, CutOptComp hd Q ε h p x w → Prop) (w : W₀) :=
  (multiOptComps hd Q ε h p x w).filter (fun c => ¬ errFamily w c)

def rejected (errFamily : ∀ w : Word d x.t, CutOptComp hd Q ε h p x w → Prop) (w : W₀) :=
  (multiOptComps hd Q ε h p x w).filter (errFamily w)

variable (errFamily : ∀ w : Word d x.t, CutOptComp hd Q ε h p x w → Prop)
local notation "S₁" => (retained hd Q ε h p x errFamily)
local notation "D₁" => (rejected hd Q ε h p x errFamily)

theorem retained_subset (w : W₀) : S₁ w ⊆ shortOrMultiOptComps hd Q ε h p x w :=
  fun _ hc => mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp (mem_filter.mp hc).1).2⟩

local notation "Z₀" => (Principal.Mixed.selected hd Q ε h p x S₁)

section Point
variable (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "Γ" => (CutOptComp hd Q ε h p x w)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "S₀" => (V2CX.Markers.sys F₀ (V2CX.occupied hd Q ε h p x w))
local notation "P₀" => (predOptComps hd Q ε h p x w)
local notation "b₀" => (KBDTol.χ τ₀ * E₀ w η a)

private theorem separate : Disjoint P₀ (S₁ w) := by
  refine disjoint_left.mpr fun c h₁ h₂ => ?_
  have hl := (mem_filter.mp h₁).2.1
  have hm := (mem_filter.mp (mem_filter.mp h₂).1).2
  omega

theorem error_partition (r : Γ → ℝ) :
    (∑ c ∈ univ \ (P₀ ∪ S₁ w), r c) =
      (∑ c ∈ n16EOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ u4EOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ singleShortOptComps hd Q ε h p x w, r c) +
      (∑ c ∈ D₁ w, r c) := by
  have hp := optComp_sum_partition hd Q ε h p x w r
  rw [← sum_sdiff (subset_univ (P₀ ∪ S₁ w)), sum_union (separate hd Q ε h p x errFamily w),
    shortOrMulti_partition] at hp
  have hsplit : (∑ c ∈ D₁ w, r c) + (∑ c ∈ S₁ w, r c) =
      ∑ c ∈ multiOptComps hd Q ε h p x w, r c :=
    sum_filter_add_sum_filter_not _ _ _
  linarith only [hp, hsplit]

def retainedSq : ℝ := (S₀).Qsum δ₀ R₀ (S₁ w)

/-- A separate discount may be used on each family. -/
def small (B : Finset Γ) : Prop :=
  ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
    (∑ i, H i) + (∑ c ∈ B, Real.log (1 + Split.discounted F₀ R₀ δ₀ H c)) ≤ b₀ / 32

/-- A tilted absolute sum suffices for any one of the discounted tests. -/
theorem small_of_sum (B : Finset Γ)
    (hp : (∑ c ∈ B, Real.exp (δ₀ * (F₀ c).card) * R₀ c) ≤ b₀ / 32) :
    small hd Q ε h p x f w η a B := by
  have hR (c : Γ) : 0 ≤ R₀ c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  refine ⟨0, fun _ => le_rfl, ?_⟩
  simp only [Pi.zero_apply, sum_const_zero, zero_add]
  exact (discounted_log_sum_le F₀ R₀ hR δ₀ 0 (fun _ => le_rfl) B).trans hp

private theorem costs {b r u t m n u₀ t₀ m₀ u₁ t₁ m₁ s : ℝ}
    (hr : r ≤ 11 * b / 384)
    (hu : u + u₀ ≤ b / 32) (ht : t + t₀ ≤ b / 32) (hm : m + m₀ ≤ b / 32)
    (hu' : u₁ ≤ u₀) (ht' : t₁ ≤ t₀) (hm' : m₁ ≤ m₀)
    (hn : n ≤ b / 400) (hs : s = u + t + m) (hb : 0 ≤ b) :
    r + s + (n + u₁ + t₁ + m₁) ≤ b / 8 := by
  linarith

/-- The first alternative uses the original predictable price. The second
transfers a stronger price to a larger multi-part square allowance. -/
def SquareFamilyTests : Prop :=
  (SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a ≤
      (τ₀).χ * scoreE hd Q ε h p x w η a / 128 ∧
    SCCube.b20C δ₀ * retainedSq hd Q ε h p x errFamily w η a ≤ b₀ / 512) ∨
  (SCCube.b20C δ₀ * predictableSq hd Q ε h p x w η a ≤
      (τ₀).χ * scoreE hd Q ε h p x w η a / 1024 ∧
    SCCube.b20C δ₀ * retainedSq hd Q ε h p x errFamily w η a ≤ b₀ / 64)

theorem square_budget (hs : scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (ht : SquareFamilyTests hd Q ε h p x f errFamily w η a) :
    SCCube.b20C δ₀ * (S₀).Qsum δ₀ R₀ (P₀ ∪ S₁ w) ≤ 11 * b₀ / 384 := by
  have hχ := mul_le_mul_of_nonneg_left hs (D0.tolerance_pos hd ε h).1.le
  have hB := (P16K2.b20C_pos _ (δK_pos hd ε h)).le
  unfold SquareFamilyTests predictableSq retainedSq at ht
  rcases ht with ⟨hp,hc⟩|⟨hp,hc⟩
  · refine (mul_le_mul_of_nonneg_left
      (sq_union S₀ δ₀ R₀ P₀ (S₁ w) (separate hd Q ε h p x errFamily w)) hB).trans ?_
    linarith only [hp,hc,hχ]
  · rw [union_comm]
    refine (mul_le_mul_of_nonneg_left
      (sq_union S₀ δ₀ R₀ (S₁ w) P₀ (separate hd Q ε h p x errFamily w).symm) hB).trans ?_
    linarith only [hp,hc,hχ]

def FamilyTests : Prop :=
  SquareFamilyTests hd Q ε h p x f errFamily w η a ∧
  small hd Q ε h p x f w η a (u4EOptComps hd Q ε h p x w) ∧
  small hd Q ε h p x f w η a (singleShortOptComps hd Q ε h p x w) ∧
  small hd Q ε h p x f w η a (D₁ w)

theorem prices (hx : OK (L₀).K ε p x) (hf : FreeSite (L₀).block.g x w)
    (hw : x.P.live w) (hs : scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hTest : FamilyTests hd Q ε h p x f errFamily w η a) :
    ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      SCCube.b20C δ₀ * (S₀).Qsum δ₀ R₀ (P₀ ∪ S₁ w) + (∑ i, H i) +
        (∑ c ∈ univ \ (P₀ ∪ S₁ w), Real.log (1 + Split.discounted F₀ R₀ δ₀ H c)) ≤ b₀ / 8 := by
  obtain ⟨hpair,⟨U,hU,hU4⟩,⟨T,hT,hT4⟩,M,hM,hM4⟩ := hTest
  let H := fun i => U i + T i + M i
  have hH (i : Site' x) : 0 ≤ H i := add_nonneg (add_nonneg (hU i) (hT i)) (hM i)
  have hR (c : Γ) : 0 ≤ R₀ c := by
    have := D0.tube_pos hd ε h
    unfold atRadius
    positivity
  have h1 := discounted_log_antitone F₀ R₀ hR δ₀ U H
    (fun i => by unfold H; linarith only [hT i, hM i]) (u4EOptComps hd Q ε h p x w)
  have h2 := discounted_log_antitone F₀ R₀ hR δ₀ T H
    (fun i => by unfold H; linarith only [hU i, hM i]) (singleShortOptComps hd Q ε h p x w)
  have h3 := discounted_log_antitone F₀ R₀ hR δ₀ M H
    (fun i => by unfold H; linarith only [hU i, hT i]) (D₁ w)
  have hE : 0 ≤ E₀ w η a := nonneg_of_mul_nonneg_right
    ((P4R.scoreE_nonneg hd Q ε h p x w η a).trans hs) (by norm_num : (0 : ℝ) < 2)
  have ht : (L₀).block.g + 1 < x.t := by have := room_of_free x w hf; omega
  have h4 := n16E_error_of_caps hd Q ε h (ETilt.tube_base hd ε h) (ETilt.price_cap hd ε h)
    p x hx ht w hw η a f (by linarith only [hs,hE]) H hH
  have h5 : (∑ i, H i) = (∑ i, U i) + (∑ i, T i) + ∑ i, M i := by
    simp only [H, sum_add_distrib]
  have h6 : 0 ≤ b₀ := mul_nonneg (D0.tolerance_pos hd ε h).1.le hE
  have hr := square_budget hd Q ε h p x f errFamily w η a hs hpair
  refine ⟨H,hH,?_⟩
  rw [error_partition]
  exact costs hr hU4 hT4 hM4 h1 h2 h3 h4 h5 h6

theorem deletions (heu : Predict.Nonneg hd Q ε h p x f) (hx : OK (L₀).K ε p x)
    (hw : x.P.live w) (hs : scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (htest : FreeSite (L₀).block.g x w → FamilyTests hd Q ε h p x f errFamily w η a)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (v : ℂ) (θ : Fin x.t → Fin m) (Y : Finset (Site' x)) :
    ‖optionalS hd Q ε h p x w η a u z v θ (univ \ Y)‖ ≤
      Real.exp ((Z₀ w η a u z).re + b₀ / 8) * Real.exp (δ₀ * Y.card) := by
  have hp : ∃ H : Site' x → ℝ, (∀ i, 0 ≤ H i) ∧
      SCCube.b20C δ₀ * (S₀).Qsum δ₀ R₀ (P₀ ∪ S₁ w) + (∑ i, H i) +
        (∑ c ∈ univ \ (P₀ ∪ S₁ w), Real.log (1 + Split.discounted F₀ R₀ δ₀ H c)) ≤ b₀ / 8 := by
    by_cases hf : FreeSite (L₀).block.g x w
    · exact prices hd Q ε h p x f errFamily w η a hx hf hw hs (htest hf)
    have he : S₁ w = ∅ :=
      eq_empty_of_forall_notMem fun c _ => hf (free_of_component hd Q ε h p x w c)
    rw [he, union_empty]
    exact (NormCX.dense hd Q ε h p x f u z v w η a θ heu hf).1
  obtain ⟨H,hH,hcost⟩ := hp
  let b := cutOptW hd Q ε h p x w η a u z v θ
  have hsel : (∑ c ∈ (P₀ ∪ S₁ w), b c) = Z₀ w η a u z := by
    have heq : b = cutOptW hd Q ε h p x w η a u z 0 (firstOrder Q x.t) :=
      funext (order_free hd Q ε h p x w η a u z v θ)
    rw [sum_union (separate hd Q ε h p x errFamily w), heq]
    rfl
  rw [P2cx.Sites.optional_eq hd Q ε h p x w η a u z v θ hx hw]
  change ‖DartHardCore.dartPartSum univ F₀ (fun _ => (∅ : Finset PEmpty)) b ∅ (univ \ Y)‖ ≤ _
  rw [Split.dart_sum F₀ (V2CX.occupied hd Q ε h p x w)]
  refine (Split.split_bound F₀ (V2CX.occupied hd Q ε h p x w) (P₀ ∪ S₁ w) b R₀ δ₀
    (atRadius_le hd Q ε h p x w η a u hu z hz v θ) (δK_pos hd ε h) H hH Y).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
  rw [hsel, add_assoc (Z₀ w η a u z).re, add_assoc (Z₀ w η a u z).re]
  exact add_le_add le_rfl hcost

end Point

local notation "O₀" => (V2CX.correction hd Q ε h p x)
abbrev cleanSq (w : W₀) (η : H₀) (a : A₀) := retainedSq hd Q ε h p x O₀ w η a
abbrev SquareTests (w : W₀) (η : H₀) (a : A₀) := SquareFamilyTests hd Q ε h p x f O₀ w η a
abbrev Tests (w : W₀) (η : H₀) (a : A₀) := FamilyTests hd Q ε h p x f O₀ w η a

/-- A direct incident square sum suffices. The identity matrix is the
special case of the Schur test used in this direction. -/
theorem test_of_squares {n t : ℕ} {α : Type} [Fintype α] (time : α → Fin t)
    (val : α → List (Fin n) → ℂ) (w : Word n t) (hit : α → Finset ℕ) (b : ℝ)
    (hb : (∑ i : Fin (t + 1), Issue.load time val w hit i.val ^ 2) ≤ b) :
    Issue.Test time val w hit b := by
  let W (i : Fin (t + 1)) := Issue.load time val w hit i.val
  refine ⟨Fin (t + 1), inferInstance, fun i j => if i = j then 1 else 0, W, 1, 1,
    zero_le_one, zero_le_one, fun i j => by by_cases he : i = j <;> simp [he],
    fun _ => sum_nonneg fun _ _ => norm_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro j
    simp
  · intro i
    simp [W]
  · simpa only [one_mul] using hb

local notation "u₀" => (fun _ : Fin 3 => ((D0.tube hd ε h : ℝ) : ℂ))

/-- Last-issuance data tested at one pair of radii. The coefficients have
only the earlier slots as word input. A live word may select the surviving
terms after checking permanent positions. Equality is needed only by grade. -/
def RadialAt (η : H₀) (a : A₀) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (time : α → Fin x.t) (slot : α → Fin d)
    (val : α → List (Fin d) → ℂ) (grade : α → A3 × ℕ) (hit : W₀ → α → Finset ℕ),
    (∀ w : W₀, Good x w →
      (∑ i : Fin (x.t + 1),
        Issue.load time (Issue.liftVal val grade u₀ ((Real.exp (L₀).K.ν : ℝ) : ℂ)) w (hit w) i.val ^ 2) ≤
          issueRate hd ε h * E₀ w η a) ∧
    ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∃ keep : Finset α, (∀ b, b ∉ keep → ∃ i ∈ permBare x.P w, i ∈ hit w b) ∧
        ∀ j : A3 × ℕ,
          (∑ c ∈ (C₀ w).filter (fun c => Issue.grades hd Q ε h p x w c = j),
            cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) c) =
          ∑ b ∈ keep.filter (fun b => grade b = j), Issue.term time slot val w b

theorem residual_of_radial (hf : Predict.Nonneg hd Q ε h p x f)
    (u : U3) (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (L₀).K.ν)
    (η : H₀) (a : A₀) (hr : RadialAt hd Q ε h p x f η a) :
    Principal.Mixed.ResidualAt hd Q ε h p x f C₀ u z η a := by
  refine Principal.Mixed.residual_of_expansion hd Q ε h p x f C₀ hf u z η a ?_
  obtain ⟨α,tα,time,slot,val,grade,hit,ht,hm⟩ := hr
  refine ⟨α,tα,time,slot,Issue.liftVal val grade u z,hit,?_,?_⟩
  · intro w hw
    have hi (i : Fin 3) : ‖u i‖ ≤ ‖u₀ i‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (D0.tube_pos hd ε h)]
      exact hu i
    have hj : ‖z‖ ≤ ‖((Real.exp (L₀).K.ν : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hz
    apply test_of_squares
    refine le_trans ?_ (ht w hw)
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) ?_ 2
    refine sum_le_sum fun b _ => ?_
    unfold Issue.coeff Issue.liftVal mon
    simp only [norm_mul,norm_pow]
    gcongr <;> exact hi _
  · intro w hw hmask
    obtain ⟨keep,hk,hc⟩ := hm w hw hmask
    refine ⟨keep,hk,?_⟩
    refine Eq.trans ?_ ((Issue.regroup (C₀ w) keep (Issue.grades hd Q ε h p x w)
      grade (cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t)) (Issue.term time slot val w) hc
      (fun j => mon j.1 u * z ^ j.2)).trans ?_)
    · exact sum_congr rfl fun c _ => component_factor hd Q ε h p x w c η a u z 0 (firstOrder Q x.t)
    · refine sum_congr rfl fun b _ => ?_
      unfold Issue.term Issue.coeff Issue.liftVal
      exact mul_left_comm _ _ _

/-- The extra strategy handles the signed sum of retained multi-part terms.
No absolute first-power bound on that sum is used. -/
theorem kbd_of_family
    (hf : Predict.Nonneg hd Q ε h p x f)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x f)
    (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        Principal.Mixed.ResidualAt hd Q ε h p x f S₁ u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, FamilyTests hd Q ε h p x f errFamily w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, JointPrices hd Q ε h p x f v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  refine Principal.Mixed.kbd_of_deletions hd Q ε h p x f S₁ (retained_subset hd Q ε h p x errFamily)
    hf hstatic hpaid (t3 hd ε h) (NormCX.forecast_caps_twice hd ε h) hx rest ?_ joint
  intro ht hn w hw hm η hy a
  exact deletions hd Q ε h p x f errFamily w η a hf hx hw (hstatic w η a)
    (fun hfree => gas ht hn w hw hm hfree η hy a)

/-- The only extra strategy is for the signed sum of clean multi-part terms.
No absolute first-power bound on that sum is used. -/
theorem kbd_of_buckets
    (hf : Predict.Nonneg hd Q ε h p x f)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x f)
    (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (L₀).K.ρu) →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (L₀).K.ν →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀,
        Principal.Mixed.ResidualAt hd Q ε h p x f C₀ u z η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, Tests hd Q ε h p x f w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, JointPrices hd Q ε h p x f v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T :=
  kbd_of_family hd Q ε h p x f O₀ hf hstatic hpaid hx rest gas joint

/-- The score and the radial data are shared by all analytic inputs. -/
theorem kbd_of_radial
    (hf : Predict.Nonneg hd Q ε h p x f)
    (hstatic : ∀ w η a, scoreE hd Q ε h p x w η a ≤ 2 * E₀ w η a)
    (hpaid : 1 ≤ x.t → Paid hd Q ε h p x f)
    (hx : OK (L₀).K ε p x)
    (rest : (L₀).block.g < x.t → x.t < x.P.S.card → Room (L₀).block.g x →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, RadialAt hd Q ε h p x f η a)
    (gas : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 → FreeSite (L₀).block.g x w →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, Tests hd Q ε h p x f w η a)
    (joint : (L₀).block.g < x.t → x.t < x.P.S.card →
      ∀ v ∈ InterpLog.tube (L₀).K.rv,
      ∀ w : W₀, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
      ∀ η : H₀, SampleGood hd Q ε h p x η → ∀ a : A₀, JointPrices hd Q ε h p x f v w η a) :
    KBDBody hd x.P Q (make hd Q ε h p x).kit.model.base.phiAt
      (L₀).K.ρu (L₀).K.ν (L₀).K.rv (L₀).K.CB x.n x.T := by
  refine kbd_of_buckets hd Q ε h p x f hf hstatic hpaid hx ?_ gas joint
  intro ht hn hroom u _ hu z _ hz η hy a
  exact residual_of_radial hd Q ε h p x f hf u hu z hz η a (rest ht hn hroom η hy a)

end CritFPTAS.CA1V2J.P16.P16K3.Multi
end
