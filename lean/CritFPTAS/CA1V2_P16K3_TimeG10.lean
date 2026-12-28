import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.SCGeomH95

/-! First moments on a closed component of a labelled diagram.
The shift embedding of each arc is independent of the other arcs. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

variable {d D : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {ι Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  {p : ι → Λ → Fin x.t} {J : Diagram ι Λ} {Y : Finset ι} {M R T O : ι → ℕ}

local notation "Z₀" => (graphZ x w)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))
local notation "S₀" => (∑ i ∈ Y, (M i : ℝ))
local notation "C₀" => (g3first d D K * (1 + 2*S₀)^4)

omit [Fintype ι] [DecidableEq ι] [DecidableEq Λ] in
private theorem arc_first (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) {i : ι}
    (ha : Arc x w D K (R i) (T i) (p i) (p (J.π i)) (J.μ i) (J.μ (J.π i)) (J.A i))
    (hi : i ∈ Y) (hi' : J.π i ∈ Y) (hr : R i ≤ M i) (ht : T i ≤ M (J.π i)) :
    ∑ y, ∑ z, J.μ i y * J.A i y z * J.μ (J.π i) z ≤ C₀ * Z₀ := by
  have hs (u) (hu : u ∈ Y) : (M u : ℝ) ≤ S₀ :=
    single_le_sum (f := fun v => (M v : ℝ)) (fun _ _ => Nat.cast_nonneg _) hu
  have h := ((ha.price hd hw (hJ.2 i)).relax hd
    ((Nat.cast_le.mpr hr).trans (hs _ hi)) ((Nat.cast_le.mpr ht).trans (hs _ hi'))
    (m := 0) (Nat.zero_le _)).1
  simpa only [mul_sum, mul_assoc] using h

omit [Fintype ι] [DecidableEq ι] [DecidableEq Λ] in
private theorem arc_off (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (hJ : J.Pos) {i : ι}
    (ha : Arc x w D K (R i) (T i) (p i) (p (J.π i)) (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : M i ≤ R i) :
    J.FwdBd i (K₀ * H₀ (gammaT * M i)) := by
  intro y
  refine (ha.fwd hd hw (hJ.2 i) y).trans (mul_le_mul_of_nonneg_left
    (dneg_anti (log_pos_of_two_le hd).le ?_) (le_trans (by norm_num) (g4_ge d D K)))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) gammaT_pos.le

/-- A cycle with at least three vertices pays for all lengths. The incoming
length O at the target need only be a lower bound for the tested length. -/
theorem g10_long (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hY : J.Closed Y)
    {n : ℕ} (c : Fin (n+3) ↪ ι) (hc : ∀ k, J.π (c k) = c (finRotate (n+3) k))
    (hsub : univ.map c ⊆ Y) (hper : ∀ i ∈ Y, J.Periodic i → i ∈ univ.map c)
    (ha : ∀ i ∈ Y, Arc x w D K (R i) (T i) (p i) (p (J.π i))
      (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i ∈ Y, R i ≤ M i) (ht : ∀ i ∈ Y, T i ≤ M (J.π i))
    (hoff : ∀ i ∈ Y \ univ.map c, M i ≤ R i)
    (ho : ∀ i ∈ univ.map c, O (J.π i) ≤ T i)
    (hm : ∀ i ∈ univ.map c, M i ≤ R i + O i) :
    J.massOn ℓ₀ Y ≤ K₀ ^ Y.card * C₀ * Z₀ * H₀ (gammaT / 6 * S₀) := by
  have hL := (log_pos_of_two_le hd).le
  have hK : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hp : 0 ≤ C₀ := mul_nonneg (g3first_nn _ _ _) (by positivity)
  rw [← mul_one (K₀ ^ Y.card * C₀)]
  refine h95_shape gammaT_pos.le hL hK zero_le_one hp J hJ ℓ₀ c hc hY hsub hper
    (fun i => (M i : ℝ)) (fun i => (O i : ℝ)) (fun i => (R i : ℝ))
    (fun _ => Nat.cast_nonneg _) ?_ Z₀ (graphZ_nn hd x w)
    (fun i => K₀ * H₀ (gammaT * M i)) ?_ (fun _ _ => le_rfl) ?_ ?_ ?_ ?_
  · intro i hi
    exact_mod_cast (hm i hi).trans (le_of_eq (Nat.add_comm _ _))
  · intro i hi
    exact arc_off hd hw hJ (ha i (mem_sdiff.mp hi).1) (hoff i hi)
  · intro i hi
    have hy := hsub hi
    exact arc_first hd hw hJ (ha i hy) hy (hY _ hy) (hr i hy) (ht i hy)
  · intro i hi y
    exact ((ha i (hsub hi)).bwd hd hw (hJ.2 i) y).trans (mul_le_mul_of_nonneg_left
      (dneg_anti hL (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ho i hi)) gammaT_pos.le))
      (zero_le_one.trans hK))
  · intro i hi
    exact (ha i (hsub hi)).fwd hd hw (hJ.2 i)
  · intro i hi
    exact (ha i (hsub hi)).le_one

omit [Fintype ι] in
private theorem pay_off {E : Finset ι} {P X : ℝ} (hE : E ⊆ Y)
    (hx : X ≤ (∏ i ∈ Y \ E, K₀ * H₀ (gammaT * (M i : ℝ))) * (P * K₀ ^ E.card)) :
    X ≤ K₀ ^ Y.card * P * H₀ (gammaT * ∑ i ∈ Y \ E, (M i : ℝ)) := by
  rw [prod_mul_distrib, prod_const, prod_dneg, ← mul_sum] at hx
  refine hx.trans_eq ?_
  rw [← card_sdiff_add_card_eq_card hE, pow_add]
  ring

/-- The off-cycle estimate, valid for every non-loop cycle, including a
two-cycle. No decay in the lengths on a two-cycle is asserted. -/
theorem g10_cycle (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hY : J.Closed Y)
    {n : ℕ} (c : Fin (n+2) ↪ ι) (hc : ∀ k, J.π (c k) = c (finRotate (n+2) k))
    (hsub : univ.map c ⊆ Y) (hper : ∀ i ∈ Y, J.Periodic i → i ∈ univ.map c)
    (ha : ∀ i ∈ Y, Arc x w D K (R i) (T i) (p i) (p (J.π i))
      (J.μ i) (J.μ (J.π i)) (J.A i))
    (hr : ∀ i ∈ Y, R i ≤ M i) (ht : ∀ i ∈ Y, T i ≤ M (J.π i))
    (hoff : ∀ i ∈ Y \ univ.map c, M i ≤ R i) :
    J.massOn ℓ₀ Y ≤ K₀ ^ Y.card * (C₀ * Z₀) *
      H₀ (gammaT * ∑ i ∈ Y \ univ.map c, (M i : ℝ)) := by
  have hK : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hk := zero_le_one.trans hK
  have hp : 0 ≤ C₀ * Z₀ :=
    mul_nonneg (mul_nonneg (g3first_nn _ _ _) (by positivity)) (graphZ_nn hd x w)
  have hv (k) : c k ∈ Y := hsub (mem_map_of_mem c (mem_univ k))
  have hn (s : Finset (Fin (n+2))) : (∏ _i ∈ s, K₀) ≤ K₀ ^ (univ.map c).card := by
    rw [prod_const,card_map]
    exact pow_le_pow_right₀ hK (card_le_card (subset_univ s))
  apply pay_off (M := M) hsub
  refine (adl_component J hJ ℓ₀ hY c hc hsub hper (fun i => K₀ * H₀ (gammaT * M i))
    (fun i hi => arc_off hd hw hJ (ha i (mem_sdiff.mp hi).1) (hoff i hi))
    (P := C₀ * Z₀) (s := 1) (s' := 1) (fun _ => K₀) (fun _ => K₀)
    (fun k _ => ?_) (fun k _ => ?_) (fun k _ => (ha _ (hv k)).le_one)
    (fun k _ _ => ?_) (fun k _ => (ha _ (hv k)).le_one)).trans ?_
  · rw [← hc k]
    exact arc_first hd hw hJ (ha _ (hv k)) (hv k) (hY _ (hv k)) (hr _ (hv k)) (ht _ (hv k))
  · rw [← hc k]
    intro y
    exact ((ha _ (hv k)).bwd hd hw (hJ.2 _) y).trans (mul_le_of_le_one_right hk
      (dneg_le_one (log_pos_of_two_le hd).le (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))))
  · intro y
    exact ((ha _ (hv k)).fwd hd hw (hJ.2 _) y).trans (mul_le_of_le_one_right hk
      (dneg_le_one (log_pos_of_two_le hd).le (mul_nonneg gammaT_pos.le (Nat.cast_nonneg _))))
  · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => mul_nonneg hk (dneg_pos _ _).le)
    simp only [mul_one]
    refine le_trans (Real.sqrt_le_sqrt ?_) (Real.sqrt_sq (mul_nonneg hp
      (pow_nonneg hk (univ.map c).card))).le
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hn _) hp)
      (mul_le_mul_of_nonneg_left (hn _) hp)
      (mul_nonneg hp (prod_nonneg fun _ _ => hk)) (mul_nonneg hp (pow_nonneg hk _))

/-- The off-cycle estimate when the periodic vertex is a loop. -/
theorem g10_loop (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hY : J.Closed Y) {i : ι}
    (hi : i ∈ Y) (hπ : J.π i = i) (hper : ∀ j ∈ Y, J.Periodic j → j = i)
    (ha : ∀ j ∈ Y, Arc x w D K (R j) (T j) (p j) (p (J.π j))
      (J.μ j) (J.μ (J.π j)) (J.A j))
    (hr : R i ≤ M i) (hoff : ∀ j ∈ Y \ {i}, M j ≤ R j) :
    J.massOn ℓ₀ Y ≤ K₀ ^ Y.card * (C₀ * Z₀) *
      H₀ (gammaT * ∑ j ∈ Y \ {i}, (M j : ℝ)) := by
  have hK : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hk := zero_le_one.trans hK
  have hp : 0 ≤ C₀ * Z₀ :=
    mul_nonneg (mul_nonneg (g3first_nn _ _ _) (by positivity)) (graphZ_nn hd x w)
  have hs : (M i : ℝ) ≤ S₀ :=
    single_le_sum (f := fun v => (M v : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi
  have h0 : ((0:ℕ):ℝ) ≤ S₀ := by rw [Nat.cast_zero]; exact (Nat.cast_nonneg _).trans hs
  have hi' := ha i hi
  rw [hπ] at hi'
  have hloop := ((hi'.loop_price hd hw (hJ.2 i)).relax hd
    ((Nat.cast_le.mpr hr).trans hs) h0 (m := 0) (Nat.zero_le _)).1
  apply pay_off (M := M) (singleton_subset_iff.mpr hi)
  refine (adl_component_loop J hJ ℓ₀ hY hπ hi hper (fun j => K₀ * H₀ (gammaT * M j))
    (fun j hj => arc_off hd hw hJ (ha j (mem_sdiff.mp hj).1) (hoff j hj))).trans ?_
  exact mul_le_mul_of_nonneg_left (hloop.trans (le_mul_of_one_le_right hp (one_le_pow₀ hK)))
    (prod_nonneg fun _ _ => mul_nonneg hk (dneg_pos _ _).le)

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
