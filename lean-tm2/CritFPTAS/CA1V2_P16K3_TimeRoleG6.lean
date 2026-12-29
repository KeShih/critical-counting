import CritFPTAS.CA1V2_P16K3_TimeBridge
import CritFPTAS.CA1V2_P16K3_TimeGeom

/-! A fixed matrix root is already paid by its atom. Its nominal measure
is useful for the G4 hypotheses, then pinning replaces it by a point mass. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen SCGeom D0.Time ConcreteCA1.L ArrowForest
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

variable {d k : ℕ} {x : Instc d} {w : Word d x.t} {Λ : Type}
  [Fintype Λ] [DecidableEq Λ] {p : Λ → Fin x.t}
  {J : Diagram (Fin (k+1)) Λ}
  (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
set_option quotPrecheck false in
local notation "D₀" => ((D0.layout hd ε).Dc + 1)
local notation "K₀" => (extPrice d)
local notation "C₀" => (g4 d D₀ K₀)

/-- The two cuts of the same pinned ring cover all nonroot lengths.
Only the nonroot coordinates pay the geometry constant. A 2-cycle is allowed. -/
theorem g6_roles (hw : (x.P.bareRun w).isSome) (hJ : J.Pos) (ℓ₀ : Λ)
    (hπ : J.π = ArrowForest.step 0) (hk : 1 ≤ k)
    (M R T O : Fin (k+1) → ℕ)
    (ha : ∀ i, Arc x w D₀ K₀ (R i) (T i) p p (J.μ i) (J.μ (J.π i)) (J.A i))
    (ho : ∀ i, 0 ≤ i → O (J.π i) ≤ T i)
    (hm : ∀ i, 0 ≤ i → M i ≤ R i + O i) (z : Λ) :
    (J.pin 0 z).massOn ℓ₀ univ ≤ geomPrice hd ε h ^ k *
      Real.exp (-(64 * D0.beta hd ε) * (∑ i ∈ univ.erase 0, (M i : ℝ))) := by
  have hl := (log_pos_of_two_le hd).le
  have hC : 1 ≤ C₀ := le_trans (by norm_num) (g4_ge d D₀ K₀)
  have hc := zero_le_one.trans hC
  have hf : Retained J 0 (outTest J 0) := by
    have h0 : (0 : Fin (k+1)) ≠ Fin.last k := by
      intro eq
      have he : (0 : ℕ) = k := congrArg Fin.val eq
      omega
    rw [Retained,if_neg h0]
    exact Or.inl rfl
  have hcut : (J.pin 0 z).massOn ℓ₀ (cycle 0) ≤ C₀^(k+2) *
      dneg (Real.log d) (gammaT / 2 * ∑ i ∈ (cycle 0).erase 0, (M i:ℝ)) := by
    refine (g6_pin J hJ ℓ₀ 0 hπ hl gammaT_pos.le hC
      (fun i => (M i:ℝ)) (fun i => (R i:ℝ)) (fun i => (O i:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_
      _ hf z).2
    · intro i hi
      exact_mod_cast hm i (mem_filter.mp hi).2
    · intro i _
      exact (ha i).fwd hd hw (hJ.2 _)
    · intro i hi y
      refine ((ha i).bwd hd hw (hJ.2 _) y).trans (mul_le_mul_of_nonneg_left
        (dneg_anti hl ?_) hc)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ho i (mem_filter.mp hi).2)) gammaT_pos.le
    · exact fun i _ y y' => ((ha i).le_one y y').trans hC
  have hcycle : cycle (0 : Fin (k+1)) = univ := by
    ext i
    exact mem_filter.trans (and_iff_left (Fin.zero_le i))
  rw [hcycle] at hcut
  have hprice : C₀^(k+2) ≤ geomPrice hd ε h ^ k := by
    refine le_trans (b := (C₀^5)^k) ?_ (pow_le_pow_left₀ (pow_nonneg hc _) ?_ _)
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hC (by omega)
    · unfold geomPrice
      exact le_mul_of_one_le_right (pow_nonneg hc _) (le_max_left _ _)
  refine hcut.trans (mul_le_mul hprice ?_ (Real.exp_pos _).le
    (pow_nonneg (geomPrice_pos hd ε h).le _))
  have hδ : gammaT * c1G7 gammaT * Real.log d ≤ gammaT * Real.log d :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right gammaT_pos.le
      (by norm_num [c1G7,gammaT,CmT])) hl
  have he : 128 * D0.beta hd ε ≤ gammaT * Real.log d := by
    linarith only [hδ,beta_gain hd ε h,D0.beta_pos hd h]
  have hU : 0 ≤ ∑ i ∈ univ.erase 0, (M i:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold dneg
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he hU]

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
