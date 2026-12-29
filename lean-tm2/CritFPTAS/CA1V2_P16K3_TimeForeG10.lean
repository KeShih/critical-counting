import CritFPTAS.CA1V2_P16K3_TimeBridge

/-! First moment of a tree ending in a forecast root. The virtual loop has
only a square moment. Retain one incoming edge when peeling the tree. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open SC.Hrel SCGeom ConcreteCA1.L D0.Time SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d D : ℕ} {K : ℝ} {x : Instc d} {w : Word d x.t}
  {Λ : Type} [Fintype Λ] [DecidableEq Λ]

local notation "Z₀" => (graphZ x w)
local notation "K₀" => (g4 d D K)
local notation "H₀" => (dneg (Real.log d))

omit [DecidableEq Λ] in
/-- The root at an issuing time can be represented by many labels. A
unit pivot mass and the square price on all sites suffice for both G5
and G10, even if the observable is only controlled on positive labels. -/
theorem forecast_moment {t : ℕ} {F : ℝ} (p : Λ → Fin t)
    (μ : Λ → ℝ) (A : Λ → Λ → ℝ) (V : Fin (t+1) → ℝ)
    (hμ : ∀ l, 0 ≤ μ l)
    (ha : ∀ l, 0 < μ l → 0 ≤ A l l ∧ A l l ≤ V (p l).castSucc)
    (hp : ∀ j, ∑ l ∈ univ.filter (fun l => p l = j), μ l ≤ 1)
    (hV : ∑ j, V j ^ 2 ≤ F) :
    ∑ l, μ l * (A l l)^2 ≤ F := by
  rw [Fin.sum_univ_castSucc] at hV
  refine le_trans ?_ ((le_add_of_nonneg_right (sq_nonneg _)).trans hV)
  rw [← sum_fiberwise univ p (fun l => μ l * (A l l)^2)]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_of_le_one_left (sq_nonneg _) (hp j))
  rw [sum_mul]
  refine sum_le_sum fun l hl => ?_
  rcases (hμ l).eq_or_lt with he | h
  · rw [← he,zero_mul,zero_mul]
  · rw [← (mem_filter.mp hl).2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha l h).1 (ha l h).2 _) h.le

section Component
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Diagram ι Λ} {i u : ι}

/-- The incoming column is bounded in L² by its L¹ mass times its
pointwise bound. Pair this with the square moment of the root. -/
private theorem forecast_pair (hJ : J.Pos) (ℓ₀ : Λ)
    (hi : J.π i = i) (hu : J.π u = i) (hne : i ≠ u)
    {a P F : ℝ} (ha : J.FwdBd u a)
    (hp : ∑ y, ∑ z, J.μ u y * J.A u y z * J.μ i z ≤ P)
    (hf : ∑ z, J.μ i z * (J.A i z z)^2 ≤ F) :
    (J.massOn ℓ₀ {i,u})^2 ≤ a * P * F := by
  let B := fun z => ∑ y, J.μ u y * J.A u y z
  have hb (z) : 0 ≤ B z := sum_nonneg fun y _ => mul_nonneg (hJ.1 u y) (hJ.2 u y z)
  have he : J.massOn ℓ₀ {i,u} = ∑ z, J.μ i z * J.A i z z * B z := by
    unfold Diagram.massOn
    simp only [prod_pair hne, hi, hu]
    refine (sum_labelsOn_pair ℓ₀ hne
      (fun z y => J.μ i z * J.A i z z * (J.μ u y * J.A u y z))).trans ?_
    exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
  have hB : ∑ z, J.μ i z * B z ^ 2 ≤ a * P := by
    calc
      _ ≤ ∑ z, a * (B z * J.μ i z) := by
        refine sum_le_sum fun z _ => ?_
        rw [sq, mul_comm (J.μ i z), mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha z) (mul_nonneg (hb z) (hJ.1 i z))
      _ ≤ a * P := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (fwdBd_nonneg J hJ ℓ₀ ha)
        unfold B
        simp only [sum_mul]
        rw [sum_comm]
        exact hp
  have hcs := sum_mul_sq_le_sq_mul_sq univ
    (fun z => Real.sqrt (J.μ i z) * B z) (fun z => Real.sqrt (J.μ i z) * J.A i z z)
  have e₁ (z) : Real.sqrt (J.μ i z) * B z * (Real.sqrt (J.μ i z) * J.A i z z) =
      J.μ i z * J.A i z z * B z := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hJ.1 i z)]
    ring
  have e₂ (z) := Real.sq_sqrt (hJ.1 i z)
  simp only [e₁, mul_pow, e₂] at hcs
  rw [he]
  have hn : 0 ≤ ∑ z, J.μ i z * B z ^ 2 :=
    sum_nonneg fun z _ => mul_nonneg (hJ.1 i z) (sq_nonneg _)
  exact hcs.trans (mul_le_mul hB hf
    (sum_nonneg fun z _ => mul_nonneg (hJ.1 i z) (sq_nonneg _)) (hn.trans hB))

variable {p : ι → Λ → Fin x.t} {Y : Finset ι} {M T : ι → ℕ}
local notation "S₀" => (∑ j ∈ Y, (M j : ℝ))
local notation "C₀" => (g3first d D K * (1 + 2*S₀)^4)

/-- A nontrivial component with a forecast root and a chosen incoming
edge. Only that edge needs a receiving length bound. -/
theorem g10_forecast_component (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (hJ : J.Pos) (ℓ₀ : Λ) (hY : J.Closed Y)
    (hu : u ∈ Y) (hi : J.π i = i) (hπ : J.π u = i) (hne : i ≠ u)
    (hper : ∀ j ∈ Y, J.Periodic j → j = i)
    (ha : ∀ j ∈ Y, j ≠ i → Arc x w D K (M j) (T j) (p j) (p (J.π j))
      (J.μ j) (J.μ (J.π j)) (J.A j))
    (hm : M i = 0) (ht : T u ≤ ∑ j ∈ Y, M j)
    {F : ℝ} (hfore : ∑ z, J.μ i z * (J.A i z z)^2 ≤ F) :
    (J.massOn ℓ₀ Y)^2 ≤ K₀ ^ (2 * Y.card) * C₀ * Z₀ * F * H₀ (gammaT * S₀) := by
  have hK : 1 ≤ K₀ := le_trans (by norm_num) (g4_ge d D K)
  have hK₀ := zero_le_one.trans hK
  have hf : 0 ≤ F := le_trans (sum_nonneg fun z _ =>
    mul_nonneg (hJ.1 i z) (sq_nonneg _)) hfore
  have hc : 0 ≤ C₀ := mul_nonneg (g3first_nn _ _ _) (by positivity)
  have hz := graphZ_nn hd x w
  have hpair : (J.massOn ℓ₀ {i,u})^2 ≤
      K₀ * H₀ (gammaT * M u) * (C₀ * Z₀) * F := by
    have hau := ha u hu hne.symm
    refine forecast_pair hJ ℓ₀ hi hπ hne (hau.fwd hd hw (hJ.2 u)) ?_ hfore
    have hs : (M u:ℝ) ≤ S₀ :=
      single_le_sum (f := fun v => (M v:ℝ)) (fun _ _ => Nat.cast_nonneg _) hu
    have ht' : (T u:ℝ) ≤ S₀ := by exact_mod_cast ht
    have h := ((hau.price hd hw (hJ.2 u)).relax hd hs ht' (m := 0) (Nat.zero_le _)).1
    rw [hπ] at h
    simpa only [mul_sum, mul_assoc] using h
  have hC : J.Closed {i,u} := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp [hi]
    · rw [mem_singleton.mp hj, hπ]
      exact mem_insert_self _ _
  have hs : ({i,u} : Finset ι) ⊆ Y :=
    insert_subset (hπ ▸ hY u hu) (singleton_subset_iff.mpr hu)
  have htree := adl_tree J hJ ℓ₀ hY hC hs
    (fun j hj h => mem_insert.mpr (Or.inl (hper j hj h)))
    (fun j => K₀ * H₀ (gammaT * M j))
    (fun j hj => (ha j (mem_sdiff.mp hj).1 (fun e =>
      (mem_sdiff.mp hj).2 (mem_insert.mpr (Or.inl e)))).fwd hd hw (hJ.2 j))
  rw [prod_mul_distrib, prod_const, prod_dneg, ← mul_sum] at htree
  let W := Y \ {i,u}
  let U := ∑ j ∈ W, (M j : ℝ)
  have hu₀ : 0 ≤ U := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hc' : W.card + 2 = Y.card := by
    simpa only [W, card_pair hne] using card_sdiff_add_card_eq_card hs
  have hs' : U + M u = S₀ := by
    simpa only [U, W, sum_pair hne, hm, Nat.cast_zero, zero_add] using
      (sum_sdiff hs (f := fun j => (M j : ℝ)))
  have hpow : K₀ ^ (2 * W.card + 1) ≤ K₀ ^ (2 * Y.card) :=
    pow_le_pow_right₀ hK (by omega)
  have hdneg : H₀ (gammaT * U)^2 * H₀ (gammaT * M u) ≤ H₀ (gammaT * S₀) := by
    rw [sq, ← dneg_add, ← dneg_add, ← hs', mul_add]
    exact dneg_anti (log_pos_of_two_le hd).le (by
      linarith only [mul_nonneg gammaT_pos.le hu₀])
  refine (pow_le_pow_left₀ (massOn_nonneg J hJ ℓ₀ Y) htree 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hpair (sq_nonneg _)).trans ?_
  calc
    _ = K₀ ^ (2 * W.card + 1) * C₀ * Z₀ * F *
          (H₀ (gammaT * U)^2 * H₀ (gammaT * M u)) := by
        rw [pow_succ K₀ (2 * W.card), mul_comm 2 W.card, pow_mul]
        dsimp [U,W]
        ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hc) hz) hf) hdneg
      (mul_nonneg (sq_nonneg _) (dneg_pos _ _).le) (by positivity)

end Component

/-- Forecast branch of G10 on a nonempty chain. -/
theorem g10_forecast {k : ℕ} {J : Diagram (Fin (k+1)) Λ} {p : Λ → Fin x.t}
    (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome) (hJ : J.Pos) (ℓ₀ : Λ)
    (hπ : J.π = ArrowForest.step (Fin.last k)) (hk : 1 ≤ k)
    (M T : Fin (k+1) → ℕ)
    (ha : ∀ j, j < Fin.last k → Arc x w D K (M j) (T j) p p
      (J.μ j) (J.μ (J.π j)) (J.A j))
    (hm : M (Fin.last k) = 0) (ht : T ⟨k-1, by omega⟩ ≤ ∑ j, M j)
    {F : ℝ} (hfore : ∑ z, J.μ (Fin.last k) z * (J.A (Fin.last k) z z)^2 ≤ F) :
    (J.massOn ℓ₀ univ)^2 ≤ K₀ ^ (2 * (k+1)) *
      (g3first d D K * (1 + 2*(∑ j, (M j:ℝ)))^4) * Z₀ * F *
      H₀ (gammaT * ∑ j, (M j:ℝ)) := by
  let u : Fin (k+1) := ⟨k-1, by omega⟩
  have hul : u.val < k := by dsimp [u]; omega
  have hu : J.π u = Fin.last k := by
    rw [hπ, ArrowForest.step, dif_pos hul]
    apply Fin.ext
    simp only [Fin.val_last,u]
    omega
  have hlast : J.π (Fin.last k) = Fin.last k := by simp [hπ, ArrowForest.step]
  have hper (j) (_ : j ∈ univ) (h : J.Periodic j) : j = Fin.last k :=
    le_antisymm (Fin.le_last _) (mem_filter.mp (ArrowForest.step_periodic J _ hπ j h)).2
  have h := g10_forecast_component (p := fun _ => p) (M := M) (T := T)
    hd hw hJ ℓ₀ (fun _ _ => mem_univ _) (mem_univ u) hlast hu
    (ne_of_gt (show u < Fin.last k from hul)) hper
    (fun j _ hj => ha j (lt_of_le_of_ne (Fin.le_last _) hj)) hm ht hfore
  simpa only [card_univ, Fintype.card_fin] using h

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
