import CritFPTAS.CA1V2_P16K3_ReqDarkSplit

/-! Several first labels can have the same selected arm. Collapse their
weighted contribution before summing over ordered spine modes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
variable {ι Λ : Type*}
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "Key" => (ℕ × List ℕ)
local notation "ν₀" => (D0.tube hd ε h)

include hd in
/-- For a full scalar arm the prefix bound gives both first-label
hypotheses. A multiplicative coefficient can be included in B. -/
theorem arm_fibre_ext {Λ V : Type} [Fintype Λ] [DecidableEq V]
    (key : Λ → Key) (path : Key → List V) (μ : Λ → ℝ) (r : ℕ)
    {B H : ℝ} (hB : 0 ≤ B) (hH : 1 ≤ H) (hμ : ∀ u, 0 ≤ μ u)
    (he : SC.Hrel.HExt d H (fun u => path (key u)) μ)
    (hlen : ∀ u, 0 < μ u → (path (key u)).length = r+1) :
    (∀ k : Key, ∑ u ∈ univ.filter (fun u => key u = k), B * (d:ℝ)^r * μ u ≤ B * H) ∧
    ∀ u, ((d:ℝ)^r)⁻¹ * (B * (d:ℝ)^r * μ u) ≤ B * H * μ u := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd₁ := (pow_pos hd' r).ne'
  constructor
  · intro k
    by_cases hp : ∃ u, key u = k ∧ 0 < μ u
    · obtain ⟨v,rfl,hv⟩ := hp
      have hs : univ.filter (fun u => key u = key v) ⊆
          univ.filter (fun u => path (key v) <+: path (key u)) := by
        intro u hu
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [(mem_filter.mp hu).2]
      have hq := (sum_le_sum_of_subset_of_nonneg hs (fun u _ _ => hμ u)).trans
        (he _ r (hlen v hv))
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ B * (d:ℝ)^r)).trans ?_
      rw [inv_pow]
      exact le_of_eq (by field_simp)
    · rw [sum_eq_zero (fun u hu => mul_eq_zero_of_right _
        (le_antisymm (le_of_not_gt (fun hp' => hp ⟨u,(mem_filter.mp hu).2,hp'⟩)) (hμ u)))]
      exact mul_nonneg hB (zero_le_one.trans hH)
  · intro u
    rw [show ((d:ℝ)^r)⁻¹ * (B * (d:ℝ)^r * μ u) = B * μ u by field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hH) (hμ u)

/-- The coefficients can depend on the complete first label. Their
total per arm and their density relative to the first measure are both
bounded by B. This costs B in the norm. -/
theorem armNorm_pin (K : Finset Key) (T : Finset Λ)
    (key : Λ → Key) (ρ μ F : Λ → ℝ) (m : ℕ) {B A E : ℝ}
    (hB : 0 ≤ B) (hρ : ∀ z ∈ T, 0 ≤ ρ z)
    (hkey : ∀ z ∈ T, key z ∈ K)
    (hlen : ∀ z ∈ T, (key z).2.length - 1 = m)
    (hcap : ∀ k ∈ K, ∑ z ∈ T.filter (fun z => key z = k), ρ z ≤ B)
    (hden : ∀ z ∈ T, ((d : ℝ)^m)⁻¹ * ρ z ≤ B * μ z)
    (hpin : ∑ z ∈ T, μ z * F z ^ 2 ≤ A ^ 2 * E) :
    armNorm hd ε K (fun k => ∑ z ∈ T.filter (fun z => key z = k), ρ z * F z) ≤
      (Real.exp (-(c₈/4 * m)) * B * A)^2 * E := by
  let W := Real.exp (-(c₈ / 2 * m))
  have hw : 0 ≤ W := (Real.exp_pos _).le
  have he : Real.exp (-(c₈/4 * m))^2 = W := by
    unfold W
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hid : (Real.exp (-(c₈/4 * m)) * B * A)^2 * E = W * B^2 * (A^2 * E) := by
    rw [mul_pow,mul_pow,he]
    ring
  rw [hid]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpin (mul_nonneg hw (sq_nonneg _)))
  rw [← sum_fiberwise_of_maps_to (g := key) hkey (fun z => μ z * F z ^ 2),mul_sum]
  unfold armNorm
  refine sum_le_sum fun k hk => ?_
  set U := T.filter (fun z => key z = k)
  have hu (z) (hz : z ∈ U) := (mem_filter.mp hz).1
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz⟩ := hn
    have hm : k.2.length - 1 = m := by
      rw [← (mem_filter.mp hz).2]
      exact hlen z (hu z hz)
    rw [hm]
    have hc := sum_mul_sq_le_sq_mul_sq U (fun i => Real.sqrt (ρ i))
      (fun i => Real.sqrt (ρ i) * F i)
    have h1 : ∑ i ∈ U, Real.sqrt (ρ i) * (Real.sqrt (ρ i) * F i) = ∑ i ∈ U, ρ i * F i :=
      sum_congr rfl fun i hi => by rw [← mul_assoc,Real.mul_self_sqrt (hρ i (hu i hi))]
    have h2 : ∑ i ∈ U, Real.sqrt (ρ i)^2 = ∑ i ∈ U, ρ i :=
      sum_congr rfl fun i hi => Real.sq_sqrt (hρ i (hu i hi))
    have h3 : ∑ i ∈ U, (Real.sqrt (ρ i) * F i)^2 = ∑ i ∈ U, ρ i * F i^2 :=
      sum_congr rfl fun i hi => by rw [mul_pow,Real.sq_sqrt (hρ i (hu i hi))]
    rw [h1,h2,h3] at hc
    have hs := hc.trans (mul_le_mul_of_nonneg_right (hcap k hk)
      (sum_nonneg (s := U) (fun i hi => mul_nonneg (hρ i (hu i hi)) (sq_nonneg _))))
    refine (mul_le_mul_of_nonneg_left hs (mul_nonneg hw (by positivity))).trans ?_
    change W * ((d : ℝ)^m)⁻¹ * (B * ∑ i ∈ U, ρ i * F i^2) ≤
      W * B^2 * ∑ i ∈ U, μ i * F i^2
    rw [mul_sum,mul_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hg := mul_le_mul_of_nonneg_right (hden i (hu i hi))
      (show 0 ≤ W * B * F i^2 by positivity)
    convert hg using 1 <;> ring
  · change Real.exp (-(c₈ / 2 * ((k.2.length - 1 : ℕ) : ℝ))) *
        ((d:ℝ)^(k.2.length - 1))⁻¹ * (∑ i ∈ U, ρ i * F i)^2 ≤
      W * B^2 * ∑ i ∈ U, μ i * F i^2
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp

/-- Sum square bounds over a finite collection of modes, with their
coefficients added before squaring. No disjointness is needed. -/
theorem armNorm_sum (K : Finset Key) (I : Finset ι) (f : ι → Key → ℝ) (a : ι → ℝ)
    {C E : ℝ} (hE : 0 ≤ E) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hf : ∀ i ∈ I, armNorm hd ε K (f i) ≤ (a i)^2 * E)
    (hC : ∑ i ∈ I, a i ≤ C) :
    armNorm hd ε K (fun k => ∑ i ∈ I, f i k) ≤ C^2 * E := by
  let W (k : Key) := Real.exp (-(c₈ / 2 * ((k.2.length - 1 : ℕ) : ℝ))) *
    ((d:ℝ)^(k.2.length - 1))⁻¹
  have hw (k) : 0 ≤ W k := by unfold W; positivity
  have hij (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      ∑ k ∈ K, W k * (f i k * f j k) ≤ a i * a j * E := by
    have h1 (u v) k : Real.sqrt (W k) * f u k * (Real.sqrt (W k) * f v k) =
        W k * (f u k * f v k) := by
      rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw _)]
    have h2 (u) : ∑ k ∈ K, (Real.sqrt (W k) * f u k)^2 = armNorm hd ε K (f u) :=
      sum_congr rfl fun k _ => by rw [mul_pow,Real.sq_sqrt (hw _)]
    have hc := sum_mul_sq_le_sq_mul_sq K (fun k => Real.sqrt (W k) * f i k)
      (fun k => Real.sqrt (W k) * f j k)
    simp_rw [h1,h2] at hc
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) hE)
    refine hc.trans ((mul_le_mul (hf i hi) (hf j hj)
      (armNorm_nn _ _ _ _) (mul_nonneg (sq_nonneg _) hE)).trans ?_)
    exact le_of_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg ha) hC 2) hE)
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ K, W k * (f i k * f j k) := by
      change (∑ k ∈ K, W k * (∑ i ∈ I, f i k)^2) = _
      simp_rw [sq,sum_mul_sum,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, a i * a j * E :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => hij i hi j hj
    _ = _ := by rw [sq,sum_mul_sum]; simp_rw [sum_mul]

/-- Normalize by the charge. This includes the case of charge zero. -/
theorem armNorm_normalize (K : Finset Key) (F : Key → ℝ) {C E : ℝ}
    (hE : 0 ≤ E) (hb : armNorm hd ε K F ≤ C^2 * E) :
    ∃ f : Key → ℝ, (∀ k ∈ K, F k = C * f k) ∧ armNorm hd ε K f ≤ E := by
  by_cases hc : C = 0
  · subst C
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul] at hb
    refine ⟨fun _ => 0,?_,by simpa [armNorm] using hE⟩
    intro k hk
    simp only [zero_mul]
    let W (k : Key) := Real.exp (-(c₈ / 2 * ((k.2.length - 1 : ℕ) : ℝ))) *
      ((d:ℝ)^(k.2.length - 1))⁻¹
    have hw (u) : 0 < W u := by
      have hd' : 0 < d := by omega
      unfold W
      positivity
    have hs : W k * F k ^ 2 ≤ 0 := (single_le_sum
      (fun u _ => mul_nonneg (hw u).le (sq_nonneg (F u))) hk).trans hb
    by_contra hn
    exact (mul_pos (hw _) (sq_pos_of_ne_zero hn)).not_ge hs
  · refine ⟨fun k => F k / C,fun k _ => by field_simp,?_⟩
    have he : armNorm hd ε K (fun k => F k / C) = armNorm hd ε K F / C^2 := by
      unfold armNorm
      rw [sum_div]
      exact sum_congr rfl fun k _ => by rw [div_pow,mul_div_assoc]
    rw [he,div_le_iff₀ (sq_pos_of_ne_zero hc),mul_comm E]
    exact hb

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
end

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open SCProb Predict SC.Words Probe2Layout Probe2Layout.PTree
open altAgy.W2 Principal.Mixed ReqSelf ReqRead ReqRead.Kernel ConcreteD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (α : ℝ) (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "E₁" => (fun γ => Pick.entry (z γ))
local notation "F₁" => (fun γ => terminalCoeff hd Q ε h p x w η a α γ (z γ))
local notation "ν₀" => (D0.tube hd ε h)
local notation "Key" => (ℕ × List ℕ)

/-- A proposed mode decomposition can use any finite menu covering the
image of the actual components. The bound per mode refers to the whole
fiber of that mode and the designated arm. -/
theorem armBudget_of_modes {ι : Type*} (I : Finset ι) (mode : CanonComp d x.t → ι)
    (K : Finset Key) (f : ι → Key → ℝ) (b : ι → ℝ) {C E : ℝ}
    (hI : ∀ γ ∈ S, mode γ ∈ I)
    (hK : ∀ γ ∈ S, armKey (E₁ γ) ∈ K)
    (hE : 0 ≤ E) (hb : ∀ i ∈ I, 0 ≤ b i) (hC : ∑ i ∈ I, b i ≤ C)
    (hf : ∀ i ∈ I, armNorm hd ε K (f i) ≤ (b i)^2 * E)
    (hrow : ∀ k ∈ S.image (fun γ => armKey (E₁ γ)), ∀ i ∈ I,
      ∑ γ ∈ (S.filter (fun γ => armKey (E₁ γ) = k)).filter (fun γ => mode γ = i),
        armTail hd ε (E₁ γ) * F₁ γ ≤
          Real.exp (ν₀ * ((k.2.length - 1 : ℕ) : ℝ)) * f i k) :
    ArmBudget hd Q ε h p x w η a α S z C E := by
  obtain ⟨g,hg,hn⟩ := armNorm_normalize hd ε K _
    hE (armNorm_sum hd ε K I f b hE hb hf hC)
  refine ⟨K,g,hK,?_,hn⟩
  intro k hk
  have hmap (γ) (hγ : γ ∈ S.filter (fun γ => armKey (E₁ γ) = k)) :=
    hI γ (mem_filter.mp hγ).1
  rw [← sum_fiberwise_of_maps_to (g := mode) hmap]
  refine (sum_le_sum (hrow k hk)).trans ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
  rw [← mul_sum,hg _ (hK u hu)]
  exact le_of_eq (by ring)

/-- In the spine application F is the mass with the first label fixed.
The mode menu may use different label types, arm lengths and diagram
sizes at each mode. -/
theorem armBudget_of_pins {ι : Type*} (I : Finset ι) (mode : CanonComp d x.t → ι)
    (K : Finset Key) (Λ : ι → Type*) (T : ∀ i, Finset (Λ i)) (key : ∀ i, Λ i → Key)
    (ρ μ F : ∀ i, Λ i → ℝ) (r : ι → ℕ) (B A : ι → ℝ) {C E : ℝ}
    (hI : ∀ γ ∈ S, mode γ ∈ I)
    (hK : ∀ γ ∈ S, armKey (E₁ γ) ∈ K) (hE : 0 ≤ E)
    (hB : ∀ i ∈ I, 0 ≤ B i) (hA : ∀ i ∈ I, 0 ≤ A i)
    (hρ : ∀ i ∈ I, ∀ u ∈ T i, 0 ≤ ρ i u)
    (hkey : ∀ i ∈ I, ∀ u ∈ T i, key i u ∈ K)
    (hlen : ∀ i ∈ I, ∀ u ∈ T i, (key i u).2.length - 1 = r i)
    (hcap : ∀ i ∈ I, ∀ k ∈ K, ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u ≤ B i)
    (hden : ∀ i ∈ I, ∀ u ∈ T i, ((d : ℝ)^(r i))⁻¹ * ρ i u ≤ B i * μ i u)
    (hpin : ∀ i ∈ I, ∑ u ∈ T i, μ i u * (F i u) ^ 2 ≤ (A i) ^ 2 * E)
    (hC : ∑ i ∈ I, Real.exp (-(c₈/4 * (r i:ℝ))) * B i * A i ≤ C)
    (hrow : ∀ k ∈ S.image (fun γ => armKey (E₁ γ)), ∀ i ∈ I,
      ∑ γ ∈ (S.filter (fun γ => armKey (E₁ γ) = k)).filter (fun γ => mode γ = i),
        armTail hd ε (E₁ γ) * F₁ γ ≤
          Real.exp (ν₀ * ((k.2.length - 1 : ℕ) : ℝ)) *
            ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u * F i u) :
    ArmBudget hd Q ε h p x w η a α S z C E :=
  armBudget_of_modes hd Q ε h p x w η a α S z I mode K
    (fun i k => ∑ u ∈ (T i).filter (fun u => key i u = k), ρ i u * F i u)
    (fun i => Real.exp (-(c₈/4 * (r i:ℝ))) * B i * A i) hI hK hE
    (fun i hi => mul_nonneg (mul_nonneg (Real.exp_pos _).le (hB i hi)) (hA i hi)) hC
    (fun i hi => armNorm_pin hd ε K (T i) (key i) (ρ i) (μ i) (F i) (r i)
      (hB i hi) (hρ i hi) (hkey i hi) (hlen i hi) (hcap i hi) (hden i hi) (hpin i hi)) hrow

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
