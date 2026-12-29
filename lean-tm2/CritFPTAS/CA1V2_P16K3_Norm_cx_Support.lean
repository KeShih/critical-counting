import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K3_Norm_cx_Links

/-!
# Stop prices away from the support of the status law

The frozen interior includes zero-probability environments. For the stop
estimate only, one can change cube coordinates without changing the
increments or the shifted exposure. The only coordinates to preserve
are on edges at vertices where the two independent sets differ.
No substitution is made in the matrix or in the signed coefficients.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 altAgyR2 altAgy.ShiftedN15 ConcreteD P16K.P3acx
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (η : D6.Sample (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "K₀" => (D6.Grid L₀ p x)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L₀ p))
local notation "H₀" => (D6.Sample L₀ p x)
local notation "P₀" => (D7.PS x)
local notation "q₀" => (Score.view hd Q ε h p x η)
local notation "u₀" => (Hid2.cube K₀ X₀ η)
local notation "A₀" => (Hid2.act P₀ (PhiConst2.hProm K₀) u₀)
local notation "θ₀" => (Prod.fst (Prod.snd (Prod.snd η)))

def differs (v : x.V) : Prop := ¬ (v ∈ η.1 ↔ v ∈ η.2.1)
local notation "D₀" => (differs hd Q ε h p x η)

def fixedEdge (e : x.V × x.V) : Prop :=
  (P₀).G.Adj e.1 e.2 ∧ (D₀ e.1 ∨ D₀ e.2)
local notation "F₀" => (fixedEdge hd Q ε h p x η)

/-- In particular this holds for every diagonal pair, even if the
original status has probability zero. -/
def Compatible : Prop :=
  ∀ i : (X₀).St, F₀ ((X₀).stDart i) →
    0 < if θ₀ i then (K₀).hProm (u₀ ((X₀).stDart i))
        else 1 - (K₀).hProm (u₀ ((X₀).stDart i))

theorem compatible_diag (hdg : η.2.1 = η.1) : Compatible hd Q ε h p x η := by
  intro i hi
  have he (v : x.V) : ¬ D₀ v := by simp [differs,hdg]
  exact False.elim (hi.2.elim (he _) (he _))

lemma interior_point : ∃ z, 0 < (K₀).hProm z ∧ (K₀).hProm z < 1 := by
  refine ⟨3/8,?_,?_⟩
  · change 0 < Real.smoothTransition (4 * (3/8) - 1)
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  · change Real.smoothTransition (4 * (3/8) - 1) < 1
    exact Real.smoothTransition.lt_one_of_lt_one (by norm_num)

/-- Auxiliary sample used only in the perturbation estimate. -/
def replaceCube (u : x.V × x.V → ℝ) : H₀ :=
  (η.1,η.2.1,θ₀,η.2.2.2.1,u,η.2.2.2.2.2)

local notation "Y₀" => (replaceCube hd Q ε h p x η)

lemma agree_of_fixed (ha : η.2.1 \ A₀ = η.1 \ A₀)
    (u : x.V × x.V → ℝ) (hu : ∀ e, F₀ e → u e = u₀ e) :
    η.2.1 \ Hid2.act P₀ (K₀).hProm u = η.1 \ Hid2.act P₀ (K₀).hProm u := by
  ext v
  by_cases hv : D₀ v
  · have hvA : v ∈ A₀ := by
      by_contra hv'
      have hh := Finset.ext_iff.mp ha v
      simp only [mem_sdiff,hv',not_false_eq_true,and_true] at hh
      exact hv hh.symm
    have hm : v ∈ Hid2.act P₀ (K₀).hProm u := by
      refine mem_filter.mpr ⟨mem_univ _,fun b hb => ?_⟩
      rw [hu (v,b) ⟨hb,Or.inl hv⟩,hu (b,v) ⟨hb.symm,Or.inr hv⟩]
      exact (mem_filter.mp hvA).2 b hb
    simp [hm]
  have he : v ∈ η.1 ↔ v ∈ η.2.1 := not_not.mp hv
  simp only [mem_sdiff,he]

theorem compatible_sample (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hl : legal hd Q ε h p x q₀) (hc : Compatible hd Q ε h p x η) :
    ∃ u, SampleGood hd Q ε h p x (Y₀ u) := by
  obtain ⟨z,hz,hz1⟩ := interior_point hd Q ε h p x
  let u (e : x.V × x.V) := if F₀ e then u₀ e else z
  have hu : ∀ e, F₀ e → u e = u₀ e := fun _ he => if_pos he
  refine ⟨u,hy,hl.1,agree_of_fixed hd Q ε h p x η hl.2 u hu,?_⟩
  change 0 < ∏ i : (X₀).St, if θ₀ i then (K₀).hProm (u ((X₀).stDart i))
    else 1 - (K₀).hProm (u ((X₀).stDart i))
  refine prod_pos fun i _ => ?_
  by_cases he : F₀ ((X₀).stDart i)
  · rw [hu _ he]
    exact hc i he
  rw [show u ((X₀).stDart i) = z from if_neg he]
  split
  · exact hz
  · exact sub_pos.mpr hz1

private lemma bit_pos (u : x.V × x.V → ℝ)
    (hu : 0 < Hid2.statusLaw (K₀).hProm (X₀).stDart u θ₀) (i : (X₀).St) :
    0 < if θ₀ i then (K₀).hProm (u ((X₀).stDart i))
        else 1 - (K₀).hProm (u ((X₀).stDart i)) := by
  unfold Hid2.statusLaw at hu
  have hn := prod_ne_zero_iff.mp hu.ne' i (mem_univ i)
  have hk := (P6.grid hd Q ε h p x).2.1.2.2.2.2.2.2.2.1 (u ((X₀).stDart i))
  exact lt_of_le_of_ne (ite_nonneg hk.1 (sub_nonneg.mpr hk.2)) (Ne.symm hn)

theorem compatible_status (hs : StatusOK hd Q ε h p x η) : Compatible hd Q ε h p x η :=
  fun i _ => bit_pos hd Q ε h p x η u₀ hs i

/-- If the status rules fail at a changed spin, a different cube
cannot witness the same spin pair and status table. -/
theorem compatible_iff (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hl : legal hd Q ε h p x q₀) :
    Compatible hd Q ε h p x η ↔ ∃ u, SampleGood hd Q ε h p x (Y₀ u) := by
  refine ⟨compatible_sample hd Q ε h p x η hy hl,?_⟩
  rintro ⟨u,hu⟩ i hi
  have hm (b : x.V × x.V → ℝ) (ha : η.2.1 \ Hid2.act P₀ (K₀).hProm b =
      η.1 \ Hid2.act P₀ (K₀).hProm b) (v : x.V) (hv : D₀ v) :
      v ∈ Hid2.act P₀ (K₀).hProm b := by
    by_contra hn
    have he := Finset.ext_iff.mp ha v
    simp only [mem_sdiff,hn,not_false_eq_true,and_true] at he
    exact hv he.symm
  have he : (K₀).hProm (u₀ ((X₀).stDart i)) = (K₀).hProm (u ((X₀).stDart i)) := by
    rcases hi with ⟨hadj,hv | hv⟩
    · exact ((mem_filter.mp (hm u₀ hl.2 _ hv)).2 _ hadj).1.trans
        ((mem_filter.mp (hm u hu.2.2.1 _ hv)).2 _ hadj).1.symm
    · exact ((mem_filter.mp (hm u₀ hl.2 _ hv)).2 _ hadj.symm).2.trans
        ((mem_filter.mp (hm u hu.2.2.1 _ hv)).2 _ hadj.symm).2.symm
  rw [he]
  exact bit_pos hd Q ε h p x η u hu.2.2.2 i

variable (w : Word d x.t) (a : D7.Cover (plan hd Q ε h) p x) (β α : ℝ)
local notation "λ₀" => (κ_sh hd / 8)
local notation "R₀" => (reserve hd Q ε h p x β α)
local notation "E₀" => (scoreEOf hd Q ε h p x (enriched hd Q ε h p x R₀) w η a)
local notation "χ₀" => (KBDTol.χ (D0.tolerance hd ε h))
local notation "U₀" => (upper hd Q ε h p x w q₀)

private lemma upper_eq_sample (q r : Score.View hd Q ε h p x)
    (he : sample hd Q ε h p x q = sample hd Q ε h p x r) :
    (∑ i, upper hd Q ε h p x w q i) = ∑ i, upper hd Q ε h p x w r i := by
  unfold upper increment value depth
  rw [he]

private lemma exposure_eq_view (q r : Score.View hd Q ε h p x)
    (h₁ : q.1.1 = r.1.1) (h₂ : q.2 = r.2) :
    exposure hd Q ε h p x λ₀ w a q = exposure hd Q ε h p x λ₀ w a r := by
  unfold exposure
  dsimp only
  rw [h₁,h₂]

private lemma sample_eq_view (q r : Score.View hd Q ε h p x)
    (h₁ : q.1.1 = r.1.1) (h₂ : q.2 = r.2) (h₃ : q.1.2.1 = r.1.2.1) :
    sample hd Q ε h p x q = sample hd Q ε h p x r := by
  unfold sample Predict.reference
  rw [h₁,h₂,h₃]

private lemma replace_status (u : x.V × x.V → ℝ) :
    (q₀).1.1 = (Score.view hd Q ε h p x (Y₀ u)).1.1 := by
  exact Eq.refl η.2.2.1

private lemma replace_spins (u : x.V × x.V → ℝ) :
    (q₀).2 = (Score.view hd Q ε h p x (Y₀ u)).2 := by
  exact Eq.refl (η.1, η.2.1)

private lemma replace_trials (u : x.V × x.V → ℝ) :
    (q₀).1.2.1 = (Score.view hd Q ε h p x (Y₀ u)).1.2.1 := by
  exact Eq.refl η.2.2.2.1

private lemma upper_transfer (q r : Score.View hd Q ε h p x)
    (h₁ : q.1.1 = r.1.1) (h₂ : q.2 = r.2) (h₃ : q.1.2.1 = r.1.2.1)
    (ht : ∑ i, upper hd Q ε h p x w r i ≤ C_u6 hd ε h ^ 2 * exposure hd Q ε h p x λ₀ w a r) :
    ∑ i, upper hd Q ε h p x w q i ≤ C_u6 hd ε h ^ 2 * exposure hd Q ε h p x λ₀ w a q := by
  rw [upper_eq_sample hd Q ε h p x w q r (sample_eq_view hd Q ε h p x q r h₁ h₂ h₃),
    exposure_eq_view hd Q ε h p x w a q r h₁ h₂]
  exact ht

lemma upper_replaced (hc : ShiftCaps hd) (hw : (x.P.bareRun w).isSome)
    (u : x.V × x.V → ℝ) (hu : SampleGood hd Q ε h p x (Y₀ u)) :
    ∑ i, U₀ i ≤ C_u6 hd ε h ^ 2 * exposure hd Q ε h p x λ₀ w a q₀ := by
  exact upper_transfer hd Q ε h p x w a q₀ (Score.view hd Q ε h p x (Y₀ u))
    (replace_status hd Q ε h p x η u) (replace_spins hd Q ε h p x η u)
    (replace_trials hd Q ε h p x η u)
    (upper_sum hd Q ε h p x w (Y₀ u) hw hu (rate_shifted hd ε h hc) a)

/-- Control the sum before truncating the individual high factors.
The paid score and the exposure here are evaluated at the original sample. -/
theorem upper_compatible (hc : ShiftCaps hd) (hf : Funding hd Q ε h β α)
    (hw : (x.P.bareRun w).isSome) (hy : η.1 ∈ indepSets x.P.G x.P.S)
    (hl : legal hd Q ε h p x q₀) (hs : Compatible hd Q ε h p x η) (ht : 1 ≤ x.t) :
    α ^ 2 * ∑ i, U₀ i ≤ χ₀ * E₀ / 16 := by
  obtain ⟨u,hu⟩ := compatible_sample hd Q ε h p x η hy hl hs
  have hx := upper_replaced hd Q ε h p x η w a hc hw u hu
  have hh := enriched_share hd Q ε h p x w a R₀ q₀
  rw [adjust_view hd Q ε h p x R₀ (reserve_nn hd Q ε h p x β α hf.1.le)
    (reserve_paid hd Q ε h p x β α (hf.2.2 p x ht)) w hw a η] at hh
  have hy' : correction hd Q ε h p x β w a q₀ ≤ 2 * E₀ := by
    rw [show correction hd Q ε h p x β w a q₀ = R₀ w a q₀ from (if_pos hl).symm]
    exact (le_add_of_nonneg_left (euStatic_nonneg hd Q ε h p x w a q₀)).trans
      (hh.trans (mul_le_mul_of_nonneg_left (units_le_scoreEOf hd ε h Q p x
        (enriched hd Q ε h p x R₀) w η a) (by norm_num)))
  have ha : 32 / χ₀ * (α ^ 2 * ∑ i, U₀ i) ≤ 2 * E₀ := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (sq_nonneg α))
      (div_nonneg (by norm_num : (0:ℝ) ≤ 32) (D0.tolerance_pos hd ε h).1.le)).trans
        (le_trans ?_ hy')
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf.2.1.2.2 (exposure_nn ..)
  rw [div_mul_eq_mul_div,div_le_iff₀ (D0.tolerance_pos hd ε h).1] at ha
  linarith only [ha]

end CritFPTAS.CA1V2J.P16.P16K3.NormCX.Stop
end
