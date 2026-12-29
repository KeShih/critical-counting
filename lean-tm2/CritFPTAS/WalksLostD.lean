import CritFPTAS.WalksPairs
import CritFPTAS.WalksBad

/-!
# Lemma `lem:goodrows` (statements) and eq. `lostflow` from it

* `goodrows_bad`: green.tex Lemma `lem:goodrows`, first part — proved from `bad_sum_le`
  (`WalksBad.lean`) and (T4) (`t4_graph`).
* `goodrows_row`: green.tex Lemma `lem:goodrows`, second part — proved from `row_bound`
  (`WalksPairs.lean`) with `C_d = 90`.
* `lostflow_of_goodrows`: eq. `lostflow` in the form used by `lowerflow_of_lostflow` — proved.
-/

namespace CritFPTAS
namespace Walks

open Finset Matrix

universe u

open Classical in
/-- **Lemma `lem:goodrows`, first part**: `Σ_{v not good} h(v)² ≤ C_{d,D₀}`. -/
theorem goodrows_bad (d : ℕ) (hd : 2 ≤ d) (D₀ : ℕ) (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ a : V,
      ∑ v, (if isGood G d D₀ (scaleIdx (visit G d a v)) v then 0 else visit G d a v ^ 2) ≤ C := by
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (σ : SlotLabel G d) (a : V), (∀ v, G.degree v ≤ d + 1) →
      (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ⬝ᵥ
        (gvec σ a - (portU V d * (portU V d)ᵀ) *ᵥ gvec σ a) ≤ C₄ := by
    refine ⟨let E : ℝ := 2 * ((d : ℝ) + 1); let b : ℝ := 1 / d
      2 * E ^ 2 + 8 * E / (1 - b) + 2 * (2 * (2 * E ^ 2 + 8 * E / (1 - b)) + 4 * E / (1 - b ^ 2)),
      fun V _ _ G _ σ a hdeg => ?_⟩
    have h4 := t4_graph σ a hd hdeg
    have h0 : 0 ≤ (gvec σ a - σ.Jm *ᵥ gvec σ a) ⬝ᵥ (gvec σ a - σ.Jm *ᵥ gvec σ a) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (le_add_of_nonneg_left h0).trans h4
  refine ⟨1 + (2 * ((d : ℝ) + 1) / d) ^ 2 * C₄ + 18 * (D₀ : ℝ) ^ 5 * (1440 * Real.exp 1),
    fun V _ _ G _ hdeg a => ?_⟩
  obtain ⟨σ⟩ := exists_slotLabel G d hdeg
  refine (bad_sum_le σ a hd hdeg D₀ hD₀ (fun v => isGood G d D₀ (scaleIdx (visit G d a v)) v)
    (fun v => Iff.rfl)).trans ?_
  have := hC₄ V G σ a hdeg
  gcongr

/-- **Lemma `lem:goodrows`, second part**: `Σ_w W_R(v,w)² ≤ C_d` for good `v`, with `C_d`
independent of `D₀`. -/
theorem goodrows_row (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ D₀ : ℕ, 1 ≤ D₀ →
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (k : ℕ) (v : V),
      isGood G d D₀ k v → ∑ w, Wmat σ D₀ k v w ^ 2 ≤ C := by
  refine ⟨90, fun D₀ hD₀ V _ _ G _ hdeg σ k v hgood => ?_⟩
  have hd1 : 1 ≤ d := by omega
  set r := rr D₀ k with hr
  have hr1 : 1 ≤ r := by
    simp only [hr, rr]; exact Nat.mul_le_mul hD₀ Nat.one_le_two_pow
  have hrow := row_bound σ hd hdeg v (4 * r)
  rw [show 2 * (4 * r) = 8 * r by ring] at hrow
  have hmono : failProb G d (4 * r) v ≤ failProb G d (8 * r) v :=
    failProb_mono hd1 hdeg v (by omega)
  have hF0 : 0 ≤ failProb G d (4 * r) v := failProb_nonneg hd1 hdeg _ v
  have hb : failProb G d (8 * r) v ≤ ((r : ℝ)⁻¹) ^ 4 := hgood
  refine le_trans (le_of_eq rfl) (hrow.trans ?_)
  set b := failProb G d (8 * r) v
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) < r := by linarith
  have hbr : (r : ℝ) ^ 4 * b ≤ 1 := by
    calc (r : ℝ) ^ 4 * b ≤ (r : ℝ) ^ 4 * ((r : ℝ)⁻¹) ^ 4 :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
  have hb0 : 0 ≤ b := hF0.trans hmono
  have hr2 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ hrR (by norm_num)
  have e1 : ((((4 * r : ℕ) : ℝ) + 2)) ^ 2 * b ≤ 36 * ((r : ℝ) ^ 4 * b) := by
    push_cast
    have : (4 * (r : ℝ) + 2) ^ 2 ≤ 36 * (r : ℝ) ^ 4 := by nlinarith
    nlinarith
  have e2 : 2 * ((((4 * r : ℕ) : ℝ) + 1)) ^ 2 * failProb G d (4 * r) v ≤
      50 * ((r : ℝ) ^ 4 * b) := by
    push_cast
    have : 2 * (4 * (r : ℝ) + 1) ^ 2 ≤ 50 * (r : ℝ) ^ 4 := by nlinarith
    calc 2 * (4 * (r : ℝ) + 1) ^ 2 * failProb G d (4 * r) v ≤
        2 * (4 * (r : ℝ) + 1) ^ 2 * b := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ 50 * (r : ℝ) ^ 4 * b := mul_le_mul_of_nonneg_right this hb0
      _ = 50 * ((r : ℝ) ^ 4 * b) := by ring
  linarith

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ} (σ : SlotLabel G d) (a : V)

/-- Symmetrization: `Σ_{v,w} F(v,w)(h_v² + h_v h_w) ≤ 2 Σ_{v,w} F(v,w) h_v²`. -/
lemma sym_bound (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (D₀ : ℕ) :
    ∑ v, ∑ w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w) ≤
      2 * ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2 := by
  have hswap : ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a w ^ 2 =
      ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [Fker_symm]
  have hpt : ∀ v w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w) ≤
      Fker σ a D₀ v w * visit G d a v ^ 2 + (Fker σ a D₀ v w * visit G d a v ^ 2 +
        Fker σ a D₀ v w * visit G d a w ^ 2) / 2 := by
    intro v w
    have hF := Fker_nonneg σ a hd hdeg D₀ v w
    nlinarith [mul_nonneg hF (sq_nonneg (visit G d a v - visit G d a w))]
  calc ∑ v, ∑ w, Fker σ a D₀ v w * (visit G d a v ^ 2 + visit G d a v * visit G d a w)
      ≤ ∑ v, ∑ w, (Fker σ a D₀ v w * visit G d a v ^ 2 + (Fker σ a D₀ v w * visit G d a v ^ 2 +
          Fker σ a D₀ v w * visit G d a w ^ 2) / 2) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hpt v w
    _ = 2 * ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, hswap]; ring

/-- Row bound: `Σ_w F(v,w) ≤ √C_row ((d+1)/d) √B` when good rows have `Σ W² ≤ C_row` and the
start maximizes `B`. -/
lemma Fker_row_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (D₀ : ℕ) {Crow : ℝ}
    (hrow : ∀ k v, isGood G d D₀ k v → ∑ w, Wmat σ D₀ k v w ^ 2 ≤ Crow)
    (hmax : ∀ a', ∑ v, visit G d a' v ^ 2 ≤ ∑ v, visit G d a v ^ 2) (v : V) :
    ∑ w, Fker σ a D₀ v w ≤
      Real.sqrt Crow * (((d : ℝ) + 1) / d) * Real.sqrt (∑ x, visit G d a x ^ 2) := by
  classical
  set c := scaleIdx (visit G d a v)
  set B := ∑ x, visit G d a x ^ 2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hv : v ∈ goodSet G d D₀ c a
  · have hg : isGood G d D₀ c v := (Finset.mem_filter.1 hv).2.2
    have h1 : ∑ w, Fker σ a D₀ v w ≤ ∑ w, Wmat σ D₀ c v w * greenFn G d v w :=
      Finset.sum_le_sum fun w _ => by
        unfold Fker
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Wmat_nonneg σ hd D₀ c v w) (greenFn_nonneg G d v w)
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) (Wmat σ D₀ c v)
      (greenFn G d v)
    have hG : ∑ w, greenFn G d v w ^ 2 ≤ (((d : ℝ) + 1) / d) ^ 2 * B :=
      (green_sq_le_visit_sq G d hd v).trans (mul_le_mul_of_nonneg_left (hmax v) (by positivity))
    have hW := hrow c v hg
    have hX0 : 0 ≤ ∑ w, Wmat σ D₀ c v w * greenFn G d v w :=
      Finset.sum_nonneg fun w _ => mul_nonneg (Wmat_nonneg σ hd D₀ c v w) (greenFn_nonneg G d v w)
    have hCrow0 : 0 ≤ Crow := le_trans (Finset.sum_nonneg fun w _ => sq_nonneg _) hW
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hsq : (∑ w, Wmat σ D₀ c v w * greenFn G d v w) ^ 2 ≤
        (Real.sqrt Crow * (((d : ℝ) + 1) / d) * Real.sqrt B) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hCrow0, Real.sq_sqrt hB0]
      refine hCS.trans ?_
      calc (∑ w, Wmat σ D₀ c v w ^ 2) * ∑ w, greenFn G d v w ^ 2
          ≤ Crow * ((((d : ℝ) + 1) / d) ^ 2 * B) :=
            mul_le_mul hW hG (Finset.sum_nonneg fun w _ => sq_nonneg _) hCrow0
        _ = Crow * (((d : ℝ) + 1) / d) ^ 2 * B := by ring
    have := (sq_le_sq₀ hX0 (by positivity)).1 hsq
    linarith
  · have : ∀ w, Fker σ a D₀ v w = 0 := fun w => by unfold Fker; rw [if_neg (fun h => hv h.2)]
    simp only [this, Finset.sum_const_zero]; positivity

end

/-- **eq. `lostflow`** from Lemma `lem:goodrows`. -/
theorem lostflow_of_goodrows (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ D₀ : ℕ, 1 ≤ D₀ → ∃ C₁ : ℝ, ∀ K₀ : ℝ, 1 ≤ K₀ →
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (σ : SlotLabel G d) (a : V),
      (∀ a', ∑ v, visit G d a' v ^ 2 ≤ ∑ v, visit G d a v ^ 2) →
      (gvec σ a - fun q => ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q) ⬝ᵥ gvec σ a ≤
        C₁ + C₂ * (∑ v, visit G d a v ^ 2) / K₀ := by
  classical
  obtain ⟨Crow, hCrow⟩ := goodrows_row.{u} d hd
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  set Cr := max Crow 0
  refine ⟨2 * ((d : ℝ) + 1) * (Real.sqrt Cr * (((d : ℝ) + 1) / d)), by positivity,
    fun D₀ hD₀ => ?_⟩
  obtain ⟨Cbad, hCbad⟩ := goodrows_bad.{u} d hd D₀ hD₀
  refine ⟨((d : ℝ) + 1) * Cbad, fun K₀ hK₀ V _ _ G _ hdeg σ a hmax => ?_⟩
  set B := ∑ v, visit G d a v ^ 2
  have hB1 : 1 ≤ B := by
    have := Finset.single_le_sum (f := fun v => visit G d a v ^ 2)
      (fun v _ => sq_nonneg _) (Finset.mem_univ a)
    simp only [visit_self, one_pow] at this; exact this
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 (by linarith)
  set K := K₀ * Real.sqrt B
  have hK : 0 < K := by positivity
  have hrow : ∀ k v, isGood G d D₀ k v → ∑ w, Wmat σ D₀ k v w ^ 2 ≤ Cr :=
    fun k v hg => (hCrow D₀ hD₀ V G hdeg σ k v hg).trans (le_max_left _ _)
  have h1 := lost_le_mass σ a hd1 hdeg K₀ D₀
  have h2 : ∑ v, visit G d a v * lostMass σ a K₀ D₀ v ≤
      Cbad + K⁻¹ * (2 * ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2) := by
    have hp := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mass_pointwise σ a hd1 hdeg K₀ D₀ hK v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hp
    refine hp.trans (add_le_add ?_ ?_)
    · exact hCbad V G hdeg a
    · exact mul_le_mul_of_nonneg_left (sym_bound σ a hd1 hdeg D₀) (inv_nonneg.2 hK.le)
  have h3 : ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2 ≤
      Real.sqrt Cr * (((d : ℝ) + 1) / d) * Real.sqrt B * B := by
    calc ∑ v, ∑ w, Fker σ a D₀ v w * visit G d a v ^ 2
        = ∑ v, visit G d a v ^ 2 * ∑ w, Fker σ a D₀ v w := by
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ v, visit G d a v ^ 2 * (Real.sqrt Cr * (((d : ℝ) + 1) / d) * Real.sqrt B) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (Fker_row_le σ a hd1 hdeg D₀ hrow hmax v) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hK' : K⁻¹ * (Real.sqrt B * B) = B / K₀ := by
    simp only [K]; field_simp
  calc (gvec σ a - fun q => ∑ k ∈ scaleSet G d a, gtil σ a K₀ D₀ k q) ⬝ᵥ gvec σ a
      ≤ ((d : ℝ) + 1) * ∑ v, visit G d a v * lostMass σ a K₀ D₀ v := h1
    _ ≤ ((d : ℝ) + 1) * (Cbad + K⁻¹ * (2 * (Real.sqrt Cr * (((d : ℝ) + 1) / d) *
          Real.sqrt B * B))) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = ((d : ℝ) + 1) * Cbad + 2 * ((d : ℝ) + 1) * (Real.sqrt Cr * (((d : ℝ) + 1) / d)) *
          (K⁻¹ * (Real.sqrt B * B)) := by ring
    _ = _ := by rw [hK']; ring

end Walks
end CritFPTAS
