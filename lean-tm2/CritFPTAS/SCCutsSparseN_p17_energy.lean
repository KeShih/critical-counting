import CritFPTAS.SCCutsSparseStmts
import CritFPTAS.SCTransportFinal
import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCLargeBasic

/-!
# CUTS-SPARSE node [P17-ENERGY]: PROVED (`cuts.md`:207–215)

Proves `N.p17_energy_proof`, the frozen type of `N.p17_energy` (`SCCutsSparseNodes.lean`),
from `SCGen.dart_energy_inc`, `SCGen.energyP0_eq`, `SCTransport.q2_unit`,
`SCTransport.degDefect_nonneg`, `SCPositive.energyP0_nonneg`, and `SCLarge.thetaDy_nonneg'`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsSparse.N

open CritFPTAS.SCCutsSparse

section aux

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

private lemma mem_nbClosed_comm {y z : V} : z ∈ nbClosed G y ↔ y ∈ nbClosed G z := by
  unfold nbClosed
  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr h.symm

private lemma card_nbClosed_le (hdeg : ∀ v, G.degree v ≤ d + 1) (z : V) :
    (nbClosed G z).card ≤ d + 2 := by
  unfold nbClosed
  calc (insert z (G.neighborFinset z)).card ≤ (G.neighborFinset z).card + 1 := card_insert_le _ _
    _ = G.degree z + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ d + 2 := by linarith [hdeg z]

/-- One layer of closed-neighbourhood enlargement via edge differences (`SCGen.energyP0_eq`). -/
private lemma sum_nbSet_sq_le (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V) (f : V → ℝ) :
    ∑ z ∈ nbSet G S, f z ^ 2 ≤
      (2 * (d : ℝ) + 3) * ∑ x ∈ S, f x ^ 2 + 4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
  have hbi : ∑ z ∈ nbSet G S, f z ^ 2 ≤ ∑ x ∈ S, ∑ y ∈ nbClosed G x, f y ^ 2 := by
    calc ∑ z ∈ nbSet G S, f z ^ 2
        ≤ ∑ z ∈ nbSet G S, ∑ x ∈ S, if z ∈ nbClosed G x then f z ^ 2 else 0 := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.1 hz
          have h1 := Finset.single_le_sum
            (f := fun x => if z ∈ nbClosed G x then f z ^ 2 else 0)
            (fun _ _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]) hx
          simpa [hzx] using h1
      _ = ∑ x ∈ S, ∑ z ∈ nbSet G S, if z ∈ nbClosed G x then f z ^ 2 else 0 := Finset.sum_comm
      _ = ∑ x ∈ S, ∑ y ∈ nbClosed G x, f y ^ 2 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_filter]
          congr 1; ext y
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.2 ⟨x, hx, h⟩, h⟩⟩
  have hpt : ∀ x, ∑ y ∈ nbClosed G x, f y ^ 2 ≤
      (2 * (d : ℝ) + 3) * f x ^ 2 + 2 * ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
    intro x
    have hx : x ∉ G.neighborFinset x := by simp
    unfold nbClosed
    rw [Finset.sum_insert hx]
    have hnbr : ∑ y ∈ G.neighborFinset x, f y ^ 2 ≤
        ∑ y ∈ G.neighborFinset x, (2 * f x ^ 2 + 2 * (f x - f y) ^ 2) :=
      Finset.sum_le_sum fun y _ => by nlinarith [sq_nonneg (2 * f x - f y)]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      SimpleGraph.card_neighborFinset_eq_degree, ← Finset.mul_sum] at hnbr
    have hdx : (G.degree x : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdeg x
    nlinarith [sq_nonneg (f x)]
  have hE : ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
      2 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
    rw [SCGen.energyP0_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : (2 : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hsub : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 ≤
      ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun x _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ z ∈ nbSet G S, f z ^ 2
      ≤ ∑ x ∈ S, ∑ y ∈ nbClosed G x, f y ^ 2 := hbi
    _ ≤ ∑ x ∈ S, ((2 * (d : ℝ) + 3) * f x ^ 2 +
          2 * ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2) := Finset.sum_le_sum fun x _ => hpt x
    _ = (2 * (d : ℝ) + 3) * ∑ x ∈ S, f x ^ 2 +
          2 * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * (d : ℝ) + 3) * ∑ x ∈ S, f x ^ 2 +
          2 * ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by linarith
    _ = (2 * (d : ℝ) + 3) * ∑ x ∈ S, f x ^ 2 + 4 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
        rw [hE]; ring

private lemma hEnv_eq_zero_of_not_mem {A : Finset V} {Ch : ℝ} {H : V → ℝ}
    (hsupp : ∀ z, z ∉ nbSet G A → H z = 0) {z : V} (hz : z ∉ nbSet G (nbSet G A)) :
    hEnv G Ch H z = 0 := by
  unfold hEnv
  have h0 : ∀ v ∈ nbClosed G z, H v = 0 := fun v hv => hsupp v fun hvA =>
    hz (Finset.mem_biUnion.2 ⟨v, hvA, (mem_nbClosed_comm G).1 hv⟩)
  rw [Finset.sum_eq_zero h0, mul_zero]

private lemma sum_hEnv_sq_le (hdeg : ∀ v, G.degree v ≤ d + 1) (Ch : ℝ) (H : V → ℝ) :
    ∑ z, hEnv G Ch H z ^ 2 ≤ Ch ^ 2 * ((d : ℝ) + 2) ^ 2 * ∑ v, H v ^ 2 := by
  have h1 : ∀ z, hEnv G Ch H z ^ 2 ≤
      Ch ^ 2 * ((d : ℝ) + 2) * ∑ v ∈ nbClosed G z, H v ^ 2 := fun z => by
    unfold hEnv
    rw [mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := nbClosed G z) (f := H)
    have hc : ((nbClosed G z).card : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast card_nbClosed_le G hdeg z
    have hsum0 : 0 ≤ ∑ v ∈ nbClosed G z, H v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc Ch ^ 2 * (∑ v ∈ nbClosed G z, H v) ^ 2
        ≤ Ch ^ 2 * (((nbClosed G z).card : ℝ) * ∑ v ∈ nbClosed G z, H v ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg Ch)
      _ ≤ Ch ^ 2 * (((d : ℝ) + 2) * ∑ v ∈ nbClosed G z, H v ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hsum0) (sq_nonneg Ch)
      _ = Ch ^ 2 * ((d : ℝ) + 2) * ∑ v ∈ nbClosed G z, H v ^ 2 := by ring
  have hswap : ∑ z, ∑ v ∈ nbClosed G z, H v ^ 2 =
      ∑ v, ((nbClosed G v).card : ℝ) * H v ^ 2 := by
    have e1 : ∀ z, ∑ v ∈ nbClosed G z, H v ^ 2 =
        ∑ v, if v ∈ nbClosed G z then H v ^ 2 else 0 := fun z => by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e2 : (∑ z, if v ∈ nbClosed G z then H v ^ 2 else 0) =
        ∑ _z ∈ nbClosed G v, H v ^ 2 := by
      rw [← Finset.sum_filter]; congr 1; ext z; simp [mem_nbClosed_comm G]
    rw [e2, Finset.sum_const, nsmul_eq_mul]
  calc ∑ z, hEnv G Ch H z ^ 2
      ≤ ∑ z, Ch ^ 2 * ((d : ℝ) + 2) * ∑ v ∈ nbClosed G z, H v ^ 2 :=
        Finset.sum_le_sum fun z _ => h1 z
    _ = Ch ^ 2 * ((d : ℝ) + 2) * ∑ z, ∑ v ∈ nbClosed G z, H v ^ 2 := by rw [← Finset.mul_sum]
    _ = Ch ^ 2 * ((d : ℝ) + 2) * ∑ v, ((nbClosed G v).card : ℝ) * H v ^ 2 := by rw [hswap]
    _ ≤ Ch ^ 2 * ((d : ℝ) + 2) * ∑ v, ((d : ℝ) + 2) * H v ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_nbClosed_le G hdeg v) (sq_nonneg _))
          (by positivity)
    _ = Ch ^ 2 * ((d : ℝ) + 2) ^ 2 * ∑ v, H v ^ 2 := by rw [← Finset.mul_sum]; ring

end aux

/-- **[P17-ENERGY]** (`cuts.md`:207–215): energy bound on `N[N[A]]` from `dart_energy_inc` and
`q2_unit`. -/
theorem p17_energy_proof {d : ℕ} (hd : 2 ≤ d) : P17EnergyStmt d := by
  intro q c U Ch Kt hq1 hq2 hc hU hCh hKt
  obtain ⟨C1, hC1, H1⟩ := SCGen.dart_energy_inc.{0} d hd hq1 hq2 hc hU
  obtain ⟨C2, hC2, H2⟩ := SCTransport.q2_unit hd Kt 1 hKt zero_le_one
  set L : ℝ := 2 * (d : ℝ) + 3 with hL
  set M : ℝ := L ^ 2 * C2 + 4 * ((d : ℝ) + 1) * (L + 1) with hM
  have hL0 : 0 ≤ L := by positivity
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * M + (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2, by positivity, ?_⟩
  intro V _ _ G _ hdeg A H hH hsupp u hu hS
  set f := SCGen.incMax G u with hf
  set h := hEnv G Ch H with hhdef
  set N2 := nbSet G (nbSet G A) with hN2
  set E := SCGen.energyP0 G d f with hEdef
  set F4 := ∑ z, f z ^ 4 with hF4def
  set Θ := SCTransport.thetaDy G d Kt A with hΘdef
  have hE0 : 0 ≤ E := SCPositive.energyP0_nonneg G d f
  have hF40 : 0 ≤ F4 := Finset.sum_nonneg fun z _ => by positivity
  have hΘ0 : 0 ≤ Θ := SCLarge.thetaDy_nonneg' G d Kt A
  have hh0 : ∀ z, 0 ≤ h z := fun z =>
    mul_nonneg hCh (Finset.sum_nonneg fun v _ => (hH v).1)
  -- (1) DART-ENERGY
  have hDE := H1 G hdeg u h hh0 hu hS
  have hdef0 : 0 ≤ ∑ v, SCGen.degDefect G d v * f v ^ 2 :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (SCTransport.degDefect_nonneg (G := G) (d := d) hdeg v) (sq_nonneg _)
  have hEF : E + F4 ≤ C1 * ∑ z, h z * f z := by linarith
  -- (2) (Q2) with w = 1_A
  have hq2 := H2 V G hdeg A (SCTransport.ind A) (fun z => by
    unfold SCTransport.ind; split_ifs <;> norm_num) f
  have hindA : ∑ z, SCTransport.ind A z * f z ^ 2 = ∑ z ∈ A, f z ^ 2 := by
    have e : ∀ z, SCTransport.ind A z * f z ^ 2 = if z ∈ A then f z ^ 2 else 0 := fun z => by
      unfold SCTransport.ind; split_ifs <;> ring
    simp_rw [e, ← Finset.sum_filter]
    congr 1; ext z; simp
  have hA : ∑ z ∈ A, f z ^ 2 ≤ C2 * (Θ + E + F4) := by rw [← hindA]; exact hq2
  -- (3) Two layers of edge differences
  have hL1 := sum_nbSet_sq_le G hdeg A f
  have hL2 := sum_nbSet_sq_le G hdeg (nbSet G A) f
  have hSf : ∑ z ∈ N2, f z ^ 2 ≤ M * (Θ + E + F4) := by
    have hL1' : L * ∑ z ∈ nbSet G A, f z ^ 2 ≤
        L * (L * ∑ x ∈ A, f x ^ 2 + 4 * ((d : ℝ) + 1) * E) :=
      mul_le_mul_of_nonneg_left hL1 hL0
    have h1 : ∑ z ∈ N2, f z ^ 2 ≤
        L ^ 2 * ∑ z ∈ A, f z ^ 2 + 4 * ((d : ℝ) + 1) * (L + 1) * E := by
      have hexp : L * (L * ∑ x ∈ A, f x ^ 2 + 4 * ((d : ℝ) + 1) * E) + 4 * ((d : ℝ) + 1) * E =
          L ^ 2 * ∑ z ∈ A, f z ^ 2 + 4 * ((d : ℝ) + 1) * (L + 1) * E := by ring
      linarith
    have h2 : L ^ 2 * ∑ z ∈ A, f z ^ 2 ≤ L ^ 2 * (C2 * (Θ + E + F4)) :=
      mul_le_mul_of_nonneg_left hA (sq_nonneg L)
    have h3 : 4 * ((d : ℝ) + 1) * (L + 1) * E ≤
        4 * ((d : ℝ) + 1) * (L + 1) * (Θ + E + F4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ∑ z ∈ N2, f z ^ 2
        ≤ L ^ 2 * ∑ z ∈ A, f z ^ 2 + 4 * ((d : ℝ) + 1) * (L + 1) * E := h1
      _ ≤ L ^ 2 * (C2 * (Θ + E + F4)) + 4 * ((d : ℝ) + 1) * (L + 1) * (Θ + E + F4) :=
          add_le_add h2 h3
      _ = M * (Θ + E + F4) := by rw [hM]; ring
  -- (4) Support of `h` on `N[N[A]]`, Young absorption, and ℓ² bound for `h`
  have hhf : ∑ z, h z * f z = ∑ z ∈ N2, h z * f z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ N2) fun z _ hz => ?_
    rw [hhdef, hEnv_eq_zero_of_not_mem G hsupp hz, zero_mul]
  have hyoung : M * C1 * ∑ z ∈ N2, h z * f z ≤
      1 / 2 * (M * C1) ^ 2 * ∑ z ∈ N2, h z ^ 2 + 1 / 2 * ∑ z ∈ N2, f z ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have hsq := sq_nonneg (M * C1 * h z - f z)
    linarith [show (M * C1 * h z - f z) ^ 2 =
      (M * C1) ^ 2 * h z ^ 2 - 2 * (M * C1 * (h z * f z)) + f z ^ 2 by ring]
  have hhN2 : ∑ z ∈ N2, h z ^ 2 ≤ Ch ^ 2 * ((d : ℝ) + 2) ^ 2 * ∑ z, H z ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N2) fun _ _ _ => sq_nonneg _).trans
      (sum_hEnv_sq_le G hdeg Ch H)
  have hMEF : M * (E + F4) ≤ M * C1 * ∑ z ∈ N2, h z * f z := by
    rw [← hhf, mul_assoc]
    exact mul_le_mul_of_nonneg_left hEF hM0
  have hH20 : 0 ≤ ∑ z, H z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMC : (M * C1) ^ 2 * ∑ z ∈ N2, h z ^ 2 ≤
      (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2 * ∑ z, H z ^ 2 := by
    calc (M * C1) ^ 2 * ∑ z ∈ N2, h z ^ 2
        ≤ (M * C1) ^ 2 * (Ch ^ 2 * ((d : ℝ) + 2) ^ 2 * ∑ z, H z ^ 2) :=
          mul_le_mul_of_nonneg_left hhN2 (sq_nonneg _)
      _ = (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2 * ∑ z, H z ^ 2 := by ring
  have hSf' : ∑ z ∈ N2, f z ^ 2 ≤ M * Θ + M * (E + F4) := by
    have : M * (Θ + E + F4) = M * Θ + M * (E + F4) := by ring
    linarith
  have hS1 : ∑ z ∈ N2, f z ^ 2 ≤ 2 * M * Θ + (M * C1) ^ 2 * ∑ z ∈ N2, h z ^ 2 := by linarith
  have hexp : (2 * M + (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2) * (Θ + ∑ z, H z ^ 2) =
      2 * M * Θ + (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2 * ∑ z, H z ^ 2 +
      2 * M * ∑ z, H z ^ 2 + (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2 * Θ := by ring
  have h1 : 0 ≤ 2 * M * ∑ z, H z ^ 2 := mul_nonneg (by linarith) hH20
  have h2 : 0 ≤ (M * C1 * Ch * ((d : ℝ) + 2)) ^ 2 * Θ := mul_nonneg (sq_nonneg _) hΘ0
  linarith

/-- The proof has exactly the frozen type of the node. -/
example {d : ℕ} (hd : 2 ≤ d) :
    P17EnergyStmt d = type_of% (p17_energy_proof hd) := rfl

end CritFPTAS.SCCutsSparse.N
