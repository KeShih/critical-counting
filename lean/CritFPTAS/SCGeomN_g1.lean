import CritFPTAS.SCGeomDefs

/-!
# SC-GEOMETRY node proofs: (G1) (`g1_cap_arith`, `g1_dneg`, `g1_label_col`)

Obligation `scgeom`; frozen statements in `SCGeomNodes.lean` (design log
`formalization/reports/SCGEOM-design.md` §5). Each theorem here has **exactly** the frozen type, in the
namespace `CritFPTAS.SCGeom.N`. Sorry-free.

Reused: `Nat.find_spec`, `ENat.recTopCoe`, `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.le_of_mul_le_mul_left`,
`Finset.card_le_card`, `Finset.card_biUnion_le`, `Finset.card_sigma`, `Finset.mem_sigma` (Mathlib);
`dneg_log_nat`, `mem_armsTo` (`SCGeomDefs`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom.N

open Finset CritFPTAS.SCGen CritFPTAS.SCGeom
open CritFPTAS.SC.Phi.Filter (FGeom)

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem g1_cap_arith (X : FGeom V) {Cm Cdisp r i : ℕ} (hCm : 1 ≤ Cm)
    (hi : i ∈ Jcap X Cm Cdisp r) :
    ((2 * hG1 Cm Cdisp r + 1 : ℕ) : ℕ∞) ≤ SC.Phi.Geo3.aMinus X.G X.v i := by
  classical
  unfold Jcap at hi
  rw [mem_filter] at hi
  obtain ⟨-, hcap⟩ := hi
  unfold SC.Phi.Geo3.capHi Probe3LEVELS.capH at hcap
  have hge1 : (1 : ℕ∞) ≤ SC.Phi.Geo3.aMinus X.G X.v i := by
    unfold SC.Phi.Geo3.aMinus SC.Phi.Geo3.aOf
    split_ifs with h
    · exact_mod_cast (Nat.find_spec h).1
    · exact le_top
  generalize SC.Phi.Geo3.aMinus X.G X.v i = a at hcap hge1 ⊢
  induction a using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have hn1 : 1 ≤ n := by exact_mod_cast hge1
    have hc : r - Cdisp ≤ Cm * (1 + n) := by
      have h' : ((r - Cdisp : ℕ) : ℕ∞) ≤ ((Cm * (1 + n) : ℕ) : ℕ∞) := by
        push_cast; exact hcap
      exact_mod_cast h'
    norm_cast
    unfold hG1
    set q := r / (4 * Cm) with hq
    by_cases hsmall : q ≤ Cdisp + 2
    · have : q - (Cdisp + 2) = 0 := Nat.sub_eq_zero_of_le hsmall
      omega
    · push_neg at hsmall
      have hdm : 4 * Cm * q ≤ r := by rw [hq]; exact Nat.mul_div_le r (4 * Cm)
      have hPq : q ≤ Cm * q := Nat.le_mul_of_pos_left q (by omega)
      have h2 : Cm * (2 * (q - (Cdisp + 2)) + 2) ≤ Cm * (2 * q) :=
        Nat.mul_le_mul_left Cm (by omega)
      have h3 : Cm * (2 * q) = 2 * (Cm * q) := by ring
      have h4 : 4 * Cm * q = 4 * (Cm * q) := by ring
      generalize Cm * q = P at hPq h3 h4
      have h5 : Cm * (2 * (q - (Cdisp + 2)) + 2) ≤ Cm * (1 + n) := by omega
      have h6 := Nat.le_of_mul_le_mul_left h5 (by omega : 0 < Cm)
      omega

end

theorem g1_dneg {d : ℕ} (hd : 2 ≤ d) {Cm : ℕ} (hCm : 1 ≤ Cm) (Cdisp r : ℕ) :
    ((d : ℝ)⁻¹) ^ hG1 Cm Cdisp r ≤
      (d : ℝ) ^ (Cdisp + 3) * dneg (Real.log d) (gammaG1 Cm * r) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (Nat.one_le_cast.2 (by omega))
  rw [← dneg_log_nat (by omega) (hG1 Cm Cdisp r)]
  have hpow : (d : ℝ) ^ (Cdisp + 3) = Real.exp (((Cdisp + 3 : ℕ) : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd0]
  rw [hpow]
  unfold dneg
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  -- the integer part: `hG1 ≥ r/(4C₋) − (Cdisp+3)`
  have hpos : 0 < 4 * Cm := by omega
  have hlt : r < 4 * Cm * (r / (4 * Cm) + 1) := by
    have h1 := Nat.div_add_mod r (4 * Cm)
    have h2 := Nat.mod_lt r hpos
    rw [Nat.mul_add, Nat.mul_one]
    generalize 4 * Cm * (r / (4 * Cm)) = P at h1 ⊢
    omega
  have hh : r / (4 * Cm) ≤ hG1 Cm Cdisp r + (Cdisp + 2) := by unfold hG1; omega
  have hCmR : (0 : ℝ) < 4 * (Cm : ℝ) := by
    have : (1 : ℝ) ≤ Cm := by exact_mod_cast hCm
    linarith
  have hltR : (r : ℝ) < 4 * (Cm : ℝ) * (((r / (4 * Cm) : ℕ) : ℝ) + 1) := by
    exact_mod_cast hlt
  have hhR : ((r / (4 * Cm) : ℕ) : ℝ) ≤ (hG1 Cm Cdisp r : ℝ) + ((Cdisp : ℝ) + 2) := by
    exact_mod_cast hh
  have hγr : gammaG1 Cm * r = (r : ℝ) / (4 * (Cm : ℝ)) := by
    unfold gammaG1; field_simp
  have hdiv : (r : ℝ) / (4 * (Cm : ℝ)) < ((r / (4 * Cm) : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hCmR]; linarith
  have key : gammaG1 Cm * r - ((Cdisp + 3 : ℕ) : ℝ) ≤ (hG1 Cm Cdisp r : ℝ) := by
    rw [hγr]; push_cast; linarith
  have := mul_le_mul_of_nonneg_right key hlog
  push_cast at this ⊢
  nlinarith

section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem g1_label_col (X : FGeom V) [DecidableRel X.G.Adj] {d Cm Cdisp r : ℕ} {Λ : Type}
    [Fintype Λ] (μ : Λ → ℝ) (ipos : Λ → ℕ) (arm : Λ → List V) {Cμ : ℝ} (hCμ : 0 ≤ Cμ) (Km : ℕ)
    (harm : ∀ ℓ, SC.Hrel.IsArm X (ipos ℓ) (arm ℓ) ∧ (arm ℓ).length = r + 1)
    (hcap : ∀ ℓ, ipos ℓ ∈ Jcap X Cm Cdisp r)
    (hμ0 : ∀ ℓ, 0 ≤ μ ℓ) (hμ : ∀ ℓ, μ ℓ ≤ Cμ * SC.Phi.Geo3.geoMass d r)
    (hmult : ∀ (i : ℕ) (a : List V), (univ.filter (fun ℓ => ipos ℓ = i ∧ arm ℓ = a)).card ≤ Km)
    (z : V) :
    ∑ ℓ ∈ univ.filter (fun ℓ => (arm ℓ).getLast? = some z), μ ℓ ≤
      Cμ * Km * ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z := by
  classical
  set S := univ.filter (fun ℓ => (arm ℓ).getLast? = some z) with hSdef
  set g := SC.Phi.Geo3.geoMass d r with hg
  have hg0 : 0 ≤ g := by rw [hg]; unfold SC.Phi.Geo3.geoMass; positivity
  set Sig := (Jcap X Cm Cdisp r).sigma (fun i => armsTo X i r z) with hSig
  have hsub : S ⊆ Sig.biUnion (fun p => univ.filter (fun ℓ => ipos ℓ = p.1 ∧ arm ℓ = p.2)) := by
    intro ℓ hℓ
    rw [mem_biUnion]
    refine ⟨⟨ipos ℓ, arm ℓ⟩, ?_, ?_⟩
    · rw [hSig, mem_sigma]
      exact ⟨hcap ℓ, (mem_armsTo X).2 ⟨(harm ℓ).1, (harm ℓ).2, (mem_filter.1 hℓ).2⟩⟩
    · simp
  have hcard : S.card ≤ Km * Sig.card := by
    calc S.card ≤ (Sig.biUnion (fun p => univ.filter
          (fun ℓ => ipos ℓ = p.1 ∧ arm ℓ = p.2))).card := card_le_card hsub
      _ ≤ ∑ p ∈ Sig, (univ.filter (fun ℓ => ipos ℓ = p.1 ∧ arm ℓ = p.2)).card :=
          card_biUnion_le
      _ ≤ ∑ p ∈ Sig, Km := sum_le_sum fun p _ => hmult p.1 p.2
      _ = Km * Sig.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcardR : (S.card : ℝ) ≤ (Km : ℝ) * (Sig.card : ℝ) := by exact_mod_cast hcard
  have hSigR : (Sig.card : ℝ) = ∑ i ∈ Jcap X Cm Cdisp r, ((armsTo X i r z).card : ℝ) := by
    rw [hSig, card_sigma]; push_cast; rfl
  have hT : ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z =
      g * ∑ i ∈ Jcap X Cm Cdisp r, ((armsTo X i r z).card : ℝ) := by
    rw [mul_sum]; rfl
  calc ∑ ℓ ∈ S, μ ℓ ≤ ∑ ℓ ∈ S, Cμ * g := sum_le_sum fun ℓ _ => hμ ℓ
    _ = (S.card : ℝ) * (Cμ * g) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Km : ℝ) * (Sig.card : ℝ)) * (Cμ * g) :=
        mul_le_mul_of_nonneg_right hcardR (mul_nonneg hCμ hg0)
    _ = Cμ * Km * ∑ i ∈ Jcap X Cm Cdisp r, armT X d i r z := by rw [hT, hSigR]; ring

end

end CritFPTAS.SCGeom.N
