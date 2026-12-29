import CritFPTAS.SCZ12

/-!
# SC-Z12 consumer / composition check

Design log: `reports/SCZ12-design.md` §6. Uses only the frozen targets of `SCZ12.lean`.

1. **A concrete read configuration** (two possible reads `a ∈ {0, 1}`, three labels, overlapping
   receptive sets `J 0 = {0,1}`, `J 1 = {1,2}`, charges `1`; counting constant `C = 1`): both source
   counts hold (`hJ2`, `hcount2`), so the law is a probability law (`check_law`), and the exact
   identity gives, with actual emitting labels `D = {1,2}`:
   * read family `R = {0}`: `E = u₀₁` (label `2 ∉ J 0` is not requested, the shared label `1` is);
   * `R = {0,1}`: `E = u₀₁ · (u₁₁ u₁₂)`;
   * `R = ∅`: `E = 1` (every unread trial contributes one);
   and the modulus bound `|Π| ≤ exp(2ε + 2C_ε)` at every outcome.
2. **(R18) shape** (`proof/readout.md:39`: "Use (A20) on the footprints […] and (Z12) on actual
   emissions with small enough modulus overhead. The resulting factors cost `C_ε^k e^{εm/4}` or
   less"): (Z12) at `ε/4`, with `|D| ≤ m` and read charges `Σ_{a∈R} ℓ_a ≤ c·k`, gives
   `|Π| ≤ (e^{C_{ε/4} c})^k e^{εm/4}`; the base depends on `ε, C, c` only.
-/

noncomputable section

namespace CritFPTAS.SC.Z12.Check

open Finset CritFPTAS.SC.Z12

/-- Receptive sets of the two possible reads (overlapping at label `1`). -/
def J2 : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]

/-- Charges. -/
def ℓ2 : Fin 2 → ℕ := fun _ => 1

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

theorem hℓ2 : ∀ a, 1 ≤ ℓ2 a := fun _ => le_rfl

/-- Source count 1 at `C = 1`: `|J_a| ≤ e^{C ℓ_a}`. -/
theorem hJ2 : ∀ a, ((J2 a).card : ℝ) ≤ Real.exp (1 * ℓ2 a) := by
  intro a
  have hc : (J2 a).card = 2 := by fin_cases a <;> rfl
  rw [hc, ℓ2]; push_cast; rw [one_mul]; exact two_le_exp_one

/-- Source count 2 at `C = 1`: at most `e^{Cl}` reads of charge `l` through one label. -/
theorem hcount2 : ∀ (j : Fin 3) (l : ℕ),
    ((univ.filter fun a => j ∈ J2 a ∧ ℓ2 a = l).card : ℝ) ≤ Real.exp (1 * l) := by
  intro j l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : (univ.filter fun a : Fin 2 => j ∈ J2 a ∧ ℓ2 a = 0) = ∅ := by
      ext a; simp [ℓ2]
    rw [this]; simp
  · have h1 : ((univ.filter fun a : Fin 2 => j ∈ J2 a ∧ ℓ2 a = l).card : ℝ) ≤ 2 := by
      have := card_filter_le (univ : Finset (Fin 2)) (fun a => j ∈ J2 a ∧ ℓ2 a = l)
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    refine h1.trans (two_le_exp_one.trans (Real.exp_le_exp.2 ?_))
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith

/-- The law of the concrete configuration is a probability law with success probabilities `p_a`. -/
theorem check_law {ε : ℝ} (hε : 0 < ε) :
    (∀ ω, 0 ≤ law (z12B ε 1) J2 ℓ2 ω) ∧ (∑ ω, law (z12B ε 1) J2 ℓ2 ω = 1) ∧
      ∀ a, ∑ ω : Omega (z12B ε 1) J2 ℓ2 with (ω a).1 = true, law (z12B ε 1) J2 ℓ2 ω =
        z12p (z12B ε 1) 1 :=
  z12_law hε zero_le_one J2 ℓ2 hℓ2

/-- One read (`R = {0}`), emitting labels `D = {1, 2}`: the read recovers exactly `u₀₁`. -/
theorem check_mean_one {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → Fin 3 → ℂ) :
    expect (z12B ε 1) J2 ℓ2 (phaseProd (z12B ε 1) J2 ℓ2 u {1, 2} {0}) = u 0 1 := by
  rw [z12_mean hε zero_le_one J2 ℓ2 hℓ2]
  have : ({1, 2} : Finset (Fin 3)) ∩ J2 0 = {1} := by decide
  simp [this]

/-- Both reads (`R = {0, 1}`), `D = {1, 2}`: `E = u₀₁ · (u₁₁ u₁₂)` (the shared label `1` is
recovered by both reads). -/
theorem check_mean_two {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → Fin 3 → ℂ) :
    expect (z12B ε 1) J2 ℓ2 (phaseProd (z12B ε 1) J2 ℓ2 u {1, 2} {0, 1}) =
      u 0 1 * (u 1 1 * u 1 2) := by
  rw [z12_mean hε zero_le_one J2 ℓ2 hℓ2]
  have h0 : ({1, 2} : Finset (Fin 3)) ∩ J2 0 = {1} := by decide
  have h1 : ({1, 2} : Finset (Fin 3)) ∩ J2 1 = {1, 2} := by decide
  rw [prod_pair (by decide), h0, h1, prod_singleton, prod_pair (by decide)]

/-- No read: every unread trial contributes one in expectation. -/
theorem check_mean_none {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → Fin 3 → ℂ) :
    expect (z12B ε 1) J2 ℓ2 (phaseProd (z12B ε 1) J2 ℓ2 u {1, 2} ∅) = 1 := by
  rw [z12_mean hε zero_le_one J2 ℓ2 hℓ2, prod_empty]

/-- The modulus bound of the concrete configuration, both reads: `|Π| ≤ exp(2ε + 2C_ε)`. -/
theorem check_bound {ε : ℝ} (hε : 0 < ε) (u : Fin 2 → Fin 3 → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1)
    (ω : Omega (z12B ε 1) J2 ℓ2) :
    ‖phaseProd (z12B ε 1) J2 ℓ2 u {1, 2} {0, 1} ω‖ ≤ Real.exp (ε * 2 + z12Ceps ε 1 * 2) := by
  have h := z12_bound hε zero_le_one J2 ℓ2 hℓ2 hJ2 hcount2 u hu {1, 2} {0, 1} ω
  have hD : (({1, 2} : Finset (Fin 3)).card : ℝ) = 2 := by
    rw [card_pair (by decide)]; norm_num
  have hR : ∑ a ∈ ({0, 1} : Finset (Fin 2)), (ℓ2 a : ℝ) = 2 := by
    rw [sum_pair (by decide)]; simp [ℓ2]; norm_num
  rwa [hD, hR] at h

/-- **(R18) shape** (`readout.md:39`): (Z12) at `ε/4` on actual emissions `D` with `|D| ≤ m`, and
read charges `Σ_{a∈R} ℓ_a ≤ c·k`, cost at most `(e^{C_{ε/4} c})^k e^{εm/4}`: a factor `C_ε^k
e^{εm/4}` with base depending only on `ε, C, c`, fixed before the instance. -/
theorem z12_R18_shape {ε C c : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    {A L : Type*} [Fintype A] [DecidableEq A] [DecidableEq L]
    (J : A → Finset L) (ℓ : A → ℕ) (hℓ : ∀ a, 1 ≤ ℓ a)
    (hJ : ∀ a, ((J a).card : ℝ) ≤ Real.exp (C * ℓ a))
    (hcount : ∀ (j : L) (l : ℕ), ((univ.filter fun a => j ∈ J a ∧ ℓ a = l).card : ℝ) ≤
      Real.exp (C * l))
    (u : A → L → ℂ) (hu : ∀ a j, ‖u a j‖ ≤ 1) (D : Finset L) (R : Finset A) {m k : ℕ}
    (hDm : D.card ≤ m) (hRk : ∑ a ∈ R, (ℓ a : ℝ) ≤ c * k) (ω : Omega (z12B (ε / 4) C) J ℓ) :
    ‖phaseProd (z12B (ε / 4) C) J ℓ u D R ω‖ ≤
      Real.exp (z12Ceps (ε / 4) C * c) ^ k * Real.exp (ε * m / 4) := by
  have h := z12_bound (by positivity) hC J ℓ hℓ hJ hcount u hu D R ω
  have hCe : 0 ≤ z12Ceps (ε / 4) C := by
    have hB : 0 ≤ z12B (ε / 4) C := by
      unfold z12B
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have h32 : 0 ≤ Real.log (1 + 32 / (ε / 4)) :=
        Real.log_nonneg (by have : 0 ≤ 32 / (ε / 4) := by positivity
                            linarith)
      linarith
    unfold z12Ceps; linarith
  refine h.trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hD' : (D.card : ℝ) ≤ m := by exact_mod_cast hDm
  have e1 : ε / 4 * D.card ≤ ε * m / 4 := by nlinarith
  have e2 : z12Ceps (ε / 4) C * ∑ a ∈ R, (ℓ a : ℝ) ≤ k * (z12Ceps (ε / 4) C * c) := by
    nlinarith [mul_le_mul_of_nonneg_left hRk hCe]
  linarith

end CritFPTAS.SC.Z12.Check
