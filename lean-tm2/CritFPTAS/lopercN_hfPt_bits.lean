import CritFPTAS.LOPercLemmas

/-!
# loperc node S2 `hfPt_bits` (bits of the certified point)

Frozen statement: `LOPercNodes.lean:344` (`CritFPTAS.LOPerc.hfPt_bits`, v1, sha256 `d8536ef4…`);
design report `formalization/reports/LOPERC-design.md` §3–§4, §13.  `may_assume`: S1 `prm_bits`
(`LOPercNodes.lean:330`) and S2a `stepQ_bits` (`LOPercNodes.lean:399`), each taken as an explicit
hypothesis whose text is the frozen statement verbatim.

Source: COMPUTABLE-SIMPLIFIED §1.2 status, "loop budgets are fixed, and iterates are grid-rounded
with norm `≤ R + Kρ`": every entry of `H_f` is `ε/2`, `0` or a grid point reached by at most `K`
relaxation steps.

## Proof

* **Iterates** (`hfB_relaxQ_iter`, induction on the budget `k`): if `relaxQ … k H₀ = some H` and
  every entry of `H₀` has `|·| ≤ M`, then either `H = H₀`, or every entry of `H` has
  `|·| ≤ M + 3k` and `sizeQ ≤ (size Ng + size ⌈M + 3k⌉₊ + 2)^C` (S2a at each step: an entry
  moves by `≤ 3`, and the new entry's size is bounded through the previous entry's magnitude
  `≤ M + 3k`; the step is taken only when `nrm2 a > 0`, as S2a requires).
* **Start point** `hsPt ε`: entries `ε/2` or `0`, so `|·| ≤ |ε|` and `sizeQ ≤ sizeQ ε + 3`
  (`sizeQ_div_le`, `sizeQ 2 = 3`); this is also the fallback of `hfPt`.
* **Magnitudes to bits** (`hfB_size_ceil_le`): `|ε| ≤ 2^{sizeQ ε}` (`LOT.abs_le_two_pow_sizeQ`),
  `K < 2^{size K}`, so `size ⌈|ε| + 3K⌉₊ ≤ S + 3` when `sizeQ ε, size K ≤ S`.
* **Parameters** (`hfB_prm_facts`): `0 < ρ ≤ 1`, `1 ≤ Ng` from the definitions (the argument of
  `hfS_prm_signs` of the A13 file, copied).  S1 gives `sizeQ ε, size Ng, size K ≤ X^{C₁}`,
  `X = size o + t + ⌈η₀⁻¹⌉₊ + 2 ≥ 2`; then `2X^{C₁} + 5 ≤ 8X^{C₁} ≤ X^{C₁+3}` and the constant is
  `C = (C₁ + 3)(C₂ + 1)`.

Helpers carry the prefix `hfB_` (no clash with other node files in `CritFPTAS.LOPerc.N`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Parameter identities (definitional) and signs -/

section Prm

theorem hfB_c (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : (prmOf o t η₀).c = ((cO o : ℕ) : ℚ) := rfl

theorem hfB_θ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).θ = 1 + 1 / ((t : ℚ) + 1) := rfl

theorem hfB_σ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).σ =
      (prmOf o t η₀).η / (24 * (prmOf o t η₀).c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1)) := rfl

theorem hfB_ε (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ε = (prmOf o t η₀).σ * (prmOf o t η₀).σ := rfl

theorem hfB_B (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).B =
      18 * ((prmOf o t η₀).c * (prmOf o t η₀).c * ((prmOf o t η₀).c * (prmOf o t η₀).c)) := rfl

theorem hfB_lam (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).lam = (prmOf o t η₀).η * (prmOf o t η₀).η / (64 * (prmOf o t η₀).B) := rfl

theorem hfB_ρ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ρ = (prmOf o t η₀).lam * (prmOf o t η₀).ε /
      (2 * (1 + (prmOf o t η₀).θ * (prmOf o t η₀).θ)) := rfl

theorem hfB_R (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).R = 20 * ((t : ℚ) + 1) * ((o.ent.length : ℚ) + 1) * ((o.r : ℚ) + 1) *
      ((prmOf o t η₀).c * (prmOf o t η₀).c) := rfl

theorem hfB_ζ (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).ζ = (prmOf o t η₀).ρ * (prmOf o t η₀).ρ / (16 * (prmOf o t η₀).R) := rfl

theorem hfB_Ng (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) :
    (prmOf o t η₀).Ng =
      ⌈((t : ℚ) * ((nH o : ℕ) : ℚ) * ((nH o : ℕ) : ℚ) + 1) / (prmOf o t η₀).ζ⌉₊ := rfl

theorem hfB_one_le_c (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ) : (1 : ℚ) ≤ (prmOf o t η₀).c := by
  rw [hfB_c]; exact_mod_cast one_le_cO o

/-- **[PROVED] The parameter facts that S2a needs**: `0 < ρ ≤ 1` and `1 ≤ Ng` (the argument of
`hfS_prm_signs` in `lopercN_hf_spec.lean`, copied; that file cannot be imported here). -/
theorem hfB_prm_facts (o : ObjRepT V d) (t : ℕ) {η₀ : ℚ} (hη : 0 < η₀) :
    0 < (prmOf o t η₀).ρ ∧ (prmOf o t η₀).ρ ≤ 1 ∧ 1 ≤ (prmOf o t η₀).Ng := by
  obtain ⟨hη0, -, hη1⟩ := prm_eta o t hη
  obtain ⟨-, hlam1, -, -⟩ := prm_lam o t hη
  have hc1 := hfB_one_le_c o t η₀
  set c := (prmOf o t η₀).c
  set η := (prmOf o t η₀).η
  have ht : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg _
  have hr : (0 : ℚ) ≤ (o.r : ℚ) := Nat.cast_nonneg _
  have hm : (0 : ℚ) ≤ (o.ent.length : ℚ) := Nat.cast_nonneg _
  have hD : (1 : ℚ) ≤ 24 * c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by
    have h1 : (1 : ℚ) ≤ c * ((t : ℚ) + 1) := by nlinarith
    have h2 : (1 : ℚ) ≤ c * ((t : ℚ) + 1) * ((o.r : ℚ) + 1) := by nlinarith
    nlinarith
  have hσpos : 0 < (prmOf o t η₀).σ := by
    rw [hfB_σ]; exact div_pos hη0 (by linarith)
  have hσ1 : (prmOf o t η₀).σ ≤ 1 := by
    rw [hfB_σ, div_le_one (by linarith)]; linarith
  have hεpos : 0 < (prmOf o t η₀).ε := by rw [hfB_ε]; positivity
  have hε1 : (prmOf o t η₀).ε ≤ 1 := by
    rw [hfB_ε]; nlinarith
  have hBpos : 0 < (prmOf o t η₀).B := by rw [hfB_B]; positivity
  have hlampos : 0 < (prmOf o t η₀).lam := by rw [hfB_lam]; positivity
  have hθpos : 0 < (prmOf o t η₀).θ := by rw [hfB_θ]; positivity
  have hρpos : 0 < (prmOf o t η₀).ρ := by rw [hfB_ρ]; positivity
  have hRpos : 0 < (prmOf o t η₀).R := by
    rw [hfB_R]
    have h3 : (1 : ℚ) ≤ c * c := by nlinarith
    positivity
  have hρ1 : (prmOf o t η₀).ρ ≤ 1 := by
    rw [hfB_ρ, div_le_one (by positivity)]
    have : (prmOf o t η₀).lam * (prmOf o t η₀).ε ≤ 1 := by nlinarith
    nlinarith [mul_self_nonneg (prmOf o t η₀).θ]
  have hζpos : 0 < (prmOf o t η₀).ζ := by
    rw [hfB_ζ]; exact div_pos (by positivity) (by linarith)
  refine ⟨hρpos, hρ1, ?_⟩
  rw [hfB_Ng]
  exact Nat.ceil_pos.2 (div_pos (by positivity) hζpos)

end Prm

/-! ## 2. Bit arithmetic -/

section Bits

/-- `sizeQ (q/2) ≤ sizeQ q + 3` (`sizeQ_div_le`, `sizeQ 2 = 3`). -/
theorem hfB_sizeQ_half_le (q : ℚ) : sizeQ (q / 2) ≤ sizeQ q + 3 := by
  have h := sizeQ_div_le q 2
  have h2 : sizeQ (2 : ℚ) = 3 := by decide
  omega

/-- `|q| ≤ 2^{sizeQ q}` in `ℚ` (from `LOT.abs_le_two_pow_sizeQ`, stated in `ℝ`). -/
theorem hfB_abs_le_two_pow (q : ℚ) : |q| ≤ (2 : ℚ) ^ sizeQ q := by
  have h := CritFPTAS.LOT.abs_le_two_pow_sizeQ q
  exact_mod_cast h

/-- **Magnitudes to bits**: if `sizeQ ε ≤ S` and `size K ≤ S` then `size ⌈|ε| + 3K⌉₊ ≤ S + 3`. -/
theorem hfB_size_ceil_le {ε : ℚ} {K S : ℕ} (hε : sizeQ ε ≤ S) (hK : Nat.size K ≤ S) :
    Nat.size ⌈|ε| + 3 * (K : ℚ)⌉₊ ≤ S + 3 := by
  have h1 : |ε| ≤ (2 : ℚ) ^ S :=
    (hfB_abs_le_two_pow ε).trans (pow_le_pow_right₀ (by norm_num) hε)
  have h2 : K < 2 ^ S := Nat.size_le.1 hK
  have h2' : (K : ℚ) ≤ (2 : ℚ) ^ S := by exact_mod_cast h2.le
  have h3 : |ε| + 3 * (K : ℚ) ≤ ((2 ^ (S + 2) : ℕ) : ℚ) := by
    push_cast
    rw [pow_add]
    nlinarith
  have h4 : ⌈|ε| + 3 * (K : ℚ)⌉₊ ≤ 2 ^ (S + 2) := Nat.ceil_le.2 h3
  apply Nat.size_le.2
  calc ⌈|ε| + 3 * (K : ℚ)⌉₊ ≤ 2 ^ (S + 2) := h4
    _ < 2 ^ (S + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The start point: every entry of `hsPt ε` is `ε/2` or `0`, so `|·| ≤ |ε|`. -/
theorem hfB_hsPt_abs_le (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (j : Fin t) (x y : Fin (nH o)) :
    |hsPt o t ε j x y| ≤ |ε| := by
  unfold hsPt
  split_ifs
  · rw [abs_div, abs_two]
    exact div_le_self (abs_nonneg _) (by norm_num)
  · simp

/-- The start point: every entry of `hsPt ε` has `sizeQ ≤ sizeQ ε + 3`. -/
theorem hfB_hsPt_sizeQ_le (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (j : Fin t) (x y : Fin (nH o)) :
    sizeQ (hsPt o t ε j x y) ≤ sizeQ ε + 3 := by
  unfold hsPt
  split_ifs
  · exact hfB_sizeQ_half_le ε
  · have h0 : sizeQ (0 : ℚ) = 1 := by decide
    omega

end Bits

/-! ## 3. Every point returned by the relaxation loop is an iterate -/

section Iter

/-- **[PROVED] The iterates of `relaxQ`** (COMPUTABLE-SIMPLIFIED §1.2 status: "iterates are
grid-rounded with norm `≤ R + Kρ`"): given the one-step bound of S2a (for steps with `nrm2 a > 0`),
a point returned with budget `k` from a start point of entries `|·| ≤ M` is the start point itself,
or has every entry of magnitude `≤ M + 3k` and size `≤ (size Ng + size ⌈M + 3k⌉₊ + 2)^C`. -/
theorem hfB_relaxQ_iter (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng C : ℕ)
    (hstep : ∀ H a : Pt o t, 0 < nrm2 o t a → ∀ j x y,
      |stepQ o t ρ Ng H a j x y| ≤ |H j x y| + 3 ∧
        sizeQ (stepQ o t ρ Ng H a j x y) ≤ (Nat.size Ng + Nat.size ⌈|H j x y|⌉₊ + 2) ^ C) :
    ∀ (k : ℕ) (M : ℚ) (H0 H : Pt o t), (∀ j x y, |H0 j x y| ≤ M) →
      relaxQ o t ε θ' ρ Ng k H0 = some H →
      H = H0 ∨ ∀ j x y, |H j x y| ≤ M + 3 * (k : ℚ) ∧
        sizeQ (H j x y) ≤ (Nat.size Ng + Nat.size ⌈M + 3 * (k : ℚ)⌉₊ + 2) ^ C := by
  intro k
  induction k with
  | zero =>
    intro M H0 H _ h
    simp only [relaxQ] at h
    split at h
    · cases h; exact Or.inl rfl
    · cases h
  | succ k ih =>
    intro M H0 H hH0 h
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    have hk1 : M + 3 + 3 * (k : ℚ) = M + 3 * ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    simp only [relaxQ] at h
    split at h
    · cases h; exact Or.inl rfl
    · rename_i a _
      split_ifs at h with ha
      have hH1 : ∀ j x y, |stepQ o t ρ Ng H0 a j x y| ≤ M + 3 := fun j x y =>
        (hstep H0 a ha j x y).1.trans (by linarith [hH0 j x y])
      have hsz1 : ∀ j x y, sizeQ (stepQ o t ρ Ng H0 a j x y) ≤
          (Nat.size Ng + Nat.size ⌈M + 3 * ((k + 1 : ℕ) : ℚ)⌉₊ + 2) ^ C := by
        intro j x y
        refine (hstep H0 a ha j x y).2.trans (Nat.pow_le_pow_left ?_ _)
        have hc : ⌈|H0 j x y|⌉₊ ≤ ⌈M + 3 * ((k + 1 : ℕ) : ℚ)⌉₊ :=
          Nat.ceil_mono (by push_cast; linarith [hH0 j x y])
        have := Nat.size_le_size hc
        omega
      right
      rcases ih (M + 3) _ H hH1 h with rfl | hb
      · intro j x y
        exact ⟨(hH1 j x y).trans (by push_cast; linarith), hsz1 j x y⟩
      · intro j x y
        refine ⟨(hb j x y).1.trans (le_of_eq hk1), (hb j x y).2.trans (le_of_eq ?_)⟩
        rw [hk1]

end Iter

/-! ## 4. The node -/

/-- **S2. Bits of the certified point, for every objective** (COMPUTABLE-SIMPLIFIED §1.2 status:
"loop budgets are fixed, and iterates are grid-rounded with norm `≤ R + Kρ`"): every entry of `H_f`
is `ε/2`, `0` or on the grid `1/Ng` with magnitude `≤ ε + K(√2ρ + 1)`.  (Conclusion verbatim from
`LOPercNodes.lean:344`, `CritFPTAS.LOPerc.hfPt_bits`; the two hypotheses are verbatim the frozen
S1 `prm_bits`, `LOPercNodes.lean:330`, and S2a `stepQ_bits`, `LOPercNodes.lean:399`.) -/
theorem hfPt_bits_proof
    (H_prm_bits : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      (∀ q ∈ [(prmOf o t η₀).η, (prmOf o t η₀).c, (prmOf o t η₀).θ, (prmOf o t η₀).σ,
          (prmOf o t η₀).ε, (prmOf o t η₀).B, (prmOf o t η₀).lam, (prmOf o t η₀).ρ,
          (prmOf o t η₀).R, (prmOf o t η₀).ζ, (prmOf o t η₀).δb, (prmOf o t η₀).τ,
          (prmOf o t η₀).τa], sizeQ q ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C) ∧
        Nat.size (prmOf o t η₀).Ng ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).K ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C ∧
        Nat.size (prmOf o t η₀).Hb ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C)
    (H_stepQ_bits : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ)
      (H a : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → 0 < nrm2 o t a → ∀ j x y,
        |stepQ o t ρ Ng H a j x y| ≤ |H j x y| + 3 ∧
          sizeQ (stepQ o t ρ Ng H a j x y) ≤ (Nat.size Ng + Nat.size ⌈|H j x y|⌉₊ + 2) ^ C) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (η₀ : ℚ), 0 < η₀ →
      ∀ j a b, sizeQ (hfPt o t (prmOf o t η₀) j a b) ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨C1, hC1⟩ := H_prm_bits
  obtain ⟨C2, hC2⟩ := H_stepQ_bits
  refine ⟨(C1 + 3) * (C2 + 1), ?_⟩
  intro V _ o t η₀ hη j a b
  obtain ⟨hq, hNg, hK, -⟩ := hC1 V o t η₀ hη
  have hε : sizeQ (prmOf o t η₀).ε ≤ (o.size + t + ⌈η₀⁻¹⌉₊ + 2) ^ C1 := hq _ (by simp)
  obtain ⟨hρ0, hρ1, hNg1⟩ := hfB_prm_facts o t hη
  generalize hX : o.size + t + ⌈η₀⁻¹⌉₊ + 2 = X at hε hNg hK ⊢
  have hX2 : 2 ≤ X := by omega
  generalize hS : X ^ C1 = S at hε hNg hK
  have hS1 : 1 ≤ S := hS ▸ Nat.one_le_pow _ _ (by omega)
  have h8 : 8 * S ≤ X ^ (C1 + 3) := by
    rw [pow_add, hS, mul_comm]
    have h3 : 2 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
    exact Nat.mul_le_mul_left _ (by simpa using h3)
  have hCa : X ^ (C1 + 3) ≤ X ^ ((C1 + 3) * (C2 + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hCb : X ^ ((C1 + 3) * C2) ≤ X ^ ((C1 + 3) * (C2 + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  -- the start point (also the fallback of `hfPt`)
  have hs : sizeQ (hsPt o t (prmOf o t η₀).ε j a b) ≤ X ^ ((C1 + 3) * (C2 + 1)) := by
    have := hfB_hsPt_sizeQ_le o t (prmOf o t η₀).ε j a b
    omega
  unfold hfPt
  cases hH : relaxQ o t (prmOf o t η₀).ε ((bisIdx o t (prmOf o t η₀) : ℚ) * (prmOf o t η₀).δb)
      (prmOf o t η₀).ρ (prmOf o t η₀).Ng (prmOf o t η₀).K (hsPt o t (prmOf o t η₀).ε) with
  | none => exact hs
  | some H =>
    show sizeQ (H j a b) ≤ _
    rcases hfB_relaxQ_iter o t _ _ _ _ C2
        (fun H a ha => hC2 V o t _ _ H a hρ0 hρ1 hNg1 ha) _ _ _ _
        (hfB_hsPt_abs_le o t (prmOf o t η₀).ε) hH with rfl | hb
    · exact hs
    · have hc := hfB_size_ceil_le hε hK
      calc sizeQ (H j a b)
          ≤ (Nat.size (prmOf o t η₀).Ng +
              Nat.size ⌈|(prmOf o t η₀).ε| + 3 * ((prmOf o t η₀).K : ℚ)⌉₊ + 2) ^ C2 := (hb j a b).2
        _ ≤ (X ^ (C1 + 3)) ^ C2 := Nat.pow_le_pow_left (by omega) _
        _ = X ^ ((C1 + 3) * C2) := (pow_mul _ _ _).symm
        _ ≤ X ^ ((C1 + 3) * (C2 + 1)) := hCb

end CritFPTAS.LOPerc.N
