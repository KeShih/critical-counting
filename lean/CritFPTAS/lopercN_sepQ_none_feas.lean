import CritFPTAS.LOPercLemmas

/-!
# loperc node A8 `sepQ_none_feas` (certification is sound)

Frozen statement: `LOPercNodes.lean:146` (`CritFPTAS.LOPerc.sepQ_none_feas`, v1, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 8, "(i) **Certifies PSD.** It finishes with pivots `d_k ≥ 0` … Then
`S = L D L^T`"; "Only the certification branch must be exact".

## Proof

`sepQ = none` means the indicator sum `ind = Σ_j negInd(resP j) + Σ_{j,i} negInd(resB j i) + indV`
is `≤ 0`.  Every summand is in `{0, 1}`, hence `0`: every `ldlQ` result is `.psd` and `indV = 0`.
`ldlQ_posSemidef_iff` (klakitDefsLA) on the symmetric `symQ S` gives `Matrix.PosSemidef` of the
real cast; the real quadratic form of `symQ S` equals that of `S` (`sepNF_qf_symQ`).  The cast
lemmas `sepNF_ptR_eq_map`, `sepNF_gR_ptR`, `sepNF_sR_ptR`, `sepNF_valR_ptR` identify the real
objects of `RegFeas` with the casts of the rational ones (`vmatR = cast vmat`).  `indV = 0` gives
`θ' ≤ valq`.  Helpers carry the prefix `sepNF_` (no clash with other node files in
`CritFPTAS.LOPerc.N`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## Indicators -/

/-- The violation indicator of an `ldlQ` result is nonnegative. -/
theorem sepNF_negInd_nonneg {n : ℕ} (r : LDLRes n) : 0 ≤ negInd r := by
  cases r <;> simp [negInd]

/-- A zero violation indicator means the decomposition succeeded. -/
theorem sepNF_isPsd_of_negInd_eq_zero {n : ℕ} {r : LDLRes n} (h : negInd r = 0) :
    r.isPsd = true := by
  cases r with
  | psd L D => rfl
  | neg x => simp [negInd] at h

/-- The value indicator is nonnegative. -/
theorem sepNF_indV_nonneg (o : ObjRepT V d) (t : ℕ) (θ' : ℚ) (H : Pt o t) :
    0 ≤ indV o t θ' H := by
  unfold indV; split_ifs <;> norm_num

/-- A zero value indicator means the value test passed. -/
theorem sepNF_le_valq_of_indV_eq_zero {o : ObjRepT V d} {t : ℕ} {θ' : ℚ} {H : Pt o t}
    (h : indV o t θ' H = 0) : θ' ≤ valq o t H := by
  unfold indV at h
  split_ifs at h with hv
  · norm_num at h
  · exact not_lt.1 hv

/-! ## Symmetrization and the real PSD cone -/

/-- `symQ S` is symmetric. -/
theorem sepNF_symQ_symm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) :
    ∀ i j, symQ S i j = symQ S j i := by
  intro i j; simp only [symQ, add_comm]

/-- A real quadratic form as a double sum. -/
theorem sepNF_qf_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ a, ∑ b, x a * M a b * x b := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The symmetrization keeps the real quadratic form.** -/
theorem sepNF_qf_symQ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((symQ S).map (fun q : ℚ => (q : ℝ)) *ᵥ x) =
      x ⬝ᵥ (S.map (fun q : ℚ => (q : ℝ)) *ᵥ x) := by
  rw [sepNF_qf_eq_sum, sepNF_qf_eq_sum]
  simp only [Matrix.map_apply, symQ]
  push_cast
  have hswap : ∑ a, ∑ b, x a * (S b a : ℝ) * x b = ∑ a, ∑ b, x a * (S a b : ℝ) * x b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hsplit : ∑ a, ∑ b, x a * (((S a b : ℝ) + (S b a : ℝ)) / 2) * x b =
      (∑ a, ∑ b, x a * (S a b : ℝ) * x b + ∑ a, ∑ b, x a * (S b a : ℝ) * x b) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit, hswap]
  ring

/-- **A successful `ldlQ` of `symQ S` certifies the real quadratic form of `S`.** -/
theorem sepNF_qpsd_of_ldlQ_symQ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ}
    (h : (ldlQ n (symQ S)).isPsd = true) : QPSD (S.map (fun q : ℚ => (q : ℝ))) := by
  intro x
  have hp := (ldlQ_posSemidef_iff (sepNF_symQ_symm S)).1 h
  have hx := (posSemidef_iff_dotProduct_mulVec.1 hp).2 x
  rw [← sepNF_qf_symQ]
  simpa using hx

/-! ## Cast lemmas -/

/-- The real image of a rational point, slot by slot. -/
theorem sepNF_ptR_eq_map (o : ObjRepT V d) (t : ℕ) (H : Pt o t) (j : Fin t) :
    ptR H j = (H j).map (fun q : ℚ => (q : ℝ)) := by
  ext a b; rfl

/-- **`G_j` commutes with the cast.** -/
theorem sepNF_gR_ptR (o : ObjRepT V d) (t : ℕ) (H : Pt o t) (k : ℕ) :
    gR o t (ptR H) k = (gq o t H k).map (fun q : ℚ => (q : ℝ)) := by
  cases k with
  | zero =>
    ext p p'
    show (o.f p : ℝ) * (o.f p' : ℝ) = ((o.f p * o.f p' : ℚ) : ℝ)
    push_cast; rfl
  | succ k =>
    by_cases hk : k < t
    · have e1 : gR o t (ptR H) (k + 1) =
          fun p p' => ∑ a, vmatR o k p a * ∑ b, ptR H ⟨k, hk⟩ a b * vmatR o k p' b := by
        simp only [gR, hk, ↓reduceDIte]; rfl
      have e2 : gq o t H (k + 1) = congrV o k (H ⟨k, hk⟩) := by
        simp only [gq, hk, ↓reduceDIte]
      rw [e1, e2]
      ext p p'
      simp only [Matrix.map_apply, congrV, vmatR, ptR]
      push_cast; rfl
    · simp [gR, gq, hk]

/-- **`S_{j,i}` commutes with the cast.** -/
theorem sepNF_sR_ptR (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (H : Pt o t) (j : Fin t)
    (i : Fin o.ent.length) :
    sR o t (ε : ℝ) (ptR H) j i = (smat o t ε H j i).map (fun q : ℚ => (q : ℝ)) := by
  ext q q'
  simp only [sR, smat, sepNF_gR_ptR, Matrix.map_apply, blkR, blk, ptR, Fin.val_inj]
  push_cast
  split_ifs <;> simp

/-- **The value commutes with the cast.** -/
theorem sepNF_valR_ptR (o : ObjRepT V d) (t : ℕ) (H : Pt o t) :
    valR o t (ptR H) = ((valq o t H : ℚ) : ℝ) := by
  simp only [valR, valq, sepNF_gR_ptR, Matrix.map_apply]
  push_cast
  rfl

/-! ## The node -/

/-- **A8 [PROVED]. Certification is sound** (learner.md Lemma 8: "(i) **Certifies PSD.** It
finishes with pivots `d_k ≥ 0` … Then `S = L D L^T`"; "Only the certification branch must be
exact").  Statement verbatim from `LOPercNodes.lean:146`. -/
theorem sepQ_none_feas_proof (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
    (h : sepQ o t ε θ' H = none) : RegFeas o t ε θ' (ptR H) := by
  unfold sepQ at h
  simp only at h
  split_ifs at h with hpos
  have hP : ∀ j ∈ (Finset.univ : Finset (Fin t)), 0 ≤ negInd (resP o t H j) :=
    fun j _ => sepNF_negInd_nonneg _
  have hB : ∀ j ∈ (Finset.univ : Finset (Fin t)),
      0 ≤ ∑ i, negInd (resB o t ε H j i) :=
    fun j _ => Finset.sum_nonneg fun i _ => sepNF_negInd_nonneg _
  have hV := sepNF_indV_nonneg o t θ' H
  have sP := Finset.sum_nonneg hP
  have sB := Finset.sum_nonneg hB
  have hle : (∑ j, negInd (resP o t H j)) + (∑ j, ∑ i, negInd (resB o t ε H j i)) +
      indV o t θ' H ≤ 0 := not_lt.1 hpos
  have eP : ∑ j, negInd (resP o t H j) = 0 := by linarith
  have eB : ∑ j, ∑ i, negInd (resB o t ε H j i) = 0 := by linarith
  have eV : indV o t θ' H = 0 := by linarith
  have eP' := (Finset.sum_eq_zero_iff_of_nonneg hP).1 eP
  have eB' := (Finset.sum_eq_zero_iff_of_nonneg hB).1 eB
  refine ⟨fun j => ?_, fun j i => ?_, ?_⟩
  · rw [sepNF_ptR_eq_map]
    exact sepNF_qpsd_of_ldlQ_symQ (sepNF_isPsd_of_negInd_eq_zero (eP' j (Finset.mem_univ _)))
  · rw [sepNF_sR_ptR]
    have e1 := eB' j (Finset.mem_univ _)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sepNF_negInd_nonneg _).1 e1 i
      (Finset.mem_univ _)
    exact sepNF_qpsd_of_ldlQ_symQ (sepNF_isPsd_of_negInd_eq_zero e2)
  · rw [sepNF_valR_ptR]
    exact_mod_cast sepNF_le_valq_of_indV_eq_zero eV

/-- Alias of `sepQ_none_feas_proof` under the node name (for the assembly file). -/
theorem sepQ_none_feas (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
    (h : sepQ o t ε θ' H = none) : RegFeas o t ε θ' (ptR H) :=
  sepQ_none_feas_proof o t ε θ' H h

end CritFPTAS.LOPerc.N
