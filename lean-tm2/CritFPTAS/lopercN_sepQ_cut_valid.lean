import CritFPTAS.LOPercLemmas

/-!
# loperc node A9 `sepQ_cut_valid` (the cut is valid)

Frozen statement: `LOPercNodes.lean:155` (`CritFPTAS.LOPerc.sepQ_cut_valid`, v1, sha256
`d8536ef4…`); design report `formalization/reports/LOPERC-design.md` §3–§4.  `may_assume`: none.

Source: learner.md Lemma 8, "For Lemma 7 a cut only has to be **valid**, and `x^T S(H) x ≥ 0` is
valid on `Ω` for *any* `x`. … `g(H) = x^T S_{j,i}(H) x` is affine in `H`"; judgment call J3 (the
sum of the cuts of all violated constraints is valid).

## Proof

Three affine identities, for every real point `X` (`§2`):
* `⟨cutP j y, X⟩ = yᵀ X_j y` (`frob_cutP`);
* `yᵀ S_{j,i}(X) y = ⟨cutB j i y, X⟩ + ε‖y‖² + [j = 0] yᵀ f fᵀ y` (`qf_sR`, via `qf_gR` for the
  `G_j` part, `qf_congr` for `yᵀ V M Vᵀ y`, and `qf_blk` for the diagonal block, reindexed by
  `finProdFinEquiv`);
* `valR(X) = ⟨cutV, X⟩ + [t = 0] eᵀ f fᵀ e` (`valR_eq_frob`).
The constants do not depend on `X`.  For a violated constraint, `ldlQ_witness` on the symmetrized
matrix (`qf_symQ`: same quadratic form) gives a strictly negative form at `H` (cast to `ℝ`:
`qf_cast`, `smat_cast`, `valq_cast`), and `RegFeas` gives a nonnegative one at `Y`; a satisfied
constraint contributes the zero cut (`negVec (.psd …) = 0`, `indV = 0`).  The Frobenius pairing is
linear in its first argument (`frob_out`), so `⟨a, H⟩ − ⟨a, Y⟩` is a sum of non-positive terms;
`0 < ind` makes one term strictly negative (`§4`, `§5`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc

/-! Helper lemmas of node A9 live in the sub-namespace `A9` (no clash with other node files). -/

namespace A9

variable {V : Type} [DecidableEq V] {d : ℕ}

/-! ## 1. Linearity of the Frobenius pairing in its first argument -/

theorem frob_add {o : ObjRepT V d} {t : ℕ} (X₁ X₂ Y : PtR o t) :
    frob (X₁ + X₂) Y = frob X₁ Y + frob X₂ Y := by
  simp only [frob, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frob_zero {o : ObjRepT V d} {t : ℕ} (Y : PtR o t) : frob (0 : PtR o t) Y = 0 := by
  simp [frob]

theorem frob_smul {o : ObjRepT V d} {t : ℕ} (c : ℝ) (X Y : PtR o t) :
    frob (c • X) Y = c * frob X Y := by
  simp only [frob, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem frob_sum {o : ObjRepT V d} {t : ℕ} {ι : Type*} (s : Finset ι) (X : ι → PtR o t)
    (Y : PtR o t) : frob (∑ k ∈ s, X k) Y = ∑ k ∈ s, frob (X k) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, frob_add, ih]

/-! ## 2. Quadratic forms -/

/-- Real coordinates of a rational vector. -/
noncomputable def vR {n : ℕ} (y : Fin n → ℚ) : Fin n → ℝ := fun k => (y k : ℝ)

/-- The quadratic form of a congruence `W M Wᵀ`. -/
theorem qf_congr {r N : ℕ} (W : Matrix (Fin r) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin r → ℝ) :
    z ⬝ᵥ ((fun p p' => ∑ a, W p a * ∑ b, M a b * W p' b : Matrix (Fin r) (Fin r) ℝ) *ᵥ z) =
      ∑ a, ∑ b, ((∑ p, W p a * z p) * (∑ p, W p b * z p)) * M a b := by
  have hW : (fun p p' => ∑ a, W p a * ∑ b, M a b * W p' b : Matrix (Fin r) (Fin r) ℝ) =
      W * (M * Wᵀ) := by
    ext p p'; simp [Matrix.mul_apply]
  rw [hW, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [transpose_apply]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The cut of `H_j ⪰ 0`: `⟨y yᵀ e_j, X⟩ = yᵀ X_j y`. -/
theorem frob_cutP (o : ObjRepT V d) (t : ℕ) (j : Fin t) (y : Fin (nH o) → ℚ) (X : PtR o t) :
    frob (ptR (cutP o t j y)) X = vR y ⬝ᵥ (X j *ᵥ vR y) := by
  unfold frob
  rw [Fintype.sum_eq_single j]
  · simp only [ptR, cutP, outerQ, vR, dotProduct, mulVec, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · intro j' hj'
    have : (j' : ℕ) ≠ j := fun h => hj' (Fin.ext h)
    simp [ptR, cutP, this]

theorem divNat_fpfe {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).divNat = p.1 := by
  have h := finProdFinEquiv.symm_apply_apply p
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.fst h

theorem modNat_fpfe {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).modNat = p.2 := by
  have h := finProdFinEquiv.symm_apply_apply p
  rw [finProdFinEquiv_symm_apply] at h
  exact congrArg Prod.snd h

/-- The block cut: `⟨(e_i⊗y)(e_i⊗y)ᵀ, M⟩ = yᵀ M[i,i] y`. -/
theorem qf_blk (o : ObjRepT V d) (M : Matrix (Fin (nH o)) (Fin (nH o)) ℝ) (i : Fin o.ent.length)
    (y : Fin o.r → ℚ) :
    ∑ a, ∑ b, ((blkOuter o i y a b : ℚ) : ℝ) * M a b = vR y ⬝ᵥ (blkR o M i *ᵥ vR y) := by
  have key : ∀ F : Fin (nH o) → ℝ, ∑ a, F a =
      ∑ i' : Fin o.ent.length, ∑ q : Fin o.r, F (finProdFinEquiv (i', q)) := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp finProdFinEquiv F).symm
  rw [key]
  simp_rw [key]
  simp only [blkOuter, divNat_fpfe, modNat_fpfe, blkR, vR, dotProduct, mulVec, Finset.mul_sum]
  rw [Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun q' _ => ?_
      simp only [and_self, if_true]
      push_cast
      ring
    · intro i'' hi''
      simp [hi'']
  · intro i' hi'
    simp [hi']

/-- The `G_k` part: `yᵀ G_k(X) y` is the pairing with the gradient
`(V_{k−1}ᵀy)(V_{k−1}ᵀy)ᵀ` in slot `k − 1`, plus the constant `yᵀ f fᵀ y` when `k = 0`. -/
theorem qf_gR (o : ObjRepT V d) (t : ℕ) (k : ℕ) (y : Fin o.r → ℚ) (X : PtR o t) :
    vR y ⬝ᵥ (gR o t X k *ᵥ vR y) =
      (∑ j' : Fin t, ∑ a, ∑ b,
          ((if (j' : ℕ) + 1 = k then outerQ (vtq o j' y) a b else 0 : ℚ) : ℝ) * X j' a b) +
        if k = 0 then vR y ⬝ᵥ ((fun p p' => (o.f p : ℝ) * o.f p') *ᵥ vR y) else 0 := by
  cases k with
  | zero =>
    simp [gR]
  | succ k =>
    by_cases hk : k < t
    · rw [Fintype.sum_eq_single ⟨k, hk⟩]
      · have hg : gR o t X (k + 1) = fun p p' =>
            ∑ a, vmatR o k p a * ∑ b, X ⟨k, hk⟩ a b * vmatR o k p' b := by
          rw [gR]; exact dif_pos hk
        rw [hg, qf_congr, if_neg (Nat.succ_ne_zero k), add_zero]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [if_true, outerQ, vtq, vmatR, vR]
        push_cast
        rfl
      · intro j' hj'
        have : (j' : ℕ) ≠ k := fun h => hj' (Fin.ext h)
        simp [this]
    · have h0 : gR o t X (k + 1) = 0 := by simp [gR, hk]
      rw [h0]
      have : ∀ j' : Fin t, (j' : ℕ) ≠ k := fun j' h => hk (h ▸ j'.2)
      simp [this]

/-- The cut of `S_{j,i} ⪰ 0`, split into its two slots. -/
theorem frob_cutB (o : ObjRepT V d) (t : ℕ) (j : Fin t) (i : Fin o.ent.length) (y : Fin o.r → ℚ)
    (X : PtR o t) :
    frob (ptR (cutB o t j i y)) X =
      (∑ j' : Fin t, ∑ a, ∑ b,
          ((if (j' : ℕ) + 1 = (j : ℕ) then outerQ (vtq o j' y) a b else 0 : ℚ) : ℝ) * X j' a b) -
        vR y ⬝ᵥ (blkR o (X j) i *ᵥ vR y) := by
  unfold frob
  simp only [ptR, cutB, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_eq_single j]
  · simp only [if_true]
    exact qf_blk o (X j) i y
  · intro j' hj'
    have : (j' : ℕ) ≠ j := fun h => hj' (Fin.ext h)
    simp [this]

/-- **Affine identity for `S_{j,i}`**: `yᵀ S_{j,i}(X) y = ⟨cutB, X⟩ + ε‖y‖² + [j = 0] (fᵀy)²`. -/
theorem qf_sR (o : ObjRepT V d) (t : ℕ) (ε : ℝ) (j : Fin t) (i : Fin o.ent.length)
    (y : Fin o.r → ℚ) (X : PtR o t) :
    vR y ⬝ᵥ (sR o t ε X j i *ᵥ vR y) =
      frob (ptR (cutB o t j i y)) X + (ε * (vR y ⬝ᵥ vR y) +
        if (j : ℕ) = 0 then vR y ⬝ᵥ ((fun p p' => (o.f p : ℝ) * o.f p') *ᵥ vR y) else 0) := by
  have hs : sR o t ε X j i =
      gR o t X j + ε • (1 : Matrix (Fin o.r) (Fin o.r) ℝ) - blkR o (X j) i := by
    ext q q'
    simp [sR, Matrix.one_apply]
  rw [hs, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, qf_gR, frob_cutB]
  ring

/-- **Affine identity for the value**: `valR(X) = ⟨cutV, X⟩ + [t = 0] (eᵀf)²`. -/
theorem valR_eq_frob (o : ObjRepT V d) (t : ℕ) (X : PtR o t) :
    valR o t X = frob (ptR (cutV o t)) X +
      if t = 0 then vR o.e ⬝ᵥ ((fun p p' => (o.f p : ℝ) * o.f p') *ᵥ vR o.e) else 0 := by
  have hv : valR o t X = vR o.e ⬝ᵥ (gR o t X t *ᵥ vR o.e) := by
    simp [valR, dotProduct, mulVec, vR]
  rw [hv, qf_gR]
  rfl

/-! ## 3. Rational quadratic forms and casts -/

theorem symQ_symm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) : ∀ a b, symQ S a b = symQ S b a := by
  intro a b; simp only [symQ]; ring

theorem qf_symQ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    x ⬝ᵥ (symQ S *ᵥ x) = x ⬝ᵥ (S *ᵥ x) := by
  have hS : symQ S = (1 / 2 : ℚ) • (S + Sᵀ) := by
    ext a b; simp [symQ]; ring
  have hT : x ⬝ᵥ (Sᵀ *ᵥ x) = x ⬝ᵥ (S *ᵥ x) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [hS, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT,
    smul_eq_mul]
  ring

theorem qf_cast {n : ℕ} (S : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℚ) :
    ((x ⬝ᵥ (S *ᵥ x) : ℚ) : ℝ) = vR x ⬝ᵥ ((fun a b => (S a b : ℝ)) *ᵥ vR x) := by
  simp only [dotProduct, mulVec, vR]
  push_cast
  rfl

theorem gq_cast (o : ObjRepT V d) (t : ℕ) (H : Pt o t) (k : ℕ) (p p' : Fin o.r) :
    ((gq o t H k p p' : ℚ) : ℝ) = gR o t (ptR H) k p p' := by
  cases k with
  | zero => simp [gq, gR]
  | succ k =>
    by_cases hk : k < t
    · have hg : gR o t (ptR H) (k + 1) = fun p p' =>
          ∑ a, vmatR o k p a * ∑ b, ptR H ⟨k, hk⟩ a b * vmatR o k p' b := by
        rw [gR]; exact dif_pos hk
      rw [hg]
      simp only [gq, dif_pos hk, congrV, vmatR, ptR]
      push_cast
      rfl
    · simp [gq, gR, hk]

theorem smat_cast (o : ObjRepT V d) (t : ℕ) (ε : ℚ) (H : Pt o t) (j : Fin t)
    (i : Fin o.ent.length) :
    (fun q q' => ((smat o t ε H j i q q' : ℚ) : ℝ)) = sR o t (ε : ℝ) (ptR H) j i := by
  funext q q'
  simp only [smat, sR, blk, blkR, ptR, Rat.cast_sub, Rat.cast_add, gq_cast, Fin.val_inj]
  congr 2
  split_ifs <;> simp

theorem valq_cast (o : ObjRepT V d) (t : ℕ) (H : Pt o t) :
    ((valq o t H : ℚ) : ℝ) = valR o t (ptR H) := by
  simp only [valq, valR]
  push_cast
  simp only [gq_cast]

/-! ## 4. Each constraint's cut is weakly valid, strictly when the constraint is violated -/

theorem vR_zero {n : ℕ} : vR (fun _ : Fin n => (0 : ℚ)) = 0 := by
  funext k; simp [vR]

theorem term_P (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) (Y : PtR o t)
    (hY : RegFeas o t ε θ' Y) (j : Fin t) :
    frob (ptR (cutP o t j (negVec (resP o t H j)))) (ptR H) ≤
        frob (ptR (cutP o t j (negVec (resP o t H j)))) Y ∧
      (negInd (resP o t H j) ≠ 0 →
        frob (ptR (cutP o t j (negVec (resP o t H j)))) (ptR H) <
          frob (ptR (cutP o t j (negVec (resP o t H j)))) Y) := by
  rw [frob_cutP, frob_cutP]
  cases hr : resP o t H j with
  | psd L D =>
    simp only [negVec, negInd, vR_zero, zero_dotProduct]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | neg x =>
    have hr' : ldlQ (nH o) (symQ (H j)) = .neg x := hr
    have hw := ldlQ_witness (symQ_symm (H j)) hr'
    rw [qf_symQ] at hw
    have hlt : vR x ⬝ᵥ (ptR H j *ᵥ vR x) < 0 := by
      have hc := qf_cast (H j) x
      have : ((x ⬝ᵥ (H j *ᵥ x) : ℚ) : ℝ) < 0 := by exact_mod_cast hw
      rw [hc] at this
      exact this
    have hge := hY.1 j (vR x)
    simp only [negVec]
    exact ⟨by linarith, fun _ => by linarith⟩

theorem term_B (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) (Y : PtR o t)
    (hY : RegFeas o t ε θ' Y) (j : Fin t) (i : Fin o.ent.length) :
    frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) (ptR H) ≤
        frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) Y ∧
      (negInd (resB o t ε H j i) ≠ 0 →
        frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) (ptR H) <
          frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) Y) := by
  cases hr : resB o t ε H j i with
  | psd L D =>
    have h0 : ∀ X : PtR o t, frob (ptR (cutB o t j i (fun _ => 0))) X = 0 := by
      intro X
      have h := qf_sR o t (ε : ℝ) j i (fun _ => 0) X
      simp only [vR_zero, zero_dotProduct, dotProduct_zero, mul_zero, ite_self, add_zero] at h
      linarith
    simp only [negVec, negInd, h0]
    exact ⟨le_rfl, fun h => absurd rfl h⟩
  | neg y =>
    have hr' : ldlQ o.r (symQ (smat o t ε H j i)) = .neg y := hr
    have hw := ldlQ_witness (symQ_symm _) hr'
    rw [qf_symQ] at hw
    have hlt : vR y ⬝ᵥ (sR o t (ε : ℝ) (ptR H) j i *ᵥ vR y) < 0 := by
      have hc := qf_cast (smat o t ε H j i) y
      have : ((y ⬝ᵥ (smat o t ε H j i *ᵥ y) : ℚ) : ℝ) < 0 := by exact_mod_cast hw
      rw [hc, smat_cast] at this
      exact this
    have hge := hY.2.1 j i (vR y)
    have e1 := qf_sR o t (ε : ℝ) j i y (ptR H)
    have e2 := qf_sR o t (ε : ℝ) j i y Y
    simp only [negVec]
    exact ⟨by linarith, fun _ => by linarith⟩

theorem term_V (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t) (Y : PtR o t)
    (hY : RegFeas o t ε θ' Y) :
    ((indV o t θ' H : ℚ) : ℝ) * frob (ptR (cutV o t)) (ptR H) ≤
        ((indV o t θ' H : ℚ) : ℝ) * frob (ptR (cutV o t)) Y ∧
      (indV o t θ' H ≠ 0 →
        ((indV o t θ' H : ℚ) : ℝ) * frob (ptR (cutV o t)) (ptR H) <
          ((indV o t θ' H : ℚ) : ℝ) * frob (ptR (cutV o t)) Y) := by
  unfold indV
  split_ifs with hv
  · have hvR : valR o t (ptR H) < (θ' : ℝ) := by
      rw [← valq_cast]; exact_mod_cast hv
    have hge := hY.2.2
    have e1 := valR_eq_frob o t (ptR H)
    have e2 := valR_eq_frob o t Y
    simp only [Rat.cast_one, one_mul]
    exact ⟨by linarith, fun _ => by linarith⟩
  · simp

/-! ## 5. Assembly -/

theorem frob_out (o : ObjRepT V d) (t : ℕ) (P : Fin t → Pt o t)
    (B : Fin t → Fin o.ent.length → Pt o t) (c : ℚ) (C : Pt o t) (X : PtR o t) :
    frob (ptR (fun j' a b => (∑ j, P j j' a b) + (∑ j, ∑ i, B j i j' a b) + c * C j' a b : Pt o t))
        X =
      (∑ j, frob (ptR (P j)) X) + (∑ j, ∑ i, frob (ptR (B j i)) X) + (c : ℝ) * frob (ptR C) X := by
  have hd : ptR (fun j' a b => (∑ j, P j j' a b) + (∑ j, ∑ i, B j i j' a b) + c * C j' a b :
      Pt o t) = (∑ j, ptR (P j)) + (∑ j, ∑ i, ptR (B j i)) + (c : ℝ) • ptR C := by
    funext j' a b
    simp [ptR, Finset.sum_apply, Matrix.sum_apply]
  rw [hd, frob_add, frob_add, frob_sum, frob_sum, frob_smul]
  simp only [frob_sum]

end A9

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED] A9. The cut is valid** (learner.md Lemma 8: "For Lemma 7 a cut only has to be
**valid**, and `x^T S(H) x ≥ 0` is valid on `Ω` for *any* `x`. … `g(H) = x^T S_{j,i}(H) x` is affine
in `H`. Its gradient is `V^T_{j−1} x x^T V_{j−1}` in the `H_{j−1}` slot and `−(e_i⊗x)(e_i⊗x)^T` in
the `H_j` slot. For the cut `H_j ⪰ 0`, it is `x x^T`. For the value constraint `Val(H) ≥ θ'`, it is
`V^T_{t−1} e e^T V_{t−1}`").  The sum of the cuts of all violated constraints is valid (J3). -/
theorem sepQ_cut_valid_proof (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
    (h : sepQ o t ε θ' H = some a) (Y : PtR o t) (hY : RegFeas o t ε θ' Y) :
    frob (ptR a) (ptR H) < frob (ptR a) Y := by
  unfold sepQ at h
  simp only at h
  split_ifs at h with hind
  obtain rfl := (Option.some.inj h).symm
  rw [A9.frob_out, A9.frob_out]
  have hP := fun j => A9.term_P o t ε θ' H Y hY j
  have hB := fun j i => A9.term_B o t ε θ' H Y hY j i
  have hV := A9.term_V o t ε θ' H Y hY
  have sP : ∑ j, frob (ptR (cutP o t j (negVec (resP o t H j)))) (ptR H) ≤
      ∑ j, frob (ptR (cutP o t j (negVec (resP o t H j)))) Y :=
    Finset.sum_le_sum fun j _ => (hP j).1
  have sB : ∑ j, ∑ i, frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) (ptR H) ≤
      ∑ j, ∑ i, frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) Y :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (hB j i).1
  by_cases eP : ∃ j, negInd (resP o t H j) ≠ 0
  · obtain ⟨j, hj⟩ := eP
    have sP' : ∑ j, frob (ptR (cutP o t j (negVec (resP o t H j)))) (ptR H) <
        ∑ j, frob (ptR (cutP o t j (negVec (resP o t H j)))) Y :=
      Finset.sum_lt_sum (fun j _ => (hP j).1) ⟨j, Finset.mem_univ _, (hP j).2 hj⟩
    linarith [hV.1]
  · push Not at eP
    by_cases eB : ∃ j i, negInd (resB o t ε H j i) ≠ 0
    · obtain ⟨j, i, hji⟩ := eB
      have sB' : ∑ j, ∑ i, frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) (ptR H) <
          ∑ j, ∑ i, frob (ptR (cutB o t j i (negVec (resB o t ε H j i)))) Y :=
        Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun i _ => (hB j i).1)
          ⟨j, Finset.mem_univ _,
            Finset.sum_lt_sum (fun i _ => (hB j i).1) ⟨i, Finset.mem_univ _, (hB j i).2 hji⟩⟩
      linarith [hV.1]
    · push Not at eB
      have eV : indV o t θ' H ≠ 0 := by
        intro hv
        simp only [eP, eB, hv, Finset.sum_const_zero, add_zero, lt_self_iff_false] at hind
      linarith [hV.2 eV]

/-- The node under its frozen name (§13 convention: same name in namespace `CritFPTAS.LOPerc.N`). -/
theorem sepQ_cut_valid (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
    (h : sepQ o t ε θ' H = some a) (Y : PtR o t) (hY : RegFeas o t ε θ' Y) :
    frob (ptR a) (ptR H) < frob (ptR a) Y :=
  sepQ_cut_valid_proof o t ε θ' H a h Y hY

end CritFPTAS.LOPerc.N
