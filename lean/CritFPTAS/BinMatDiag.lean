import CritFPTAS.BinMatBasic

/-!
# Diagonal completions and the count `ν(K) ≥ 2^{b(K)}`

Inequality (3) of `intersection.md` §1, in the form used here: for a symmetric `K` over `𝔽₂` the
number `ν(K)` of `0/1` diagonals `y` with `K + diag y` nonsingular is at least `2^{b(K)}`.
(Taking complements, `ν(K)` is the number of monomials of `p_K(1 + z)` in the note.)

Proof: take a disjoint cut minor `K[L, R]` of size `b` with independent rows. For each diagonal
`y_L` on `L` the rows `L` of `K + diag y_L` stay independent, so they extend to a principal basis
`S ⊇ L` (`symm_principal_basis`), and a diagonal supported off `S` makes the whole matrix
nonsingular (`exists_diag_completion`). Distinct `y_L` give distinct completions.
-/

namespace CritFPTAS.BinMat

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expanding along a unit row: `det (A with row j := e_j)` is the complementary principal minor. -/
private theorem det_updateRow_single_one {R : Type*} [CommRing R] (A : Matrix ι ι R) (j : ι) :
    (A.updateRow j (Pi.single j 1)).det =
      (A.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  rw [twoBlockTriangular_det' _ (fun i => i = j), ← one_mul (A.submatrix _ _).det]
  · congr 1
    · have : Unique {a // a = j} := ⟨⟨⟨j, rfl⟩⟩, fun x => Subtype.ext x.2⟩
      have hd : ((default : {a // a = j}) : ι) = j := (default : {a // a = j}).2
      convert det_unique (toSquareBlockProp (A.updateRow j (Pi.single j 1)) (fun i => i = j))
        using 1 <;> simp [toSquareBlockProp, toBlock, hd]
    · congr 1
      ext a b
      simp [toSquareBlockProp, toBlock, updateRow_ne a.2]
  · intro i hi k hk
    subst hi
    simp [hk]

/-- The determinant is affine in one diagonal entry, with slope the complementary principal
minor. -/
theorem det_add_diagonal_single {R : Type*} [CommRing R] (A : Matrix ι ι R) (j : ι) (t : R) :
    (A + diagonal (Pi.single j t)).det =
      A.det + t * (A.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  have h : A + diagonal (Pi.single j t) = A.updateRow j (A j + t • Pi.single j 1) := by
    ext a b
    by_cases ha : a = j
    · subst ha
      by_cases hb : b = a
      · subst hb; simp
      · simp [diagonal_apply_ne _ (Ne.symm hb), hb]
    · simp [diagonal_apply, ha]
  rw [h, det_updateRow_add, det_updateRow_smul, updateRow_eq_self, det_updateRow_single_one]

omit [Fintype ι] in
private theorem diagonal_add' {R : Type*} [AddZeroClass R] (a b : ι → R) :
    diagonal (a + b) = diagonal a + diagonal b :=
  (diagonal_add a b).symm

private theorem zmod2_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  revert x h; decide

/-- Inductive form of `exists_diag_completion`, indexed by the complement `T`. -/
private theorem exists_diag_completion_aux (T : Finset ι) :
    ∀ Q : Matrix ι ι (ZMod 2),
      (Q.submatrix (Subtype.val : {i // i ∉ T} → ι) Subtype.val).det ≠ 0 →
      ∃ δ : ι → ZMod 2, (∀ i, i ∉ T → δ i = 0) ∧ (Q + diagonal δ).det ≠ 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro Q hQ
    refine ⟨0, fun _ _ => rfl, ?_⟩
    let e : {i // i ∉ (∅ : Finset ι)} ≃ ι := Equiv.subtypeUnivEquiv (fun i => by simp)
    have := det_submatrix_equiv_self e Q
    rw [show Q + diagonal (0 : ι → ZMod 2) = Q by ext a b; simp, ← this]
    exact hQ
  | @insert j T hj ih =>
    intro Q hQ
    set M := Q.submatrix (Subtype.val : {i // i ∉ T} → ι) Subtype.val with hM
    let j' : {i // i ∉ T} := ⟨j, hj⟩
    set t : ZMod 2 := M.det + 1 with ht
    -- the complementary minor of `M` at `j'` is `Q[(insert j T)ᶜ]`
    have hsub : (M.submatrix (Subtype.val : {k // k ≠ j'} → {i // i ∉ T}) Subtype.val).det =
        (Q.submatrix (Subtype.val : {i // i ∉ insert j T} → ι) Subtype.val).det := by
      let e : {i // i ∉ insert j T} ≃ {k : {i // i ∉ T} // k ≠ j'} :=
        { toFun := fun i => ⟨⟨i.1, fun h => i.2 (Finset.mem_insert_of_mem h)⟩,
            fun h => i.2 (by
              have h' : (i : ι) = j := congrArg Subtype.val h
              rw [h']; exact Finset.mem_insert_self _ _)⟩
          invFun := fun k => ⟨k.1.1, by
            rw [Finset.mem_insert, not_or]
            exact ⟨fun h => k.2 (Subtype.ext h), k.1.2⟩⟩
          left_inv := fun i => rfl
          right_inv := fun k => rfl }
      rw [← det_submatrix_equiv_self e]
      rfl
    have hQ1 := zmod2_ne_zero hQ
    have hdet : ((Q + diagonal (Pi.single j t)).submatrix
        (Subtype.val : {i // i ∉ T} → ι) Subtype.val).det ≠ 0 := by
      have heq : (Q + diagonal (Pi.single j t)).submatrix
          (Subtype.val : {i // i ∉ T} → ι) Subtype.val = M + diagonal (Pi.single j' t) := by
        ext a b
        simp [hM, diagonal_apply, Pi.single_apply, Subtype.ext_iff, j']
      rw [heq, det_add_diagonal_single, hsub, hQ1, ht]
      generalize M.det = x
      revert x; decide
    obtain ⟨δ', hδ'0, hδ'⟩ := ih _ hdet
    refine ⟨Pi.single j t + δ', fun i hi => ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hi
      simp [hi.1, hδ'0 i hi.2]
    · rwa [diagonal_add', ← add_assoc]

/-- A nonsingular principal submatrix `Q[S, S]` over `𝔽₂` can be completed to a nonsingular matrix
by a `0/1` diagonal supported off `S`. -/
theorem exists_diag_completion (Q : Matrix ι ι (ZMod 2)) (S : Finset ι)
    (hS : (Q.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0) :
    ∃ δ : ι → ZMod 2, (∀ i ∈ S, δ i = 0) ∧ (Q + diagonal δ).det ≠ 0 := by
  let e : {i // i ∉ Sᶜ} ≃ S := Equiv.subtypeEquivRight (fun i => by simp)
  obtain ⟨δ, hδ0, hδ⟩ := exists_diag_completion_aux Sᶜ Q (by
    rw [← det_submatrix_equiv_self e] at hS
    exact hS)
  exact ⟨δ, fun i hi => hδ0 i (by simpa using hi), hδ⟩

/-- **(3)**: `2^{b(K)} ≤ ν(K)` for symmetric `K` over `𝔽₂`. -/
theorem pow_bc_le_nu (K : Matrix ι ι (ZMod 2)) (hK : K.IsSymm) : 2 ^ bc K ≤ nu K := by
  obtain ⟨L, R, hLR, hLc, -, hind⟩ := exists_bc_minor K
  have key : ∀ y : L → ZMod 2, ∃ z : ι → ZMod 2,
      (∀ i : L, z i = y i) ∧ (K + diagonal z).det = 1 := by
    intro y
    let ext : ι → ZMod 2 := fun i => if h : i ∈ L then y ⟨i, h⟩ else 0
    set X := K + diagonal ext with hX
    have hXs : X.IsSymm := hK.add (isSymm_diagonal _)
    have hXL : LinearIndependent (ZMod 2) (fun i : L => X i) := by
      apply LinearIndependent.of_comp
        (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : R → ι))
      convert hind using 1
      ext i j
      have hij : (i : ι) ≠ j := fun h => Finset.disjoint_left.mp hLR i.2 (h ▸ j.2)
      simp [hX, LinearMap.funLeft_apply, diagonal_apply_ne _ hij]
    obtain ⟨S, hLS, -, hSdet, -⟩ := symm_principal_basis X hXs L hXL
    obtain ⟨δ, hδS, hδ⟩ := exists_diag_completion X S hSdet
    refine ⟨ext + δ, fun i => ?_, ?_⟩
    · simp [ext, hδS i (hLS i.2)]
    · rw [diagonal_add', ← add_assoc]
      exact zmod2_ne_zero hδ
  choose f hfL hfdet using key
  have hcard : 2 ^ bc K = (univ : Finset (L → ZMod 2)).card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe, hLc]
  rw [hcard, nu]
  refine Finset.card_le_card_of_injOn f (fun y _ => ?_) (fun y _ y' _ h => ?_)
  · simpa using hfdet y
  · funext i
    rw [← hfL y i, ← hfL y' i, h]

end CritFPTAS.BinMat
