import CritFPTAS.BinMatRank

/-! # Independent rows, principal bases, cut minors and the cut rank `bc` -/

namespace CritFPTAS.BinMat

open Matrix Finset

section Indep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

set_option linter.unusedSectionVars false in
/-- Extend an independent subfamily `L ⊆ T` to a maximal one `S`, `L ⊆ S ⊆ T`, spanning `T`. -/
theorem exists_indep_superset {κ : Type*} (v : ι → κ → F) (L T : Finset ι) (hLT : L ⊆ T)
    (hL : LinearIndependent F (fun i : L => v i)) :
    ∃ S : Finset ι, L ⊆ S ∧ S ⊆ T ∧ LinearIndependent F (fun i : S => v i) ∧
      ∀ i ∈ T, v i ∈ Submodule.span F (Set.range (fun j : S => v j)) := by
  classical
  obtain ⟨b, hbT, hLb, hspan, hb⟩ :=
    exists_linearIndepOn_extension (K := F) (v := v) (s := (L : Set ι)) (t := (T : Set ι)) hL
      (by exact_mod_cast hLT)
  have hcoe : ((b.toFinset : Finset ι) : Set ι) = b := Set.coe_toFinset b
  refine ⟨b.toFinset, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simpa using hLb (by simpa using hi)
  · intro i hi
    simpa using hbT (by simpa using hi)
  · have h2 : LinearIndepOn F v ((b.toFinset : Finset ι) : Set ι) := by rw [hcoe]; exact hb
    exact h2
  · intro i hi
    have h3 := hspan ⟨i, by simpa using hi, rfl⟩
    have h4 : v '' b = Set.range (fun j : b.toFinset => v j) := by
      ext x; simp
    rw [← h4]; exact h3

/-- **Principal basis.** In a symmetric matrix, independent rows `L` extend to a set `S` of
`rank X` rows spanning all rows, and `X[S, S]` is nonsingular. -/
theorem symm_principal_basis (X : Matrix ι ι F) (hX : X.IsSymm) (L : Finset ι)
    (hL : LinearIndependent F (fun i : L => X i)) :
    ∃ S : Finset ι, L ⊆ S ∧ S.card = X.rank ∧
      (X.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0 ∧
      ∀ i, X i ∈ Submodule.span F (Set.range (fun j : S => X j)) := by
  classical
  obtain ⟨S, hLS, -, hS, hSspan⟩ := exists_indep_superset (fun i => X i) L univ
    (Finset.subset_univ _) hL
  have hSspan' : ∀ i, X i ∈ Submodule.span F (Set.range (fun j : S => X j)) :=
    fun i => hSspan i (Finset.mem_univ _)
  refine ⟨S, hLS, ?_, ?_, hSspan'⟩
  · rw [rank_eq_finrank_span_row]
    have hsp : Submodule.span F (Set.range X.row) =
        Submodule.span F (Set.range (fun j : S => X j)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hSspan' i
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨i, rfl⟩
    rw [hsp, finrank_span_eq_card hS, Fintype.card_coe]
  · intro hdet
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    -- `w` is orthogonal to every row of `X` (restricted to the columns `S`)
    have hrow : ∀ k, ∑ j : S, w j * X k j = 0 := by
      intro k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hSspan' k)
      have hk : ∀ j : ι, X k j = ∑ s : S, c s * X s j := by
        intro j
        rw [← hc]
        simp [Finset.sum_apply]
      have hMw : ∀ s : S, ∑ j : S, X s j * w j = 0 := by
        intro s
        have := congrFun hw s
        simpa [mulVec, dotProduct] using this
      calc ∑ j : S, w j * X k j = ∑ j : S, w j * ∑ s : S, c s * X s j := by
            simp_rw [hk]
        _ = ∑ s : S, c s * ∑ j : S, X s j * w j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = 0 := Finset.sum_eq_zero fun s _ => by rw [hMw s, mul_zero]
    have hcomb : ∑ j : S, w j • X j = 0 := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hrow k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX.apply]
    exact hw0 (funext (Fintype.linearIndependent_iff.mp hS w hcomb))

/-- A cut submatrix `A[L, R]` of rank `t` contains a square `t × t` submatrix with independent
rows. -/
theorem exists_cut_minor (A : Matrix ι ι F) (L R : Finset ι) :
    ∃ L0 ⊆ L, ∃ R0 ⊆ R,
      L0.card = (A.submatrix (Subtype.val : L → ι) (Subtype.val : R → ι)).rank ∧
      R0.card = L0.card ∧ LinearIndependent F (fun i : L0 => fun j : R0 => A i j) := by
  classical
  -- rows of `A[L, R]`
  obtain ⟨L0, -, hL0L, hL0, hL0span⟩ := exists_indep_superset (fun i => fun j : R => A i j)
    ∅ L (Finset.empty_subset _) (linearIndependent_empty_type)
  have hrank1 : (A.submatrix (Subtype.val : L → ι) (Subtype.val : R → ι)).rank = L0.card := by
    rw [rank_eq_finrank_span_row]
    have hsp : Submodule.span F (Set.range (A.submatrix (Subtype.val : L → ι)
        (Subtype.val : R → ι)).row) =
        Submodule.span F (Set.range (fun i : L0 => fun j : R => A i j)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hL0span i i.2
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i, hL0L i.2⟩, rfl⟩
    rw [hsp, finrank_span_eq_card hL0, Fintype.card_coe]
  -- columns of `A[L0, R]`
  obtain ⟨R0, -, hR0R, hR0, hR0span⟩ := exists_indep_superset (fun j => fun i : L0 => A i j)
    ∅ R (Finset.empty_subset _) (linearIndependent_empty_type)
  have hrank2 : (A.submatrix (Subtype.val : L0 → ι) (Subtype.val : R → ι)).rank = R0.card := by
    rw [← Matrix.finrank_span_range_col]
    have hsp : Submodule.span F (Set.range (A.submatrix (Subtype.val : L0 → ι)
        (Subtype.val : R → ι)).col) =
        Submodule.span F (Set.range (fun j : R0 => fun i : L0 => A i j)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hR0span j j.2
      · apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j, hR0R j.2⟩, rfl⟩
    rw [hsp, finrank_span_eq_card hR0, Fintype.card_coe]
  have hrank3 : (A.submatrix (Subtype.val : L0 → ι) (Subtype.val : R → ι)).rank = L0.card := by
    have := LinearIndependent.rank_matrix
      (M := A.submatrix (Subtype.val : L0 → ι) (Subtype.val : R → ι)) hL0
    rwa [Fintype.card_coe] at this
  have hcard : R0.card = L0.card := hrank2.symm.trans hrank3
  refine ⟨L0, hL0L, R0, hR0R, hrank1.symm, hcard, ?_⟩
  -- the square minor `A[L0, R0]` has independent columns, hence independent rows
  set N := A.submatrix (Subtype.val : L0 → ι) (Subtype.val : R0 → ι) with hN
  have hNt : Nᵀ.rank = R0.card := by
    have := LinearIndependent.rank_matrix (M := Nᵀ) hR0
    rwa [Fintype.card_coe] at this
  rw [rank_transpose] at hNt
  have hrow : LinearIndependent F N.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← rank_eq_finrank_span_row,
      hNt, Fintype.card_coe, hcard]
  exact hrow

theorem rank_cut_le_bc (A : Matrix ι ι F) (L R : Finset ι) (h : Disjoint L R) :
    (A.submatrix (Subtype.val : L → ι) (Subtype.val : R → ι)).rank ≤ bc A := by
  unfold bc
  exact Finset.le_sup (s := univ.filter (fun LR : Finset ι × Finset ι => Disjoint LR.1 LR.2))
    (f := fun LR : Finset ι × Finset ι =>
      (A.submatrix (Subtype.val : LR.1 → ι) (Subtype.val : LR.2 → ι)).rank)
    (b := (L, R)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A square nonsingular cut minor of size `bc A`. -/
theorem exists_bc_minor (A : Matrix ι ι F) :
    ∃ L R : Finset ι, Disjoint L R ∧ L.card = bc A ∧ R.card = bc A ∧
      LinearIndependent F (fun i : L => fun j : R => A i j) := by
  classical
  have hne : (univ.filter (fun LR : Finset ι × Finset ι => Disjoint LR.1 LR.2)).Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _⟩⟩
  obtain ⟨⟨L, R⟩, hLR, heq⟩ := Finset.exists_mem_eq_sup _ hne
    (fun LR : Finset ι × Finset ι =>
      (A.submatrix (Subtype.val : LR.1 → ι) (Subtype.val : LR.2 → ι)).rank)
  have hd : Disjoint L R := (Finset.mem_filter.mp hLR).2
  have hbc : bc A = (A.submatrix (Subtype.val : L → ι) (Subtype.val : R → ι)).rank := heq
  obtain ⟨L0, hL0, R0, hR0, h1, h2, h3⟩ := exists_cut_minor A L R
  exact ⟨L0, R0, Finset.disjoint_of_subset_left hL0 (Finset.disjoint_of_subset_right hR0 hd),
    h1.trans hbc.symm, h2.trans (h1.trans hbc.symm), h3⟩

/-- Square independent cut minors give lower bounds for `bc`. -/
theorem card_le_bc (A : Matrix ι ι F) (L R : Finset ι) (h : Disjoint L R)
    (hi : LinearIndependent F (fun i : L => fun j : R => A i j)) : L.card ≤ bc A := by
  have h1 := LinearIndependent.rank_matrix
    (M := A.submatrix (Subtype.val : L → ι) (Subtype.val : R → ι)) hi
  rw [Fintype.card_coe] at h1
  rw [← h1]
  exact rank_cut_le_bc A L R h

theorem bc_add_le (A E : Matrix ι ι F) : bc (A + E) ≤ bc A + E.rank := by
  unfold bc
  refine Finset.sup_le fun LR hLR => ?_
  have hd : Disjoint LR.1 LR.2 := (Finset.mem_filter.mp hLR).2
  rw [submatrix_add]
  refine (rank_add_le _ _).trans (add_le_add ?_ (rank_submatrix_le _ _ _))
  exact rank_cut_le_bc A LR.1 LR.2 hd

theorem bc_add_diagonal (A : Matrix ι ι F) (δ : ι → F) : bc (A + diagonal δ) = bc A := by
  unfold bc
  refine Finset.sup_congr rfl fun LR hLR => ?_
  have hd : Disjoint LR.1 LR.2 := (Finset.mem_filter.mp hLR).2
  congr 1
  ext i j
  have hij : (i : ι) ≠ j := fun he => Finset.disjoint_left.mp hd i.2 (he ▸ j.2)
  simp [diagonal_apply_ne _ hij]

end Indep

end CritFPTAS.BinMat
