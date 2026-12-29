import CritFPTAS.BinMatBasic

/-!
# Cut rank controls the distance to a diagonal matrix

The "general observation" of `intersection.md` §1 (also used in Lemma 4): a square matrix `A` with
disjoint cut rank `b = b(A)` differs from some diagonal matrix by rank at most `3b`. Take disjoint
`L, R` with `A[L, R]` nonsingular of size `b` and `A₀ = A[*, R] A[L, R]⁻¹ A[L, *]` (rank `≤ b`).
`A₀` agrees with `A` on the rows of `L`, on the columns of `R`, and (bordering the minor by one row
and one column, which keeps a disjoint cut) off the diagonal on the square outside `L ∪ R`. Match
the diagonal there; the remaining error lies on the rows of `R` and the columns of `L`
(rank `≤ 2b`).

For nonsingular `W` over `𝔽₂` the approximating diagonal has at most `3b(W)` zeros, so
`rank (W - I) ≤ 6 b(W)`.
-/

namespace CritFPTAS.BinMat

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F]

private lemma rank_diag_indicator (S : Finset ι) :
    (diagonal (fun i => if i ∈ S then (1 : F) else 0)).rank = S.card := by
  classical
  rw [rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  simp

theorem diag_approx (A : Matrix ι ι F) : ∃ δ : ι → F, (A - diagonal δ).rank ≤ 3 * bc A := by
  classical
  obtain ⟨L, R, hLR, hL, hR, hind⟩ := exists_bc_minor A
  set b := bc A with hb
  let M : Matrix L R F := fun l j => A l j
  have hcard : Fintype.card L = Fintype.card R := by simp [hL, hR]
  have hspan : ∀ i : ι, ∃ c : L → F, ∑ l, c l • M l = fun j : R => A i j :=
    fun i => indep_square_span M hind hcard _
  choose c hc using hspan
  have huniq : ∀ d e : L → F, ∑ l, d l • M l = ∑ l, e l • M l → d = e := by
    intro d e h
    have := Fintype.linearIndependent_iff.mp hind (d - e)
      (by simp [sub_smul, Finset.sum_sub_distrib, M] at h ⊢; simp [h])
    funext l
    exact sub_eq_zero.mp (this l)
  let A0 : Matrix ι ι F := (Matrix.of fun i (l : L) => c i l) * (Matrix.of fun (l : L) j => A l j)
  have hA0 : ∀ i j, A0 i j = ∑ l, c i l * A l j := by
    intro i j
    simp [A0, Matrix.mul_apply]
  have hA0rank : A0.rank ≤ b := by
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    simp [hL]
  have h1 : ∀ i, ∀ j ∈ R, A0 i j = A i j := by
    intro i j hj
    have := congrFun (hc i) ⟨j, hj⟩
    simpa [hA0, Finset.sum_apply, M] using this
  have h2 : ∀ i ∈ L, ∀ j, A0 i j = A i j := by
    intro i hi j
    have : c i = Pi.single ⟨i, hi⟩ 1 := by
      apply huniq
      rw [hc i, Fintype.sum_eq_single ⟨i, hi⟩ (fun l hl => by simp [hl])]
      funext k
      simp [M]
    rw [hA0, this]
    simp [Pi.single_apply]
  have h3 : ∀ i j, i ∉ L → i ∉ R → j ∉ L → j ∉ R → i ≠ j → A0 i j = A i j := by
    intro i j hiL hiR hjL hjR hij
    have hdisj : Disjoint (insert i L) (insert j R) := by
      rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      refine ⟨?_, ?_⟩
      · simp [hij, hiR]
      · exact ⟨hjL, hLR⟩
    have hA'le := rank_cut_le_bc A (insert i L) (insert j R) hdisj
    let incl : R → ↥(insert j R : Finset ι) := fun k => ⟨k.1, Finset.mem_insert_of_mem k.2⟩
    let u : L → ↥(insert j R : Finset ι) → F := fun l k => A l k
    have hu : LinearIndependent F u := by
      refine LinearIndependent.of_comp (LinearMap.funLeft F F incl) ?_
      have : (LinearMap.funLeft F F incl) ∘ u = fun (l : L) (k : R) => A l k := by
        funext l k; rfl
      rw [this]; exact hind
    let x : ↥(insert j R : Finset ι) → F := fun k => A i k
    have hx : x ∈ Submodule.span F (Set.range u) := by
      by_contra hx
      have hli := hu.option hx
      have := card_le_rank_of_mem_span
        (A.submatrix (Subtype.val : ↥(insert i L : Finset ι) → ι)
          (Subtype.val : ↥(insert j R : Finset ι) → ι)) _ hli ?_
      · simp [hL] at this
        omega
      · rintro (_ | l)
        · exact Submodule.subset_span ⟨⟨i, Finset.mem_insert_self _ _⟩, rfl⟩
        · exact Submodule.subset_span ⟨⟨l, Finset.mem_insert_of_mem l.2⟩, rfl⟩
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have hdc : d = c i := by
      apply huniq
      rw [hc i]
      funext k
      have := congrFun hd (incl k)
      simpa [Finset.sum_apply, u, x, M, incl] using this
    have := congrFun hd ⟨j, Finset.mem_insert_self _ _⟩
    rw [hA0, ← hdc]
    simpa [Finset.sum_apply, u, x] using this
  let δ : ι → F := fun i => if i ∈ L ∨ i ∈ R then 0 else A i i - A0 i i
  refine ⟨δ, ?_⟩
  set E := A - diagonal δ - A0 with hE
  have hEsupp : ∀ i j, E i j ≠ 0 → i ∈ R ∨ j ∈ L := by
    intro i j hne
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hiR, hjL⟩ := hcon
    apply hne
    simp only [E, Matrix.sub_apply, diagonal_apply]
    by_cases hiL : i ∈ L
    · rw [h2 i hiL j]
      split_ifs with hij
      · subst hij; simp [δ, hiL]
      · simp
    by_cases hjR : j ∈ R
    · rw [h1 i j hjR]
      split_ifs with hij
      · subst hij; simp [δ, hjR]
      · simp
    by_cases hij : i = j
    · subst hij; simp [δ, hiL, hiR]
    · rw [if_neg hij, h3 i j hiL hiR hjL hjR hij]; simp
  let DR : Matrix ι ι F := diagonal fun i => if i ∈ R then 1 else 0
  let DL : Matrix ι ι F := diagonal fun i => if i ∈ L then 1 else 0
  have hdecomp : E = DR * E + ((1 - DR) * E) * DL := by
    ext i j
    simp only [DR, DL, Matrix.add_apply, diagonal_mul, mul_diagonal, sub_mul, one_mul, Matrix.sub_apply]
    by_cases hiR : i ∈ R
    · simp [hiR]
    · by_cases hjL : j ∈ L
      · simp [hiR, hjL]
      · have : E i j = 0 := by
          by_contra h
          rcases hEsupp i j h with h | h <;> contradiction
        simp [hiR, hjL, this]
  have hEr : E.rank ≤ (DR * E).rank + (((1 - DR) * E) * DL).rank := by
    calc E.rank = (DR * E + ((1 - DR) * E) * DL).rank := congrArg Matrix.rank hdecomp
      _ ≤ _ := rank_add_le _ _
  have hsplit : A - diagonal δ = E + A0 := by simp [E]
  have hDR : (DR * E).rank ≤ R.card :=
    (rank_mul_le_left _ _).trans (rank_diag_indicator R).le
  have hDL : (((1 - DR) * E) * DL).rank ≤ L.card :=
    (rank_mul_le_right _ _).trans (rank_diag_indicator L).le
  calc (A - diagonal δ).rank = (E + A0).rank := by rw [hsplit]
    _ ≤ E.rank + A0.rank := rank_add_le _ _
    _ ≤ 3 * b := by omega

theorem rank_sub_one_le (W : Matrix ι ι (ZMod 2)) (hW : W.det ≠ 0) : (W - 1).rank ≤ 6 * bc W := by
  classical
  obtain ⟨δ, hδ⟩ := diag_approx W
  have hWr : W.rank = Fintype.card ι :=
    rank_of_isUnit W ((isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hW))
  have h1 : W.rank ≤ (W - diagonal δ).rank + (diagonal δ).rank := by
    calc W.rank = ((W - diagonal δ) + diagonal δ).rank := by rw [sub_add_cancel]
      _ ≤ _ := rank_add_le _ _
  have hz : ∀ x : ZMod 2, x - 1 ≠ 0 ↔ x = 0 := by decide
  have hcount : Fintype.card {i // δ i ≠ 0} + Fintype.card {i // δ i = 0} = Fintype.card ι := by
    rw [Fintype.card_subtype, Fintype.card_subtype, add_comm]
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have h2 : (diagonal (δ - 1)).rank = Fintype.card {i // δ i = 0} := by
    rw [rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp [hz]))
  rw [rank_diagonal] at h1
  have hsum : W - 1 = (W - diagonal δ) + diagonal (δ - 1) := by
    rw [← diagonal_one',
      show diagonal (δ - 1) = diagonal δ - diagonal (1 : ι → ZMod 2) from (diagonal_sub _ _).symm]
    abel
  calc (W - 1).rank = ((W - diagonal δ) + diagonal (δ - 1)).rank := by rw [hsum]
    _ ≤ (W - diagonal δ).rank + (diagonal (δ - 1)).rank := rank_add_le _ _
    _ ≤ 6 * bc W := by omega

end CritFPTAS.BinMat
