import CritFPTAS.BinMatBasic
import Mathlib.Tactic.LinearCombination

/-!
# Replacing `V` by a matrix with at most one nonzero per row

`intersection.md` §1: take rows `S` of `V` and disjoint column sets `L₁, L₂` of the same size `m`
with `V[S, L₁]`, `V[S, L₂]` nonsingular, `m` maximal. For a row `v` of `V` let `x` (resp. `y`) be
`v` minus the unique combination of the rows `S` matching `v` on `L₁` (resp. `L₂`), restricted to
the columns outside `L₁ ∪ L₂`. Maximality forbids distinct outside columns `c ≠ d` with
`x_c = y_d = 1` (border both minors by the row and the columns), so either `x = 0`, or `y = 0`, or
`x = y` is a unit vector. The new row is `0` in the first two cases and this unit vector in the
third. The error lies, on the outside columns, in the span of the rows `S` restricted there, so
`rank (V - V') ≤ 3m`.
-/

namespace CritFPTAS.BinMat

open Matrix Finset

variable {β ρ : Type*} [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ]

/-- Independence of the rows `S` of `V[S, L]`, phrased with coefficient functions on `β`. -/
private def IndepOn (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L : Finset ρ) : Prop :=
  ∀ g : β → ZMod 2, (∀ j ∈ L, ∑ s ∈ S, g s * V s j = 0) → ∀ s ∈ S, g s = 0

omit [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ] in
private lemma indepOn_iff (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L : Finset ρ) :
    LinearIndependent (ZMod 2) (fun i : S => fun j : L => V i j) ↔ IndepOn V S L := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg s hs
    refine h (fun i => g i) ?_ ⟨s, hs⟩
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_coe_sort S (fun i => g i * V i j)]
    exact hg j j.2
  · intro h g hg i
    have := h (fun s => if hs : s ∈ S then g ⟨s, hs⟩ else 0) ?_ i i.2
    · simpa using this
    · intro j hj
      have := congrFun hg ⟨j, hj⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← this, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.2]

omit [Fintype β] [DecidableEq β] [Fintype ρ] [DecidableEq ρ] in
private lemma exists_coef (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L : Finset ρ)
    (hind : IndepOn V S L) (hcard : S.card = L.card) (i : β) :
    ∃ c : β → ZMod 2, ∀ j ∈ L, ∑ s ∈ S, c s * V s j = V i j := by
  classical
  obtain ⟨c, hc⟩ := indep_square_span (fun (s : S) (j : L) => V s j) ((indepOn_iff V S L).mpr hind)
    (by simp [hcard]) (fun j : L => V i j)
  refine ⟨fun s => if hs : s ∈ S then c ⟨s, hs⟩ else 0, fun j hj => ?_⟩
  have := congrFun hc ⟨j, hj⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [k.2]

omit [Fintype β] [Fintype ρ] in
private lemma indepOn_insert (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L : Finset ρ)
    (hind : IndepOn V S L) (i : β) (hi : i ∉ S) (o : ρ) (c : β → ZMod 2)
    (hc : ∀ j ∈ L, ∑ s ∈ S, c s * V s j = V i j) (ho : V i o - ∑ s ∈ S, c s * V s o ≠ 0) :
    IndepOn V (insert i S) (insert o L) := by
  intro g hg
  have hgi : ∀ j ∈ insert o L, g i * V i j + ∑ s ∈ S, g s * V s j = 0 := fun j hj => by
    have := hg j hj
    rwa [Finset.sum_insert hi] at this
  have h1 : ∀ s ∈ S, g i * c s + g s = 0 := by
    apply hind (fun s => g i * c s + g s)
    intro j hj
    have := hgi j (Finset.mem_insert_of_mem hj)
    rw [← hc j hj] at this
    rw [← this, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hgi0 : g i = 0 := by
    have := hgi o (Finset.mem_insert_self o L)
    have h2 : ∑ s ∈ S, g s * V s o = -(g i * ∑ s ∈ S, c s * V s o) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      linear_combination (V s o) * h1 s hs
    rw [h2] at this
    have h3 : g i * (V i o - ∑ s ∈ S, c s * V s o) = 0 := by linear_combination this
    exact (mul_eq_zero.mp h3).resolve_right ho
  intro s hs
  rcases Finset.mem_insert.mp hs with rfl | hs
  · exact hgi0
  · have := h1 s hs
    rwa [hgi0, zero_mul, zero_add] at this

omit [Fintype β] [Fintype ρ] [DecidableEq ρ] in
private lemma coef_self (V : Matrix β ρ (ZMod 2)) (S : Finset β) (L : Finset ρ)
    (hind : IndepOn V S L) (i : β) (hi : i ∈ S) (c : β → ZMod 2)
    (hc : ∀ j ∈ L, ∑ s ∈ S, c s * V s j = V i j) (j : ρ) :
    ∑ s ∈ S, c s * V s j = V i j := by
  have h := hind (fun s => c s - if s = i then 1 else 0) (fun j hj => by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', if_pos hi, hc j hj, sub_self])
  calc ∑ s ∈ S, c s * V s j = ∑ s ∈ S, (if s = i then 1 else 0) * V s j :=
        Finset.sum_congr rfl fun s hs => by rw [sub_eq_zero.mp (h s hs)]
    _ = V i j := by simp [hi]

theorem exists_Vprime (V : Matrix β ρ (ZMod 2)) :
    ∃ (S : Finset β) (L1 L2 : Finset ρ) (V' : Matrix β ρ (ZMod 2)),
      Disjoint L1 L2 ∧ S.card = L1.card ∧ S.card = L2.card ∧
      LinearIndependent (ZMod 2) (fun i : S => fun j : L1 => V i j) ∧
      LinearIndependent (ZMod 2) (fun i : S => fun j : L2 => V i j) ∧
      (∀ i, V' i = 0 ∨ ∃ o, V' i = Pi.single o 1) ∧
      (V - V').rank ≤ 3 * S.card := by
  classical
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  -- choose a maximal valid triple
  obtain ⟨⟨S, L1, L2⟩, hmem, hmax⟩ := Finset.exists_max_image
    (univ.filter (fun T : Finset β × Finset ρ × Finset ρ => Disjoint T.2.1 T.2.2 ∧
      T.1.card = T.2.1.card ∧ T.1.card = T.2.2.card ∧ IndepOn V T.1 T.2.1 ∧ IndepOn V T.1 T.2.2))
    (fun T => T.1.card) ⟨(∅, ∅, ∅), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp, by simp, by simp, ?_, ?_⟩ <;> intro g _ s hs <;> simp at hs⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hdisj, hcd1, hcd2, hi1, hi2⟩ := hmem
  choose c1 hc1 using exists_coef V S L1 hi1 hcd1
  choose c2 hc2 using exists_coef V S L2 hi2 hcd2
  set r1 : β → ρ → ZMod 2 := fun i j => V i j - ∑ s ∈ S, c1 i s * V s j with hr1
  set r2 : β → ρ → ZMod 2 := fun i j => V i j - ∑ s ∈ S, c2 i s * V s j with hr2
  -- maximality
  have key : ∀ i o1 o2, o1 ∉ L1 ∪ L2 → o2 ∉ L1 ∪ L2 → o1 ≠ o2 → r1 i o1 ≠ 0 → r2 i o2 ≠ 0 →
      False := by
    intro i o1 o2 ho1 ho2 hne h1 h2
    simp only [Finset.mem_union, not_or] at ho1 ho2
    have hiS : i ∉ S := fun hiS => h1 (by
      simp only [hr1]; rw [coef_self V S L1 hi1 i hiS (c1 i) (hc1 i) o1, sub_self])
    have hv := hmax (insert i S, insert o1 L1, insert o2 L2) (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_, indepOn_insert V S L1 hi1 i hiS o1 (c1 i) (hc1 i) h1,
        indepOn_insert V S L2 hi2 i hiS o2 (c2 i) (hc2 i) h2⟩
      · simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, hne.symm, ho1.2, ho2.1,
          hdisj]
      · simp [Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem ho1.1, hcd1]
      · simp [Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem ho2.2, hcd2])
    simp [Finset.card_insert_of_notMem hiS] at hv
  -- the new rows
  let Z1 : β → Prop := fun i => ∀ j, j ∉ L1 ∪ L2 → r1 i j = 0
  let Z2 : β → Prop := fun i => ∀ j, j ∉ L1 ∪ L2 → r2 i j = 0
  let V' : Matrix β ρ (ZMod 2) := fun i =>
    if Z1 i ∨ Z2 i then 0 else fun j => if j ∈ L1 ∪ L2 then 0 else r1 i j
  have hunit : ∀ i, V' i = 0 ∨ ∃ o, V' i = Pi.single o 1 := by
    intro i
    by_cases hZ : Z1 i ∨ Z2 i
    · left; simp [V', hZ]
    · right
      simp only [Z1, Z2, not_or, not_forall] at hZ
      obtain ⟨⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩ := hZ
      have ho12 : o1 = o2 := by
        by_contra hne; exact key i o1 o2 ho1 ho2 hne h1 h2
      subst ho12
      refine ⟨o1, ?_⟩
      have hZ' : ¬ (Z1 i ∨ Z2 i) := by
        simp only [Z1, Z2, not_or, not_forall]; exact ⟨⟨o1, ho1, h1⟩, ⟨o1, ho2, h2⟩⟩
      funext j
      simp only [V', if_neg hZ', Pi.single_apply]
      by_cases hj : j = o1
      · subst hj; simp [ho1, h01 _ h1]
      · rw [if_neg hj]
        by_cases hjL : j ∈ L1 ∪ L2
        · rw [if_pos hjL]
        · rw [if_neg hjL]
          by_contra hr
          exact key i j o1 hjL ho1 hj hr h2
  -- the error lies in the span of the rows `S` on the outside columns
  have hspan : ∀ i, ∃ c : β → ZMod 2, ∀ j, j ∉ L1 ∪ L2 →
      (V - V') i j = ∑ s ∈ S, c s * V s j := by
    intro i
    by_cases h : Z2 i ∧ ¬ Z1 i
    · refine ⟨c2 i, fun j hj => ?_⟩
      have hV' : V' i = 0 := by simp [V', h.1]
      have := h.1 j hj
      simp only [hr2] at this
      simp only [Matrix.sub_apply, hV', Pi.zero_apply, sub_zero]
      linear_combination this
    · refine ⟨c1 i, fun j hj => ?_⟩
      have hV' : V' i j = r1 i j := by
        by_cases hZ1 : Z1 i
        · simp [V', hZ1, (hZ1 j hj).symm]
        · have hZ2 : ¬ Z2 i := fun hZ2 => h ⟨hZ2, hZ1⟩
          simp only [V', if_neg (not_or.mpr ⟨hZ1, hZ2⟩), if_neg hj]
      simp only [Matrix.sub_apply, hV', hr1]
      ring
  choose cc hcc using hspan
  -- factorization through `L1 ⊕ L2 ⊕ S`
  let A : Matrix β (L1 ⊕ (L2 ⊕ S)) (ZMod 2) := fun i k =>
    Sum.elim (fun l : L1 => (V - V') i l) (Sum.elim (fun l : L2 => (V - V') i l)
      (fun s : S => cc i s)) k
  let B : Matrix (L1 ⊕ (L2 ⊕ S)) ρ (ZMod 2) := fun k j =>
    Sum.elim (fun l : L1 => if j = l.1 then (1 : ZMod 2) else 0)
      (Sum.elim (fun l : L2 => if j = l.1 then (1 : ZMod 2) else 0)
        (fun s : S => if j ∈ L1 ∪ L2 then 0 else V s j)) k
  have hAB : V - V' = A * B := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort L1 (fun l => (V - V') i l * if j = l then 1 else 0),
      Finset.sum_coe_sort L2 (fun l => (V - V') i l * if j = l then 1 else 0),
      Finset.sum_coe_sort S (fun s => cc i s * if j ∈ L1 ∪ L2 then 0 else V s j)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hj1 : j ∈ L1
    · have hj2 : j ∉ L2 := Finset.disjoint_left.mp hdisj hj1
      simp [hj1, hj2]
    · by_cases hj2 : j ∈ L2
      · simp [hj1, hj2]
      · have hj : j ∉ L1 ∪ L2 := by simp [hj1, hj2]
        simp only [hj1, hj2, if_false, hj, zero_add]
        exact hcc i j hj
  refine ⟨S, L1, L2, V', hdisj, hcd1, hcd2, (indepOn_iff V S L1).mpr hi1,
    (indepOn_iff V S L2).mpr hi2, hunit, ?_⟩
  rw [hAB]
  refine (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (le_of_eq ?_))
  simp [Fintype.card_sum, ← hcd1, ← hcd2]
  ring

/-- The Gram matrix of rows that are zero or unit vectors is diagonal. -/
theorem gram_unit_diag (V' : Matrix β ρ (ZMod 2)) (hV' : ∀ i, V' i = 0 ∨ ∃ o, V' i = Pi.single o 1)
    (z : β → ZMod 2) : ∃ δ : ρ → ZMod 2, V'ᵀ * diagonal z * V' = diagonal δ := by
  refine ⟨fun p => (V'ᵀ * diagonal z * V') p p, ?_⟩
  ext p q
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [diagonal_apply_ne _ hpq, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hV' i with h | ⟨o, h⟩
    · have : V' i p = 0 := by rw [h]; rfl
      simp [this]
    · have hp : V' i p = (Pi.single o 1 : ρ → ZMod 2) p := by rw [h]
      have hq : V' i q = (Pi.single o 1 : ρ → ZMod 2) q := by rw [h]
      rw [hp, hq]
      by_cases hop : p = o
      · subst hop; simp [Ne.symm hpq]
      · simp [Pi.single_apply, hop]

theorem rank_gram_sub_le {F : Type*} [Field F] (V V' : Matrix β ρ F) (Z : Matrix β β F) :
    (Vᵀ * Z * V - V'ᵀ * Z * V').rank ≤ 2 * (V - V').rank := by
  have h : Vᵀ * Z * V - V'ᵀ * Z * V' = (V - V')ᵀ * Z * V + V'ᵀ * Z * (V - V') := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h]
  refine (rank_add_le _ _).trans ?_
  have h1 : ((V - V')ᵀ * Z * V).rank ≤ (V - V').rank := by
    rw [Matrix.mul_assoc]
    exact (rank_mul_le_left _ _).trans (rank_transpose _).le
  have h2 : (V'ᵀ * Z * (V - V')).rank ≤ (V - V').rank := rank_mul_le_right _ _
  omega

end CritFPTAS.BinMat
