import CritFPTAS.IntegT14

/-!
# (I14) on public tables: non-vacuity of the restated class (GAPS.md P16)

Design: `formalization/reports/I14-design.md` §3.

The old (I14), `CritFPTAS.continuation_vector_decomp`, is trivially true: its approximants `a_s` are
arbitrary functions of the history, so one term `a = b` with size `0` works (P16).  In the
restatement `CritFPTAS.I14.continuation_vector_decomp_T` the approximants are
`approx c P = ∑_S 1{S ⊆ D(P)} c_S` with **fixed** vectors `c_S ∈ E`, so the P16 witness does not
typecheck.  Its closest analogue in the new class is a **single-set witness**
`c = Pi.single S₀ c₀`, whose approximant is `1{S₀ ⊆ D(P)} c₀` (for `S₀ = ∅`: the constant `c₀`).

This file shows, on a four-vertex example with the empty table, the identity contraction product
on `E = ℝ`, terminal vector `1`, cut `j = 1`, one suffix step and the dart `0 → 1`:

* `contVec_p₁ : b(p₁) = 1` and `contVec_p₂ : b(p₂) = 1/2` — two live prefixes with the same end dart
  and different continuation vectors (the prefix `p₂` erased the vertex `2`, which kills two of the
  four continuations);
* `single_set_errSq_gt` — **every single-set witness has squared error `> (1/16)²`**, whatever its
  vector and its set;
* `not_I14_single_set` — consequently the restriction of the frozen statement to single-set
  witnesses is **false**, for every choice of the table constants `(a, CJ ≥ 0, k₀)` and of `θ`;
* `two_set_exact` — sanity check that the class is the right one: the two-set witness
  `c_∅ = 1/2`, `c_{{(0, (none, a₁))}} = 1/2` is exact, with weighted norm `1/4 + θ⁻¹/4`.

## The example (`d = 2`, vertices `Fin 4`)

Edges `0–1, 0–2, 1–2, 1–3`; root `0`; slots list the neighbours other than the arrival vertex in
increasing order.  From the root, `a₁ = (id, 0)` moves to `1` deleting nothing, and
`a₂ = (swap, 1)` deletes slot `1` (vertex `2`) and moves to `1`.  Both prefixes end at the dart
`0 → 1`, and they are the only live prefixes of length one there (`endDart_eq`).  From `1`
(entered from `0`) the slots are `[2, 3]`: after `a₁` all four letters are live, after `a₂` only
the two letters moving to `3` (`live_p₂_iff`).

**Scope (honest).** This refutes the P16 witness shape.  It does not show that the polynomial
weighted bound is non-trivial for long prefixes; see the design report §3 for the discussion
(exact witnesses always exist; for `j = O(log((n+2)/ε))` one set per prefix already meets the
bound, so the content of (I14) is the uniformity in `j`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS

namespace I14

open Finset
open scoped RealInnerProductSpace

/-! ## Generic: the identity contraction product -/

section IdProduct

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d) (𝔗 : PublicTable V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The contraction product whose matrices are all the identity. -/
def idMats (k : ℕ) : TableMats V d k E := fun _ _ _ _ _ => ContinuousLinearMap.id ℝ E

theorem sufProd_idMats {j : ℕ} : ∀ {m : ℕ} (w : Word d (j + m)),
    sufProd P 𝔗 (idMats 𝔗.k) w = ContinuousLinearMap.id ℝ E
  | 0, _ => rfl
  | m + 1, w => by
    show tableStep P 𝔗 (fun _ _ _ _ _ => ContinuousLinearMap.id ℝ E) (Fin.tail w) (w 0) ∘L
      sufProd P 𝔗 (idMats 𝔗.k) (m := m) (Fin.tail w) = _
    rw [sufProd_idMats (m := m), tableStep_const_id]
    rfl

open Classical in
/-- For the identity product, `b(P)` is the full-survival mass of the continuations times `v`. -/
theorem contVec_idMats [CompleteSpace E] (v : E) (j m : ℕ) (p : Word d j) :
    contVec P 𝔗 (idMats 𝔗.k) v j m p =
      (∑ q : Word d m, if P.live (joinW q p) then mass d m else 0) • v := by
  unfold contVec
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sufProd_idMats, ContinuousLinearMap.adjoint_id]
  rfl

open Classical in
/-- One suffix step: the continuations are the letters. -/
theorem sum_one_step {X : Type*} [AddCommMonoid X] {j : ℕ} (p : Word d j)
    (F : Word d (j + 1) → X) :
    ∑ q : Word d 1, F (joinW q p) = ∑ ℓ : Letter d, F (ext p ℓ) := by
  rw [sum_word_succ 0]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Fintype.sum_unique]
  rfl

end IdProduct

/-! ## Generic: single-set and additive witnesses -/

section Witness

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} (P : DirectedProblem V d)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The approximant of a single-set witness is `1{S₀ ⊆ D(P)} c₀`. -/
theorem approx_single (S₀ : Finset (V × MoveType V d)) (c₀ : E) {j : ℕ} (p : Word d j) :
    approx P (Pi.single S₀ c₀) p = if S₀ ⊆ typeSet P p then c₀ else 0 := by
  unfold approx
  rw [Finset.sum_eq_single S₀]
  · rw [Pi.single_eq_same]
  · intro S _ hS
    rw [Pi.single_eq_of_ne hS]
    simp
  · intro h
    exact absurd (Finset.mem_univ S₀) h

/-- The approximant is additive in the coefficients. -/
theorem approx_add (c c' : Finset (V × MoveType V d) → E) {j : ℕ} (p : Word d j) :
    approx P (c + c') p = approx P c p + approx P c' p := by
  unfold approx
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

end Witness

/-! ## The four-vertex example -/

namespace NV

/-- Directed edge pairs of `0–1, 0–2, 1–2, 1–3`. -/
def edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (1, 3), (3, 1)]

/-- The example graph. -/
def G : SimpleGraph (Fin 4) where
  Adj a b := (a, b) ∈ edges
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable ((a, b) ∈ edges))

/-- Slots: the neighbours of `v` other than the arrival vertex `p`, in increasing order. -/
def slots (v : Fin 4) (p : Option (Fin 4)) (j : Fin 2) : Option (Fin 4) :=
  (((List.finRange 4).filter fun u => decide ((v, u) ∈ edges)).filter
    fun u => decide (p ≠ some u))[j.val]?

theorem slot_adj : ∀ v p j u, slots v p j = some u → G.Adj v u ∧ p ≠ some u := by decide

theorem slot_inj : ∀ v p j k u, slots v p j = some u → slots v p k = some u → j = k := by decide

theorem slot_cover : ∀ v p u, u ∈ (Finset.univ : Finset (Fin 4)) → G.Adj v u → p ≠ some u →
    (p = none → v = 0) → (∀ x, p = some x → G.Adj v x) → ∃ j, slots v p j = some u := by decide

/-- The example directed problem (`d = 2`, `S` = all four vertices, root `0`). -/
def P : DirectedProblem (Fin 4) 2 where
  G := G
  decAdj := inferInstance
  S := Finset.univ
  root := 0
  root_mem := Finset.mem_univ _
  slots := slots
  slot_adj := slot_adj
  slot_inj := slot_inj
  slot_cover := slot_cover

/-- From the root: move to `1` (slot `0`), deleting nothing. -/
def a₁ : Letter 2 := (1, 0)
/-- From the root: delete slot `1` (vertex `2`), move to `1` (slot `0`). -/
def a₂ : Letter 2 := (Equiv.swap 0 1, 1)

/-- The two prefixes of length one. -/
def p₁ : Word 2 1 := ext (hroot 2) a₁
def p₂ : Word 2 1 := ext (hroot 2) a₂

/-- The common end dart `0 → 1`. -/
def δ₀ : Option (Fin 4) × Fin 4 := (some 0, 1)

theorem p₁_ne_p₂ : p₁ ≠ p₂ := by decide

theorem endDart_p₁ : endDart P p₁ = some δ₀ := by decide
theorem endDart_p₂ : endDart P p₂ = some δ₀ := by decide

/-- `p₁, p₂` are the only prefixes of length one ending at the dart `0 → 1`. -/
theorem endDart_eq : ∀ p : Word 2 1, endDart P p = some δ₀ → p = p₁ ∨ p = p₂ := by decide

/-- After `p₁` every letter is live. -/
theorem live_p₁ : ∀ ℓ : Letter 2, P.live (ext p₁ ℓ) := by
  unfold DirectedProblem.live
  decide

/-- After `p₂` exactly the two letters moving to `3` are live. -/
theorem live_p₂_iff : ∀ ℓ : Letter 2, P.live (ext p₂ ℓ) ↔ (ℓ = (Equiv.swap 0 1, 0) ∨ ℓ = (1, 1)) := by
  unfold DirectedProblem.live
  decide

theorem pastType_p₁ : P.pastType p₁ 0 = some (none, a₁) := by decide
theorem pastType_p₂ : P.pastType p₂ 0 = some (none, a₂) := by decide
theorem a₁_ne_a₂ : a₁ ≠ a₂ := by decide

/-- The empty table, the identity product on `ℝ`. -/
abbrev 𝔗₀ : PublicTable (Fin 4) 2 := PublicTable.empty (Fin 4) 2
noncomputable abbrev M₀ : TableMats (Fin 4) 2 𝔗₀.k ℝ := idMats 𝔗₀.k

theorem mass_one : mass 2 1 = 1 / 4 := by
  unfold mass
  norm_num [Nat.factorial]

theorem card_letter : Fintype.card (Letter 2) = 4 := by
  simp [Letter, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]

/-- **`b(p₁) = 1`**: all four continuations survive. -/
theorem contVec_p₁ : contVec P 𝔗₀ M₀ (1 : ℝ) 1 1 p₁ = 1 := by
  classical
  rw [contVec_idMats, sum_one_step p₁ (fun w => if P.live w then mass 2 1 else 0)]
  simp only [live_p₁, if_true, Finset.sum_const, Finset.card_univ, card_letter, mass_one,
    nsmul_eq_mul, smul_eq_mul]
  norm_num

/-- **`b(p₂) = 1/2`**: two of the four continuations survive the erasure of vertex `2`. -/
theorem contVec_p₂ : contVec P 𝔗₀ M₀ (1 : ℝ) 1 1 p₂ = 1 / 2 := by
  classical
  rw [contVec_idMats, sum_one_step p₂ (fun w => if P.live w then mass 2 1 else 0)]
  have hne : ((Equiv.swap 0 1, 0) : Letter 2) ≠ (1, 1) := by decide
  have h : ∀ ℓ : Letter 2, (if P.live (ext p₂ ℓ) then mass 2 1 else 0) =
      if ℓ ∈ ({(Equiv.swap 0 1, 0), (1, 1)} : Finset (Letter 2)) then mass 2 1 else 0 := by
    intro ℓ
    by_cases hℓ : P.live (ext p₂ ℓ)
    · rw [if_pos hℓ, if_pos (by simpa using (live_p₂_iff ℓ).1 hℓ)]
    · rw [if_neg hℓ, if_neg (by simpa using fun h => hℓ ((live_p₂_iff ℓ).2 h))]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hne, mass_one,
    smul_eq_mul, nsmul_eq_mul]
  norm_num

/-- The squared error at the dart `0 → 1` is the sum of the two prefix terms. -/
theorem errSq_eq (c : Finset (Fin 4 × MoveType (Fin 4) 2) → ℝ) :
    errSq P 𝔗₀ M₀ (1 : ℝ) 1 1 δ₀ c =
      1 / 4 * (1 - approx P c p₁) ^ 2 + 1 / 4 * (1 / 2 - approx P c p₂) ^ 2 := by
  classical
  unfold errSq
  rw [Fintype.sum_eq_add p₁ p₂ p₁_ne_p₂]
  · rw [if_pos endDart_p₁, if_pos endDart_p₂, contVec_p₁, contVec_p₂, mass_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  · rintro p ⟨h₁, h₂⟩
    have : endDart P p ≠ some δ₀ := fun h => (endDart_eq p h).elim h₁ h₂
    rw [if_neg this, zero_mul]

private theorem not_single_le (S₀ : Finset (Fin 4 × MoveType (Fin 4) 2)) (c₀ : ℝ) :
    ¬ errSq P 𝔗₀ M₀ (1 : ℝ) 1 1 δ₀ (Pi.single S₀ c₀) ≤ (1 / 16 : ℝ) ^ 2 := by
  rw [errSq_eq, approx_single, approx_single]
  split_ifs <;> nlinarith [sq_nonneg (c₀ - 3 / 4), sq_nonneg (c₀ - 1), sq_nonneg (c₀ - 1 / 2)]

/-- **No single-set witness works**: for every set `S₀` and every vector `c₀`, the squared error of
`Pi.single S₀ c₀` at the dart `0 → 1` exceeds `(1/16)²`. -/
theorem single_set_errSq_gt (S₀ : Finset (Fin 4 × MoveType (Fin 4) 2)) (c₀ : ℝ) :
    (1 / 16 : ℝ) ^ 2 < errSq P 𝔗₀ M₀ (1 : ℝ) 1 1 δ₀ (Pi.single S₀ c₀) := by
  rw [← not_le]
  exact not_single_le S₀ c₀

/-- **Sanity check: an exact two-set witness.**  `c_∅ = 1/2`, `c_{{(0,(none,a₁))}} = 1/2`
reproduces `b` at the dart `0 → 1` exactly, with weighted norm `1/4 + θ⁻¹/4`. -/
theorem two_set_exact (θ : ℝ) :
    let c : Finset (Fin 4 × MoveType (Fin 4) 2) → ℝ :=
      Pi.single ∅ (1 / 2) + Pi.single {((0 : Fin 4), ((none : Option (Fin 4)), a₁))} (1 / 2)
    errSq P 𝔗₀ M₀ (1 : ℝ) 1 1 δ₀ c = 0 ∧ wNorm θ c = 1 / 4 + θ⁻¹ / 4 := by
  intro c
  have hne : (∅ : Finset (Fin 4 × MoveType (Fin 4) 2)) ≠
      {((0 : Fin 4), ((none : Option (Fin 4)), a₁))} := by
    intro h
    exact Finset.empty_ne_singleton _ h
  have h₁ : ({((0 : Fin 4), ((none : Option (Fin 4)), a₁))} : Finset _) ⊆ typeSet P p₁ := by
    rw [Finset.singleton_subset_iff]
    simp [typeSet, pastType_p₁]
  have h₂ : ¬ ({((0 : Fin 4), ((none : Option (Fin 4)), a₁))} : Finset _) ⊆ typeSet P p₂ := by
    rw [Finset.singleton_subset_iff]
    simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and, pastType_p₂]
    intro h
    exact a₁_ne_a₂ (Prod.ext_iff.1 (Option.some.inj h)).2.symm
  refine ⟨?_, ?_⟩
  · rw [errSq_eq, approx_add, approx_add, approx_single, approx_single, approx_single,
      approx_single, if_pos (Finset.empty_subset _), if_pos (Finset.empty_subset _), if_pos h₁,
      if_neg h₂]
    norm_num
  · unfold wNorm
    rw [Fintype.sum_eq_add _ _ hne]
    · simp only [c, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        Pi.single_eq_of_ne hne.symm, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
        Real.norm_eq_abs]
      norm_num
      ring
    · rintro S ⟨hS₁, hS₂⟩
      simp [c, Pi.single_eq_of_ne hS₁, Pi.single_eq_of_ne hS₂]

end NV

open NV in
/-- **Non-vacuity of the restated (I14) against the P16 witness shape.**  The restriction of the
frozen statement `continuation_vector_decomp_T` to single-set witnesses `Pi.single S₀ c₀` (the
analogue of P16's "one term `a = b` with `sz = 0`"; for `S₀ = ∅` the constant witness) is false,
for every choice of table constants `(a, CJ ≥ 0, k₀)`, every `θ` and every `C_θ`: the four-vertex
example with the empty table, the identity product on `ℝ` and `ε = 1/16` is a counterexample. -/
theorem not_I14_single_set (a CJ : ℝ) (k₀ : ℕ) (hCJ : 0 ≤ CJ) (θ : ℝ) :
    ¬ ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V 2) (n : ℕ),
      P.S.card ≤ n → ∀ (𝔗 : PublicTable V 2), TabConst a CJ k₀ 𝔗 →
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        (M : TableMats V 2 𝔗.k E) (v : E), (∀ t p c ℓ o, ‖M t p c ℓ o‖ ≤ 1) → ‖v‖ ≤ 1 →
      ∀ (j m : ℕ) (δ : Option V × V) (ε : ℝ), 0 < ε → ε ≤ 1 →
        ∃ (S₀ : Finset (V × MoveType V 2)) (c₀ : E),
          wNorm θ (Pi.single S₀ c₀) ≤ (((n : ℝ) + 2) / ε) ^ Cθ ∧
            errSq P 𝔗 M v j m δ (Pi.single S₀ c₀) ≤ ε ^ 2 := by
  rintro ⟨Cθ, h⟩
  obtain ⟨S₀, c₀, -, herr⟩ := h (Fin 4) NV.P 4 (by simp [NV.P]) 𝔗₀
    (tabConst_empty (Fin 4) a hCJ k₀) ℝ M₀ 1
    (fun _ _ _ _ _ => ContinuousLinearMap.norm_id_le) (by simp) 1 1 δ₀ (1 / 16) (by norm_num)
    (by norm_num)
  exact NV.not_single_le S₀ c₀ herr

end I14

end CritFPTAS
