import CritFPTAS.KLAMirror
import CritFPTAS.KLAPrimTime
import CriticalCounting.Walks.Cost.HCArith
import CriticalCounting.Walks.Cost.HCLevelBase

/-!
# K-LA (obligation `klakit`): the shared sorry-free definitions and proved nodes (v1)

Design: `formalization/reports/KLA-design.md` §12 (statement review v1 and the parallel proving
plan).  This module collects every definition and every **proved** node and target of the v0
files `KLANodes.lean` and `KLA.lean`, so that the node proof files
`lean/CritFPTAS/klakitN_<node>.lean` import a **sorry-free** module.  It was split out of v0
without changing any statement or definition body; the only text changes are the status labels of
`projRankOne_spec` and `sqrtLoRel_bracket` (`[STATED]` → `[PROVED]`, review P7).

New in v1 (review round): the definition `LDLLev` (level-entry invariant, interface of the split
of the Bareiss node `ldlInv_bits`, report §12.3) and the proved helpers `LDLInv.mono`,
`LDLLev.mono`.

Status labels: **[PROVED]** sorry-free, `#print axioms` = `[propext, Classical.choice,
Quot.sound]`.  No hypothesis is a source input: every statement is about the fixed definitions of
`KLADefs.lean`/`KLAMirror.lean`.  Symmetry of the input is assumed exactly where the source assumes
it ("exact LDLᵀ" of the symmetric matrices `H`, `I − AᵀA`, Gram matrices).

The skeleton template with the open (frozen, `sorry`) node statements is `KLANodes.lean`; the
target template is `KLA.lean` (`ldlQ_bits`, `ldlQM_time_le`).  Neither may be imported by a node
proof file.
-/
namespace CritFPTAS.KLA

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-! ## 1. Algebra of the bordered factor -/

@[simp] theorem consL_zero_zero {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ) :
    consL m L 0 0 = 1 := rfl
@[simp] theorem consL_zero_succ {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (j : Fin n) : consL m L 0 j.succ = 0 := rfl
@[simp] theorem consL_succ_zero {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (i : Fin n) : consL m L i.succ 0 = m i := rfl
@[simp] theorem consL_succ_succ {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (i j : Fin n) : consL m L i.succ j.succ = L i j := rfl

/-- Entries of `L·diag D·Lᵀ`. -/
theorem ldl_apply {n : ℕ} (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) (a b : Fin n) :
    (L * diagonal D * Lᵀ) a b = ∑ k, L a k * D k * L b k := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- **[PROVED]** The bordered product, entry by entry. -/
theorem consL_ldl {n : ℕ} (m : Fin n → ℚ) (L : Matrix (Fin n) (Fin n) ℚ) (p : ℚ)
    (D : Fin n → ℚ) :
    (consL m L * diagonal (Fin.cons p D : Fin (n + 1) → ℚ) * (consL m L)ᵀ) 0 0 = p ∧
    (∀ j, (consL m L * diagonal (Fin.cons p D : Fin (n + 1) → ℚ) * (consL m L)ᵀ) 0 j.succ
      = p * m j) ∧
    (∀ i, (consL m L * diagonal (Fin.cons p D : Fin (n + 1) → ℚ) * (consL m L)ᵀ) i.succ 0
      = m i * p) ∧
    (∀ i j, (consL m L * diagonal (Fin.cons p D : Fin (n + 1) → ℚ) * (consL m L)ᵀ) i.succ j.succ
      = m i * p * m j + (L * diagonal D * Lᵀ) i j) := by
  refine ⟨?_, fun j => ?_, fun i => ?_, fun i j => ?_⟩ <;>
    simp [ldl_apply, Fin.sum_univ_succ]

/-! ## 2. Correctness of `ldlQ` -/

theorem schur_symm {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (hS : ∀ i j, S i j = S j i) : ∀ i j, schur S i j = schur S j i := by
  intro i j
  simp only [schur]
  rw [hS i.succ j.succ, hS i.succ 0, hS 0 j.succ]
  ring

theorem find_none_row {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (h : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) = none) :
    ∀ j : Fin n, S 0 j.succ = 0 := by
  intro j
  have := List.find?_eq_none.1 h j (List.mem_finRange j)
  simpa using this

theorem find_some_row {n : ℕ} {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ} {j : Fin n}
    (h : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) = some j) :
    S 0 j.succ ≠ 0 := by
  have := List.find?_some h
  simpa using this

/-- **[PROVED] Soundness of `ldlQ`** (source: "`ldlQ_sound` (`S = LDLᵀ`, `D ≥ 0` ⇒ PSD)",
COMPUTABLE-SIMPLIFIED §3 Step 2): for symmetric `S`, a `psd` output is an exact factorization
`S = L·diag D·Lᵀ` with `D ≥ 0` and `L` unit lower triangular. -/
theorem ldlQ_sound_aux : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, S i j = S j i) →
    ∀ L D, ldlQ n S = .psd L D →
      S = L * diagonal D * Lᵀ ∧ (∀ i, 0 ≤ D i) ∧ (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0)
  | 0, S, _, L, D, _ => ⟨by ext i; exact i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | n + 1, S, hS, L, D, h => by
    by_cases hneg : S 0 0 < 0
    · rw [ldlQ, if_pos hneg] at h; cases h
    by_cases hz : S 0 0 = 0
    · rw [ldlQ, if_neg hneg, if_pos hz] at h
      cases hf : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
      | some j => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        have hrow := find_none_row hf
        cases hr : ldlQ n (S.submatrix Fin.succ Fin.succ) with
        | neg x => rw [hr] at h; cases h
        | psd L' D' =>
          rw [hr] at h
          cases h
          obtain ⟨h1, h2, h3, h4⟩ := ldlQ_sound_aux n _ (fun i j => hS _ _) L' D' hr
          obtain ⟨e00, e0s, es0, ess⟩ := consL_ldl (fun _ => 0) L' 0 D'
          refine ⟨?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
          · ext a b
            refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
            · rw [e00, hz]
            · rw [e0s, hrow]; ring
            · rw [es0, hS, hrow]; ring
            · rw [ess, ← h1]; simp
          · refine Fin.cases ?_ (fun i => ?_) i
            · simp
            · simpa using h2 i
          · refine Fin.cases ?_ (fun i => ?_) i
            · rfl
            · simpa using h3 i
          · revert hij
            refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
              intro hij
            · exact absurd hij (lt_irrefl _)
            · rfl
            · exact absurd hij (not_lt.2 (Fin.zero_le _))
            · exact h4 i j (Fin.succ_lt_succ_iff.1 hij)
    · have hp : 0 < S 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
      rw [ldlQ, if_neg hneg, if_neg hz] at h
      cases hr : ldlQ n (schur S) with
      | neg x => rw [hr] at h; cases h
      | psd L' D' =>
        rw [hr] at h
        cases h
        obtain ⟨h1, h2, h3, h4⟩ := ldlQ_sound_aux n _ (schur_symm hS) L' D' hr
        obtain ⟨e00, e0s, es0, ess⟩ := consL_ldl (fun i => S i.succ 0 / S 0 0) L' (S 0 0) D'
        refine ⟨?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
        · ext a b
          refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
          · rw [e00]
          · rw [e0s, hS b.succ 0]; field_simp
          · rw [es0]; field_simp
          · rw [ess, ← h1]
            simp only [schur]
            rw [hS b.succ 0]
            field_simp
            ring
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hp.le
          · simpa using h2 i
        · refine Fin.cases ?_ (fun i => ?_) i
          · rfl
          · simpa using h3 i
        · revert hij
          refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
            intro hij
          · exact absurd hij (lt_irrefl _)
          · rfl
          · exact absurd hij (not_lt.2 (Fin.zero_le _))
          · exact h4 i j (Fin.succ_lt_succ_iff.1 hij)

/-- **[PROVED]** The zero-pivot direction (remote `H/LdlZeroWitness.ldlZeroWitness_quadForm`,
adapted): for symmetric `S` with `S 0 0 = 0` and `a = S 0 (j+1) ≠ 0`, `xᵀSx = −2a²`. -/
theorem zeroWit_qf {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (j : Fin n)
    (hS : ∀ i j, S i j = S j i) (h00 : S 0 0 = 0) (ha : S 0 j.succ ≠ 0) :
    zeroWit S j ⬝ᵥ (S *ᵥ zeroWit S j) = -2 * S 0 j.succ ^ 2 := by
  have hw : (fun i : Fin n => if (i : ℕ) = j then (1 : ℚ) else 0) = Pi.single j 1 := by
    funext i; simp [Pi.single_apply, Fin.val_inj]
  unfold zeroWit
  rw [hw, qf_cons]
  have s1 : ∑ l, S 0 l.succ * (Pi.single j (1 : ℚ) : Fin n → ℚ) l = S 0 j.succ := by
    simp [Pi.single_apply]
  have s2 : ∑ i, (Pi.single j (1 : ℚ) : Fin n → ℚ) i * S i.succ 0 = S 0 j.succ := by
    simp [Pi.single_apply, hS j.succ 0]
  have s3 : (Pi.single j (1 : ℚ) : Fin n → ℚ) ⬝ᵥ
      (S.submatrix Fin.succ Fin.succ *ᵥ (Pi.single j (1 : ℚ) : Fin n → ℚ)) = S j.succ j.succ := by
    simp
  rw [s1, s2, s3, h00]
  have h2a : S 0 j.succ + S 0 j.succ ≠ 0 := by
    intro h; apply ha; linarith
  field_simp
  ring

/-- **[PROVED] Witness soundness** (source: "`ldlQ_witness` (`xᵀSx < 0`)"): for symmetric `S`, a
`neg x` output is a negative direction. -/
theorem ldlQ_witness_aux : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, S i j = S j i) →
    ∀ x, ldlQ n S = .neg x → x ⬝ᵥ (S *ᵥ x) < 0
  | 0, S, _, x, h => by rw [ldlQ] at h; cases h
  | n + 1, S, hS, x, h => by
    by_cases hneg : S 0 0 < 0
    · rw [ldlQ, if_pos hneg] at h
      cases h
      rw [qf_cons]
      simpa [dotProduct, mulVec] using hneg
    by_cases hz : S 0 0 = 0
    · rw [ldlQ, if_neg hneg, if_pos hz] at h
      cases hf : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
      | some j =>
        rw [hf] at h
        cases h
        have ha := find_some_row hf
        rw [zeroWit_qf S j hS hz ha]
        have := pow_pos (abs_pos.2 ha) 2
        rw [sq_abs] at this
        linarith
      | none =>
        rw [hf] at h
        cases hr : ldlQ n (S.submatrix Fin.succ Fin.succ) with
        | psd L D => rw [hr] at h; cases h
        | neg x' =>
          rw [hr] at h
          cases h
          have ih := ldlQ_witness_aux n _ (fun i j => hS _ _) x' hr
          rw [qf_cons, hz]
          simp only [zero_mul, zero_add]
          exact ih
    · have hp : 0 < S 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
      rw [ldlQ, if_neg hneg, if_neg hz] at h
      cases hr : ldlQ n (schur S) with
      | psd L D => rw [hr] at h; cases h
      | neg x' =>
        rw [hr] at h
        cases h
        have ih := ldlQ_witness_aux n (schur S) (schur_symm hS) x' hr
        rw [qf_schur] at ih
        rw [qf_cons]
        have hb : ∑ i, x' i * S i.succ 0 = ∑ l, S 0 l.succ * x' l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hS i.succ 0]; ring
        rw [hb] at ih ⊢
        set a := ∑ l, S 0 l.succ * x' l
        set Q := x' ⬝ᵥ (S.submatrix Fin.succ Fin.succ *ᵥ x')
        have key : S 0 0 * ((0 - a) / S 0 0) ^ 2 + (0 - a) / S 0 0 * a + (0 - a) / S 0 0 * a + Q
            = Q - a * a / S 0 0 := by
          field_simp
          ring
        rw [key]
        exact ih

/-- **[PROVED] Positive definite input** (learner.md Lemma 9: "Let `H°_j = L_j D_j L_jᵀ` be the
exact LDLᵀ, with `D_j > 0`"): for symmetric positive definite `S` (elementary form), `ldlQ`
returns factors with all pivots positive (reuses `Walks.Solve.schur_posDef`). -/
theorem ldlQ_posDef_aux : ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, S i j = S j i) →
    (∀ x, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) → ∃ L D, ldlQ n S = .psd L D ∧ ∀ i, 0 < D i
  | 0, S, _, _ => ⟨0, 0, rfl, fun i => i.elim0⟩
  | n + 1, S, hS, hpd => by
    obtain ⟨hp, hS'⟩ := schur_posDef S hpd
    obtain ⟨L', D', hr, hD'⟩ := ldlQ_posDef_aux n (schur S) (schur_symm hS) hS'
    refine ⟨consL (fun i => S i.succ 0 / S 0 0) L', Fin.cons (S 0 0) D', ?_, fun i => ?_⟩
    · rw [ldlQ, if_neg (not_lt.2 hp.le), if_neg hp.ne', hr]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hp
      · simpa using hD' i

/-! ## 3. Bit and time bounds of `ldlQ` (Bareiss) -/

/-- The size invariant along the elimination (the analogue of the old `Walks.Solve.ElimInv`):
every entry of every level, every output rational of every level, and every suffix sum of a
witness lift has `sizeQ ≤ σ`. -/
def LDLInv (σ : ℕ) : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Prop
  | 0, _ => True
  | n + 1, S =>
    (∀ i j, sizeQ (S i j) ≤ σ) ∧ (ldlQ (n + 1) S).AllQ (fun q => sizeQ q ≤ σ) ∧
    (S 0 0 = 0 → LDLInv σ n (S.submatrix Fin.succ Fin.succ)) ∧
    (0 < S 0 0 → LDLInv σ n (schur S) ∧
      ∀ x, ldlQ n (schur S) = .neg x →
        ∀ j, sizeQ (((List.finRange n).drop j).map (fun l => S 0 l.succ * x l)).sum ≤ σ)

/-- **[PROVED]** The invariant bounds the output. -/
theorem ldlInv_allQ {σ : ℕ} : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ}, LDLInv σ n S →
    (ldlQ n S).AllQ (fun q => sizeQ q ≤ σ)
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | _ + 1, _, h => h.2.1

/-- **[PROVED] (v1)** The invariant is monotone in its bound. -/
theorem LDLInv.mono {σ σ' : ℕ} (h : σ ≤ σ') : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ},
    LDLInv σ n S → LDLInv σ' n S
  | 0, _, _ => trivial
  | n + 1, S, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨fun i j => (h1 i j).trans h, ?_, fun hz => LDLInv.mono h (h3 hz),
      fun hp => ⟨LDLInv.mono h (h4 hp).1, fun x hx j => ((h4 hp).2 x hx j).trans h⟩⟩
    revert h2
    cases ldlQ (n + 1) S with
    | psd L D => exact fun h2 => ⟨fun i j => (h2.1 i j).trans h, fun i => (h2.2 i).trans h⟩
    | neg x => exact fun h2 i => (h2 i).trans h

/-- **(v1) The level-entry invariant** (interface of the split of the Bareiss node `ldlInv_bits`,
report §12.3): every entry of every recursion level of `ldlQ` (both branches of the zero-pivot
test, exactly as in `LDLInv`) has `sizeQ ≤ σ`.  A definition, not an assertion. -/
def LDLLev (σ : ℕ) : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → Prop
  | 0, _ => True
  | n + 1, S =>
    (∀ i j, sizeQ (S i j) ≤ σ) ∧ (S 0 0 = 0 → LDLLev σ n (S.submatrix Fin.succ Fin.succ)) ∧
    (0 < S 0 0 → LDLLev σ n (schur S))

/-- **[PROVED] (v1)** The level-entry invariant is monotone in its bound. -/
theorem LDLLev.mono {σ σ' : ℕ} (h : σ ≤ σ') : ∀ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ},
    LDLLev σ n S → LDLLev σ' n S
  | 0, _, _ => trivial
  | _ + 1, _, ⟨h1, h2, h3⟩ =>
    ⟨fun i j => (h1 i j).trans h, fun hz => LDLLev.mono h (h2 hz), fun hp => LDLLev.mono h (h3 hp)⟩

/-- **[PROVED]** Absorbing a polynomial in a polynomial (`X = n + s + 2`). -/
theorem pow_compose_le (C₁ C₂ n s : ℕ) :
    (n + (n + s + 2) ^ C₂ + 2) ^ C₁ ≤ (n + s + 2) ^ ((C₂ + 2) * C₁) := by
  have hX : 2 ≤ n + s + 2 := by omega
  set X := n + s + 2
  have h1 : 1 ≤ X ^ C₂ := Nat.one_le_pow _ _ (by omega)
  have h2 : n + X ^ C₂ + 2 ≤ X ^ (C₂ + 2) := by
    have e : X ^ (C₂ + 2) = X ^ C₂ * X * X := by ring
    rw [e]
    have : X ^ C₂ * X ≥ X ^ C₂ * 2 := Nat.mul_le_mul_left _ hX
    have h3 : X ^ C₂ * X * X ≥ X ^ C₂ * X * 2 := Nat.mul_le_mul_left _ hX
    have h4 : X ^ C₂ * X ≥ X := by nlinarith
    omega
  calc (n + X ^ C₂ + 2) ^ C₁ ≤ (X ^ (C₂ + 2)) ^ C₁ := Nat.pow_le_pow_left h2 _
    _ = X ^ ((C₂ + 2) * C₁) := by rw [← pow_mul]

/-! ## 4. Solve and inverse (reused) -/

/-- **[PROVED]** (`Walks.Solve.solve_posDef`, verbatim.) -/
theorem solveQ_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) (y : Fin n → ℚ) : A *ᵥ solveQ n A y = y :=
  CriticalCounting.Walks.Solve.solve_posDef A hA y

/-- **[PROVED]** (`Walks.Solve.solve_psd`, verbatim.) -/
theorem solveQ_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hs : ∀ i j, A i j = A j i)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) {y z : Fin n → ℚ} (hz : A *ᵥ z = y) :
    A *ᵥ solveQ n A y = y :=
  (CriticalCounting.Walks.Solve.solve_psd hs hpsd hz).1

/-- **[PROVED]** One common denominator (`Walks.Cost.solve_grid`, verbatim). -/
theorem solveQ_grid {N Nb s : ℕ} (hN : N ≤ Nb) (A : Matrix (Fin N) (Fin N) ℚ) (y : Fin N → ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    ∃ D : ℕ, 0 < D ∧ D ≤ CriticalCounting.Walks.Cost.solDen Nb s ∧
      ∀ i, CriticalCounting.Walks.Cost.OnGrid D (CriticalCounting.Walks.Cost.solDen Nb s)
        (solveQ N A y i) :=
  CriticalCounting.Walks.Cost.solve_grid hN A y hA hy

/-- **[PROVED]** Time of one solve (`Walks.Cost.solveM_time_nb`, verbatim). -/
theorem solveQM_time_le {N Nb s : ℕ} (hN : N ≤ Nb) (A : Matrix (Fin N) (Fin N) ℚ)
    (y : Fin N → ℚ) (hA : ∀ i j, sizeQ (A i j) ≤ s) (hy : ∀ i, sizeQ (y i) ≤ s) :
    (solveQM N A y).time ≤ CriticalCounting.Walks.Cost.tSolve Nb s :=
  CriticalCounting.Walks.Cost.solveM_time_nb hN A y hA hy

/-- **[PROVED]** The inverse of a positive definite matrix. -/
theorem invQ_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)) : A * invQ n A = 1 := by
  ext i j
  have h := congrFun (solveQ_posDef A hA (unitQ n j)) i
  rw [Matrix.mul_apply]
  simp only [mulVec, dotProduct] at h
  rw [show ∑ k, A i k * invQ n A k j = ∑ k, A i k * solveQ n A (unitQ n j) k from rfl, h]
  simp [unitQ, Matrix.one_apply, Fin.val_inj]

/-! ## 5. K-PROJ -/

/-- **[PROVED] The rank-one projector update** (source: "K-PROJ | rank-one projector update |
`Q − bbᵀ/‖b‖²`", COMPUTABLE-SIMPLIFIED §2; learner.md Lemma 11 "set `Q ← Q − w wᵀ/‖w‖²` … `w_k ∈
ran Q`, so `Q'` is the projector onto `ran Q ∩ w^⊥`"): for an orthogonal projector `Q` and a
nonzero `b` in its range, `Q' = projRankOne Q b` is an orthogonal projector, kills `b`, has range
inside that of `Q`, and its trace drops by one. -/
theorem projRankOne_spec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ)
    (hQs : Qᵀ = Q) (hQ2 : Q * Q = Q) (hb : Q *ᵥ b = b) (hb0 : b ≠ 0) :
    (projRankOne Q b)ᵀ = projRankOne Q b ∧ projRankOne Q b * projRankOne Q b = projRankOne Q b ∧
      projRankOne Q b *ᵥ b = 0 ∧ projRankOne Q b * Q = projRankOne Q b ∧
      (projRankOne Q b).trace = Q.trace - 1 := by
  set β := ∑ k, b k * b k with hβ
  have hβ0 : β ≠ 0 := fun h => hb0 (dotProduct_self_eq_zero.1 h)
  set P := vecMulVec b b with hPdef
  have hP : projRankOne Q b = Q - β⁻¹ • P := by
    ext i j
    simp only [projRankOne, Matrix.sub_apply, Matrix.smul_apply, hPdef, vecMulVec_apply,
      smul_eq_mul]
    rw [div_eq_inv_mul]
  have hbQ : b ᵥ* Q = b := by
    conv_lhs => rw [← hQs]
    rw [vecMul_transpose, hb]
  have hQP : Q * P = P := by rw [hPdef, mul_vecMulVec, hb]
  have hPQ : P * Q = P := by rw [hPdef, vecMulVec_mul, hbQ]
  have hPP : P * P = β • P := by
    rw [hPdef, vecMulVec_mul_vecMulVec, vecMulVec_smul]
    rfl
  have hc : β⁻¹ * β⁻¹ * β = β⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
  rw [hP]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, hPdef, transpose_vecMulVec, hQs]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ2, Matrix.mul_smul, hQP,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hPQ, hPP, smul_smul, smul_smul, hc]
    abel
  · rw [Matrix.sub_mulVec, hb, Matrix.smul_mulVec, hPdef, vecMulVec_mulVec, op_smul_eq_smul,
      smul_smul]
    show b - (β⁻¹ * β) • b = 0
    rw [inv_mul_cancel₀ hβ0, one_smul, sub_self]
  · rw [Matrix.sub_mul, hQ2, Matrix.smul_mul, hPQ]
  · rw [Matrix.trace_sub, Matrix.trace_smul, hPdef, trace_vecMulVec, smul_eq_mul]
    show Q.trace - β⁻¹ * β = Q.trace - 1
    rw [inv_mul_cancel₀ hβ0]

/-! ## 6. K-SQRT (reused `lowerSqrt`) -/

open CriticalCounting.Walks.HardCore.Arith (lowerSqrt lowerSqrt_nonneg lowerSqrt_le_sqrt
  sqrt_sub_lowerSqrt_le)

/-- **[PROVED] The two brackets** (source: "K-SQRT | rational square-root brackets | lower and
upper"; old `lowerSqrt_le_sqrt`, `sqrt_sub_lowerSqrt_le`). -/
theorem sqrt_bracket {x τ : ℚ} (hx : 0 ≤ x) (hτ : 0 < τ) :
    0 ≤ sqrtLo x τ ∧ (sqrtLo x τ : ℝ) ≤ √(x : ℝ) ∧ √(x : ℝ) ≤ sqrtHi x τ ∧
      sqrtHi x τ - sqrtLo x τ = τ := by
  refine ⟨lowerSqrt_nonneg x τ, lowerSqrt_le_sqrt hx τ, ?_, by simp [sqrtHi, sqrtLo]⟩
  have := sqrt_sub_lowerSqrt_le hx hτ
  simp only [sqrtHi, Rat.cast_add]
  linarith

/-- **[PROVED]** The rational form of the brackets: `(sqrtLo x τ)² ≤ x ≤ (sqrtHi x τ)²`. -/
theorem sqrt_bracket_sq {x τ : ℚ} (hx : 0 ≤ x) (hτ : 0 < τ) :
    sqrtLo x τ ^ 2 ≤ x ∧ x ≤ sqrtHi x τ ^ 2 := by
  obtain ⟨h0, h1, h2, -⟩ := sqrt_bracket hx hτ
  have hs : (0 : ℝ) ≤ √(x : ℝ) := Real.sqrt_nonneg _
  have hsq : √(x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt (by exact_mod_cast hx)
  have h0' : (0 : ℝ) ≤ (sqrtLo x τ : ℝ) := by exact_mod_cast h0
  constructor
  · have : ((sqrtLo x τ : ℚ) : ℝ) ^ 2 ≤ (x : ℝ) := by nlinarith
    exact_mod_cast this
  · have : (x : ℝ) ≤ ((sqrtHi x τ : ℚ) : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this

/-- **[PROVED] Relative brackets** (source: learner.md T4 "rational brackets `s_-² ≤ q ≤ s_+²`
within relative `τ`", Lemma 9 "`(1−τ)d_{j,k} ≤ s²_{j,k} ≤ d_{j,k}` (T4, lower brackets)"). -/
theorem sqrtLoRel_bracket {x τ : ℚ} (hx : 0 < x) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (1 - τ) * x ≤ sqrtLoRel x τ ^ 2 ∧ sqrtLoRel x τ ^ 2 ≤ x := by
  set tol := τ / 2 * x / (x + 1) with htol
  have htol0 : 0 < tol := by positivity
  have h0 := lowerSqrt_nonneg x tol
  have h1 := lowerSqrt_le_sqrt hx.le tol
  have h2 := sqrt_sub_lowerSqrt_le hx.le htol0
  have hsq : sqrtLoRel x τ = lowerSqrt x tol := rfl
  rw [hsq]
  set s := lowerSqrt x tol
  set y := √(x : ℝ) with hydef
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hyy : y ^ 2 = (x : ℝ) := Real.sq_sqrt (by exact_mod_cast hx.le)
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have htolr : ((tol : ℚ) : ℝ) = (τ : ℝ) / 2 * ((x : ℝ) / (x + 1)) := by
    rw [htol]; push_cast; ring
  have hfrac : (x : ℝ) / (x + 1) ≤ y := by
    rw [div_le_iff₀ (by linarith)]
    rw [← hyy]
    nlinarith [mul_nonneg hy0 (sq_nonneg (y - 1 / 2))]
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hτ1r : (τ : ℝ) ≤ 1 := by exact_mod_cast hτ1
  have htl : ((tol : ℚ) : ℝ) ≤ (τ : ℝ) / 2 * y := by
    rw [htolr]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h0
  constructor
  · have hlow : y * (1 - τ / 2) ≤ (s : ℝ) := by linarith
    have h3 : 0 ≤ y * (1 - τ / 2) := mul_nonneg hy0 (by linarith)
    have h4 := mul_self_le_mul_self h3 hlow
    have : ((1 - τ) * x : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  · have : (s : ℝ) ^ 2 ≤ x := by nlinarith
    exact_mod_cast this

/-- **[PROVED]** Size of the lower bracket (old `Walks.Cost.sizeQ_lowerSqrt_le`). -/
theorem sizeQ_sqrtLo_le (x τ : ℚ) : sizeQ (sqrtLo x τ) ≤ sizeQ x + 3 * sizeQ τ + 17 :=
  CriticalCounting.Walks.Cost.sizeQ_lowerSqrt_le x τ

/-- **[PROVED]** Time of the lower bracket (old `Walks.Cost.lowerSqrtM_time_le`). -/
theorem sqrtLoM_time_le (x τ : ℚ) :
    (sqrtLoM x τ).time ≤ CriticalCounting.Walks.Cost.tLowerSqrt (sizeQ x + sizeQ τ) :=
  CriticalCounting.Walks.Cost.lowerSqrtM_time_le x τ

/-! ## 7. K-CERT -/

/-- **[PROVED]** `gramDefect A = 1 − AᵀA`. -/
theorem gramDefect_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) : gramDefect A = 1 - Aᵀ * A := by
  ext i j
  by_cases h : (i : ℕ) = j
  · have hij : i = j := Fin.ext h
    subst hij
    simp [gramDefect, Matrix.mul_apply]
  · have hij : i ≠ j := fun e => h (congrArg Fin.val e)
    simp [gramDefect, h, Matrix.mul_apply, Matrix.one_apply_ne hij]

theorem gramDefect_symm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    ∀ i j, gramDefect A i j = gramDefect A j i := by
  intro i j
  rw [gramDefect_eq]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Matrix.one_apply, Matrix.one_apply]
  congr 1
  · by_cases h : i = j <;> simp [h, eq_comm]
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **[PROVED] Certificate soundness** (learner.md Lemma 10: "exact LDLᵀ gives `I − AᵀA = L D Lᵀ`
… Hence `ContrCert A (Lᵀ) D` holds, since `AᵀA + L D Lᵀ = I`"). -/
theorem contrCertOfLDL_sound_aux {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    {L : Matrix (Fin r) (Fin r) ℚ} {D : Fin r → ℚ} (h : contrCertOfLDL A = some (L, D)) :
    ContrCert A L D := by
  unfold contrCertOfLDL at h
  cases hr : ldlQ r (gramDefect A) with
  | neg x => rw [hr] at h; cases h
  | psd L' D' =>
    rw [hr] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, -, -⟩ := ldlQ_sound_aux r _ (gramDefect_symm A) L' D' hr
    refine ⟨?_, h2⟩
    rw [Matrix.transpose_transpose, ← h1, gramDefect_eq]
    abel

/-- A rational contraction has `xᵀ(1 − AᵀA)x ≥ 0` for rational `x`. -/
theorem qf_gramDefect_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℚ} (hA : IsContrQ A)
    (x : Fin r → ℚ) : 0 ≤ x ⬝ᵥ (gramDefect A *ᵥ x) := by
  have key := hA (ratVec x)
  have hx : (ratOp A (ratVec x)) = ratVec (A *ᵥ x) := by
    ext p
    simp [ratOp, ratVec, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [hx] at key
  have k2 : ‖ratVec (A *ᵥ x)‖ ^ 2 ≤ ‖ratVec x‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) key 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at k2
  have e1 : ∑ i, (ratVec (A *ᵥ x)).ofLp i ^ 2 = (((A *ᵥ x) ⬝ᵥ (A *ᵥ x) : ℚ) : ℝ) := by
    simp [ratVec, dotProduct, sq]
  have e2 : ∑ i, (ratVec x).ofLp i ^ 2 = ((x ⬝ᵥ x : ℚ) : ℝ) := by
    simp [ratVec, dotProduct, sq]
  rw [e1, e2] at k2
  have k3 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x := by exact_mod_cast k2
  have e3 : x ⬝ᵥ (gramDefect A *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [gramDefect_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [e3]
  linarith

/-- **[PROVED] Certificate completeness** (source: "`ldlQ` must be **complete on PSD input** (the
zero-pivot rule; linoracle review P4)"): every rational contraction gets a certificate. -/
theorem contrCertOfLDL_complete_aux {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (hA : IsContrQ A) :
    ∃ L D, contrCertOfLDL A = some (L, D) := by
  unfold contrCertOfLDL
  cases hr : ldlQ r (gramDefect A) with
  | psd L D => exact ⟨Lᵀ, D, rfl⟩
  | neg x =>
    have := ldlQ_witness_aux r _ (gramDefect_symm A) x hr
    have := qf_gramDefect_nonneg hA x
    linarith

/-- **[PROVED] Rounding error** (compress.md §4.7: "`F_κ := ⌊N_o (1−κ₀) Ã_κ⌋ / N_o`"): each entry
moves by less than `1/N`. -/
theorem shrinkRound_err {r : ℕ} (γ : ℚ) {N : ℕ} (hN : 1 ≤ N) (A : Matrix (Fin r) (Fin r) ℚ)
    (i j : Fin r) : |shrinkRound γ N A i j - (1 - γ) * A i j| ≤ 1 / N := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  set y := (1 - γ) * A i j
  have h1 := Int.floor_le (y * N)
  have h2 := Int.lt_floor_add_one (y * N)
  have e : shrinkRound γ N A i j - y = ((⌊y * N⌋ : ℚ) - y * N) / N := by
    show (⌊y * N⌋ : ℚ) / N - y = _
    field_simp
  rw [e, abs_div, abs_of_pos hN']
  gcongr
  rw [abs_le]
  constructor <;> linarith

/-! ## 8. K-EVAL -/

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
/-- **[PROVED] The rational evaluator casts to `valT`** (source: "`valQ_cast` (§7): a rational
evaluator `valQ` of `ObjRepT` on rational Kronecker data, whose cast equals `valT`", compress.md
§4.2 Step 3; COMPUTABLE-SIMPLIFIED §2 K-EVAL "rational mirror of `mpObjective`").  Stated for
arbitrary rational key matrices of width `w` (Kronecker data is the special case of a Kronecker
key matrix, a consumer-side bridge). -/
theorem valQ_cast (o : ObjRepT V d) (t : ℕ) {w : ℕ} (A : TKey V d → Matrix (Fin w) (Fin w) ℚ)
    (u v : Fin w → ℚ) :
    ((valQ o t (fun i => A (o.ent.get i).1) u v : ℚ) : ℝ) =
      o.valT t (fun κ => ratOp (A κ)) (ratVec u) (ratVec v) := by
  have hop : ∀ (X : Matrix (Fin w) (Fin w) ℚ) (y : Fin w → ℚ),
      ratOp X (ratVec y) = ratVec (X *ᵥ y) := by
    intro X y
    ext p
    simp [ratOp, ratVec, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hcore : ∀ j i p q, o.cores j i p q = ((coreQ o j i p q : ℚ) : ℝ) := by
    intro j i p q
    unfold ObjRepT.cores coreQ
    split_ifs <;> simp
  have hagg : ∀ j p, agg o.cores o.fR (o.keyOps fun κ => ratOp (A κ)) (ratVec u) j p
      = ratVec (aggQ o (fun i => A (o.ent.get i).1) u j p) := by
    intro j
    induction j with
    | zero =>
      intro p
      ext k
      simp [agg, aggQ, ObjRepT.fR, ratVec]
    | succ j ih =>
      intro p
      simp only [agg, ih, ObjRepT.keyOps, hop, hcore]
      ext k
      simp [aggQ, ratVec]
  unfold ObjRepT.valT mpObjective valQ
  simp only [hagg]
  have hsum : ∑ p, o.eR p • ratVec (aggQ o (fun i => A (o.ent.get i).1) u t p)
      = ratVec (fun k => ∑ p, o.e p * aggQ o (fun i => A (o.ent.get i).1) u t p k) := by
    ext k
    simp [ratVec, ObjRepT.eR]
  rw [hsum, inner_ratVec]

/-- **[PROVED from `valQ_cast`]** The rational value of a mixture casts to `valRep`. -/
theorem valRepQ_cast (o : ObjRepT V d) (t : ℕ) (y : MixRepT V d) :
    ((valRepQ o t y : ℚ) : ℝ) = o.valRep t y := by
  unfold valRepQ ObjRepT.valRep
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show entMats o (y.comp j) = fun i => (y.comp j).mat (o.ent.get i).1 from rfl, valQ_cast]
  rfl

end Eval

end CritFPTAS.KLA

/-! ## The proved targets of v0 `KLA.lean` (moved here verbatim in v1; `KLA.lean` keeps the two
targets assembled from open nodes) -/

namespace CritFPTAS.KLA

open Matrix
open CriticalCounting.Ising.Cost

/-- **Target `ldlQ_sound`** (source: "`ldlQ_sound` (`S = LDLᵀ`, `D ≥ 0` ⇒ PSD)",
COMPUTABLE-SIMPLIFIED §3 Step 2). -/
theorem ldlQ_sound {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ} (hS : ∀ i j, S i j = S j i)
    {L : Matrix (Fin n) (Fin n) ℚ} {D : Fin n → ℚ} (h : ldlQ n S = .psd L D) :
    S = L * diagonal D * Lᵀ ∧ (∀ i, 0 ≤ D i) ∧ (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) :=
  ldlQ_sound_aux n S hS L D h

/-- **Target `ldlQ_witness`** (source: "`ldlQ_witness` (`xᵀSx < 0`)"). -/
theorem ldlQ_witness {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ} (hS : ∀ i j, S i j = S j i)
    {x : Fin n → ℚ} (h : ldlQ n S = .neg x) : x ⬝ᵥ (S *ᵥ x) < 0 :=
  ldlQ_witness_aux n S hS x h

/-- **Target `ldlQ_complete_psd`** (source: "`ldlQ_complete_psd`"; "`ldlQ` must be **complete on
PSD input** (the zero-pivot rule; linoracle review P4)"). -/
theorem ldlQ_complete_psd {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ} (hS : ∀ i j, S i j = S j i)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : ∃ L D, ldlQ n S = .psd L D := by
  cases hr : ldlQ n S with
  | psd L D => exact ⟨L, D, rfl⟩
  | neg x =>
    have := ldlQ_witness hS hr
    have := hpsd x
    linarith

/-- **Target `ldlQ_posDef`** (learner.md Lemma 9: "the exact LDLᵀ, with `D_j > 0`"). -/
theorem ldlQ_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ} (hS : ∀ i j, S i j = S j i)
    (hpd : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : ∃ L D, ldlQ n S = .psd L D ∧ ∀ i, 0 < D i :=
  ldlQ_posDef_aux n S hS hpd

/-- **Target `ldlQ_posSemidef_iff`**: the exact decision of the real PSD cone (Mathlib's
`Matrix.PosSemidef` of the real cast) for symmetric rational input. -/
theorem ldlQ_posSemidef_iff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚ} (hS : ∀ i j, S i j = S j i) :
    (ldlQ n S).isPsd = true ↔ (S.map (fun q : ℚ => (q : ℝ))).PosSemidef := by
  constructor
  · intro h
    cases hr : ldlQ n S with
    | neg x => rw [hr] at h; cases h
    | psd L D =>
      obtain ⟨h1, h2, -, -⟩ := ldlQ_sound hS hr
      have hD : (0 : Fin n → ℝ) ≤ fun i => (D i : ℝ) := fun i => by
        simpa using (show (0 : ℝ) ≤ (D i : ℝ) by exact_mod_cast h2 i)
      have hmap : S.map (fun q : ℚ => (q : ℝ)) =
          L.map (fun q : ℚ => (q : ℝ)) * diagonal (fun i => (D i : ℝ)) *
            (L.map (fun q : ℚ => (q : ℝ)))ᴴ := by
        rw [conjTranspose_eq_transpose_of_trivial, h1]
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply]
        push_cast [apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero]
        rfl
      rw [hmap]
      exact (PosSemidef.diagonal hD).mul_mul_conjTranspose_same _
  · intro h
    have hq : ∀ x : Fin n → ℚ, 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
      intro x
      have := (posSemidef_iff_dotProduct_mulVec.1 h).2 (fun i => (x i : ℝ))
      have e : star (fun i => (x i : ℝ)) ⬝ᵥ (S.map (fun q : ℚ => (q : ℝ)) *ᵥ fun i => (x i : ℝ))
          = ((x ⬝ᵥ (S *ᵥ x) : ℚ) : ℝ) := by
        simp [dotProduct, mulVec, Matrix.map_apply]
      rw [e] at this
      exact_mod_cast this
    obtain ⟨L, D, hr⟩ := ldlQ_complete_psd hS hq
    rw [hr]; rfl


/-- **Target `contrCertOfLDL_sound`** (learner.md Lemma 10). -/
theorem contrCertOfLDL_sound {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    {L : Matrix (Fin r) (Fin r) ℚ} {D : Fin r → ℚ} (h : contrCertOfLDL A = some (L, D)) :
    ContrCert A L D :=
  contrCertOfLDL_sound_aux A h

/-- **Target `contrCertOfLDL_complete`**: every rational contraction is certified. -/
theorem contrCertOfLDL_complete {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (hA : IsContrQ A) :
    ∃ L D, contrCertOfLDL A = some (L, D) :=
  contrCertOfLDL_complete_aux A hA

/-- **Target**: the certificate procedure decides contractivity exactly. -/
theorem contrCertOfLDL_isSome_iff {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) :
    (contrCertOfLDL A).isSome = true ↔ IsContrQ A := by
  constructor
  · intro h
    obtain ⟨⟨L, D⟩, hLD⟩ := Option.isSome_iff_exists.1 h
    exact (contrCertOfLDL_sound A hLD).isContrQ
  · intro hA
    obtain ⟨L, D, h⟩ := contrCertOfLDL_complete A hA
    rw [h]; rfl

end CritFPTAS.KLA
