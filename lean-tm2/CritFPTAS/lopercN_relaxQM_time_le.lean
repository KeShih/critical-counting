import CritFPTAS.LOPercLemmas

/-!
# loperc node M2c `relaxQM_time_le` (time of the relaxation loop)

Frozen statement: `LOPercNodes.lean:609` (`CritFPTAS.LOPerc.relaxQM_time_le`, v1 node M2c, sub-node
of M2d; skeleton sha256 `d8536ef442a378380abcddab6b7e60ac46d85bd814727564318dcc2c0d69f3d9`, equal
to the frozen copy in `frozen/loperc/`); design report
`formalization/reports/LOPERC-design.md` §4, §13.  `may_assume`: M2c1 `sepQM_time_le`, M2c2
`stepQM_time_le`, S2a `stepQ_bits`, S2b `sepQ_cut_bits`, M1d `sepQM_val`, M1e `stepQM_val`, taken
below as explicit hypotheses `H_<name>` whose types are verbatim the frozen statements
(`LOPercNodes.lean:581, 594, 399, 410, 509, 521`), i.e. the types of the frozen constants (the
section variable `{d : ℕ}`, resp. `{V : Type} [DecidableEq V] {d : ℕ}`, made an explicit implicit
binder).  The conclusion is verbatim the type of the frozen constant `relaxQM_time_le`
(`∀ {d : ℕ}` followed by the frozen binders).

Source: COMPUTABLE-SIMPLIFIED §1.2 status ("loop budgets are fixed, and iterates are grid-rounded
with norm `≤ R + Kρ`"); the relaxation loop of learner.md Lemma 7 (`relaxQ`, `LOPercDefs.lean`) and
its mirror `relaxQM` (`LOPercMirror.lean`).

## Proof

Write `x₀ = size o + t + s + k`.  Every iterate of the loop has entries of magnitude `≤ 1 + 3i`
after `i ≤ k` steps (S2a: one step moves an entry by `≤ 3`) and of bit size
`≤ S = x₀ + (4x₀ + 4)^{C_b}` (S2a: after a step the size is `≤ (size Ng + size ⌈|h|⌉₊ + 2)^{C_b}`
with `size Ng ≤ s`, `size ⌈|h|⌉₊ ≤ 1 + 3k`; the start has size `≤ s`).  One iteration on an
iterate of size `≤ S` costs at most
* `(x₀ + x₀ + S + 2)^{C_s}` for `sepQM` (M2c1 at `s := S`);
* the norm `nrm2M` of the cut `a`, whose entries have size `≤ A = (x₀ + x₀ + S + 2)^{C_c}` (S2b,
  with `sepQM.val = sepQ`, M1d): three nested `sumF` (`sumF_time_sz`, `sizeQ_sumF_le` of the old
  project), bounded by `nrmT x₀ (x₀²) A`, and the value has size `≤ nrmS x₀ (x₀²) A`;
* the comparison `ltQ 0 ‖a‖²`, `(sizeQ ‖a‖² + 2)²`;
* `(x₀ + x₀ + (S + A) + 2)^{C_st}` for `stepQM` (M2c2 at `s := S + A`), whose value is `stepQ`
  (M1e).
Their sum `T = Tf C_s C_c C_st C_b x₀` is a fixed polynomial expression in `x₀` (the constants are
obtained before every input), so a private one-variable closure `PB` (adapted from the two-variable
closure of `klakitN_invQM_time_le.lean`) gives `T ≤ (x₀ + 2)^C`.  Induction on the budget `k'`
(generalizing the iterate and its step index `i` with `i + k' ≤ k`) gives
`time (relaxQM k' H) ≤ (k' + 1) · T`: the zero-budget case and the exits (`sepQ = none`, a cut of
zero norm) cost one separation call, the stepping case costs one iteration plus the induction
hypothesis at `stepQ H a` with index `i + 1`.

Reused (exact names): `CriticalCounting.Walks.Cost.sumF_time_sz`, `sizeQ_sumF_le`, `sumSz`
(`Walks/Cost/HCLevelBase.lean`), `CriticalCounting.Walks.Cost.sumF` (`HCBase.lean`),
`CriticalCounting.Ising.Cost.TimeM.time_bind`, `time_pure`, `ltQ_val`, `ltQ_time`, `mulQ`,
`time_charge`, `sizeQ_mul_le`, `sizeQ_zero`, `size_le_self` (`Ising/Cost/TimeM.lean`),
`CriticalCounting.Walks.Solve.readV`, `readM` (`Walks/SolveCost.lean`),
`CritFPTAS.LOPerc.nrm2M_val` (`LOPercLemmas.lean`); the closure pattern `PB` of
`CritFPTAS.KLA.N` (`klakitN_invQM_time_le.lean`, private there, re-written for one variable).

No hypothesis beyond the six `may_assume` frozen statements and the four K-LA interface hypotheses
of the frozen statement itself; no source input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.LOPerc.N

open Matrix
open CritFPTAS.KLA
open CritFPTAS.LOPerc
open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

namespace RelaxQMTime

/-! ## A private one-variable polynomial-bound closure -/

/-- `f x` is at most a fixed power of `x + 2`. -/
private def PB (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ x, f x ≤ (x + 2) ^ C

private theorem PB.const (c : ℕ) : PB (fun _ => c) :=
  ⟨c, fun x => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem PB.var : PB (fun x => x) :=
  ⟨1, fun x => by show x ≤ _; rw [pow_one]; omega⟩

private theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun x => ?_⟩
  show f x + g x ≤ _
  have hX : 1 ≤ x + 2 := by omega
  have h1 : (x + 2) ^ a ≤ (x + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (x + 2) ^ b ≤ (x + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (x + 2) ^ (a + b) * 2 ≤ (x + 2) ^ (a + b) * (x + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha x
  have := hb x
  omega

private theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun x => by rw [pow_add]; exact Nat.mul_le_mul (ha x) (hb x)⟩

private theorem PB.pow {f : ℕ → ℕ} (hf : PB f) (k : ℕ) : PB (fun x => f x ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha x) k⟩

private theorem PB.size {f : ℕ → ℕ} (hf : PB f) : PB (fun x => Nat.size (f x)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun x => (size_le_self _).trans (ha x)⟩

/-! ## The bounds -/

/-- The size bound of every iterate. -/
private def Sf (Cb x : ℕ) : ℕ := x + (4 * x + 4) ^ Cb

/-- The size bound of every cut. -/
private def Af (Cb Cc x : ℕ) : ℕ := (x + x + Sf Cb x + 2) ^ Cc

/-- The size bound of `‖a‖²` (three nested sums). -/
private def nrmS (tB NB A : ℕ) : ℕ :=
  CriticalCounting.Walks.Cost.sumSz tB
    (CriticalCounting.Walks.Cost.sumSz NB (CriticalCounting.Walks.Cost.sumSz NB (2 * A)))

/-- The time bound of `nrm2M` (three nested `sumF_time_sz`). -/
private def nrmT (tB NB A : ℕ) : ℕ :=
  tB * (NB * (NB * ((tB + 2 * NB + (2 * A + 1) ^ 2) +
      (2 * CriticalCounting.Walks.Cost.sumSz NB (2 * A) + 1) ^ 2) +
    (2 * CriticalCounting.Walks.Cost.sumSz NB (CriticalCounting.Walks.Cost.sumSz NB (2 * A)) + 1) ^ 2) +
    (2 * nrmS tB NB A + 1) ^ 2)

/-- The time bound of one iteration. -/
private def Tf (Cs Cc Cst Cb x : ℕ) : ℕ :=
  (x + x + Sf Cb x + 2) ^ Cs +
    (nrmT x (x * x) (Af Cb Cc x) + (nrmS x (x * x) (Af Cb Cc x) + 2) ^ 2) +
    (x + x + (Sf Cb x + Af Cb Cc x) + 2) ^ Cst

private theorem pb_Sf (Cb : ℕ) : PB (fun x => Sf Cb x) := by
  unfold Sf
  repeat' (first
    | with_reducible exact PB.var
    | with_reducible apply PB.add
    | with_reducible apply PB.mul
    | with_reducible apply PB.pow
    | with_reducible apply PB.const)

private theorem pb_Af (Cb Cc : ℕ) : PB (fun x => Af Cb Cc x) := by
  unfold Af
  repeat' (first
    | with_reducible exact PB.var
    | with_reducible exact pb_Sf Cb
    | with_reducible apply PB.add
    | with_reducible apply PB.mul
    | with_reducible apply PB.pow
    | with_reducible apply PB.const)

private theorem pb_Tf (Cs Cc Cst Cb : ℕ) : PB (fun x => Tf Cs Cc Cst Cb x) := by
  unfold Tf nrmT nrmS CriticalCounting.Walks.Cost.sumSz
  repeat' (first
    | with_reducible exact PB.var
    | with_reducible exact pb_Sf Cb
    | with_reducible exact pb_Af Cb Cc
    | with_reducible apply PB.add
    | with_reducible apply PB.mul
    | with_reducible apply PB.pow
    | with_reducible apply PB.size
    | with_reducible apply PB.const)

/-! ## The norm of a cut -/

section Obj

variable {V : Type} [DecidableEq V] {d : ℕ}

omit [DecidableEq V] in
private theorem nH_le (o : ObjRepT V d) : nH o ≤ o.size * o.size := by
  have h1 : o.ent.length ≤ o.size := by unfold ObjRepT.size; omega
  have h2 : o.r ≤ o.size := by unfold ObjRepT.size; omega
  exact Nat.mul_le_mul h1 h2

/-- **Time and value size of `nrm2M`**: three nested `sumF` of products of entries of size
`≤ A`, with `t ≤ tB` and `nH o ≤ NB`. -/
private theorem nrm2M_time (o : ObjRepT V d) (t : ℕ) (a : Pt o t) {A tB NB : ℕ}
    (hA : ∀ j x y, sizeQ (a j x y) ≤ A) (ht : t ≤ tB) (hN : nH o ≤ NB) :
    (nrm2M o t a).time ≤ nrmT tB NB A ∧ sizeQ (nrm2M o t a).val ≤ nrmS tB NB A := by
  -- the innermost summand
  have hc0 : ∀ (j : Fin t) (x y : Fin (nH o)),
      (do
        let aj ← CriticalCounting.Walks.Solve.readV a j
        let u ← CriticalCounting.Walks.Solve.readM aj x y
        mulQ u u : TimeM ℚ).time ≤ tB + 2 * NB + (2 * A + 1) ^ 2 ∧
      sizeQ (do
        let aj ← CriticalCounting.Walks.Solve.readV a j
        let u ← CriticalCounting.Walks.Solve.readM aj x y
        mulQ u u : TimeM ℚ).val ≤ 2 * A := by
    intro j x y
    simp only [time_bind, val_bind, CriticalCounting.Walks.Solve.readV,
      CriticalCounting.Walks.Solve.readM, mulQ, time_charge, val_charge]
    have hj := j.isLt
    have hx := x.isLt
    have hy := y.isLt
    have h1 := hA j x y
    have h2 : (sizeQ (a j x y) + sizeQ (a j x y) + 1) ^ 2 ≤ (2 * A + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    refine ⟨by omega, ?_⟩
    exact (sizeQ_mul_le _ _).trans (by omega)
  -- the inner sum (over `y`)
  have hc1 : ∀ (j : Fin t) (x : Fin (nH o)),
      (CriticalCounting.Walks.Cost.sumF (fun y : Fin (nH o) => do
        let aj ← CriticalCounting.Walks.Solve.readV a j
        let u ← CriticalCounting.Walks.Solve.readM aj x y
        mulQ u u)).time ≤
        NB * ((tB + 2 * NB + (2 * A + 1) ^ 2) +
          (2 * CriticalCounting.Walks.Cost.sumSz NB (2 * A) + 1) ^ 2) ∧
      sizeQ (CriticalCounting.Walks.Cost.sumF (fun y : Fin (nH o) => do
        let aj ← CriticalCounting.Walks.Solve.readV a j
        let u ← CriticalCounting.Walks.Solve.readM aj x y
        mulQ u u)).val ≤ CriticalCounting.Walks.Cost.sumSz NB (2 * A) := by
    intro j x
    exact ⟨CriticalCounting.Walks.Cost.sumF_time_sz _ hN (fun y => (hc0 j x y).1)
        (fun y => (hc0 j x y).2),
      CriticalCounting.Walks.Cost.sizeQ_sumF_le _ (fun y => (hc0 j x y).2) hN⟩
  -- the middle sum (over `x`)
  have hc2 : ∀ (j : Fin t),
      (CriticalCounting.Walks.Cost.sumF (fun x : Fin (nH o) =>
        CriticalCounting.Walks.Cost.sumF (fun y : Fin (nH o) => do
          let aj ← CriticalCounting.Walks.Solve.readV a j
          let u ← CriticalCounting.Walks.Solve.readM aj x y
          mulQ u u))).time ≤
        NB * (NB * ((tB + 2 * NB + (2 * A + 1) ^ 2) +
          (2 * CriticalCounting.Walks.Cost.sumSz NB (2 * A) + 1) ^ 2) +
          (2 * CriticalCounting.Walks.Cost.sumSz NB
            (CriticalCounting.Walks.Cost.sumSz NB (2 * A)) + 1) ^ 2) ∧
      sizeQ (CriticalCounting.Walks.Cost.sumF (fun x : Fin (nH o) =>
        CriticalCounting.Walks.Cost.sumF (fun y : Fin (nH o) => do
          let aj ← CriticalCounting.Walks.Solve.readV a j
          let u ← CriticalCounting.Walks.Solve.readM aj x y
          mulQ u u))).val ≤
        CriticalCounting.Walks.Cost.sumSz NB (CriticalCounting.Walks.Cost.sumSz NB (2 * A)) := by
    intro j
    exact ⟨CriticalCounting.Walks.Cost.sumF_time_sz _ hN (fun x => (hc1 j x).1)
        (fun x => (hc1 j x).2),
      CriticalCounting.Walks.Cost.sizeQ_sumF_le _ (fun x => (hc1 j x).2) hN⟩
  unfold nrm2M nrmT nrmS
  exact ⟨CriticalCounting.Walks.Cost.sumF_time_sz _ ht (fun j => (hc2 j).1) (fun j => (hc2 j).2),
    CriticalCounting.Walks.Cost.sizeQ_sumF_le _ (fun j => (hc2 j).2) ht⟩

end Obj

end RelaxQMTime

open RelaxQMTime

section Main

variable {d : ℕ}

/-- **[PROVED from M2c1, M2c2, S2a, S2b, M1d, M1e] M2c. Time of the relaxation loop**
(COMPUTABLE-SIMPLIFIED §1.2 status: "loop budgets are fixed, and iterates are grid-rounded with norm
`≤ R + Kρ`"): `k + 1` separation calls and `k` steps from a start of magnitude `≤ 1`.  The
conclusion is verbatim the type of the frozen constant `relaxQM_time_le` (`LOPercNodes.lean:609`);
the hypotheses `H_*` are verbatim the frozen statements M2c1, M2c2, S2a, S2b, M1d, M1e
(`LOPercNodes.lean:581, 594, 399, 410, 509, 521`). -/
theorem relaxQM_time_le_proof
    (H_sepQM_time_le : ∀ {d : ℕ}
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
      (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQM n S).time ≤ (n + s + 2) ^ C),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H : Pt o t)
        (s : ℕ), sizeQ ε ≤ s → sizeQ θ' ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
        (sepQM o t ε θ' (fun j => vmat o j) H).time ≤ (o.size + t + s + 2) ^ C)
    (H_stepQM_time_le : ∀ {d : ℕ}
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C)
      (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ)
        (H a : Pt o t) (s : ℕ), sizeQ ρ ≤ s → Nat.size Ng ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
        (∀ j x y, sizeQ (a j x y) ≤ s) → (stepQM o t ρ Ng H a).time ≤ (o.size + t + s + 2) ^ C)
    (H_stepQ_bits : ∀ {d : ℕ},
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ρ : ℚ) (Ng : ℕ)
        (H a : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → 0 < nrm2 o t a → ∀ j x y,
          |stepQ o t ρ Ng H a j x y| ≤ |H j x y| + 3 ∧
            sizeQ (stepQ o t ρ Ng H a j x y) ≤ (Nat.size Ng + Nat.size ⌈|H j x y|⌉₊ + 2) ^ C)
    (H_sepQ_cut_bits : ∀ {d : ℕ}
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C)),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ) (H a : Pt o t)
        (s : ℕ), sizeQ ε ≤ s → sizeQ θ' ≤ s → (∀ j x y, sizeQ (H j x y) ≤ s) →
        sepQ o t ε θ' H = some a → ∀ j x y, sizeQ (a j x y) ≤ (o.size + t + s + 2) ^ C)
    (H_sepQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ε θ' : ℚ)
      (H : Pt o t),
      (∀ j : ℕ, j ≤ t → ((gListM o t (fun j => vmat o j) H).val).getD j 0 = gq o t H j) ∧
        (∀ (Gj : Matrix (Fin o.r) (Fin o.r) ℚ) (Hj : Matrix (Fin (nH o)) (Fin (nH o)) ℚ)
          (i : Fin o.ent.length), (sqM o ε Gj Hj i).val =
            fun q q' => Gj q q' + (if (q : ℕ) = q' then ε else 0) - blk o Hj i q q') ∧
        (∀ Gt : Matrix (Fin o.r) (Fin o.r) ℚ,
          (valqM o Gt).val = ∑ p, o.e p * ∑ p', Gt p p' * o.e p') ∧
        (sepQM o t ε θ' (fun j => vmat o j) H).val = sepQ o t ε θ' H)
    (H_stepQM_val : ∀ {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ) (ρ : ℚ)
      (Ng : ℕ) (H a : Pt o t),
      (stepQM o t ρ Ng H a).val = stepQ o t ρ Ng H a) :
    ∀ {d : ℕ}
      (hK_ldlQ_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQ n S).AllQ (fun q => sizeQ q ≤ (n + s + 2) ^ C))
      (hK_ldlQM_time_le : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
        (ldlQM n S).time ≤ (n + s + 2) ^ C)
      (hK_sqrtM_time_le : ∃ C : ℕ, ∀ (s : ℕ) (x τ : ℚ), sizeQ x ≤ s → sizeQ τ ≤ s →
        (sqrtHiM x τ).time ≤ (s + 2) ^ C ∧ (sqrtLoRelM x τ).time ≤ (s + 2) ^ C)
      (hK_shrinkRoundM_time_le : ∃ C : ℕ, ∀ (r s N : ℕ) (γ : ℚ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
        sizeQ γ ≤ s → Nat.size N ≤ s → (shrinkRoundM γ N A).time ≤ (r + s + 2) ^ C),
      ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t : ℕ) (ε θ' ρ : ℚ) (Ng k s : ℕ)
        (H : Pt o t), 0 < ρ → ρ ≤ 1 → 1 ≤ Ng → sizeQ ε ≤ s → sizeQ θ' ≤ s → sizeQ ρ ≤ s →
        Nat.size Ng ≤ s → (∀ j x y, |H j x y| ≤ 1) → (∀ j x y, sizeQ (H j x y) ≤ s) →
        (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k H).time ≤
          (k + 1) * (o.size + t + s + k + 2) ^ C := by
  intro d hK_ldlQ_bits hK_ldlQM_time_le hK_sqrtM_time_le hK_shrinkRoundM_time_le
  obtain ⟨Cs, hCs⟩ := H_sepQM_time_le (d := d) hK_ldlQ_bits hK_ldlQM_time_le
  obtain ⟨Cst, hCst⟩ := H_stepQM_time_le (d := d) hK_sqrtM_time_le hK_shrinkRoundM_time_le
  obtain ⟨Cb, hCb⟩ := H_stepQ_bits (d := d)
  obtain ⟨Cc, hCc⟩ := H_sepQ_cut_bits (d := d) hK_ldlQ_bits
  obtain ⟨C, hC⟩ := pb_Tf Cs Cc Cst Cb
  refine ⟨C, fun V _ o t ε θ' ρ Ng k s H hρ hρ1 hNg hε hθ hρs hNgs hH1 hHs => ?_⟩
  -- the scale `x₀` and the uniform bounds
  set x0 := o.size + t + s + k with hx0
  set S := Sf Cb x0 with hS
  set A := Af Cb Cc x0 with hA
  set T := Tf Cs Cc Cst Cb x0 with hT
  have hsS : s ≤ S := by rw [hS]; unfold Sf; omega
  have hoS : o.size ≤ x0 := by omega
  have htS : t ≤ x0 := by omega
  have hNx : nH o ≤ x0 * x0 := (nH_le o).trans (Nat.mul_le_mul hoS hoS)
  -- one iteration
  have hsep : ∀ H' : Pt o t, (∀ j x y, sizeQ (H' j x y) ≤ S) →
      (sepQM o t ε θ' (fun j => vmat o j) H').time ≤ (x0 + x0 + S + 2) ^ Cs := by
    intro H' hH'
    refine (hCs V o t ε θ' H' S (hε.trans hsS) (hθ.trans hsS) hH').trans ?_
    exact Nat.pow_le_pow_left (by omega) _
  have hcut : ∀ (H' a : Pt o t), (∀ j x y, sizeQ (H' j x y) ≤ S) → sepQ o t ε θ' H' = some a →
      ∀ j x y, sizeQ (a j x y) ≤ A := by
    intro H' a hH' hsa j x y
    refine (hCc V o t ε θ' H' a S (hε.trans hsS) (hθ.trans hsS) hH' hsa j x y).trans ?_
    rw [hA]; unfold Af
    exact Nat.pow_le_pow_left (by rw [← hS]; omega) _
  have hiter : ∀ (H' a : Pt o t), (∀ j x y, sizeQ (H' j x y) ≤ S) → sepQ o t ε θ' H' = some a →
      (sepQM o t ε θ' (fun j => vmat o j) H').time + ((nrm2M o t a).time +
        ((sizeQ 0 + sizeQ (nrm2 o t a) + 1) ^ 2 + (stepQM o t ρ Ng H' a).time)) ≤ T := by
    intro H' a hH' hsa
    have ha := hcut H' a hH' hsa
    have h1 := hsep H' hH'
    obtain ⟨h2, h3⟩ := nrm2M_time o t a ha htS hNx
    rw [nrm2M_val] at h3
    have h4 : (sizeQ 0 + sizeQ (nrm2 o t a) + 1) ^ 2 ≤ (nrmS x0 (x0 * x0) A + 2) ^ 2 := by
      rw [sizeQ_zero]; exact Nat.pow_le_pow_left (by omega) 2
    have h5 : (stepQM o t ρ Ng H' a).time ≤ (x0 + x0 + (S + A) + 2) ^ Cst := by
      refine (hCst V o t ρ Ng H' a (S + A) (by omega) (by omega)
        (fun j x y => (hH' j x y).trans (by omega))
        (fun j x y => (ha j x y).trans (by omega))).trans ?_
      exact Nat.pow_le_pow_left (by omega) _
    have e : T = (x0 + x0 + S + 2) ^ Cs +
        (nrmT x0 (x0 * x0) A + (nrmS x0 (x0 * x0) A + 2) ^ 2) +
        (x0 + x0 + (S + A) + 2) ^ Cst := by
      rw [hT, hS, hA]; rfl
    rw [e]
    omega
  -- one step keeps the iterate on the grid
  have hnext : ∀ (H' a : Pt o t) (i : ℕ), i + 1 ≤ k →
      (∀ j x y, |H' j x y| ≤ 1 + 3 * (i : ℚ)) → 0 < nrm2 o t a →
      (∀ j x y, |stepQ o t ρ Ng H' a j x y| ≤ 1 + 3 * ((i + 1 : ℕ) : ℚ)) ∧
        ∀ j x y, sizeQ (stepQ o t ρ Ng H' a j x y) ≤ S := by
    intro H' a i hik hH' hpos
    have hb := hCb V o t ρ Ng H' a hρ hρ1 hNg hpos
    refine ⟨fun j x y => ?_, fun j x y => ?_⟩
    · have := (hb j x y).1
      have := hH' j x y
      push_cast
      linarith
    · refine (hb j x y).2.trans ?_
      have hc : ⌈|H' j x y|⌉₊ ≤ 1 + 3 * i := by
        refine Nat.ceil_le.mpr ?_
        have := hH' j x y
        push_cast
        linarith
      have hc' : Nat.size ⌈|H' j x y|⌉₊ ≤ 1 + 3 * i := (size_le_self _).trans hc
      have hle : Nat.size Ng + Nat.size ⌈|H' j x y|⌉₊ + 2 ≤ 4 * x0 + 4 := by omega
      calc (Nat.size Ng + Nat.size ⌈|H' j x y|⌉₊ + 2) ^ Cb ≤ (4 * x0 + 4) ^ Cb :=
            Nat.pow_le_pow_left hle _
        _ ≤ S := by rw [hS]; unfold Sf; omega
  -- the induction on the budget
  have key : ∀ (k' : ℕ) (H' : Pt o t) (i : ℕ), i + k' ≤ k →
      (∀ j x y, |H' j x y| ≤ 1 + 3 * (i : ℚ)) → (∀ j x y, sizeQ (H' j x y) ≤ S) →
      (relaxQM o t ε θ' ρ Ng (fun j => vmat o j) k' H').time ≤ (k' + 1) * T := by
    intro k'
    induction k' with
    | zero =>
      intro H' i hik hH' hS'
      rw [relaxQM, time_bind, (H_sepQM_val o t ε θ' H').2.2.2]
      have h1 := hsep H' hS'
      have hT1 : (x0 + x0 + S + 2) ^ Cs ≤ T := by
        rw [hT]; unfold Tf; rw [← hS]; omega
      cases sepQ o t ε θ' H' with
      | none => simp only [time_pure]; omega
      | some a => simp only [time_pure]; omega
    | succ k' ih =>
      intro H' i hik hH' hS'
      rw [relaxQM, time_bind, (H_sepQM_val o t ε θ' H').2.2.2]
      have h1 := hsep H' hS'
      have hT1 : (x0 + x0 + S + 2) ^ Cs ≤ T := by
        rw [hT]; unfold Tf; rw [← hS]; omega
      cases hsa : sepQ o t ε θ' H' with
      | none =>
        simp only [time_pure]
        have : T ≤ (k' + 1 + 1) * T := Nat.le_mul_of_pos_left T (by omega)
        omega
      | some a =>
        dsimp only
        rw [time_bind, time_bind, ltQ_time, ltQ_val, nrm2M_val]
        have hit := hiter H' a hS' hsa
        have hmul : (k' + 1 + 1) * T = (k' + 1) * T + T := by ring
        by_cases hp : 0 < nrm2 o t a
        · rw [decide_eq_true hp, if_pos rfl, time_bind, H_stepQM_val]
          obtain ⟨hn1, hn2⟩ := hnext H' a i (by omega) hH' hp
          have hih := ih (stepQ o t ρ Ng H' a) (i + 1) (by omega) hn1 hn2
          omega
        · rw [decide_eq_false hp]
          simp only [Bool.false_eq_true, if_false, time_pure]
          omega
  have hmain := key k H 0 (by omega) (fun j x y => by simpa using hH1 j x y)
    (fun j x y => (hHs j x y).trans hsS)
  exact hmain.trans (Nat.mul_le_mul_left _ (hC x0))

end Main

end CritFPTAS.LOPerc.N
