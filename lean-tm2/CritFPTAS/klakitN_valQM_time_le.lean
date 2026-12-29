import CritFPTAS.klakitDefsLA
import CritFPTAS.LinOracleTBasic

/-!
# klakit node `valQM_time_le` (time of the rational evaluator)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.valQM_time_le`, v0 statement unchanged in v1);
design report `formalization/reports/KLA-design.md` §12.5–§12.6 (row 21).  `may_assume`:
`aggQ_grid`, taken as the explicit hypothesis `H_aggQ_grid` whose type is the frozen statement
verbatim, specialised to the node's `d` (convention of `PlanConvTest.stub_valQM_time_le`).

Source: "Mirrors for all of them", COMPUTABLE-SIMPLIFIED §3 Step 2; docstring of the frozen node:
"Time of the rational evaluator: polynomial in the objective size, the level, the width and the
entry sizes of the data (exact rationals: the aggregate sizes grow linearly in `t`, by clearing
denominators)."

## Proof

Let `X = o.size + t + w + s + 2`.  `H_aggQ_grid` puts every aggregate `aggQ o A u j p k`, `j ≤ t`,
on one grid `(D, 2^{X^{C₀}})` with `D ≤ 2^{X^{C₀}}`, so (`OnGrid.sizeQ_le`, `gsz_mono`,
`Nat.size_pow`) every aggregate has `sizeQ ≤ 3·X^{C₀} + 2`.  Put `Z = 3·X^{C₀+1} + 3`: then `Z`
bounds `o.size`, `t`, `w`, `s`, `r`, `|ent|`, every index, every input entry size and every
aggregate size.  All bounds below are explicit expressions in `Z` (`bT0 … bTot`):
* layer `0` of `aggQM` (`bT0`): two `tabM`, per cell two `readV` and one `mulQ`;
* one `aggStepM` (`bStep`) on any table `X` of entries of size `≤ Z`: the stored products
  `Y i q = A i *ᵥ X q` (`mulVecM`: `tabM` of `sumF`, summand `readM`, `readV`, `mulQ`; entries of
  size `≤ sumSz Z (2Z)` by clearing denominators), then two `tabM` of a double `sumF` whose summand
  is `coreEntryM` (`readF`, `eqN` on the key time `≤ TKey.size ≤ o.size`, `readM`) and three
  `readV` and one `mulQ`;
* `aggQM t ≤ bT0 + t·bStep` by induction on the layer (`aggQM_val` feeds the true aggregates,
  of size `≤ Z`, into the next step);
* the final double `sumF` of `valQM` (`bFin`).
Sums are bounded by the old clearing-denominator tool `sumF_time_sz` / `sizeQ_sumF_le`
(`Walks/Cost/HCLevelBase`), which needs only summand sizes (no hand-made grid).  The private
closure `P1` (bounded by a fixed power of `Z + 2`; closed under constants, `Z`, `+`, `*`, `^k`,
`Nat.size`) absorbs `bTot`, and `Z + 2 ≤ X^{C₀+4}`.

Reused (exact names): `CriticalCounting.Walks.Cost.sumF_time_sz`,
`CriticalCounting.Walks.Cost.sizeQ_sumF_le`, `CriticalCounting.Walks.Cost.sumSz`,
`CriticalCounting.Walks.Cost.OnGrid.sizeQ_le`, `CriticalCounting.Walks.Cost.gsz`,
`CriticalCounting.Walks.Cost.gsz_mono`, `CriticalCounting.Walks.Solve.tabM_time_le`,
`CriticalCounting.Walks.Solve.tabM_val`, `CriticalCounting.Ising.Cost.sizeQ_mul_le`,
`CriticalCounting.Ising.Cost.size_le_self`, `CriticalCounting.Ising.Cost.eqN_time`,
`CriticalCounting.Ising.Cost.TimeM.time_bind`, `CritFPTAS.KLA.readV_time`,
`CritFPTAS.KLA.readM_time`, `CritFPTAS.KLA.aggQM_val`, `CritFPTAS.KLA.mulVecM_val`,
`CritFPTAS.KLA.coreEntryM_val`, `CritFPTAS.LOT.sizeQ_f_le`, `CritFPTAS.LOT.sizeQ_e_le`,
`CritFPTAS.LOT.sizeQ_core_le`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-! ## A private one-variable polynomial-bound closure -/

/-- `f Z` is at most a fixed power of `Z + 2`. -/
private def P1 (f : ℕ → ℕ) : Prop := ∃ K : ℕ, ∀ Z, f Z ≤ (Z + 2) ^ K

private theorem P1.const (c : ℕ) : P1 (fun _ => c) :=
  ⟨c, fun _ => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

private theorem P1.var : P1 (fun Z => Z) :=
  ⟨1, fun Z => by show Z ≤ _; rw [pow_one]; omega⟩

private theorem P1.add {f g : ℕ → ℕ} (hf : P1 f) (hg : P1 g) : P1 (fun Z => f Z + g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, fun Z => ?_⟩
  show f Z + g Z ≤ _
  have hX : 1 ≤ Z + 2 := by omega
  have h1 : (Z + 2) ^ a ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h2 : (Z + 2) ^ b ≤ (Z + 2) ^ (a + b) := Nat.pow_le_pow_right hX (by omega)
  have h3 : (Z + 2) ^ (a + b) * 2 ≤ (Z + 2) ^ (a + b) * (Z + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_succ]
  have := ha Z
  have := hb Z
  omega

private theorem P1.mul {f g : ℕ → ℕ} (hf : P1 f) (hg : P1 g) : P1 (fun Z => f Z * g Z) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun Z => by rw [pow_add]; exact Nat.mul_le_mul (ha Z) (hb Z)⟩

private theorem P1.pow {f : ℕ → ℕ} (hf : P1 f) (k : ℕ) : P1 (fun Z => f Z ^ k) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a * k, fun Z => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha Z) k⟩

private theorem P1.size {f : ℕ → ℕ} (hf : P1 f) : P1 (fun Z => Nat.size (f Z)) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun Z => (size_le_self _).trans (ha Z)⟩

/-! ## The explicit bounds, as functions of the common bound `Z` -/

open CriticalCounting.Walks.Cost (sumF sumSz sumF_time_sz sizeQ_sumF_le gsz gsz_mono)

/-- Size of an entry of `A_i X_q` (`w ≤ Z` products of two entries of size `≤ Z`). -/
private def bS1 (Z : ℕ) : ℕ := sumSz Z (Z + Z)
/-- One summand of `mulVecM`. -/
private def bC1 (Z : ℕ) : ℕ := (Z + Z + 2) + ((Z + 1) + (Z + Z + 1) ^ 2)
/-- One row of `mulVecM`. -/
private def bRow (Z : ℕ) : ℕ := Z * (bC1 Z + (2 * sumSz Z (Z + Z) + 1) ^ 2)
/-- `mulVecM`. -/
private def bMV (Z : ℕ) : ℕ := Z * bRow Z + Z + 1
/-- One cell of the stored products `Y`. -/
private def bYc (Z : ℕ) : ℕ := (Z + 1) + ((Z + 1) + bMV Z)
/-- The stored products `Y`. -/
private def bY (Z : ℕ) : ℕ := Z * (Z * bYc Z + Z + 1) + Z + 1
/-- Size of one summand `core · y` of the double sum. -/
private def bS2 (Z : ℕ) : ℕ := Z + bS1 Z
/-- One summand of the double sum. -/
private def bC2 (Z : ℕ) : ℕ :=
  ((Z + 1) + (Z + Z + 1) + (Z + Z + 2)) + ((Z + 1) + ((Z + 1) + ((Z + 1) + (Z + bS1 Z + 1) ^ 2)))
/-- The inner sum (over `q`). -/
private def bC3 (Z : ℕ) : ℕ := Z * (bC2 Z + (2 * sumSz Z (bS2 Z) + 1) ^ 2)
/-- Size of the inner sum. -/
private def bS3 (Z : ℕ) : ℕ := sumSz Z (bS2 Z)
/-- The outer sum (over `i`). -/
private def bC4 (Z : ℕ) : ℕ := Z * (bC3 Z + (2 * sumSz Z (bS3 Z) + 1) ^ 2)
/-- One row of the new layer. -/
private def bC5 (Z : ℕ) : ℕ := Z * bC4 Z + Z + 1
/-- The new layer from `Y`. -/
private def bP2 (Z : ℕ) : ℕ := Z * bC5 Z + Z + 1
/-- One `aggStepM`. -/
private def bStep (Z : ℕ) : ℕ := bY Z + bP2 Z
/-- One cell of layer `0`. -/
private def bB0c (Z : ℕ) : ℕ := (Z + 1) + ((Z + 1) + (Z + Z + 1) ^ 2)
/-- Layer `0`. -/
private def bT0 (Z : ℕ) : ℕ := Z * (Z * bB0c Z + Z + 1) + Z + 1
/-- One summand `e_p X_p[k]` of the final inner sum. -/
private def bF1 (Z : ℕ) : ℕ := (Z + 1) + ((Z + 1) + ((Z + 1) + (Z + Z + 1) ^ 2))
/-- The final inner sum. -/
private def bF2 (Z : ℕ) : ℕ := Z * (bF1 Z + (2 * sumSz Z (Z + Z) + 1) ^ 2)
/-- One summand `v_k · (Σ_p …)` of the final outer sum. -/
private def bF3 (Z : ℕ) : ℕ := (Z + 1) + (bF2 Z + (Z + bS1 Z + 1) ^ 2)
/-- The final outer sum. -/
private def bFin (Z : ℕ) : ℕ := Z * (bF3 Z + (2 * sumSz Z (bS2 Z) + 1) ^ 2)
/-- The whole evaluator. -/
private def bTot (Z : ℕ) : ℕ := bT0 Z + Z * bStep Z + bFin Z

private theorem P1_bTot : P1 bTot := by
  unfold bTot bT0 bB0c bStep bY bYc bMV bRow bC1 bP2 bC5 bC4 bC3 bC2 bFin bF3 bF2 bF1 bS3 bS2
    bS1 sumSz
  repeat' (first
    | with_reducible exact P1.var
    | with_reducible apply P1.add
    | with_reducible apply P1.mul
    | with_reducible apply P1.pow
    | with_reducible apply P1.size
    | with_reducible apply P1.const)

/-! ## Generic pieces -/

/-- Time of a bind, with an invariant of the intermediate value. -/
private theorem bind_le {α β : Type} {m : TimeM α} {f : α → TimeM β} {a b : ℕ} (P : α → Prop)
    (hm : m.time ≤ a) (hP : P m.val) (hf : ∀ x, P x → (f x).time ≤ b) :
    (m >>= f).time ≤ a + b := by
  rw [TimeM.time_bind]
  exact Nat.add_le_add hm (hf _ hP)

/-- `tabM` with the length bounded by `Z`. -/
private theorem tabM_le {α : Type} {n Z c : ℕ} (f : Fin n → TimeM α) (dflt : α) (hn : n ≤ Z)
    (h : ∀ i, (f i).time ≤ c) : (CriticalCounting.Walks.Solve.tabM n f dflt).time ≤ Z * c + Z + 1 :=
  (CriticalCounting.Walks.Solve.tabM_time_le n f dflt c h).trans
    (by have := Nat.mul_le_mul_right c hn; omega)

/-- Size of a `Finset` sum over `Fin n` of rationals of size `≤ S` (clearing denominators). -/
private theorem sizeQ_finsum_le {n Nb S : ℕ} (g : Fin n → ℚ) (hg : ∀ i, sizeQ (g i) ≤ S)
    (hn : n ≤ Nb) : sizeQ (∑ i, g i) ≤ sumSz Nb S := by
  have := sizeQ_sumF_le (fun i => (pure (g i) : TimeM ℚ)) (S := S) (Nb := Nb) hg hn
  simpa [CriticalCounting.Walks.Cost.sumF_val] using this

/-- Entries of a matrix–vector product. -/
private theorem sizeQ_mulVec_le {w Z : ℕ} (M : Matrix (Fin w) (Fin w) ℚ) (x : Fin w → ℚ)
    (hw : w ≤ Z) (hM : ∀ p q, sizeQ (M p q) ≤ Z) (hx : ∀ k, sizeQ (x k) ≤ Z) (k : Fin w) :
    sizeQ ((M *ᵥ x) k) ≤ bS1 Z :=
  sizeQ_finsum_le (fun l => M k l * x l)
    (fun l => (sizeQ_mul_le _ _).trans (Nat.add_le_add (hM k l) (hx l))) hw

/-- Time of `mulVecM`. -/
private theorem mulVecM_time_bnd {w Z : ℕ} (M : Matrix (Fin w) (Fin w) ℚ) (x : Fin w → ℚ)
    (hw : w ≤ Z) (hM : ∀ p q, sizeQ (M p q) ≤ Z) (hx : ∀ k, sizeQ (x k) ≤ Z) :
    (mulVecM M x).time ≤ bMV Z := by
  unfold mulVecM bMV
  refine tabM_le _ _ hw (fun k => ?_)
  unfold bRow
  refine sumF_time_sz (c := bC1 Z) (S := Z + Z) _ hw (fun l => ?_) (fun l => ?_)
  · simp only [TimeM.time_bind, readM_time, readV_time, CriticalCounting.Walks.Solve.readM_val,
      CriticalCounting.Walks.Solve.readV_val, mulQ, TimeM.time_charge]
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (hM k l) (hx l)) 1) 2
    have := k.isLt
    have := l.isLt
    unfold bC1
    omega
  · simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readM_val,
      CriticalCounting.Walks.Solve.readV_val, mulQ, TimeM.val_charge]
    exact (sizeQ_mul_le _ _).trans (Nat.add_le_add (hM k l) (hx l))

/-! ## Facts about the objective -/

private theorem valQM_r_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) : o.r ≤ o.size := by
  unfold ObjRepT.size; omega

private theorem valQM_length_le_size {V : Type} {d : ℕ} (o : ObjRepT V d) :
    o.ent.length ≤ o.size := by
  unfold ObjRepT.size; omega

/-- The time of an entry's key is at most the objective size. -/
private theorem valQM_keyTime_le {V : Type} {d : ℕ} (o : ObjRepT V d) (i : Fin o.ent.length) :
    (o.ent.get i).1.1 ≤ o.size := by
  have h3 : (o.ent.get i).1.size + ∑ p', ∑ q', sizeQ ((o.ent.get i).2 p' q') ≤
      (o.ent.map fun e => e.1.size + ∑ i, ∑ j, sizeQ (e.2 i j)).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  have h4 : (o.ent.get i).1.1 ≤ (o.ent.get i).1.size := by unfold TKey.size; omega
  unfold ObjRepT.size; omega

/-- Entries of the rational cores. -/
private theorem sizeQ_coreQ_le {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (j : ℕ)
    (i : Fin o.ent.length) (p q : Fin o.r) {Z : ℕ} (hZ : 1 ≤ Z) (ho : o.size ≤ Z) :
    sizeQ (coreQ o j i p q) ≤ Z := by
  unfold coreQ
  split_ifs
  · exact (LOT.sizeQ_core_le o i p q).trans ho
  · simpa using hZ

/-- Time of one core entry: `readF`, one `eqN` on the key time, one `readM`. -/
private theorem coreEntryM_time_bnd {V : Type} {d : ℕ} (o : ObjRepT V d) (j : ℕ)
    (i : Fin o.ent.length) (p q : Fin o.r) {Z : ℕ} (ho : o.size ≤ Z) (hj : j ≤ Z) :
    (coreEntryM o j i p q).time ≤ (Z + 1) + (Z + Z + 1) + (Z + Z + 2) := by
  have h1 : sizeN (o.ent.get i).1.1 ≤ o.size := (size_le_self _).trans (valQM_keyTime_le o i)
  have h2 : sizeN j ≤ j := size_le_self _
  have hm := valQM_length_le_size o
  have hr := valQM_r_le_size o
  have hi := i.isLt
  have hp := p.isLt
  have hq := q.isLt
  have hif : ∀ b : Bool,
      (if b = true then CriticalCounting.Walks.Solve.readM (o.ent.get i).2 p q else (pure 0 : TimeM ℚ)).time ≤
        p.val + q.val + 2 := by
    intro b; cases b <;> simp
  unfold coreEntryM
  rw [TimeM.time_bind, TimeM.time_bind]
  have h5 := hif (eqN ((readF o.ent.get i).val.1.1) j).val
  simp only [readF, TimeM.time_charge, TimeM.val_charge, eqN_time] at h5 ⊢
  omega

/-! ## One layer step -/

private theorem aggStepM_time_bnd {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) {w : ℕ}
    (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (j : ℕ) (X : Fin o.r → Fin w → ℚ)
    {Z : ℕ} (hZ : 1 ≤ Z) (ho : o.size ≤ Z) (hj : j ≤ Z) (hw : w ≤ Z)
    (hA : ∀ i p q, sizeQ (A i p q) ≤ Z) (hX : ∀ p k, sizeQ (X p k) ≤ Z) :
    (aggStepM o A j X).time ≤ bY Z + bP2 Z := by
  have hr : o.r ≤ Z := (valQM_r_le_size o).trans ho
  have hm : o.ent.length ≤ Z := (valQM_length_le_size o).trans ho
  unfold aggStepM
  refine bind_le (fun Y => ∀ i q k, sizeQ (Y i q k) ≤ bS1 Z) ?_ ?_ ?_
  · -- the stored products `Y i q = A i *ᵥ X q`
    unfold bY
    refine tabM_le _ _ hm (fun i => ?_)
    refine tabM_le _ _ hr (fun q => ?_)
    simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val]
    have := mulVecM_time_bnd (A i) (X q) hw (hA i) (hX q)
    have := i.isLt
    have := q.isLt
    unfold bYc
    omega
  · intro i q k
    simp only [CriticalCounting.Walks.Solve.tabM_val, TimeM.val_bind,
      CriticalCounting.Walks.Solve.readV_val, mulVecM_val]
    exact sizeQ_mulVec_le (A i) (X q) hw (hA i) (hX q) k
  · intro Y hY
    unfold bP2
    refine tabM_le _ _ hr (fun p => ?_)
    unfold bC5
    refine tabM_le _ _ hw (fun k => ?_)
    unfold bC4
    have hsum : ∀ i : Fin o.ent.length, ∀ q : Fin o.r,
        sizeQ (coreQ o j i p q * Y i q k) ≤ bS2 Z := fun i q =>
      (sizeQ_mul_le _ _).trans (Nat.add_le_add (sizeQ_coreQ_le o j i p q hZ ho) (hY i q k))
    refine sumF_time_sz (c := bC3 Z) (S := bS3 Z) _ hm (fun i => ?_) (fun i => ?_)
    · unfold bC3
      refine sumF_time_sz (c := bC2 Z) (S := bS2 Z) _ hr (fun q => ?_) (fun q => ?_)
      · simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val, mulQ,
          TimeM.time_charge, coreEntryM_val]
        have h1 := coreEntryM_time_bnd o j i p q ho hj
        have h2 := sizeQ_coreQ_le o j i p q hZ ho
        have h3 := hY i q k
        have h4 : (sizeQ (coreQ o j i p q) + sizeQ (Y i q k) + 1) ^ 2 ≤ (Z + bS1 Z + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have := i.isLt
        have := q.isLt
        have := k.isLt
        unfold bC2
        omega
      · simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ,
          TimeM.val_charge, coreEntryM_val]
        exact hsum i q
    · refine sizeQ_sumF_le _ (fun q => ?_) hr
      simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ,
        TimeM.val_charge, coreEntryM_val]
      exact hsum i q

/-! ## All layers -/

private theorem aggQM_time_bnd {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) {w : ℕ}
    (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ) {Z t : ℕ}
    (hZ : 1 ≤ Z) (ho : o.size ≤ Z) (ht : t ≤ Z) (hw : w ≤ Z)
    (hA : ∀ i p q, sizeQ (A i p q) ≤ Z) (hu : ∀ k, sizeQ (u k) ≤ Z)
    (hagg : ∀ j ≤ t, ∀ p k, sizeQ (aggQ o A u j p k) ≤ Z) :
    ∀ j ≤ t, (aggQM o A u j).time ≤ bT0 Z + j * bStep Z := by
  have hr : o.r ≤ Z := (valQM_r_le_size o).trans ho
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.zero_mul, Nat.add_zero]
    simp only [aggQM]
    unfold bT0
    refine tabM_le _ _ hr (fun p => ?_)
    refine tabM_le _ _ hw (fun k => ?_)
    simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val, mulQ,
      TimeM.time_charge]
    have h1 := (LOT.sizeQ_f_le o p).trans ho
    have h2 := hu k
    have h3 : (sizeQ (o.f p) + sizeQ (u k) + 1) ^ 2 ≤ (Z + Z + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have := p.isLt
    have := k.isLt
    unfold bB0c
    omega
  | succ j ih =>
    intro hj
    simp only [aggQM]
    refine (bind_le (fun X => ∀ p k, sizeQ (X p k) ≤ Z) (ih (by omega)) ?_
      (fun X hX => aggStepM_time_bnd o A j X hZ ho (by omega) hw hA hX)).trans ?_
    · intro p k
      rw [aggQM_val]
      exact hagg j (by omega) p k
    · unfold bStep
      rw [Nat.succ_mul]
      omega

/-! ## The final sum -/

/-- The outer summand of the final sum: `readV`, a costed value `g`, one `mulQ`. -/
private theorem bind_read_mul_le {n : ℕ} (v : Fin n → ℚ) (k : Fin n) (g : TimeM ℚ) {c S Z : ℕ}
    (hg : g.time ≤ c) (hgs : sizeQ g.val ≤ S) (hv : sizeQ (v k) ≤ Z) :
    (CriticalCounting.Walks.Solve.readV v k >>= fun vk => g >>= fun s => mulQ vk s).time ≤
      (k.val + 1) + (c + (Z + S + 1) ^ 2) := by
  simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val, mulQ,
    TimeM.time_charge]
  have := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hv hgs) 1) 2
  omega

private theorem valQM_time_bnd {V : Type} [DecidableEq V] {d : ℕ} (o : ObjRepT V d) (t : ℕ)
    {w : ℕ} (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ) {Z : ℕ}
    (hZ : 1 ≤ Z) (ho : o.size ≤ Z) (ht : t ≤ Z) (hw : w ≤ Z)
    (hA : ∀ i p q, sizeQ (A i p q) ≤ Z) (hu : ∀ k, sizeQ (u k) ≤ Z)
    (hv : ∀ k, sizeQ (v k) ≤ Z) (hagg : ∀ j ≤ t, ∀ p k, sizeQ (aggQ o A u j p k) ≤ Z) :
    (valQM o t A u v).time ≤ bTot Z := by
  have hr : o.r ≤ Z := (valQM_r_le_size o).trans ho
  have hlay : (aggQM o A u t).time ≤ bT0 Z + Z * bStep Z :=
    (aggQM_time_bnd o A u hZ ho ht hw hA hu hagg t le_rfl).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
  unfold valQM bTot
  refine bind_le (fun X => ∀ p k, sizeQ (X p k) ≤ Z) hlay ?_ ?_
  · intro p k
    rw [aggQM_val]
    exact hagg t le_rfl p k
  · intro X hX
    unfold bFin
    have hin : ∀ k : Fin w, ∀ p : Fin o.r, sizeQ (o.e p * X p k) ≤ Z + Z := fun k p =>
      (sizeQ_mul_le _ _).trans (Nat.add_le_add ((LOT.sizeQ_e_le o p).trans ho) (hX p k))
    refine sumF_time_sz (c := bF3 Z) (S := bS2 Z) _ hw (fun k => ?_) (fun k => ?_)
    · refine (bind_read_mul_le v k _ (c := bF2 Z) (S := bS1 Z) ?_ ?_ (hv k)).trans ?_
      · unfold bF2
        refine sumF_time_sz (c := bF1 Z) (S := Z + Z) _ hr (fun p => ?_) (fun p => ?_)
        · simp only [TimeM.time_bind, readV_time, CriticalCounting.Walks.Solve.readV_val, mulQ,
            TimeM.time_charge]
          have h1 := (LOT.sizeQ_e_le o p).trans ho
          have h2 := hX p k
          have h3 : (sizeQ (o.e p) + sizeQ (X p k) + 1) ^ 2 ≤ (Z + Z + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have := p.isLt
          have := k.isLt
          unfold bF1
          omega
        · simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ,
            TimeM.val_charge]
          exact hin k p
      · refine sizeQ_sumF_le _ (fun p => ?_) hr
        simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ,
          TimeM.val_charge]
        exact hin k p
      · have := k.isLt
        unfold bF3
        omega
    · simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, mulQ, TimeM.val_charge]
      refine (sizeQ_mul_le _ _).trans ?_
      unfold bS2
      refine Nat.add_le_add (hv k) ?_
      refine sizeQ_sumF_le _ (fun p => ?_) hr
      simp only [TimeM.val_bind, CriticalCounting.Walks.Solve.readV_val, TimeM.val_charge]
      exact hin k p

/-! ## The node -/

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED from `aggQ_grid`] Time of the rational evaluator** (frozen statement
`CritFPTAS.KLA.valQM_time_le`, `KLANodes.lean`, verbatim; source: "Time of the rational evaluator:
polynomial in the objective size, the level, the width and the entry sizes of the data (exact
rationals: the aggregate sizes grow linearly in `t`, by clearing denominators)").  The hypothesis
`H_aggQ_grid` is the frozen statement `CritFPTAS.KLA.aggQ_grid` verbatim at the node's `d`. -/
theorem valQM_time_le
    (H_aggQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      (valQM o t A u v).time ≤ (o.size + t + w + s + 2) ^ C := by
  obtain ⟨C0, hC0⟩ := H_aggQ_grid
  obtain ⟨K, hK⟩ := P1_bTot
  refine ⟨(C0 + 4) * K, fun V _ o t w s A u v hA hu hv => ?_⟩
  obtain ⟨D, hD0, hDle, hgrid⟩ := hC0 V o t w s A u hA hu
  obtain ⟨X, hX⟩ : ∃ X, X = o.size + t + w + s + 2 := ⟨_, rfl⟩
  rw [← hX] at hDle hgrid ⊢
  have hX2 : 2 ≤ X := by omega
  have hXp : X ≤ X ^ (C0 + 1) := Nat.le_self_pow (by omega) X
  have hEp : X ^ C0 ≤ X ^ (C0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 * X ^ (C0 + 1) + 3 := ⟨_, rfl⟩
  have hXZ : X ≤ Z := by omega
  have hG : ∀ j ≤ t, ∀ p k, sizeQ (aggQ o A u j p k) ≤ Z := by
    intro j hj p k
    refine ((hgrid j hj p k).sizeQ_le hD0).trans ?_
    refine (gsz_mono hDle le_rfl).trans ?_
    unfold gsz
    rw [← pow_add, Nat.size_pow, Nat.size_pow]
    omega
  have hT := valQM_time_bnd o t A u v (Z := Z) (by omega) (by omega) (by omega) (by omega)
    (fun i p q => (hA i p q).trans (by omega)) (fun k => (hu k).trans (by omega))
    (fun k => (hv k).trans (by omega)) hG
  refine hT.trans ((hK Z).trans ?_)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have e : X ^ (C0 + 4) = X ^ (C0 + 1) * X ^ 3 := by rw [← pow_add]
  have h8 : 2 ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hX2 3
  have h1 : 1 ≤ X ^ (C0 + 1) := Nat.one_le_pow _ _ (by omega)
  have h9 : X ^ (C0 + 1) * 8 ≤ X ^ (C0 + 1) * X ^ 3 := Nat.mul_le_mul_left _ h8
  rw [e]
  omega

/-- The same theorem under the workflow's name `valQM_time_le_proof`. -/
theorem valQM_time_le_proof
    (H_aggQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      (valQM o t A u v).time ≤ (o.size + t + w + s + 2) ^ C :=
  valQM_time_le H_aggQ_grid

end Eval

end CritFPTAS.KLA.N
