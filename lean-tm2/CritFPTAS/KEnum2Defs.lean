import CritFPTAS.KEnum2Mirror
import CritFPTAS.klakitDefsEnum

/-!
# K-ENUM re-priced (obligation `kenum2`): proved helper facts (sorry-free)

Design log `formalization/reports/KENUM2-design.md`.  This module holds the proved, non-mirror
facts about the re-priced mirrors of `KEnum2Mirror.lean`, imported by the node statements
(`KEnum2Nodes.lean`) and by the node proof files:

* **C7 dominance of the declared prices** (`gT_dominates_slot`, `suppT_dominates`): the tariff
  `gT V d` dominates the flat index of a slot `(y, p, j)` in an `n(n+1)d` array (the claim of the
  EngAKernel docstring), and the kernel context price `EngA.suppT V d j` (`KEnum2Kernel.lean`)
  dominates the pointer index of a support context `(j', p, c, ℓ)`, `j' ≤ j`, in a layer-major
  array of row pointers of all contexts (the C7 model of `KEnum2Kernel.lean`: it does not dominate
  a scan of the serialized lists, which their consumers charge cell by cell);
* **the charges are really there** (`dartSuccM_time_ge`, `outcomesLM_time_ge`): every slot query
  of a dart costs at least `gT V d`, every context lookup at least `suppT V d j + 1`;
* **same values as the old mirrors** (`*_val_eq_old`): at every old price `ce`.

Status labels: **[PROVED]** sorry-free.
-/

namespace CritFPTAS.KEnum2

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM
open CriticalCounting.Walks.Cost (flatMapL flatMapL_val flatMapL_time dedupL eqC)
open CritFPTAS.EngA (gT suppT slotM memSM slotM_val memSM_val slotM_time memSM_time)

/-! ## 1. Prices: the C7 dominance arguments -/

/-- **[PROVED]** `|Letter d| = d!·d` (the proof of `CritFPTAS.I4.card_letter_eq`, restated here to
avoid importing `IntegT4Chain`). -/
theorem card_letter (d : ℕ) : Fintype.card (Letter d) = d.factorial * d := by
  simp [Letter, Fintype.card_prod, Fintype.card_perm]

/-- **[PROVED]** `gT V d ≥ 4`. -/
theorem four_le_gT (V : Type) [Fintype V] (d : ℕ) : 4 ≤ gT V d := by
  unfold gT
  have h1 : 1 ≤ (Fintype.card V + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : 4 ≤ (d + 2) ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 4 = 1 * 4 := by norm_num
    _ ≤ (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2 := Nat.mul_le_mul h1 h2

/-- **[PROVED] (C7, slot tariff)** `gT V d` dominates the flat index of a slot `(y, p, j)`
(`y : V`, `p : Option V`, `j : Fin d`) in an array of `n(n+1)d` entries, `n = |V|`. -/
theorem gT_dominates_slot (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card V * Fintype.card (Option V) * d ≤ gT V d := by
  rw [Fintype.card_option]
  unfold gT
  have h1 : Fintype.card V * (Fintype.card V + 1) ≤ (Fintype.card V + 1) ^ 2 := by nlinarith
  have h2 : d ≤ (d + 2) ^ 2 := by nlinarith
  calc Fintype.card V * (Fintype.card V + 1) * d ≤ (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2 :=
        Nat.mul_le_mul h1 h2

/-- **[PROVED] (C7, support-context tariff)** The kernel price `EngA.suppT V d j` dominates the
pointer index of a context `(j', p, c, ℓ)`, `j' ≤ j`, in a layer-major array of row pointers of all
contexts (`(j+1)·(n+1)·n·d!d` entries). -/
theorem suppT_dominates (V : Type) [Fintype V] (d j : ℕ) :
    (j + 1) * (Fintype.card (Option V) * Fintype.card V * Fintype.card (Letter d)) ≤
      suppT V d j := by
  rw [Fintype.card_option, card_letter]
  unfold suppT gT
  have h1 : (Fintype.card V + 1) * Fintype.card V ≤ (Fintype.card V + 1) ^ 2 * (d + 2) ^ 2 := by
    have : 1 ≤ (d + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc (j + 1) * ((Fintype.card V + 1) * Fintype.card V * (d.factorial * d))
      = (j + 1) * ((Fintype.card V + 1) * Fintype.card V) * (d.factorial * d) := by ring
    _ ≤ (j + 1) * ((Fintype.card V + 1) ^ 2 * (d + 2) ^ 2) * (d.factorial * d + 1) := by
        gcongr
        omega

/-! ## 2. The charges are really there (lower bounds) -/

section Lower

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **[PROVED] (helper)** A `flatMapL` whose every body costs at least `c` costs at least
`|l|·c`. -/
theorem flatMapL_time_ge {α β : Type} (f : α → TimeM (List β)) {c : ℕ}
    (hc : ∀ a, c ≤ (f a).time) : ∀ l : List α, l.length * c ≤ (flatMapL f l).time
  | [] => by simp
  | a :: l => by
    have ih := flatMapL_time_ge f hc l
    have ha := hc a
    rw [flatMapL_time] at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- **[PROVED]** Every one of the `d` slot queries of a dart is charged at least `gT V d`. -/
theorem dartSuccM_time_ge (P : DirectedProblem V d) (x : Option V × V) :
    d * gT V d ≤ (dartSuccM P x).time := by
  unfold dartSuccM
  refine le_of_eq_of_le (by rw [List.length_finRange]) (flatMapL_time_ge _ (fun j => ?_) _)
  simp only [time_bind, slotM_time]
  omega

omit [DecidableEq V] in
/-- **[PROVED]** Every context lookup of the outcomes mirror is charged `suppT V d j + 1`. -/
theorem outcomesLM_time_ge [DecidableEq V] {𝔗 : PublicTable V d} (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    suppT V d j + 1 ≤ (outcomesLM Ls Ds sE j p c ℓ).time := by
  simp only [outcomesLM, time_bind, suppRowM_time]
  omega

end Lower

/-! ## 3. Same values as the old mirrors (at every old price `ce`) -/

section Old

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **[PROVED]** -/
theorem dartSuccM_val_eq_old (P : DirectedProblem V d) (ce : ℕ) (x : Option V × V) :
    (dartSuccM P x).val = (KEnum.dartSuccM P ce x).val := by
  rw [dartSuccM_val, KEnum.dartSuccM_val]

/-- **[PROVED]** -/
theorem dartStepM_val_eq_old (P : DirectedProblem V d) (ce : ℕ) (L : List (Option V × V)) :
    (dartStepM P L).val = (KEnum.dartStepM P ce L).val := by
  rw [dartStepM_val, KEnum.dartStepM_val]

/-- **[PROVED] The re-priced dart list has the value of the old mirror.** -/
theorem dartsQM_val_eq_old (P : DirectedProblem V d) (ce n : ℕ) :
    (dartsQM P n).val = (KEnum.dartsQM P ce n).val := by
  rw [dartsQM_val, KEnum.dartsQM_val]

/-- **[PROVED]** -/
theorem outcomesLM_val_eq_old {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) (p : Option V) (c : V)
    (ℓ : Letter d) :
    (outcomesLM Ls Ds sE j p c ℓ).val = (KEnum.outcomesLM ce Ls Ds sE j p c ℓ).val := by
  rw [outcomesLM_val, KEnum.outcomesLM_val]

/-- **[PROVED]** -/
theorem effKeysLM_val_eq_old {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (t : ℕ) :
    (effKeysLM Ls Ds sE t).val = (KEnum.effKeysLM ce Ls Ds sE t).val := by
  rw [effKeysLM_val, KEnum.effKeysLM_val]

/-- **[PROVED]** -/
theorem effKeysAtLM_val_eq_old {𝔗 : PublicTable V d} (ce : ℕ) (Ls : List (Letter d))
    (Ds : List (Option V × V)) (sE : KEnum.SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtLM Ls Ds sE j).val = (KEnum.effKeysAtLM ce Ls Ds sE j).val := by
  rw [effKeysAtLM_val, KEnum.effKeysAtLM_val]

/-- **[PROVED] The re-priced key list has the value of the old mirror.** -/
theorem effKeysListM_val_eq_old (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (t : ℕ) :
    (effKeysListM P n sE t).val = (KEnum.effKeysListM P ce n sE t).val := by
  rw [effKeysListM_val, KEnum.effKeysListM_val]

/-- **[PROVED] The re-priced per-layer key list has the value of the old mirror.** -/
theorem effKeysAtListM_val_eq_old (P : DirectedProblem V d) (ce n : ℕ) {𝔗 : PublicTable V d}
    (sE : KEnum.SuppEnum 𝔗) (j : ℕ) :
    (effKeysAtListM P n sE j).val = (KEnum.effKeysAtListM P ce n sE j).val := by
  rw [effKeysAtListM_val, KEnum.effKeysAtListM_val]

end Old

end CritFPTAS.KEnum2
