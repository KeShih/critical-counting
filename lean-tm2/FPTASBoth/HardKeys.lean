import CritFPTAS.MSARunFinal
import CritFPTAS.MSATabN_tabLawM_time
import CritFPTAS.citnN_cuts_core
import CritFPTAS.IntegT4Chain

/-! Reachable key arities for the actual hard-core iterates.

TKey.size charges the lengths of the reports and need not bound their number.
At positive iterations compression constructs every key afresh from one of the
canonical deduplicated layer lists. No invariant on the input mixture is needed. -/

open CritFPTAS CritFPTAS.MSA
namespace FPTASBoth.HardInput.Keys

variable {d n : ℕ} {V : Type}

/-- Fixed independently of the graph, accuracy, run constants and iteration. -/
def trials (d : ℕ) : ℕ := 27 + 12 * (d.factorial * d)

def ProductOK (t k : ℕ) (c : CPRepT V d) : Prop :=
  ∀ e ∈ c.ent, e.key.1 < t ∧ e.key.2.2.2.2.length = k

def MixOK (t k : ℕ) (m : MixRepT V d) : Prop :=
  ∀ i : Fin m.len, ProductOK t k (m.comp i)

def LevelsOK (x : LRep V d n) : Prop :=
  ∀ t : Fin n, MixOK t.val (trials d) (x t)

def StateOK (x : LPair V d n) : Prop := LevelsOK x.1 ∧ LevelsOK x.2

section Products
variable [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  {T : PublicTable V d} (sE : KEnum.SuppEnum T)

theorem outKeys_facts {t : ℕ} {κ : TKey V d} (hk : κ ∈ CompC.outKeys P sE t) :
    κ.1 < t ∧ κ.2.2.2.2.length = T.k := by
  obtain ⟨j,hj,hmem⟩ := List.mem_flatMap.mp hk
  have h := CITN.N.cuts_core_key_facts P sE (t := j) (κ := κ) hmem
  exact ⟨h.1.trans_lt (List.mem_range.mp hj),h.2⟩

theorem outRep_facts (f : CompC.RProd V d) (cuts : List (CompC.CutQ f.r))
    (t : ℕ) (η : ℚ) : ProductOK t T.k (CompC.outRep P sE f cuts t η) := by
  intro e he
  simp only [CompC.outRep, LOT.repOfKeys, CompC.keyObj] at he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨κ,hκ,rfl⟩ := List.mem_map.mp ha
  exact outKeys_facts P sE hκ

/-- At t = 0 the single product stores no entries. At positive levels
the key list is independent of the CIT output and of the incoming mixture. -/
theorem compress_facts (p : Prec) (t : ℕ) (m : MixRepT V d) (η : ℚ) :
    MixOK t T.k (CompC.compressQS p V P T sE t m η) := by
  simp only [CompC.compressQS, CompC.compressWith]
  split
  · intro i e he
    exact False.elim (List.not_mem_nil he)
  · intro i
    exact outRep_facts P sE _ _ _ _

end Products

section Run
variable (K : MSAConsts d) (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (ε : ℚ)

theorem trial_count (t : ℕ) :
    (MSARun.tabsR K V P n ε t).k = trials d := by
  have ht := MSATab.tabQ_k_eq K.tp V P (DampQ.dampQ V P n) n (K.c.s d n ε) t
  exact ht.trans (congrArg (fun z : ℕ => 27 + 12 * z) (I4.card_letter_eq (d := d)))

theorem compressed (x : LPair V d n) (η : ℚ) :
    StateOK (compressPairE (CompC.compressQS K.p) V P
      (MSARun.tabsR K V P n ε) (MSARun.sEsR K V P n ε) x η) := by
  constructor
  · intro t
    have h := compress_facts P (MSARun.sEsR K V P n ε t) K.p t (x.1 t) η
    rw [trial_count K V P n ε t] at h
    exact h
  · intro t
    have h := compress_facts P (MSARun.sEsR K V P n ε t) K.p t (x.2 t) η
    rw [trial_count K V P n ε t] at h
    exact h

/-- Both sides, all levels and all components, including the empty initial
state. No restriction on j, n or ε is needed for this structural statement. -/
theorem iter_keys (j : ℕ) : StateOK (MSARun.itR K V P n ε j) := by
  cases j with
  | zero =>
    have hz : LevelsOK (LRep.zero : LRep V d n) := by
      intro t i
      exact Fin.elim0 i
    exact ⟨hz,hz⟩
  | succ j =>
    unfold MSARun.itR
    rw [repIterE, repStepE]
    exact compressed K V P n ε _ _

/-- A key belonging to either side of a real run has exactly this many
report slots. Empty reports are counted. -/
theorem entry_facts (j : ℕ) (t : Fin n) (m : MixRepT V d)
    (hm : m = (MSARun.itR K V P n ε j).1 t ∨ m = (MSARun.itR K V P n ε j).2 t)
    (i : Fin m.len) (e : CEntry V d (m.comp i).r) (he : e ∈ (m.comp i).ent) :
    e.key.1 < t.val ∧ e.key.2.2.2.2.length = 27 + 12 * (d.factorial * d) := by
  have h := iter_keys K V P n ε j
  have hlev : MixOK t.val (trials d) m := by
    rcases hm with h₁ | h₂
    · rw [h₁]
      exact h.1 t
    · rw [h₂]
      exact h.2 t
  exact hlev i e he

end Run

#print axioms outKeys_facts
#print axioms outRep_facts
#print axioms compress_facts
#print axioms trial_count
#print axioms compressed
#print axioms iter_keys
#print axioms entry_facts

end FPTASBoth.HardInput.Keys
