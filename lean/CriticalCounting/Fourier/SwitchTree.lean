import CriticalCounting.Fourier.SwitchSelect
import CriticalCounting.Fourier.SwitchNormalize
import CriticalCounting.Fourier.SwitchMass

open Finset

namespace CriticalCounting.Fourier.Switch

def setBit {n : ℕ} (r : Partial n) (i : Fin n) (b : Bool) : Partial n :=
  fun j => if j = i then some b else r j

def freeSet {n : ℕ} (r : Partial n) : Finset (Fin n) := univ.filter fun i => r i = none

theorem freeSet_setBit {n : ℕ} (r : Partial n) (i : Fin n) (b : Bool) :
    freeSet (setBit r i b) = (freeSet r).erase i := by
  ext j
  simp only [freeSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
  by_cases h : j = i <;> simp [setBit, h]

theorem realize_setBit {n : ℕ} (r : Partial n) (x : Cube n) (i : Fin n)
    (hi : r i = none) : realize (setBit r i (x i)) x = realize r x := by
  funext j
  by_cases h : j = i
  · subst j; simp [realize, setBit, hi]
  · simp [realize, setBit, h]

/-- Query the entire selected clause's free block before invoking the continuation. -/
def runBatch {n : ℕ} : List (Fin n) → (Partial n → DecisionTree n) →
    Partial n → DecisionTree n
  | [], next, r => next r
  | i :: is, next, r => .query i
    (runBatch is next (setBit r i false)) (runBatch is next (setBit r i true))

def applyAnswers {n : ℕ} (x : Cube n) : List (Fin n) → Partial n → Partial n
  | [], r => r
  | i :: is, r => applyAnswers x is (setBit r i (x i))

theorem runBatch_eval {n : ℕ} (s : List (Fin n)) (next : Partial n → DecisionTree n)
    (r : Partial n) (x : Cube n) :
    (runBatch s next r).eval x = (next (applyAnswers x s r)).eval x := by
  induction s generalizing r with
  | nil => rfl
  | cons i is ih =>
    cases h : x i <;> simp [h, runBatch, DecisionTree.eval, applyAnswers, ih]

theorem freeSet_applyAnswers {n : ℕ} (x : Cube n) (s : List (Fin n)) (r : Partial n) :
    freeSet (applyAnswers x s r) = freeSet r \ s.toFinset := by
  induction s generalizing r with
  | nil => simp [applyAnswers]
  | cons i s ih =>
    rw [applyAnswers, ih, freeSet_setBit]
    ext j
    simp only [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
      not_or]
    tauto

theorem realize_applyAnswers {n : ℕ} (x : Cube n) (s : List (Fin n)) (r : Partial n)
    (hnd : s.Nodup) (hf : ∀ i ∈ s, r i = none) :
    realize (applyAnswers x s r) x = realize r x := by
  induction s generalizing r with
  | nil => rfl
  | cons i s ih =>
    have hh := List.nodup_cons.mp hnd
    rw [applyAnswers, ih _ hh.2, realize_setBit r x i (hf i (by simp))]
    intro j hjs
    have ne : j ≠ i := fun eq => hh.1 (eq ▸ hjs)
    simpa [setBit, ne] using hf j (by simp [hjs])

def BatchChoice {n : ℕ} (r : Partial n) (c : Clause n) : List (Fin n) :=
  (c.filter fun l => r l.1 == none).map Prod.fst

theorem mem_BatchChoice {n : ℕ} (r : Partial n) (c : Clause n) (i : Fin n) :
    i ∈ BatchChoice r c ↔ ∃ b, (i,b) ∈ c ∧ r i = none := by
  simp only [BatchChoice, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨j,b⟩, ⟨hc, hr⟩, h⟩
    cases h
    exact ⟨b, hc, hr⟩
  · rintro ⟨b,hc,hr⟩
    exact ⟨(i,b), ⟨hc,hr⟩, rfl⟩

theorem BatchChoice_nodup {n : ℕ} (r : Partial n) (c : Clause n)
    (h : (c.map Prod.fst).Nodup) : (BatchChoice r c).Nodup :=
  ((List.filter_sublist : (c.filter fun l => r l.1 == none).Sublist c).map Prod.fst).nodup h

theorem BatchChoice_length_le {n : ℕ} (r : Partial n) (c : Clause n) :
    (BatchChoice r c).length ≤ c.length := by
  simp only [BatchChoice, List.length_map]
  exact List.length_filter_le _ _

theorem freeSet_decreases {n : ℕ} (r : Partial n) (x : Cube n) (s : List (Fin n))
    (hne : s ≠ []) (hf : ∀ i ∈ s, r i = none) :
    (freeSet (applyAnswers x s r)).card < (freeSet r).card := by
  rw [freeSet_applyAnswers]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.sdiff_subset, ?_⟩
  cases s with
  | nil => contradiction
  | cons i is =>
    intro eq
    have hm : i ∈ freeSet r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i (by simp)⟩
    have hms : i ∈ (i::is).toFinset := by simp
    rw [← eq] at hm
    exact (Finset.mem_sdiff.mp hm).2 hms


def FormulaSat {n : ℕ} (F : Formula n) (x : Cube n) : Prop :=
  ∀ c ∈ F, ClauseSat x c

noncomputable def satValue {n : ℕ} (F : Formula n) (x : Cube n) : ℝ := by
  classical
  exact if FormulaSat F x then 1 else 0

theorem indicator_eq_sat {n : ℕ} (F : Formula n) (x : Cube n) :
    indicator F x = satValue F x := by
  classical
  have h : (F.all (fun c => c.any fun l => x l.1 == l.2) = true) ↔ FormulaSat F x := by
    simp [FormulaSat, ClauseSat, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  simp only [indicator, satValue, h]

noncomputable def canonical {n : ℕ} (F : Formula n) : ℕ → Partial n → DecisionTree n
  | 0, r => by
      classical
      exact .leaf (decide (FormulaSat F (realize r (fun _ => false))))
  | fuel+1, r =>
    match firstOpen r F with
    | none => .leaf true
    | some c =>
      match BatchChoice r c with
      | [] => .leaf false
      | i :: is => runBatch (i::is) (canonical F fuel) r

theorem canonical_eval {n : ℕ} (F : Formula n)
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup)
    (fuel : ℕ) (r : Partial n) (hsize : (freeSet r).card ≤ fuel) (x : Cube n) :
    (canonical F fuel r).eval x = indicator F (realize r x) := by
  classical
  induction fuel generalizing r with
  | zero =>
    have heq : realize r (fun _ => false) = realize r x := by
      funext i
      cases hi : r i with
      | none =>
        have he : freeSet r = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize)
        have hm : i ∈ freeSet r := by simp [freeSet, hi]
        rw [he] at hm
        exact False.elim (Finset.notMem_empty i hm)
      | some b => simp [realize, hi]
    simp [canonical, DecisionTree.eval, heq, indicator_eq_sat, satValue]
  | succ fuel ih =>
    cases hsel : firstOpen r F with
    | none =>
      have hsat : FormulaSat F (realize r x) := by
        intro c hc
        obtain ⟨l,hl,hv⟩ := firstOpen_none r F hsel c hc
        exact ⟨l,hl,by simp [realize, hv]⟩
      simp [canonical, hsel, DecisionTree.eval, indicator_eq_sat, satValue, hsat]
    | some c =>
      obtain ⟨pre,post,he,_,hop⟩ := firstOpen_some r F c hsel
      have hcm : c ∈ F := by rw [he]; simp
      cases hbatch : BatchChoice r c with
      | nil =>
        have hn : ¬ FormulaSat F (realize r x) := by
          intro hs
          obtain ⟨l, hl, hv⟩ := hs c hcm
          have hfixed : r l.1 ≠ none := by
            intro hnone
            have hm := (mem_BatchChoice r c l.1).2 ⟨l.2, hl, hnone⟩
            rw [hbatch] at hm
            exact List.not_mem_nil hm
          exact hop ⟨l, hl, (filled_literal_iff_of_assigned r x l.1 l.2 hfixed).1 hv⟩
        simp [canonical, hsel, hbatch, DecisionTree.eval, indicator_eq_sat, satValue, hn]
      | cons i is =>
        have hf (j : Fin n) (hj : j ∈ i::is) : r j = none := by
          rw [← hbatch] at hj
          obtain ⟨b, hb, hn⟩ := (mem_BatchChoice r c j).1 hj
          exact hn
        have hnd' : (i::is).Nodup := hbatch ▸ BatchChoice_nodup r c (hnd c hcm)
        have hsz : (freeSet (applyAnswers x (i::is) r)).card ≤ fuel := by
          have hh := freeSet_decreases r x (i::is) (by simp) hf
          omega
        simp only [canonical, hsel, hbatch, runBatch_eval]
        rw [ih _ hsz, realize_applyAnswers x (i::is) r hnd' hf]


theorem runBatch_depth_le {n : ℕ} (s : List (Fin n)) (next : Partial n → DecisionTree n)
    (r : Partial n) (hnd : s.Nodup) (hs : ∀ i ∈ s, i ∈ freeSet r)
    (hnext : ∀ r', freeSet r' ⊆ freeSet r \ s.toFinset →
      (next r').depth ≤ (freeSet r').card) :
    (runBatch s next r).depth ≤ (freeSet r).card := by
  induction s generalizing r with
  | nil => exact hnext r (by simp)
  | cons i is ih =>
    obtain ⟨hni,hnd⟩ := List.nodup_cons.mp hnd
    have him : i ∈ freeSet r := hs i (by simp)
    have hb (b : Bool) :
        (runBatch is next (setBit r i b)).depth ≤ (freeSet r).card - 1 := by
      have hs' (j : Fin n) (hj : j ∈ is) : j ∈ freeSet (setBit r i b) := by
        rw [freeSet_setBit]
        exact Finset.mem_erase.mpr ⟨(fun eq => hni (eq ▸ hj)), hs j (by simp [hj])⟩
      have hn' (r' : Partial n)
          (hh : freeSet r' ⊆ freeSet (setBit r i b) \ is.toFinset) :
          (next r').depth ≤ (freeSet r').card := by
        apply hnext r'
        intro j hj
        have hm := hh hj
        rw [freeSet_setBit] at hm
        simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
          not_or] at hm ⊢
        tauto
      have hh := ih (setBit r i b) hnd hs' hn'
      simpa only [freeSet_setBit, Finset.card_erase_of_mem him] using hh
    have hpos : 0 < (freeSet r).card := Finset.card_pos.mpr ⟨i, him⟩
    simp only [runBatch, DecisionTree.depth]
    have hmax := max_le (hb false) (hb true)
    omega

theorem canonical_depth {n : ℕ} (F : Formula n)
    (hnd : ∀ c ∈ F, (c.map Prod.fst).Nodup)
    (fuel : ℕ) (r : Partial n) (hsize : (freeSet r).card ≤ fuel) :
    (canonical F fuel r).depth ≤ (freeSet r).card := by
  classical
  induction fuel generalizing r with
  | zero => simp [canonical, DecisionTree.depth]
  | succ fuel ih =>
    cases hsel : firstOpen r F with
    | none => simp [canonical, hsel, DecisionTree.depth]
    | some c =>
      obtain ⟨pre,post,he,_,_⟩ := firstOpen_some r F c hsel
      have hcm : c ∈ F := by rw [he]; simp
      cases hbatch : BatchChoice r c with
      | nil => simp [canonical, hsel, hbatch, DecisionTree.depth]
      | cons i is =>
        have hf (j : Fin n) (hj : j ∈ i::is) : j ∈ freeSet r := by
          rw [← hbatch] at hj
          obtain ⟨b, hb, hn⟩ := (mem_BatchChoice r c j).1 hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
        have hnd' : (i::is).Nodup := hbatch ▸ BatchChoice_nodup r c (hnd c hcm)
        simp only [canonical, hsel, hbatch]
        apply runBatch_depth_le (i::is) _ r hnd' hf
        intro r' hr'
        apply ih r'
        have hmn : i ∈ freeSet r := hf i (by simp)
        have hsub : freeSet r' ⊆ (freeSet r).erase i := by
          intro j hj
          have hm := Finset.mem_sdiff.mp (hr' hj)
          apply Finset.mem_erase.mpr
          exact ⟨(fun eq => hm.2 (eq ▸ (by simp : i ∈ (i::is).toFinset))), hm.1⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmn] at hcard
        omega


noncomputable def twoCNFTree {n : ℕ} (F : Formula n) (r : Partial n) : DecisionTree n :=
  canonical (normalize F) n r

theorem twoCNFTree_eval {n : ℕ} (F : Formula n) (r : Partial n)
    (hwidth : ∀ c ∈ F, c.length ≤ 2) (x : Cube n) :
    (twoCNFTree F r).eval x = indicator F (realize r x) := by
  have hcard : (freeSet r).card ≤ n := by
    simpa using Finset.card_le_univ (freeSet r)
  rw [twoCNFTree, canonical_eval (normalize F)
    (fun c hc => (normalize_wellFormed F hwidth c hc).2) n r hcard x,
    indicator_eq_sat, indicator_eq_sat]
  have hi : FormulaSat (normalize F) (realize r x) ↔ FormulaSat F (realize r x) :=
    normalize_preserves (realize r x) F
  by_cases hs : FormulaSat F (realize r x)
  · simp only [satValue, if_pos hs, if_pos (hi.mpr hs)]
  · simp only [satValue, if_neg hs, if_neg (fun ht => hs (hi.mp ht))]

theorem twoCNFTree_depth {n : ℕ} (F : Formula n) (r : Partial n)
    (hwidth : ∀ c ∈ F, c.length ≤ 2) : (twoCNFTree F r).depth ≤ n := by
  have hcard : (freeSet r).card ≤ n := by
    simpa using Finset.card_le_univ (freeSet r)
  exact (canonical_depth (normalize F)
    (fun c hc => (normalize_wellFormed F hwidth c hc).2) n r hcard).trans hcard

end CriticalCounting.Fourier.Switch
