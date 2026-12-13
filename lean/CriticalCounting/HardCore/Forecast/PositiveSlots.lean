import CriticalCounting.HardCore.Forecast.RawWordTilt
import CriticalCounting.HardCore.Forecast.PulseColumns

/-!
# The actual ordered log-vacancy cost on the tilted raw word

The tested coordinate retains the whole independent product law. Only the
outer, fresh traversal is moved to a tilted slot word. Its trace is in the
same port order as the original, without removing repeated sites. Neither
the anchor prior nor an activation mask changes the raw slot transition.

Integration notes (review). Status: sound; exact bookkeeping on nominal words, no estimate, no cost model. Fix a level r, a coarse tag c, a screen E and an outer slot b. (i) observed_list/raw_list: cell j's segment of `ordered` (PulseColumns) is a function of cell j's window only (readList), including the truncated last cell and empty cells (live = min(W, t-a)). (ii) logCost_words: if 1 <= d and, for one xi > 0 and every cell j, xi <= cellKernel(rep c) j (hK) and xi <= screenMass(passTest E c) j (hpass), then the hlog integrand logCost P H (wordsAt c) (ordered c) (passing E c) beta q b equals sum_j E_{v ~ tilted_j} scoreList(wordList_j(anchor_j, v)). Only the fresh coordinate is tilted, and the latent coordinates inside cost keep the passing product law, so there is no product of inverse screen masses. This is RawWordTilt.transport with F = scoreList o readList, and it makes formal that note's informal remark about the ordered log-pulse cost. At positive tags of DensityGuard.enforceDensity E xi, hK and hpass are supplied by density_factors (strongKernel, ample); that one-line glue is not written. (iii) tilted_live/wordList_depart (PortInj, positive screen mass of cell j, positive tilt): the raw nominal word has a next state at every live step, and its emitted list equals departWord, the pivot followed by the earlier populated port slots in port order without deduplication. These slots are NOMINAL: P.slots does not depend on S, and no erasure, chronology or later validity is used. The section heading 'Physical slots' should read 'Nominal slot tapes on the positive-tilt support'. Here 'outer' means the fresh coordinate j of columnCost, not the outer raw slot tree of hlog. Not closed: hlog (W = L^{O(1)}, the D.3 transport (U16)-(U23)); the corollary E_tilted F <= xi^{-2} E_raw F; the identification of departWord with histStep/childSet erasure sets, SlotPath step P, Walk runProb/stopW or PhysicalCrossing's E, so the D.2/D.3 bare-to-erasure transfer is open on the identification side; joint multi-cell density. Because scan telescopes (scan_eq), the order kept by departWord has no consumer yet. flatMap_eq duplicates Mathlib's List.flatMap_congr, and wordList is definitionally the right side of raw_list.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-positive-slots (sha256 5fd97ee1...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.RawWord

section Transfer

open Finset Seeds Chronology ForecastSwap ForecastSwap.LiftedPulse ForecastSwap.RawSpike
  Branch Branch.Physical.Scored Branch.Physical.Scored.AllStart

theorem wordAt_iff (t : ℕ) (r : Fin (PortNumbering.padExp t))
    (j : Fin (cells r)) (i : Fin t) :
    wordAt t r i = j ↔ origin r j ≤ i.val ∧ i.val < origin r j + 2^(r.val+1) := by
  have h := wordAt_spec t r i
  have hsep (k l : Fin (cells r)) (he : k < l) :
      origin r k + 2^(r.val+1) ≤ origin r l := by
    unfold origin
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (show k.val+1 ≤ l.val from he)
  constructor
  · rintro rfl
    exact h
  intro hi
  rcases lt_trichotomy (wordAt t r i) j with hlt|he|hgt
  · exact False.elim ((not_lt_of_ge hi.1) (Nat.lt_of_lt_of_le h.2 (hsep _ _ hlt)))
  · exact he
  · exact False.elim ((not_lt_of_ge h.1) (Nat.lt_of_lt_of_le hi.2 (hsep _ _ hgt)))

theorem segment {X : Type*} (a w : ℕ) (f : ℕ → List X) (n : ℕ) :
    ((List.finRange n).flatMap fun i =>
      if a ≤ i.val ∧ i.val < a+w then f i.val else []) =
      (List.range (live n a w)).flatMap (fun i => f (a+i)) := by
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [Fin.val_castSucc, Fin.val_last, List.flatMap_singleton]
    rw [ih]
    by_cases h : a ≤ n ∧ n < a+w
    · rw [if_pos h, show live (n+1) a w = live n a w + 1 by unfold live; omega,
        List.range_succ, List.flatMap_append, List.flatMap_singleton,
        show a + live n a w = n by unfold live; omega]
    rw [if_neg h, List.append_nil, show live (n+1) a w = live n a w by unfold live; omega]

theorem flatMap_eq {X : Type*} {f g : ℕ → List X} (l : List ℕ)
    (he : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.flatMap_cons, he i (by simp)]
    exact congrArg (g i ++ ·) (ih fun x hx => he x (List.mem_cons_of_mem _ hx))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t)) (c : Coarse P s t r)
  (j : Fin (cells r))

def readList (p : Window V d r) : List V :=
  (List.range (live t (origin r j) (2^(r.val+1)))).flatMap fun i =>
    emitList P (unfoldAt r j p (origin r j+i)) (unfoldAt r j p (origin r j+(i+1)))

omit [DecidableRel G.Adj] in
theorem observed_list (z : NomBlocks P s t r j) :
    readList P t r j (observed P s t r (rep P s t r c) j z) = ordered P s t r c j z := by
  let q := P.Xs s t (replaceBlock (positions r) (rep P s t r c) j z)
  let f := fun i => emitList P (q i) (q (i+1))
  have he :
      (fun i : Fin t => if wordAt t r i = j then f i.val else []) =
      (fun i : Fin t => if origin r j ≤ i.val ∧ i.val < origin r j + 2^(r.val+1)
        then f i.val else []) := by
    funext i
    exact if_congr (wordAt_iff t r j i) rfl rfl
  change _ = (List.finRange t).flatMap (fun i => if wordAt t r i = j then f i.val else [])
  rw [he, segment]
  refine flatMap_eq _ fun i hi => ?_
  have hw : i < 2^(r.val+1) := (List.mem_range.mp hi).trans_le (min_le_left _ _)
  rw [unfoldAt_eq _ _ _ i hw.le, unfoldAt_eq _ _ _ (i+1) hw]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem raw_list (u : NState V d) (v : Draw d t r j) :
    readList P t r j (rawView P t r j u v) =
      (List.range (live t (origin r j) (2^(r.val+1)))).flatMap fun i =>
        emitList P (P.nomPathRec u v i) (P.nomPathRec u v (i+1)) := by
  refine flatMap_eq _ fun i hi => ?_
  have h := List.mem_range.mp hi
  have hw : i < 2^(r.val+1) := h.trans_le (min_le_left _ _)
  rw [unfoldAt_eq _ _ _ i hw.le, unfoldAt_eq _ _ _ (i+1) hw]
  change emitList P (P.nomPathRec u v (min i _)) (P.nomPathRec u v (min (i+1) _)) = _
  rw [min_eq_left h.le, min_eq_left h]

variable (E : Extra P s t r) (H : Finset V) (β : ℝ) (q : ℕ)

def scoreList (b : Slot P) (l : List V) : ℝ :=
  cost (passing P s t r E c) β q
    (unionField (wordsAt P s t r c) (fun U => scan G (lamC d) b.val (H ∪ U) l))

def wordList (u : NState V d) (v : Draw d t r j) : List V :=
  (List.range (live t (origin r j) (2^(r.val+1)))).flatMap fun i =>
    emitList P (P.nomPathRec u v i) (P.nomPathRec u v (i+1))

open scoped Classical in
theorem at_type (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hK : ξ ≤ cellKernel P s t r (rep P s t r c) j)
    (hpass : ξ ≤ screenMass (rawBlocks P s t r) (passTest P s t r E c) j) (b : Slot P) :
    (∑ z, passing P s t r E c j z *
      scoreList P s t r c E H β q b (ordered P s t r c j z)) =
      ∑ v, tilted P s t r (rep P s t r c) j (passTest P s t r E c) v *
        scoreList P s t r c E H β q b
          (wordList P t r j (anchor P s t r (rep P s t r c) j) v) := by
  have h := (transport P s t r (rep P s t r c) j (passTest P s t r E c)
    hd hξ hK hpass).2.1 (fun p => scoreList P s t r c E H β q b (readList P t r j p))
  simp only [observed_list, raw_list] at h
  exact h

open scoped Classical in
/-- This is an identity of the original hlog integrand, not an upper
bound on its raw accumulation. Its only tilt factor concerns one fresh
word at a time. There is no product of inverse screen masses. -/
theorem logCost_words (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    (hK : ∀ j, ξ ≤ cellKernel P s t r (rep P s t r c) j)
    (hpass : ∀ j, ξ ≤ screenMass (rawBlocks P s t r) (passTest P s t r E c) j) (b : Slot P) :
    logCost P H (wordsAt P s t r c) (ordered P s t r c) (passing P s t r E c) β q b =
      ∑ j, ∑ v, tilted P s t r (rep P s t r c) j (passTest P s t r E c) v *
        scoreList P s t r c E H β q b
          (wordList P t r j (anchor P s t r (rep P s t r c) j) v) := by
  unfold logCost columnCost
  exact sum_congr rfl fun i _ =>
    at_type P s t r c i E H β q hd hξ (hK i) (hpass i) b

end Transfer

/-!
# Physical slots under the selected tilt

Missing moves still belong to the raw average. A positive tilted word
necessarily has an arrival at every live step, so *on that support* the
nominal ordered log-pulse is exactly a concatenation of pivot plus earlier
siblings. No assertion is made about later validity or chronology against
a different word, and no survival normalization is introduced.
-/

open Finset Seeds Chronology ForecastSwap ForecastSwap.LiftedPulse
  Branch Branch.Physical.Scored Branch.Physical.Scored.AllStart

theorem tilt_witness {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq C]
    {μ : A → ℝ} {f : A → C} {ρ : B → ℝ} {g : B → C} {b : B}
    (h : 0 < tilt μ f ρ g b) : ∃ z, μ z ≠ 0 ∧ f z = g b := by
  have hx : imageMass μ f (g b) ≠ 0 := by
    intro hz
    rw [tilt, hz, zero_div, mul_zero] at h
    exact (lt_irrefl _ h)
  unfold imageMass at hx
  obtain ⟨z,hz,hn⟩ := exists_ne_zero_of_sum_ne_zero hx
  exact ⟨z,hn,(mem_filter.mp hz).2⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d)
  (t : ℕ) (r : Fin (PortNumbering.padExp t)) (c : Coarse P s t r)
  (j : Fin (cells r)) (E : Extra P s t r)

open scoped Classical in
omit [DecidableRel G.Adj] in
theorem tilted_live
    (hpass : 0 < screenMass (rawBlocks P s t r) (passTest P s t r E c) j)
    {v : Draw d t r j} (hv : 0 < tilted P s t r (rep P s t r c) j (passTest P s t r E c) v)
    {i : ℕ} (hi : i < live t (origin r j) (2^(r.val+1))) :
    P.nomPathRec (anchor P s t r (rep P s t r c) j) v (i+1) ≠ none := by
  unfold tilted at hv
  obtain ⟨z,hz,he⟩ := tilt_witness hv
  have hp : passTest P s t r E c j z := by
    by_contra hn
    rw [screenLaw, if_neg hpass.ne', if_neg hn, zero_div] at hz
    exact hz rfl
  have h0 := hi.trans_le (min_le_right _ _)
  have h1 := hi.trans_le (min_le_left _ _)
  let k : Fin t := ⟨origin r j + i, by omega⟩
  have hj : wordAt t r k = j := (wordAt_iff t r j k).mpr (by dsimp [k]; omega)
  obtain ⟨u,hu,_⟩ := hp.2 k hj
  have he' := congrFun he (⟨i+1, Nat.lt_succ_of_le h1⟩ : Fin (2^(r.val+1)+1))
  let q := P.Xs s t (replaceBlock (positions r) (rep P s t r c) j z)
  change q (origin r j + (i+1)) = P.nomPathRec _ v (min (i+1) _) at he'
  change (q (origin r j + i + 1)).map Prod.fst = some u at hu
  rw [min_eq_left hi, ← Nat.add_assoc] at he'
  rw [he'] at hu
  intro he0
  rw [he0] at hu
  cases hu

def departure : NState V d → Fin d → List V
  | none, _ => []
  | some (x,b), k =>
    x :: ((P.slots ⟨∅,x,b⟩).take k.val).filterMap id

theorem emit_of_live (hinj : P.PortInj) (q : NState V d) (k : Fin d)
    (h : P.nomMove q k ≠ none) :
    emitList P q (P.nomMove q k) = departure P q k := by
  rcases q with _|⟨x,b⟩
  · exact False.elim (h rfl)
  cases hu : P.nbr x (b.succAbove k) with
  | none => simp [PortNumbering.nomMove,hu] at h
  | some y =>
    have he : P.slotOf ⟨∅,x,b⟩ y = some k := P.slotOf_eq hinj (st := ⟨∅,x,b⟩) (k := k) (u := y) hu
    simp [PortNumbering.nomMove,hu,emitList,he,departure]

def departWord (u : NState V d) (v : Draw d t r j) : List V :=
  (List.range (live t (origin r j) (2^(r.val+1)))).flatMap fun i =>
    if hi : i < live t (origin r j) (2^(r.val+1)) then
      departure P (P.nomPathRec u v i) (v ⟨i,hi⟩)
    else []

open scoped Classical in
theorem wordList_depart (hinj : P.PortInj)
    (hpass : 0 < screenMass (rawBlocks P s t r) (passTest P s t r E c) j)
    {v : Draw d t r j} (hv : 0 < tilted P s t r (rep P s t r c) j (passTest P s t r E c) v) :
    wordList P t r j (anchor P s t r (rep P s t r c) j) v =
      departWord P t r j (anchor P s t r (rep P s t r c) j) v := by
  refine flatMap_eq _ fun i hi => ?_
  have h := List.mem_range.mp hi
  have hx := tilted_live P s t r c j E hpass hv h
  rw [P.nomPathRec_succ _ v h] at hx
  rw [dif_pos h, P.nomPathRec_succ _ v h]
  exact emit_of_live P hinj _ _ hx

end CriticalCounting.ForecastLayers.Dyadic.RawWord
