import CriticalCounting.HardCore.Walk.G4Lag

/-!
# One-sided domination of the stopped law by a raw prefix event

The raw tape is unpruned, while the stopped walk starts with a possibly
nonempty older taboo history. Hence the two laws are not identified.
Instead, every marked stopped output is paid by a raw prefix. For a loose
root the average over the d+1 incoming ports pays the first step exactly.

Integration notes (review). `runProb_le_witness` is a one-sided domination: (stopped law) ≤ (raw nominal tape). For every predicate A on chronological words and every simple history x::p (loose x included), Geometry.runProb of {A(word)} is at most any bound B that holds, for every initial incoming port i ∈ Fin(d+1), on the slotKernel-mass of length-n tapes having some bareLive prefix whose arrival list satisfies A. It does not identify the two laws. The raw tape ignores the old history p and may continue past a hit of p where the stopped walk stops. The domination uses only that A is tested on the stopped word, which is replayed as a live raw prefix. The hypotheses are maximum degree ≤ d+1 and d ≥ 1. PortInj is not needed. hB is demanded for all d+1 ports even for a non-loose start, where only backPort x u is used. For a loose start, the 'exact' payment refers to the identity `port_sum` (each first child is excluded by exactly one of the d+1 ports); the result is still an inequality. This closes two items listed as not covered in the PreSlot notes: the identification of the slot-word law with runProb (replaced by this domination) and the loose-root kernel. No monotonicity of the lag sum from a prefix to the final word is needed, because A is evaluated on the stopped word itself. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-stopped-raw (sha256 85ae145f...); rechecked here.
-/

noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Walk.Entropy
open CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (d : ℕ)

/-- Remaining mass of a marked stop within h tests, including the
current arrival as the first test. -/
def stopPay (R : List V → Prop) [DecidablePred R] : ℕ → List V → ℝ
  | 0, _ => 0
  | h+1, l =>
      (if R l then 1 - (step G l).card / slots d l else 0) +
      (slots d l)⁻¹ * ∑ r ∈ step G l, stopPay R h r

variable {G d} {q l : List V} {R : List V → Prop} [DecidablePred R]

/-- Unroll the exact stopped-word payment, including the t=0 term. -/
theorem runProb_eq_stopPay (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (q : List V) (R : List V → Prop) [DecidablePred R] :
    runProb G d q R = stopPay G d R (Fintype.card V) q := by
  let n := Fintype.card V
  let F := fun t => ∑ l ∈ ext G t q, runW d q l * stopPay G d R (n-t) l
  have hs : ∀ t ∈ range n, (∑ l ∈ ext G t q, if R l then stopW G d q l else 0)
      = F t - F (t+1) := by
    intro t ht
    have htn := mem_range.1 ht
    dsimp only [F]
    rw [ext_succ, sum_biUnion (step_pairwiseDisjoint _), ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro l hl
    have hc : (∑ r ∈ step G l, runW d q r * stopPay G d R (n-(t+1)) r) =
        (runW d q l * (slots d l)⁻¹) * ∑ r ∈ step G l, stopPay G d R (n-(t+1)) r := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro r hr
      obtain ⟨v, p, w, _, _, _, rfl⟩ := mem_step.1 hr
      rw [runW_cons (length_le_of_mem_ext hl)]
    rw [hc, show n-t = n-(t+1)+1 by omega, stopPay, stopW]
    split_ifs <;> ring
  unfold runProb
  rw [sum_congr rfl hs, sum_range_sub' F]
  simp [F, ext_zero, runW_self, stopPay, n]

private lemma stop_step_mem (hl : l ∈ SP G) {r : List V} (hr : r ∈ step G l) :
    r ∈ SP G := by
  obtain ⟨v, p, w, rfl, hadj, hw, rfl⟩ := mem_step.1 hr
  obtain ⟨_, hnd, hc⟩ := mem_SP.1 hl
  exact mem_SP.2 ⟨by simp, List.nodup_cons.2 ⟨hw, hnd⟩,
    List.isChain_cons_cons.2 ⟨hadj.symm, hc⟩⟩

private lemma slot_capacity (hdeg : ∀ v, G.degree v ≤ d+1) (hl : l ∈ SP G) :
    ((step G l).card : ℝ) ≤ slots d l := by
  rw [slots]
  split_ifs with h
  · cases l with
    | nil => exact (ne_nil_of_mem_SP hl rfl).elim
    | cons v p => exact_mod_cast (card_step_le_degree (G := G) v p).trans (hdeg v)
  · exact_mod_cast card_step_le_of_two_le hdeg (by omega : 2 ≤ l.length) (mem_SP.1 hl).2.2

theorem stopPay_le_one (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1) (h : ℕ)
    (hl : l ∈ SP G) : stopPay G d R h l ≤ 1 := by
  induction h generalizing l with
  | zero => simp [stopPay]
  | succ h ih =>
    have hp := slots_pos hd l
    have hs : 0 ≤ 1 - (step G l).card / slots d l :=
      sub_nonneg.2 ((div_le_one hp).2 (slot_capacity hdeg hl))
    have hu : (∑ r ∈ step G l, stopPay G d R h r) ≤ (step G l).card := by
      calc
        _ ≤ ∑ _r ∈ step G l, (1 : ℝ) :=
          sum_le_sum fun r hr => ih (stop_step_mem hl hr)
        _ = _ := by simp
    rw [stopPay]
    calc
      _ ≤ (1 - (step G l).card / slots d l) + (slots d l)⁻¹ * (step G l).card :=
        add_le_add (by split_ifs; exact le_rfl; exact hs)
          (mul_le_mul_of_nonneg_left hu (inv_nonneg.2 hp.le))
      _ = 1 := by rw [div_eq_mul_inv]; ring

private def fresh (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (p : List V) :=
  (G.neighborFinset v).filter fun w => w ∉ v :: p

private lemma stopPay_unmarked {h : ℕ} {v : V} {p : List V} (hn : ¬R (v :: p)) :
    stopPay G d R (h+1) (v :: p) = (slots d (v :: p))⁻¹ *
      ∑ w ∈ fresh G v p, stopPay G d R h (w :: v :: p) := by
  unfold fresh
  rw [stopPay, if_neg hn, zero_add, step, sum_image (fun _ _ _ _ he => (List.cons.inj he).1)]

variable {A : List V → Prop} {X : List (Fin d) → Option V}
  {s : List (Fin d)} {x₀ : V}

/-- A marked arrival at any live prefix of this tape, not necessarily
the terminal one. -/
def witnessed (X : List (Fin d) → Option V) (x₀ : V) (A : List V → Prop)
    (ω : List (Fin d)) : Prop :=
  ∃ m ≤ ω.length, bareLive X (ω.take m) ∧ A (liveWord (pivots X x₀ ω) m)

def witnessMass (X : List (Fin d) → Option V) (x₀ : V) (A : List V → Prop)
    (ω : List (Fin d)) : ℝ := if witnessed X x₀ A ω then 1 else 0

private lemma witness_nonneg (hd : 1 ≤ d) (h : ℕ) (s : List (Fin d)) :
    0 ≤ ex (slotKernel d) h s (witnessMass X x₀ A) := by
  refine ex_nonneg (slotKernel_valid hd) _ _ ?_
  intro u _
  unfold witnessMass
  split_ifs <;> norm_num

private lemma liveWord_past (X : List (Fin d) → Option V) (x₀ : V)
    (s u : List (Fin d)) :
    liveWord (pivots X x₀ (s ++ u)) s.length = liveWord (pivots X x₀ s) s.length := by
  unfold liveWord
  apply congrArg List.ofFn
  funext i
  simp only [pivots, List.take_append_of_le_length (Nat.le_of_lt_succ i.isLt)]

private lemma witness_now (hd : 1 ≤ d) (h : ℕ) (hl : bareLive X s)
    (hm : A (liveWord (pivots X x₀ s) s.length)) :
    ex (slotKernel d) h s (witnessMass X x₀ A) = 1 := by
  refine (ex_congr (κ := slotKernel d) h s (F := witnessMass X x₀ A)
    (F' := fun _ => 1) ?_).trans (ex_const (slotKernel_valid hd) h s 1)
  intro u _
  apply if_pos
  exact ⟨s.length, by simp, by rw [List.take_left]; exact hl,
    by rw [liveWord_past]; exact hm⟩

private lemma liveWord_append {a : Fin d} {w : V} (hx : X (s ++ [a]) = some w) :
    liveWord (pivots X x₀ (s ++ [a])) (s ++ [a]).length =
      liveWord (pivots X x₀ s) s.length ++ [w] := by
  rw [← liveWord_past X x₀ s [a]]
  have he : pivots X x₀ (s ++ [a]) (s.length+1) = w := by
    rw [pivots, show s.length + 1 = (s ++ [a]).length by simp,
      List.take_length, hx, Option.getD_some]
  rw [show (s ++ [a]).length = s.length + 1 by simp, liveWord, List.ofFn_succ_last]
  change liveWord (pivots X x₀ (s ++ [a])) s.length ++
    [pivots X x₀ (s ++ [a]) (s.length+1)] = _
  rw [he]

private lemma word_append (w : V) (hl : q.length ≤ l.length) :
    word q (w :: l) = word q l ++ [w] := by
  rw [word, word, List.length_cons, show l.length+1-q.length=l.length-q.length+1 by omega]
  rw [List.take_succ_cons, List.reverse_cons]

/-- The replay invariant keeps the entire old path for the stopping
test, but records only new arrivals, including the initial head. -/
private structure Replay (P : PortNumbering G d) (q : List V) (x₀ : V) (i₀ : Fin (d+1))
    (s : List (Fin d)) (v : V) (p : List V) (inc : Fin (d+1)) : Prop where
  simple : v :: p ∈ SP G
  size : q.length ≤ (v :: p).length
  dart : s.foldl P.nomMove (some (x₀, i₀)) = some (v, inc)
  live : bareLive (nominalX G P (some (x₀, i₀))) s
  seen : ∀ t ≤ s.length, ∃ y ∈ v :: p, nominalX G P (some (x₀, i₀)) (s.take t) = some y
  word_eq : word q (v :: p) = liveWord (pivots (nominalX G P (some (x₀, i₀))) x₀ s) s.length

private lemma replay_start (P : PortNumbering G d) (i₀ : Fin (d+1)) {q : List V}
    (hq : x₀ :: q ∈ SP G) :
    Replay P (x₀ :: q) x₀ i₀ [] x₀ q i₀ := by
  refine ⟨hq, le_rfl, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t _
    simp [nominalX]
  · intro i j hij hj
    simp at hj
    omega
  · intro t _
    exact ⟨x₀, by simp, by simp [nominalX]⟩
  · simp [word, liveWord, pivots, nominalX]

variable {P : PortNumbering G d} {i₀ inc : Fin (d+1)} {v w : V} {p : List V}

private lemma replay_step (hr : Replay P q x₀ i₀ s v p inc)
    (hw : w ∈ fresh G v p) {a : Fin d} (ha : P.nbr v (inc.succAbove a) = some w) :
    Replay P q x₀ i₀ (s ++ [a]) w (v :: p) (P.backPort w v) := by
  let X := nominalX G P (some (x₀, i₀))
  have hs : (s ++ [a]).foldl P.nomMove (some (x₀, i₀)) = some (w,P.backPort w v) := by
    simp [hr.dart, PortNumbering.nomMove, ha]
  have hx : X (s ++ [a]) = some w := by
    simp only [X, nominalX, hs, Option.map_some]
  have ht : ∀ t ≤ (s ++ [a]).length,
      X ((s ++ [a]).take t) = some w ∧ t = (s ++ [a]).length ∨
      (∃ y ∈ v :: p, X ((s ++ [a]).take t) = some y) ∧ t ≤ s.length := by
    intro t h
    by_cases he : t = (s ++ [a]).length
    · exact Or.inl ⟨by rw [he, List.take_length, hx], he⟩
    · have hle : t ≤ s.length := by simp only [List.length_append, List.length_singleton] at h he; omega
      exact Or.inr ⟨by rw [List.take_append_of_le_length hle]; exact hr.seen t hle, hle⟩
  obtain ⟨hn, hnew⟩ := mem_filter.1 hw
  have he : w :: v :: p ∈ step G (v :: p) :=
    mem_step.2 ⟨v, p, w, rfl, (G.mem_neighborFinset v w).1 hn, hnew, rfl⟩
  refine ⟨stop_step_mem hr.simple he, ?_, hs, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hr.size.trans (Nat.le_succ _)
  · intro t h
    change X ((s ++ [a]).take t) ≠ none
    rcases ht t h with ⟨hh, _⟩ | ⟨⟨y, _, hh⟩, _⟩ <;> rw [hh] <;> simp
  · intro i j hij hj
    change X ((s ++ [a]).take i) ≠ X ((s ++ [a]).take j)
    have hi : i ≤ s.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    rcases ht j hj with ⟨hjx, _⟩ | ⟨_, hjl⟩
    · obtain ⟨y, hy, hiy⟩ := hr.seen i hi
      rw [List.take_append_of_le_length hi, hjx]
      intro heq
      have hey : y = w := Option.some.inj (hiy.symm.trans heq)
      exact hnew (hey ▸ hy)
    · rw [List.take_append_of_le_length hi, List.take_append_of_le_length hjl]
      exact hr.live.2 i j hij hjl
  · intro t ht'
    rcases ht t ht' with ⟨heq, _⟩ | ⟨⟨y, hy, heq⟩, _⟩
    · exact ⟨w, List.mem_cons_self, heq⟩
    · exact ⟨y, List.mem_cons_of_mem _ hy, heq⟩
  · rw [word_append w hr.size, hr.word_eq, liveWord_append hx]

private lemma children_dominate (hd : 1 ≤ d) (P : PortNumbering G d)
    {F : List V → ℝ} {B : List (Fin d) → ℝ} (hB : ∀ u, 0 ≤ B u)
    (S : Finset V) (hs : S ⊆ fresh G v p)
    (hports : ∀ w ∈ S, P.backPort v w ≠ inc)
    (h : ℕ) (s : List (Fin d))
    (ih : ∀ w ∈ fresh G v p, ∀ a : Fin d, P.nbr v (inc.succAbove a) = some w →
      F (w :: v :: p) ≤ ex (slotKernel d) h (s ++ [a]) B) :
    (d : ℝ)⁻¹ * ∑ w ∈ S, F (w :: v :: p) ≤ ex (slotKernel d) (h+1) s B := by
  have he : ∀ w ∈ S, ∃ a : Fin d, P.nbr v (inc.succAbove a) = some w := by
    intro w hw
    have hadj := (G.mem_neighborFinset v w).1 (mem_filter.1 (hs hw)).1
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (hports w hw)
    exact ⟨a, by rw [ha]; exact P.nbr_backPort ((P.adj_iff v w).1 hadj)⟩
  let k : V → Fin d := fun w => if hw : w ∈ S then Classical.choose (he w hw) else ⟨0,hd⟩
  have hk (w : V) (hw : w ∈ S) : P.nbr v (inc.succAbove (k w)) = some w := by
    simp only [k, dif_pos hw]
    exact Classical.choose_spec (he w hw)
  rw [ex, mul_sum]
  refine Geometry.sum_le_sum_of_injOn' k ?_ (fun _ _ => mem_univ _) ?_ ?_
  · intro x hx y hy hxy
    have hh := hk x hx
    rw [hxy, hk y hy] at hh
    exact Option.some.inj hh.symm
  · intro w hw
    exact mul_le_mul_of_nonneg_left (ih w (hs hw) _ (hk w hw))
      (by positivity : 0 ≤ (d : ℝ)⁻¹)
  · intro a _
    exact mul_nonneg ((slotKernel_valid hd).nonneg _ _)
      (ex_nonneg (slotKernel_valid hd) _ _ fun _ _ => hB _)

private lemma occupied_next {w : V} (hw : w ∈ fresh G v p) :
    ∀ y, P.nbr w (P.backPort w v) = some y → y ∈ w :: v :: p := by
  have hadj := (G.mem_neighborFinset v w).1 (mem_filter.1 hw).1
  intro y hy
  rw [P.nbr_backPort ((P.adj_iff w v).1 hadj.symm)] at hy
  have he := Option.some.inj hy
  rw [← he]
  simp

variable [DecidablePred A]

private lemma marked_le_raw (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (hr : Replay P q x₀ i₀ s v p inc) (h : ℕ) (ha : A (word q (v :: p))) :
    stopPay G d (fun l => A (word q l)) h (v :: p) ≤
      ex (slotKernel d) h s (witnessMass (nominalX G P (some (x₀,i₀))) x₀ A) := by
  rw [hr.word_eq] at ha
  rw [witness_now hd h hr.live ha]
  exact stopPay_le_one hd hdeg h hr.simple

private lemma descendant_le_raw (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (A : List V → Prop) [DecidablePred A] (h : ℕ)
    (s : List (Fin d)) (v : V) (p : List V) (inc : Fin (d+1))
    (hr : Replay P q x₀ i₀ s v p inc)
    (hsize : 2 ≤ (v :: p).length)
    (hocc : ∀ y, P.nbr v inc = some y → y ∈ v :: p) :
    stopPay G d (fun l => A (word q l)) h (v :: p) ≤
      ex (slotKernel d) h s (witnessMass (nominalX G P (some (x₀,i₀))) x₀ A) := by
  induction h generalizing s v p inc with
  | zero =>
    rw [stopPay]
    exact witness_nonneg hd _ _
  | succ h ih =>
    by_cases ha : A (word q (v :: p))
    · exact marked_le_raw hd hdeg hr _ ha
    rw [stopPay_unmarked (R := fun l => A (word q l)) ha, slots, if_neg (by omega)]
    refine children_dominate hd P (F := stopPay G d (fun l => A (word q l)) h)
      (B := witnessMass (nominalX G P (some (x₀,i₀))) x₀ A) (v := v) (p := p)
      (fun _ => by unfold witnessMass; split_ifs <;> norm_num)
      (fresh G v p) (Subset.refl _) (inc := inc) ?_ h s ?_
    · intro w hw he
      obtain ⟨hn, hnew⟩ := mem_filter.1 hw
      have hadj := (G.mem_neighborFinset v w).1 hn
      exact hnew (hocc w (by rw [← he]; exact P.nbr_backPort ((P.adj_iff v w).1 hadj)))
    · intro w hw a ha'
      exact ih (s ++ [a]) w (v :: p) (P.backPort w v) (replay_step hr hw ha')
        (by simp) (occupied_next hw)

/-- Every first child is charged once, by averaging the d choices of
an incoming port other than that child's canonical port. -/
private lemma port_sum (hd : 1 ≤ d) (S : Finset V) (c : V → Fin (d+1)) (f : V → ℝ) :
    (∑ i : Fin (d+1), (d : ℝ)⁻¹ * ∑ w ∈ S.filter (fun w => c w ≠ i), f w)
      = ∑ w ∈ S, f w := by
  have hdp : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  rw [← mul_sum, ← sum_filter]
  have he : univ.filter (fun i => c w ≠ i) = univ.erase (c w) := by
    ext i
    simp [ne_comm]
  rw [he, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hdp, one_mul]

/-- Any uniform incoming-port bound on the event of a witnessed prefix
dominates the marked-stop mass from an arbitrary earlier simple history.
This includes a loose start (p=[]), without a factor of d+1 or n. -/
theorem runProb_le_witness (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d+1)
    (P : PortNumbering G d) (A : List V → Prop) [DecidablePred A]
    (x : V) (p : List V) (hq : x :: p ∈ SP G) {B : ℝ}
    (hB : ∀ i : Fin (d+1), ex (slotKernel d) (Fintype.card V) []
      (witnessMass (nominalX G P (some (x,i))) x A) ≤ B) :
    runProb G d (x :: p) (fun l => A (word (x :: p) l)) ≤ B := by
  rw [runProb_eq_stopPay]
  cases p with
  | cons u p =>
    have hxu := (List.isChain_cons_cons.1 (mem_SP.1 hq).2.2).1
    let i := P.backPort x u
    have hinc : ∀ y, P.nbr x i = some y → y ∈ x :: u :: p := by
      intro y hy
      have hu : P.nbr x i = some u := P.nbr_backPort ((P.adj_iff x u).1 hxu)
      rw [← Option.some.inj (hu.symm.trans hy)]
      simp
    exact (descendant_le_raw hd hdeg A _ [] x (u :: p) i
      (replay_start P i hq) (by simp) hinc).trans (hB i)
  | nil =>
    generalize Fintype.card V = n at hB ⊢
    cases n with
    | zero =>
      rw [stopPay]
      exact le_trans (witness_nonneg hd _ _) (hB 0)
    | succ h =>
      by_cases ha : A (word [x] [x])
      · exact (marked_le_raw hd hdeg (replay_start P 0 hq) _ ha).trans (hB 0)
      let f := fun w => stopPay G d (fun l => A (word [x] l)) h (w :: [x])
      let S := fresh G x []
      let c := P.backPort x
      have hrow : ∀ i : Fin (d+1), (d : ℝ)⁻¹ *
          ∑ w ∈ S.filter (fun w => c w ≠ i), f w ≤ B := by
        intro i
        refine le_trans ?_ (hB i)
        refine children_dominate hd P (F := stopPay G d (fun l => A (word [x] l)) h)
          (B := witnessMass (nominalX G P (some (x,i))) x A) (v := x) (p := [])
          (fun _ => by unfold witnessMass; split_ifs <;> norm_num)
          (S.filter (fun w => c w ≠ i)) (filter_subset _ _) (inc := i)
          (fun _ hw => (mem_filter.1 hw).2) h [] ?_
        intro w hw a ha'
        exact descendant_le_raw hd hdeg A h [a] w [x] (P.backPort w x)
          (replay_step (replay_start P i hq) hw ha') (by simp) (occupied_next hw)
      have hsum : (∑ w ∈ S, f w) ≤ ((d : ℝ)+1) * B := by
        rw [← port_sum hd S c f]
        refine le_trans (sum_le_sum (fun i _ => hrow i)) ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [stopPay_unmarked (R := fun l => A (word [x] l)) ha]
      have hp : 0 < (d : ℝ)+1 := by positivity
      rw [slots, if_pos (by simp)]
      exact (inv_mul_le_iff₀ hp).2 hsum

end CriticalCounting.HardCore.Walk.PreSlot
