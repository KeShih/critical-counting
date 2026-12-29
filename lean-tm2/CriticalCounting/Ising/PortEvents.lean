import CriticalCounting.Ising.Stability.Orient
import CriticalCounting.Integration.Tapes.Binary
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Local checks for the fixed-length Ising proposal (§1.4)

A state can carry counters or other local information: only its decoded dart matters.
For length N > 0 exactly N² binary factors test the rooted residual cycle, its orientation,
and optional blocked vertices/edges. A killed position is rejected even on the diagonal.
The rank compares two *outgoing darts at the root*, not vertex labels. It therefore
distinguishes the two orientations without excluding multigraph cycles.

This module concerns a single component at fixed length; it neither constructs a
cycle-to-polymer bijection nor implements the child-batch proposal or ancestor masks.

Integration notes (review). Scope and status. All results are pointwise in the tape configuration: for an arbitrary local decoder `read`, the N² pair factors multiply to the indicator that the decoded word is an `IsOCyc` word through `x` in `U` that also satisfies `Forward rank` and the static `Clear` tests. This is the fixed-length, all-positions-decode variant of §1.4. The spine route's stopped path (first return to `x`, reject before step 3, deterministic padding) would need a padded variant of `Test`. Lengths 1 and 2 (loop darts, parallel edges of the expansion) are admitted by `IsOCyc`. They are excluded only by graph hypotheses (simple graph, injective `endPort`), not by a test here. `blockV` could be absorbed into the residual `U`, and `blockE` is an optional extra test with no counterpart in the paper; neither is an ancestor mask (see `AncestorMask`). `orientOK_forward` gives a computable rule (compare the first dart with the reverse of the last, both leaving the root) that satisfies `Stability.OrientOK` at every root and residual with one κ. It can replace the noncomputable `canon`. `endpoint_restore` and `signed_endpoint_restore` are algebraic consequences of `rootWordProb_eq`. They restore the dart-wise product of `t`; identifying this with the polymer weight `∏_{e∈C} t_e` needs the word-to-polymer bridge, which is not proved. Also not proved: a tape law whose decoded words have probability `rootWordProb`, decoder injectivity or multiplicity, the length mixture and its normalization, child batches and counters, the expectation identity for one component, Tape 2, and any precision or cost bound.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-port-events (sha256 26c72a94...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.PortEvents

open CriticalCounting.Ising.Proposal WeightedMultigraph WalkNorm Stability

section Decoding

variable {σ D : Type*} {N : ℕ}
variable (read : Fin N → σ → Option D)
variable (test : Fin N → Fin N → D → D → Prop)

/-- One binary query, rejecting a kill in either position. -/
def Seen (i j : Fin N) (a b : σ) : Prop :=
  ∃ f g, read i a = some f ∧ read j b = some g ∧ test i j f g

/-- Every position decodes, and every pair (including the diagonal) passes. -/
def Decodes (z : Fin N → σ) : Prop :=
  ∃ y : Fin N → D, (∀ i, read i (z i) = some (y i)) ∧ ∀ i j, test i j (y i) (y j)

theorem decodes_iff (z : Fin N → σ) :
    Decodes read test z ↔ ∀ i j, Seen read test i j (z i) (z j) := by
  constructor
  · rintro ⟨y, hy, ht⟩ i j
    exact ⟨y i, y j, hy i, hy j, ht i j⟩
  · intro h
    have hx : ∀ i, ∃ f, read i (z i) = some f := by
      intro i
      obtain ⟨f, _, hf, _⟩ := h i i
      exact ⟨f, hf⟩
    choose y hy using hx
    refine ⟨y, hy, fun i j => ?_⟩
    obtain ⟨f, g, hf, hg, ht⟩ := h i j
    have hi := Option.some.inj ((hy i).symm.trans hf)
    have hj := Option.some.inj ((hy j).symm.trans hg)
    rw [hi, hj]
    exact ht

open Classical in
def pairAt (i j : Fin N) : PairFactor N σ where
  a := i
  b := j
  φ a b := if Seen read test i j a b then 1 else 0
  abs_le := by intro a b; split_ifs <;> simp

def queries (ij : Fin (N * N)) : PairFactor N σ :=
  let p := (finProdFinEquiv.symm ij : Fin N × Fin N)
  pairAt read test p.1 p.2

theorem queries_nonneg (ij : Fin (N * N)) (z : Fin N → σ) :
    0 ≤ (queries read test ij).toFactor.φ z := by
  simp only [queries, pairAt, PairFactor.toFactor]
  split_ifs <;> simp

theorem queries_exact (z : Fin N → σ) [Decidable (Decodes read test z)] :
    prodFactors (fun ij => (queries read test ij).toFactor) z =
      if Decodes read test z then 1 else 0 := by
  split_ifs with h
  · refine prod_eq_one fun ij _ => ?_
    let p := (finProdFinEquiv.symm ij : Fin N × Fin N)
    simp only [queries, pairAt, PairFactor.toFactor]
    exact if_pos ((decodes_iff read test z).mp h p.1 p.2)
  · rw [decodes_iff] at h
    push Not at h
    obtain ⟨i,j,hij⟩ := h
    refine prod_eq_zero (mem_univ (finProdFinEquiv (i, j))) ?_
    simp [queries, pairAt, PairFactor.toFactor, hij]

end Decoding

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {Δ n : ℕ}

abbrev XEdge (V E : Type*) (Δ : ℕ) := (V × Fin (Δ - 1)) ⊕ E

theorem alphabet_size :
    Fintype.card (Option (XDart V E Δ)) =
      (Fintype.card V * (Δ - 1) + Fintype.card E) * 2 + 1 := by
  simp [XDart, Fintype.card_option, Fintype.card_prod, Fintype.card_sum]

variable (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
local notation "X" => H.expand Δ pf ps

/-- A local orientation rule on rooted words: order the two outgoing darts at the root. -/
def Forward (rank : XDart V E Δ → ℕ) (c : List (XDart V E Δ)) : Prop :=
  match c.head?, c.getLast? with
  | some f, some l => rank f < rank (rev l)
  | _, _ => False

variable (rank : XDart V E Δ → ℕ)

theorem forward_reverse (hr : Function.Injective rank)
    {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    Forward rank (revW c) ↔ ¬ Forward rank c := by
  have hne : rank (c.head hc.ne_nil) ≠ rank (rev (c.getLast hc.ne_nil)) :=
    fun h => hc.link_last_first.2 (hr h)
  simp only [Forward, revW, List.head?_reverse, List.getLast?_map,
    List.getLast?_reverse, List.head?_map, List.head?_eq_some_head hc.ne_nil,
    List.getLast?_eq_some_getLast hc.ne_nil, Option.map_some, rev_rev]
  omega

theorem orientOK_forward (hr : Function.Injective rank) :
    OrientOK H pf ps U (canOr (Forward rank)) x :=
  orientOK_can H pf ps U (Forward rank) x fun _ hc =>
    forward_reverse H pf ps U x rank hr ((mem_OCyc H pf ps).mp hc)

theorem forward_ofFn (y : Fin (n + 1) → XDart V E Δ) :
    Forward rank (List.ofFn y) ↔ rank (y 0) < rank (rev (y (Fin.last n))) := by
  have hn : List.ofFn y ≠ [] := by simp
  unfold Forward
  rw [List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn, List.head_ofFn,
    List.getLast_ofFn_succ]
  rfl

/-- At positions i,j, test presence, return to the prescribed port, adjacent links,
no repeated heads, the closing link, and the local direction. -/
structure CyclePair (i j : Fin (n + 1)) (f g : XDart V E Δ) : Prop where
  present : Present H pf ps U f
  returns : i = Fin.last n → dartHead X f = x
  next : i.val + 1 = j.val → Link H pf ps f g
  simple : dartHead X f = dartHead X g → i = j
  closes : i = 0 → j = Fin.last n → Link H pf ps g f
  forward : i = 0 → j = Fin.last n → rank f < rank (rev g)

theorem cyclePair_iff (y : Fin (n + 1) → XDart V E Δ) :
    (∀ i j, CyclePair H pf ps U x rank i j (y i) (y j)) ↔
      IsOCyc H pf ps U x (List.ofFn y) ∧ Forward rank (List.ofFn y) := by
  have hn : List.ofFn y ≠ [] := by simp
  rw [forward_ofFn]
  constructor
  · intro t
    have he := t 0 (Fin.last n)
    refine ⟨⟨hn, ?_, ?_, ?_, ?_⟩, he.forward rfl rfl⟩
    · intro f hf
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      exact (t i i).present
    · apply (Cycle.chain_ne_nil _ hn).mpr
      rw [List.isChain_cons, List.getLast_ofFn_succ]
      constructor
      · intro f hf
        rw [List.head?_eq_some_head hn, List.head_ofFn] at hf
        have h0 : y 0 = f := Option.some.inj hf
        rw [← h0]
        exact he.closes rfl rfl
      · refine List.isChain_ofFn.mpr (fun i hi => ?_)
        exact (t ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩).next rfl
    · intro f hf
      rw [List.getLast?_eq_some_getLast hn, List.getLast_ofFn_succ] at hf
      have hl : y (Fin.last n) = f := Option.some.inj hf
      rw [← hl]
      exact (t (Fin.last n) (Fin.last n)).returns rfl
    · rw [List.map_ofFn, List.nodup_ofFn]
      exact fun i j hij => (t i j).simple hij
  · rintro ⟨hc,hd⟩ i j
    refine ⟨hc.present _ (List.mem_ofFn.mpr ⟨i,rfl⟩), ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have e := hc.head_getLast
      rw [List.getLast_ofFn_succ] at e
      exact e
    · intro h
      have hlen : i.val + 1 < n + 1 := h.trans_lt j.isLt
      have hstep := List.isChain_ofFn.mp hc.chain' i.val hlen
      have hj : (⟨i.val + 1, hlen⟩ : Fin (n + 1)) = j := Fin.ext h
      rw [hj] at hstep
      exact hstep
    · have nd := hc.nodup
      rw [List.map_ofFn, List.nodup_ofFn] at nd
      exact fun hs => nd hs
    · rintro rfl rfl
      have e := hc.link_last_first
      rw [List.getLast_ofFn_succ, List.head_ofFn] at e
      exact e
    · rintro rfl rfl
      exact hd

/- Vertices and edges forbidden independently of the other tapes. Dynamic
ancestor exclusions remain binary cross-tape checks. -/
variable (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ))

def Clear (f : XDart V E Δ) : Prop :=
  dartHead X f ∉ blockV ∧ dartTail X f ∉ blockV ∧ f.1 ∉ blockE

def Test (i j : Fin (n + 1)) (f g : XDart V E Δ) : Prop :=
  CyclePair H pf ps U x rank i j f g ∧ Clear H pf ps blockV blockE f

def Accepted (c : List (XDart V E Δ)) : Prop :=
  IsOCyc H pf ps U x c ∧ Forward rank c ∧ ∀ f ∈ c, Clear H pf ps blockV blockE f

theorem test_iff (y : Fin (n + 1) → XDart V E Δ) :
    (∀ i j, Test H pf ps U x rank blockV blockE i j (y i) (y j)) ↔
      Accepted H pf ps U x rank blockV blockE (List.ofFn y) := by
  constructor
  · intro ht
    obtain ⟨hc,hd⟩ := (cyclePair_iff H pf ps U x rank y).mp fun i j => (ht i j).1
    refine ⟨hc, hd, fun f hf => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact (ht i i).2
  · rintro ⟨hc,hd,hb⟩ i j
    exact ⟨(cyclePair_iff H pf ps U x rank y).mpr ⟨hc,hd⟩ i j,
      hb _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

variable {σ : Type*} (read : Fin (n + 1) → σ → Option (XDart V E Δ))

def AcceptsTape (z : Fin (n + 1) → σ) : Prop :=
  ∃ y : Fin (n + 1) → XDart V E Δ, (∀ i, read i (z i) = some (y i)) ∧
    Accepted H pf ps U x rank blockV blockE (List.ofFn y)

def factors (ij : Fin ((n+1) * (n+1))) : PairFactor (n+1) σ :=
  queries read (Test H pf ps U x rank blockV blockE) ij

theorem factors_nonneg (ij : Fin ((n+1) * (n+1))) (z : Fin (n + 1) → σ) :
    0 ≤ (factors H pf ps U x rank blockV blockE read ij).toFactor.φ z :=
  queries_nonneg _ _ _ _

theorem factors_exact (z : Fin (n + 1) → σ)
    [Decidable (AcceptsTape H pf ps U x rank blockV blockE read z)] :
    prodFactors (fun ij => (factors H pf ps U x rank blockV blockE read ij).toFactor) z =
      if AcceptsTape H pf ps U x rank blockV blockE read z then 1 else 0 := by
  classical
  have he : Decodes read (Test H pf ps U x rank blockV blockE) z ↔
      AcceptsTape H pf ps U x rank blockV blockE read z := by
    unfold Decodes AcceptsTape
    exact exists_congr fun y => and_congr_right fun _ => test_iff H pf ps U x rank blockV blockE y
  unfold factors
  rw [queries_exact]
  exact if_congr he rfl rfl

/-- The proposal telescoping identity is applicable to every accepted cycle. -/
theorem cycle_rootWord {c : List (XDart V E Δ)} (hc : IsOCyc H pf ps U x c) :
    IsRootWord H pf ps U x c := by
  obtain ⟨f,fs,rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  exact ⟨⟨hc.tail_head, hc.present f List.mem_cons_self⟩,
    isWord_of_chain H pf ps f fs hc.chain' fun g hg =>
      hc.present g (List.mem_cons_of_mem _ hg)⟩

/-- Local last-dart acceptance, correcting the loose-root endpoint law. -/
def endpoint (f : XDart V E Δ) : ℝ := 1 / (dR Δ * h f)

theorem endpoint_mem (hΔ : 2 ≤ Δ) (f : XDart V E Δ) :
    0 ≤ endpoint f ∧ endpoint f ≤ 1 := by
  have hd := dR_pos hΔ
  have h1 : 1 ≤ dR Δ * h f := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (inv_le_h hΔ f)
  have hp : 0 < dR Δ * h f := zero_lt_one.trans_le h1
  exact ⟨div_nonneg zero_le_one hp.le, (div_le_one hp).mpr h1⟩

theorem endpoint_restore (hΔ : 2 ≤ Δ) {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) :
    3 * dR Δ * rootWordProb H pf ps U x c * endpoint (c.getLast hc.ne_nil) =
      wordWeight c := by
  obtain ⟨f,fs,rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
  rw [rootWordProb_eq H pf ps hΔ U x f fs (cycle_rootWord H pf ps U x hc), endpoint]
  have hd := (dR_pos hΔ).ne'
  have hf := (h_pos hΔ ((f :: fs).getLast hc.ne_nil)).ne'
  field_simp

/-- The signed-to-envelope correction is local at a dart. -/
def signedRatio (f : XDart V E Δ) : ℝ := (H.expand Δ pf ps).t f.1 / w f

theorem signedRatio_bound (hΔ : 2 ≤ Δ) (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)
    (f : XDart V E Δ) : |signedRatio H pf ps f| ≤ 1 := by
  rw [signedRatio, abs_div, abs_of_pos (w_pos hΔ f), div_le_one (w_pos hΔ f)]
  obtain ⟨p | e, b⟩ := f
  · change |(1 : ℝ)| ≤ 1
    simp
  · exact ht e

theorem signedRatio_restore (hΔ : 2 ≤ Δ) (c : List (XDart V E Δ)) :
    wordWeight c * (c.map (signedRatio H pf ps)).prod =
      (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod := by
  induction c with
  | nil => simp [wordWeight]
  | cons f fs ih =>
    have hf : w f * signedRatio H pf ps f = (H.expand Δ pf ps).t f.1 := by
      unfold signedRatio
      have hp := (w_pos hΔ f).ne'
      field_simp
    have hw : wordWeight (f :: fs) = w f * wordWeight fs := by
      rw [wordWeight, wordWeight, List.map_cons, List.prod_cons]
    rw [hw, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      mul_mul_mul_comm, hf, ih]

/-- Exact restoration on an accepted word, before any child-batch factors. -/
theorem signed_endpoint_restore (hΔ : 2 ≤ Δ) {c : List (XDart V E Δ)}
    (hc : IsOCyc H pf ps U x c) :
    3 * dR Δ * rootWordProb H pf ps U x c * endpoint (c.getLast hc.ne_nil) *
      (c.map (signedRatio H pf ps)).prod = (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod := by
  rw [endpoint_restore H pf ps U x hΔ hc, signedRatio_restore H pf ps hΔ]

end CriticalCounting.Ising.PortEvents

