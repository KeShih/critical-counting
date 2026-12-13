import CriticalCounting.HardCore.Walk.PreSlot
import CriticalCounting.HardCore.Geometry.Paths
import CriticalCounting.HardCore.Seeds.Nominal
import Mathlib.Data.Fintype.BigOperators

/-!
# From pre-slot failures to the deterministic pivot lag inequality

A fixed live prefix and any initial segment of older targets are used
simultaneously. Killing a continuation pays one entire Green row, not
one row per target. A single reversed step moves lag b+1 to lag b, so
iteration gives d^(-b) without a halfway cut of the descending spine.
Caps remain inclusive; no survival or endpoint conditioning is used.

Integration notes (review). This module proves on the nominal d-slot tape the deterministic pivot half of the (G4) stripping comparison (paper App. C.2, 'strip the initial backward spine… sum d^{-(i−k)} geometrically, then sum over k'). `nominalX_cover` gives `SlotCover` for (foldl P.nomMove q₀).map Prod.fst with no PortInj: after an arrival with predecessor u, every neighbour other than u has a slot. `pivotLag_bound` (d ≥ 2, live prefix of length m, realized pivot profile ∀u Σ_{j≤m} G(u,z_j) ≤ M, M ≥ 0) states pivotLag(cap h+1, lag b) ≤ d^{-b}(m+1)M + (d/(d−1))·M·W_{m+1}. W is `PreSlot.loadBefore` with `rawFailure (bareLive X)` and window h+1. The proof differs from the paper's: it uses a one-unit lag reduction (`pivotLag_step`), not a cut at ⌊b0/2⌋. This is why the later cutoff condition is n·d^{-b} ≤ 1 rather than n·d^{-⌊b/2⌋} ≤ 1. The weight-bearing hypotheses are `SlotCover`, liveness of the prefix and the realized profile bound M. The bound refers only to pivots and to the nominal tape (no sibling erasures). Closed neighbourhoods and the instantiation of PreSlot's `hstrip` are in `G4Lag.lowerLag_of_profile`. The transfer to `Geometry.runProb` is in `StoppedRaw`. No cost model is involved.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-g4lag, file TabooLag.v1 (sha256 72086054...; lint fixes: one unused binder, one <;>); rechecked here.
-/

noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false

namespace CriticalCounting.HardCore.Walk.PreSlot
open CriticalCounting.HardCore.Walk.Entropy

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- Coverage, not bijectivity, is sufficient for the upper bound.
The first two displayed states encode an actual incoming dart. -/
def SlotCover (X : List (Fin d) → Option V) : Prop :=
  ∀ (s : List (Fin d)) (k : Fin d) (u x y : V),
    X s = some u → X (s ++ [k]) = some x → G.Adj x y → y ≠ u →
    ∃ a, X ((s ++ [k]) ++ [a]) = some y

/-- A chronological, unpruned slot tape. Child validity is NOT tested. -/
def nominalX (P : PortNumbering G d) (q₀ : NState V d) (s : List (Fin d)) : Option V :=
  (s.foldl P.nomMove q₀).map Prod.fst

variable {G}

/-- This holds for the actual nominal move. Duplicated port labels can
only enlarge the cover; PortInj is not needed. -/
theorem nominalX_cover (P : PortNumbering G d) (q₀ : NState V d) :
    SlotCover G (nominalX G P q₀) := by
  intro s k u x y hu hx hxy hyu
  unfold nominalX at hu hx ⊢
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hx ⊢
  cases hs : s.foldl P.nomMove q₀ with
  | none => rw [hs] at hu; contradiction
  | some q =>
    rcases q with ⟨v, inc⟩
    rw [hs] at hu hx
    have hv : v = u := by simpa using hu
    subst v
    cases hk : P.nbr u (inc.succAbove k) with
    | none => simp [PortNumbering.nomMove, hk] at hx
    | some t =>
      have ht : t = x := by simpa [PortNumbering.nomMove, hk] using hx
      subst t
      have hadj : G.Adj u x := (P.adj_iff u x).2 ⟨_, hk⟩
      have hb := P.nbr_backPort ((P.adj_iff x u).1 hadj.symm)
      obtain ⟨i, hi⟩ := (P.adj_iff x y).1 hxy
      have hne : i ≠ P.backPort x u := by
        intro he
        rw [he, hb] at hi
        exact hyu (Option.some.inj hi.symm)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
      exact ⟨a, by simp [PortNumbering.nomMove, hk, ha, hi]⟩

variable (G d)

/-- Read the stored list from x towards z. None has zero continuations. -/
private def tapePaths (h : ℕ) (A : Finset V) (x : Option V) (z : V) : Finset (List V) :=
  match x with
  | none => ∅
  | some v => (capPaths G h z v).filter fun p => ∀ w ∈ p, w ∉ A

private def tapeMass (h : ℕ) (A : Finset V) (x : Option V) (z : V) : ℝ :=
  ∑ p ∈ tapePaths G h A x z, pathMass d p

/-- The first k targets, each carrying its own occurrence index. -/
def pivotRow (h : ℕ) (z : ℕ → V) (i k : ℕ) : ℝ :=
  ∑ j ∈ range k, greenCap G d h (z i) (z j)

def pivotLag (h b m : ℕ) (z : ℕ → V) : ℝ :=
  ∑ i ∈ range (m+1), pivotRow G d h z i (i-b)

variable {G d} {h k m : ℕ} {x z : V} {A : Finset V}

private lemma cap_nonneg (x z : V) (h : ℕ) : 0 ≤ greenCap G d h x z :=
  sum_nonneg fun _ _ => greenJ_nonneg _ _ _

private lemma cap_le_green (x z : V) (h : ℕ) :
    greenCap G d h x z ≤ green G d x z := by
  rw [← greenCap_eq_green (show Fintype.card V ≤ h + Fintype.card V + 1 by omega) x z]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ =>
    greenJ_nonneg _ _ _

private lemma tape_empty (x z : V) (h : ℕ) :
    tapeMass G d h ∅ (some x) z = greenCap G d h x z := by
  rw [greenCap_symm, greenCap_eq_sum]
  simp [tapeMass, tapePaths]

private lemma tape_le_cap {l : ℕ} (hl : h ≤ l) (x z : V) :
    tapeMass G d h A (some x) z ≤ greenCap G d l x z := by
  rw [greenCap_symm, greenCap_eq_sum]
  unfold tapeMass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by unfold pathMass; positivity)
  intro p hp
  simp only [tapePaths, mem_filter] at hp
  obtain ⟨hlen, hs, hn, hc, he⟩ := mem_capPaths.1 hp.1
  exact mem_capPaths.2 ⟨by omega, hs, hn, hc, he⟩

private lemma tape_zero (hxz : x ≠ z) : tapeMass G d 0 A (some x) z = 0 := by
  have he : tapePaths G 0 A (some x) z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    simp only [tapePaths, mem_filter] at hp
    obtain ⟨hlen, hs, _, _, hh⟩ := mem_capPaths.1 hp.1
    cases p with
    | nil => contradiction
    | cons v p =>
      cases p with
      | nil =>
        rw [List.singleton_suffix_iff_getLast?_eq_some] at hs
        have hv : v = x := Option.some.inj hh
        have hz : v = z := Option.some.inj hs
        exact hxz (hv.symm.trans hz)
      | cons w p => simp at hlen
  simp only [tapeMass, he, sum_empty]

private lemma peel (hxz : x ≠ z) {p : List V}
    (hp : p ∈ tapePaths G (h+1) A (some x) z) :
    p = x :: p.tail ∧
    (∃ y, p.tail.head? = some y ∧ G.Adj x y ∧ y ∉ A) ∧
    p.tail ∈ tapePaths G h (insert x A) p.tail.head? z ∧
    pathMass d p = (d : ℝ)⁻¹ * pathMass d p.tail := by
  simp only [tapePaths, mem_filter] at hp
  obtain ⟨hc, ha⟩ := hp
  obtain ⟨hlen, hs, hn, hchain, he⟩ := mem_capPaths.1 hc
  cases p with
  | nil => contradiction
  | cons v p =>
    have hv : v = x := Option.some.inj he
    subst v
    cases p with
    | nil =>
      rw [List.singleton_suffix_iff_getLast?_eq_some] at hs
      exact (hxz (Option.some.inj hs)).elim
    | cons y ys =>
      have hch := List.isChain_cons_cons.1 hchain
      refine ⟨rfl, ⟨y, rfl, hch.1, ha y (by simp)⟩, ?_, ?_⟩
      · change y :: ys ∈ tapePaths G h (insert x A) (some y) z
        simp only [tapePaths, mem_filter]
        refine ⟨mem_capPaths.2 ⟨?_, ?_, hn.of_cons, hch.2, rfl⟩, ?_⟩
        · simp only [List.length_cons] at hlen ⊢
          omega
        · rw [List.singleton_suffix_iff_getLast?_eq_some] at hs ⊢
          change ([x] ++ y :: ys).getLast? = some z at hs
          rw [List.getLast?_append_cons] at hs
          exact hs
        · intro w hw
          rw [mem_insert, not_or]
          refine ⟨?_, ha w (List.mem_cons_of_mem _ hw)⟩
          intro heq
          exact hn.notMem (heq ▸ hw)
      · simp only [pathMass, List.tail_cons, List.length_cons, Nat.add_sub_cancel,
          pow_succ, mul_inv]
        ring

private lemma tape_step {ι : Type*} [Fintype ι] (f : ι → Option V) (hxz : x ≠ z)
    (hf : ∀ y, G.Adj x y → y ∉ A → ∃ a, f a = some y) :
    tapeMass G d (h+1) A (some x) z ≤
      (d : ℝ)⁻¹ * ∑ a, tapeMass G d h (insert x A) (f a) z := by
  let paths := tapePaths G (h+1) A (some x) z
  calc
    _ ≤ ∑ p ∈ paths, ∑ a, if p.tail.head? = f a then pathMass d p else 0 := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨_, ⟨y, he, hadj, hy⟩, _, _⟩ := peel (d := d) hxz hp
      obtain ⟨a, ha⟩ := hf y hadj hy
      have hw : 0 ≤ pathMass d p := by unfold pathMass; positivity
      have hs := single_le_sum (s := univ)
        (f := fun b => if p.tail.head? = f b then pathMass d p else 0)
        (fun b _ => by split_ifs; exact hw; exact le_rfl) (mem_univ a)
      simpa only [he, ha, if_true] using hs
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum ?_
      intro a _
      rw [← sum_filter, tapeMass, mul_sum]
      refine Geometry.sum_le_sum_of_injOn' List.tail ?_ ?_ ?_ ?_
      · intro p hp q hq he
        have ep := (peel (d := d) hxz (mem_filter.1 hp).1).1
        have eq := (peel (d := d) hxz (mem_filter.1 hq).1).1
        exact ep.trans ((congrArg (List.cons x) he).trans eq.symm)
      · intro p hp
        obtain ⟨hm, he⟩ := mem_filter.1 hp
        rw [← he]
        exact (peel (d := d) hxz hm).2.2.1
      · intro p hp
        exact (peel (d := d) hxz (mem_filter.1 hp).1).2.2.2.le
      · intro p _
        unfold pathMass
        positivity

/-- Entire target row before the expectation; this is the important
order, since a first failure may be shared by many target paths. -/
private def row (G : SimpleGraph V) [DecidableRel G.Adj] (d h : ℕ)
    (A : Finset V) (x : Option V) (z : ℕ → V) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, tapeMass G d h A x (z j)

private lemma row_step {ι : Type*} [Fintype ι] (f : ι → Option V) {Z : ℕ → V}
    (hx : ∀ j < k, x ≠ Z j)
    (hf : ∀ y, G.Adj x y → y ∉ A → ∃ a, f a = some y) :
    row G d (h+1) A (some x) Z k ≤
      (d : ℝ)⁻¹ * ∑ a, row G d h (insert x A) (f a) Z k := by
  unfold row
  rw [sum_comm (s := univ) (t := range k), mul_sum]
  exact sum_le_sum fun j hj => tape_step f (hx j (mem_range.1 hj)) hf

variable {X : List (Fin d) → Option V} {Z : ℕ → V} {M : ℝ}

private def earlier (X : List (Fin d) → Option V) (s : List (Fin d))
    (Z : ℕ → V) (k : ℕ) : Prop :=
  ∀ j < k, ∃ t < s.length, X (s.take t) = some (Z j)

private lemma earlier_push {s : List (Fin d)} (ht : earlier X s Z k) (a : Fin d) :
    earlier X (s ++ [a]) Z k := by
  intro j hj
  obtain ⟨t, ht, he⟩ := ht j hj
  exact ⟨t, by simp only [List.length_append, List.length_singleton]; omega,
    by rw [List.take_append_of_le_length ht.le, he]⟩

private lemma miss_targets {s : List (Fin d)} (ht : earlier X s Z k)
    (hl : bareLive X s) (hx : X s = some x) : ∀ j < k, x ≠ Z j := by
  intro j hj he
  obtain ⟨t, ht, he'⟩ := ht j hj
  apply hl.2 t s.length ht le_rfl
  rw [List.take_length, hx, he, he']

private lemma dead_cost (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range k, green G d u (Z j) ≤ M)
    (q : Option V) : row G d h A q Z k ≤ M := by
  cases q with
  | none => simpa [row, tapeMass, tapePaths] using hM
  | some u =>
    exact le_trans (sum_le_sum fun j _ =>
      (tape_le_cap (A := A) (le_refl h) u (Z j)).trans (cap_le_green u (Z j) h)) (hrow u)

private lemma row_dead (hd : 1 ≤ d) (hM : 0 ≤ M)
    (hrow : ∀ u, ∑ j ∈ range k, green G d u (Z j) ≤ M) {s : List (Fin d)}
    (hl : ¬bareLive X s) :
    row G d h A (X s) Z k ≤
      M * ex (slotKernel d) h s (fun u => if ¬bareLive X u then 1 else 0) := by
  have hc : ∀ u : List (Fin d), ¬bareLive X (s ++ u) := by
    intro u hh
    apply hl
    simpa only [List.take_left] using bareLive_take hh s.length
  have eqc : ex (slotKernel d) h s (fun u => if ¬bareLive X u then 1 else 0) = 1 := by
    exact (ex_congr (κ := slotKernel d) h s (F := fun u => if ¬bareLive X u then 1 else 0)
      (F' := fun _ => 1)
      (fun u _ => if_pos (hc u))).trans (ex_const (slotKernel_valid hd) h _ 1)
  rw [eqc, mul_one]
  exact dead_cost hM hrow _

private lemma has_current {s : List (Fin d)} (hl : bareLive X s) : ∃ x, X s = some x := by
  have hne := hl.1 _ le_rfl
  rw [List.take_length] at hne
  exact Option.ne_none_iff_exists'.1 hne

/-- Nonreverse recursion. The set A only forbids the already-marched
portion of the new path. The old spine is NOT included, because hitting
it for the first time must charge the corresponding dead continuation. -/
private lemma row_failure (hd : 1 ≤ d) (hX : SlotCover G X)
    (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range k, green G d u (Z j) ≤ M)
    (h : ℕ) (A : Finset V) (s : List (Fin d)) (a : Fin d) (v : V)
    (hv : X s = some v) (ha : v ∈ A) (ht : earlier X (s ++ [a]) Z k) :
    row G d h A (X (s ++ [a])) Z k ≤
      M * ex (slotKernel d) h (s ++ [a]) (fun u => if ¬bareLive X u then 1 else 0) := by
  induction h generalizing A s a v with
  | zero =>
    by_cases hl : bareLive X (s ++ [a])
    · obtain ⟨x, hx⟩ := has_current hl
      have hmiss := miss_targets ht hl hx
      rw [hx]
      simp only [row, ex, hl, not_true_eq_false, if_false, mul_zero]
      exact le_of_eq (sum_eq_zero fun j hj => tape_zero (hmiss j (mem_range.1 hj)))
    · exact row_dead hd hM hrow hl
  | succ h ih =>
    by_cases hl : bareLive X (s ++ [a])
    case neg => exact row_dead hd hM hrow hl
    obtain ⟨x, hx⟩ := has_current hl
    have hmiss := miss_targets ht hl hx
    rw [hx]
    let f : Fin d → Option V := fun e => X ((s ++ [a]) ++ [e])
    have hcov : ∀ y, G.Adj x y → y ∉ A → ∃ e, f e = some y := by
      intro y hadj hn
      apply hX s a v x y hv hx hadj
      rintro rfl
      exact hn ha
    refine (row_step f hmiss hcov).trans ?_
    rw [ex, mul_sum, mul_sum]
    refine sum_le_sum ?_
    intro e _
    simp only [slotKernel]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left
      (ih (insert x A) (s ++ [a]) e x hx (mem_insert_self _ _) (earlier_push ht e))
      (by positivity)

/-- A simultaneous bound at one incoming dart. The dummy Option.none
ticket pays the real reversed edge, separately from all d raw slots. -/
private lemma row_split (hd : 1 ≤ d) (hX : SlotCover G X)
    (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range k, green G d u (Z j) ≤ M)
    (s : List (Fin d)) (a : Fin d) (u x : V) (hu : X s = some u)
    (hx : X (s ++ [a]) = some x) (hl : bareLive X (s ++ [a]))
    (ht : earlier X (s ++ [a]) Z k) :
    (∑ j ∈ range k, greenCap G d (h+1) x (Z j)) ≤
      (d : ℝ)⁻¹ * (∑ j ∈ range k, greenCap G d (h+1) u (Z j)) +
      M * cw (slotKernel d) (h+1) (rawFailure (bareLive X)) (s ++ [a]).length (s ++ [a]) := by
  let f : Option (Fin d) → Option V
    | none => some u
    | some e => X ((s ++ [a]) ++ [e])
  have hf : ∀ y, G.Adj x y → y ∉ (∅ : Finset V) → ∃ e, f e = some y := by
    intro y hadj _
    by_cases he : y = u
    · subst y; exact ⟨none, rfl⟩
    · obtain ⟨e, he⟩ := hX s a u x y hu hx hadj he
      exact ⟨some e, he⟩
  have hs := row_step (d := d) (h := h) f (miss_targets ht hl hx) hf
  have he : row G d (h+1) ∅ (some x) Z k =
      ∑ j ∈ range k, greenCap G d (h+1) x (Z j) :=
    sum_congr rfl (fun j _ => tape_empty x (Z j) _)
  rw [he, Fintype.sum_option, mul_add] at hs
  refine hs.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => tape_le_cap (Nat.le_succ h) u (Z j)) (by positivity)
  · rw [mark_at_start (slotKernel_valid hd), if_pos hl, ex, mul_sum, mul_sum]
    refine sum_le_sum ?_
    intro e _
    simp only [slotKernel]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left
      (row_failure hd hX hM hrow h (insert x ∅) (s ++ [a]) e x hx
        (mem_insert_self _ _) (earlier_push ht e)) (by positivity)

variable {ω : List (Fin d)} {x₀ : V}

private lemma seen {i : ℕ} (hm : m ≤ ω.length) (hl : bareLive X (ω.take m)) (hi : i ≤ m) :
    X (ω.take i) = some (pivots X x₀ ω i) := by
  have hne := hl.1 i (by rw [List.length_take, min_eq_left hm]; exact hi)
  rw [List.take_take, min_eq_left hi] at hne
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
  simp only [pivots, hv, Option.getD_some]

private lemma green_prefix {k : ℕ} (hk : k ≤ m+1)
    (hrow : ∀ u, ∑ j ∈ range (m+1), green G d u (Z j) ≤ M) :
    ∀ u, ∑ j ∈ range k, green G d u (Z j) ≤ M :=
  fun u => le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun _ _ _ => green_nonneg _ _)) (hrow u)

/-- The one correction is the actual raw prediction at i+1. There is
no probability multiplier for the number k of earlier target indices. -/
theorem pivotRow_step (hd : 1 ≤ d) (hX : SlotCover G X)
    (hm : m ≤ ω.length) (hl : bareLive X (ω.take m))
    (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range (m+1), green G d u (pivots X x₀ ω j) ≤ M)
    {i : ℕ} (hi : i < m) (hk : k ≤ i) :
    pivotRow G d (h+1) (pivots X x₀ ω) (i+1) k ≤
      (d : ℝ)⁻¹ * pivotRow G d (h+1) (pivots X x₀ ω) i k +
      M * cw (slotKernel d) (h+1) (rawFailure (bareLive X)) (i+1) (ω.take (i+1)) := by
  have hiw := hi.trans_le hm
  have hlen : (ω.take (i+1)).length = i+1 := by
    rw [List.length_take, min_eq_left (show i+1 ≤ ω.length from hiw)]
  have hsub : bareLive X (ω.take (i+1)) := by
    simpa only [List.take_take, min_eq_left (show i+1 ≤ m from hi)] using bareLive_take hl (i+1)
  have ht : earlier X (ω.take (i+1)) (pivots X x₀ ω) k := by
    intro j hj
    refine ⟨j, by omega, ?_⟩
    rw [List.take_take, min_eq_left (show j ≤ i+1 by omega)]
    exact seen hm hl (by omega)
  have hx := seen (x₀ := x₀) hm hl (show i+1 ≤ m from hi)
  have he := List.take_succ_eq_append_getElem hiw
  rw [he] at hsub ht hx
  have hstep := row_split (h := h) hd hX hM (green_prefix (by omega : k ≤ m+1) hrow)
    (ω.take i) ω[i] _ _ (seen (x₀ := x₀) hm hl hi.le) hx hsub ht
  rw [← he, hlen] at hstep
  exact hstep

private lemma marked_nonneg (hd : 1 ≤ d) (X : List (Fin d) → Option V)
    (ω : List (Fin d)) (h i : ℕ) :
    0 ≤ cw (slotKernel d) h (rawFailure (bareLive X)) i (ω.take i) := by
  unfold cw
  exact ex_nonneg (slotKernel_valid hd) _ _ fun _ _ => by split_ifs <;> norm_num

private lemma pivotRow_nonneg (Z : ℕ → V) (i k : ℕ) :
    0 ≤ pivotRow G d h Z i k := sum_nonneg fun _ _ => cap_nonneg _ _ _

/-- One long-lag reduction removes a full unit of lag. The reversed
branch is enlarged from length h to h+1, not to a larger scale. -/
theorem pivotLag_step (hd : 1 ≤ d) (hX : SlotCover G X)
    (hm : m ≤ ω.length) (hl : bareLive X (ω.take m))
    (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range (m+1), green G d u (pivots X x₀ ω j) ≤ M)
    (h b : ℕ) :
    pivotLag G d (h+1) (b+1) m (pivots X x₀ ω) ≤
      (d : ℝ)⁻¹ * pivotLag G d (h+1) b m (pivots X x₀ ω) +
      M * loadBefore (slotKernel d) (h+1) (rawFailure (bareLive X)) (m+1) ω := by
  let z := pivots X x₀ ω
  let p := fun i => cw (slotKernel d) (h+1) (rawFailure (bareLive X)) i (ω.take i)
  have hzero : pivotRow G d (h+1) z 0 0 = 0 := by simp [pivotRow]
  have htail : (∑ i ∈ range m, p (i+1)) ≤ ∑ i ∈ range (m+1), p i := by
    rw [sum_range_succ']
    exact le_add_of_nonneg_right (marked_nonneg hd X ω _ 0)
  have hprev : (∑ i ∈ range m, pivotRow G d (h+1) z i (i-b)) ≤
      pivotLag G d (h+1) b m z := by
    rw [pivotLag, sum_range_succ]
    exact le_add_of_nonneg_right (pivotRow_nonneg _ _ _)
  calc
    _ = ∑ i ∈ range m, pivotRow G d (h+1) z (i+1) (i-b) := by
      change pivotLag G d (h+1) (b+1) m z = _
      rw [pivotLag, sum_range_succ']
      simp only [Nat.add_sub_add_right, Nat.zero_sub, hzero, add_zero]
    _ ≤ ∑ i ∈ range m,
        ((d : ℝ)⁻¹ * pivotRow G d (h+1) z i (i-b) + M * p (i+1)) :=
      sum_le_sum (fun i hi => pivotRow_step hd hX hm hl hM hrow
        (mem_range.1 hi) (Nat.sub_le i b))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hprev (by positivity))
        (mul_le_mul_of_nonneg_left htail hM)

/-- Deterministic pivot contribution. For b with (m+1) d^(-b) ≤ 1
the first term is at most M. This estimate concerns only the pivots;
the separate neighborhood comparison is Geometry.G3_nbhd. -/
theorem pivotLag_bound (hd : 2 ≤ d) (hX : SlotCover G X)
    (hm : m ≤ ω.length) (hl : bareLive X (ω.take m))
    (hM : 0 ≤ M) (hrow : ∀ u, ∑ j ∈ range (m+1), green G d u (pivots X x₀ ω j) ≤ M)
    (h b : ℕ) :
    pivotLag G d (h+1) b m (pivots X x₀ ω) ≤
      ((d : ℝ)⁻¹)^b * ((m+1 : ℕ) : ℝ) * M +
      ((d : ℝ) / (d-1)) * M *
        loadBefore (slotKernel d) (h+1) (rawFailure (bareLive X)) (m+1) ω := by
  have hd1 : 1 ≤ d := by omega
  have hdone : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have hdp : (0 : ℝ) < d := zero_lt_one.trans hdone
  have hsub : 0 < (d : ℝ) - 1 := sub_pos.2 hdone
  have hgeom : (d : ℝ)⁻¹ * (d / ((d : ℝ)-1)) + 1 = d / ((d : ℝ)-1) := by
    field_simp
    ring
  let z := pivots X x₀ ω
  let W := loadBefore (slotKernel d) (h+1) (rawFailure (bareLive X)) (m+1) ω
  have hW : 0 ≤ W := sum_nonneg fun i _ => marked_nonneg hd1 X ω _ i
  induction b with
  | zero =>
    rw [pow_zero, one_mul]
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) hW)
    calc
      _ ≤ ∑ _i ∈ range (m+1), M := by
        refine sum_le_sum ?_
        intro i hi
        exact le_trans
          (sum_le_sum fun j _ => cap_le_green (z i) (z j) (h+1))
          (green_prefix (by have := mem_range.1 hi; omega : i-0 ≤ m+1) hrow (z i))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  | succ b ih =>
    calc
      _ ≤ _ := pivotLag_step hd1 hX hm hl hM hrow h b
      _ ≤ (d : ℝ)⁻¹ * (((d : ℝ)⁻¹)^b * ((m+1 : ℕ) : ℝ) * M +
          ((d : ℝ) / (d-1)) * M * W) + M * W :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
      _ = ((d : ℝ)⁻¹)^(b+1) * ((m+1 : ℕ) : ℝ) * M +
          ((d : ℝ)⁻¹ * (d / ((d : ℝ)-1)) + 1) * M * W := by
        rw [pow_succ]
        ring
      _ = _ := by rw [hgeom]

end CriticalCounting.HardCore.Walk.PreSlot
