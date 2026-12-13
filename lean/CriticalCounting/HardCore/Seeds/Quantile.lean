import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quantile seeds on a refined common partition

Paper, §2 ("Forecast estimate"): "draw the endpoint, then recursively draw midpoints given
interval endpoints. Quantile partitions refined over all possible endpoint pairs give
polynomial-size rational alphabets"; Appendix E ("Independent midpoint coordinates"): "using
independent quantile seeds ... Refine the unit-interval partitions over all possible endpoint
pairs, taking arbitrary values on impossible pairs. ... Given the path the seeds are independent,
each subject to one quantile restriction."

A probability vector `p` on a finite linearly ordered set `β` partitions `[0, 1)` into the
quantile cells `[cdfLo p x, cdfHi p x)`; a uniform `U` decodes to the `x` whose cell contains it.
For a finite *family* `P j` of probability vectors (one for each possible endpoint pair `j`), the
**common refinement** of all these partitions has as breakpoints all the numbers `cdfLo (P j) x`,
`cdfHi (P j) x`, together with `0` and `1`.  Its cells are the *atoms*; an atom is named by its left
endpoint `b`, and its probability is its length `nextBp b − b`.  A seed is an atom; decoding the
seed `b` with endpoint pair `j` returns the `x` with `b ∈ [cdfLo (P j) x, cdfHi (P j) x)`.

## Main results

* `sum_filter_nextBp`: telescoping of atom lengths between two breakpoints.
* `qdec_eq_iff`: `qdec p x₀ b = x ↔ cdfLo p x ≤ b < cdfHi p x` for `0 ≤ b < 1`.
* `sum_atomLen`: the atom lengths form a probability vector on the common alphabet `atoms P`;
  `atomLen_pos`: every atom has positive probability.
* `sum_atomLen_qdec` (**quantile mass**): for every endpoint pair `j` and state `x`, the atoms
  decoding to `x` have total probability `P j x`.

## Deviations

Atom probabilities are real numbers (rational in the paper when the kernels are rational; the
rationality and the polynomial size of the alphabet are not formalized).  The order on the
states is an arbitrary fixed linear order.
-/

noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Seeds

/-! ### Telescoping over a finite set of breakpoints -/

/-- The next breakpoint of `B` after `b` (`b` itself if there is none). -/
noncomputable def nextBp (B : Finset ℝ) (b : ℝ) : ℝ :=
  if h : (B.filter (b < ·)).Nonempty then (B.filter (b < ·)).min' h else b

lemma lt_nextBp {B : Finset ℝ} {b v : ℝ} (hv : v ∈ B) (hbv : b < v) :
    b < nextBp B b ∧ nextBp B b ≤ v := by
  have hne : (B.filter (b < ·)).Nonempty := ⟨v, mem_filter.mpr ⟨hv, hbv⟩⟩
  unfold nextBp
  rw [dif_pos hne]
  refine ⟨(mem_filter.mp ((B.filter (b < ·)).min'_mem hne)).2, ?_⟩
  exact min'_le _ _ (mem_filter.mpr ⟨hv, hbv⟩)

/-- **Telescoping**: the lengths of the cells of `B` between two breakpoints `u ≤ v` add up to
`v − u`. -/
theorem sum_filter_nextBp (B : Finset ℝ) {u : ℝ} (hu : u ∈ B) :
    ∀ n : ℕ, ∀ v ∈ B, u ≤ v → (B.filter (fun b => u ≤ b ∧ b < v)).card = n →
      ∑ b ∈ B.filter (fun b => u ≤ b ∧ b < v), (nextBp B b - b) = v - u := by
  intro n
  induction n with
  | zero =>
    intro v hv huv hc
    rw [Finset.card_eq_zero] at hc
    rw [hc, Finset.sum_empty]
    rcases eq_or_lt_of_le huv with h | h
    · rw [h, sub_self]
    · exfalso
      have hmem : u ∈ B.filter (fun b => u ≤ b ∧ b < v) := mem_filter.mpr ⟨hu, le_rfl, h⟩
      rw [hc] at hmem
      exact Finset.notMem_empty _ hmem
  | succ n ih =>
    intro v hv huv hc
    set F := B.filter (fun b => u ≤ b ∧ b < v) with hF
    have hne : F.Nonempty := by rw [← Finset.card_pos, hc]; omega
    set w := F.max' hne with hw
    have hwF : w ∈ F := F.max'_mem hne
    have hw' := mem_filter.mp hwF
    obtain ⟨hwB, huw, hwv⟩ := hw'
    have hnext : nextBp B w = v := by
      have hne' : (B.filter (w < ·)).Nonempty := ⟨v, mem_filter.mpr ⟨hv, hwv⟩⟩
      unfold nextBp
      rw [dif_pos hne']
      apply le_antisymm
      · exact min'_le _ _ (mem_filter.mpr ⟨hv, hwv⟩)
      · apply le_min'
        intro c hc
        obtain ⟨hcB, hwc⟩ := mem_filter.mp hc
        by_contra hcv'
        have hcv : c < v := lt_of_not_ge hcv'
        have hcF : c ∈ F := mem_filter.mpr ⟨hcB, huw.trans hwc.le, hcv⟩
        have := F.le_max' c hcF
        linarith
    have hsplit : F = insert w (B.filter (fun b => u ≤ b ∧ b < w)) := by
      ext b
      simp only [hF, mem_filter, mem_insert]
      constructor
      · rintro ⟨hb, hub, hbv⟩
        by_cases hbw : b = w
        · left; exact hbw
        · right
          have hle : b ≤ w := F.le_max' b (mem_filter.mpr ⟨hb, hub, hbv⟩)
          exact ⟨hb, hub, lt_of_le_of_ne hle hbw⟩
      · rintro (rfl | ⟨hb, hub, hbw⟩)
        · exact ⟨hwB, huw, hwv⟩
        · exact ⟨hb, hub, hbw.trans hwv⟩
    have hnot : w ∉ B.filter (fun b => u ≤ b ∧ b < w) := by simp
    have hcard : (B.filter (fun b => u ≤ b ∧ b < w)).card = n := by
      have := Finset.card_insert_of_notMem hnot
      rw [← hsplit] at this
      omega
    rw [hsplit, Finset.sum_insert hnot, ih w hwB huw hcard, hnext]
    ring

/-! ### Quantile decoding -/

variable {β : Type*} [Fintype β] [LinearOrder β]

/-- Lower end of the quantile cell of `x`: `Σ_{y < x} p y`. -/
def cdfLo (p : β → ℝ) (x : β) : ℝ := ∑ y ∈ univ.filter (· < x), p y

/-- Upper end of the quantile cell of `x`: `Σ_{y ≤ x} p y`. -/
def cdfHi (p : β → ℝ) (x : β) : ℝ := ∑ y ∈ univ.filter (· ≤ x), p y

/-- Quantile decoding of `b ∈ [0, 1)`: the least `x` with `b < cdfHi p x` (default `x₀`). -/
def qdec (p : β → ℝ) (x₀ : β) (b : ℝ) : β :=
  if h : (univ.filter fun x => b < cdfHi p x).Nonempty then
    (univ.filter fun x => b < cdfHi p x).min' h else x₀

lemma cdfHi_eq (p : β → ℝ) (x : β) : cdfHi p x = cdfLo p x + p x := by
  unfold cdfHi cdfLo
  have : univ.filter (· ≤ x) = insert x (univ.filter (· < x)) := by
    ext y; simp [le_iff_lt_or_eq, or_comm]
  rw [this, Finset.sum_insert (by simp), add_comm]

lemma cdfLo_nonneg {p : β → ℝ} (hp : ∀ x, 0 ≤ p x) (x : β) : 0 ≤ cdfLo p x :=
  Finset.sum_nonneg fun y _ => hp y

lemma cdfHi_le_one {p : β → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (x : β) :
    cdfHi p x ≤ 1 := by
  rw [← hp1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hp y

lemma cdfHi_le_cdfLo {p : β → ℝ} (hp : ∀ x, 0 ≤ p x) {x y : β} (hxy : x < y) :
    cdfHi p x ≤ cdfLo p y := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hp z
  intro z hz
  simp only [mem_filter, mem_univ, true_and] at hz ⊢
  exact lt_of_le_of_lt hz hxy

/-- **Quantile decoding**: `b` decodes to `x` iff it lies in the quantile cell of `x`. -/
theorem qdec_eq_iff {p : β → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b < 1) (x₀ x : β) : qdec p x₀ b = x ↔ cdfLo p x ≤ b ∧ b < cdfHi p x := by
  set F := univ.filter fun x => b < cdfHi p x with hF
  have hβ : (univ : Finset β).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hp1
    exact zero_ne_one hp1
  have hne : F.Nonempty := by
    refine ⟨univ.max' hβ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have : cdfHi p (univ.max' hβ) = 1 := by
      rw [← hp1]; unfold cdfHi
      congr 1
      ext y; simp [le_max' _ y (mem_univ y)]
    rw [this]; exact hb1
  have hq : qdec p x₀ b = F.min' hne := by
    unfold qdec; rw [dif_pos hne]
  rw [hq]
  constructor
  · intro hx
    have hxF : x ∈ F := hx ▸ F.min'_mem hne
    refine ⟨?_, (mem_filter.mp hxF).2⟩
    by_contra hlt'
    have hlt : b < cdfLo p x := lt_of_not_ge hlt'
    have hlo : (univ.filter (· < x)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have : cdfLo p x = 0 := by unfold cdfLo; rw [hem, Finset.sum_empty]
      linarith
    set y := (univ.filter (· < x)).max' hlo with hy
    have hyx : y < x := (mem_filter.mp ((univ.filter (· < x)).max'_mem hlo)).2
    have heq : cdfLo p x = cdfHi p y := by
      unfold cdfLo cdfHi
      congr 1
      ext z
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hz; exact (univ.filter (· < x)).le_max' z (mem_filter.mpr ⟨mem_univ _, hz⟩)
      · intro hz; exact lt_of_le_of_lt hz hyx
    have hyF : y ∈ F := mem_filter.mpr ⟨mem_univ _, heq ▸ hlt⟩
    have := F.min'_le y hyF
    rw [hx] at this
    exact absurd hyx (not_lt.mpr this)
  · rintro ⟨hlo, hhi⟩
    have hxF : x ∈ F := mem_filter.mpr ⟨mem_univ _, hhi⟩
    apply le_antisymm (F.min'_le x hxF)
    apply F.le_min'
    intro y hyF
    by_contra hyx'
    have hyx : y < x := lt_of_not_ge hyx'
    have h1 := cdfHi_le_cdfLo hp hyx
    have h2 := (mem_filter.mp hyF).2
    linarith

/-! ### The common refinement over a family of laws -/

variable {ι : Type*} [Fintype ι]

/-- Breakpoints of the common refinement of the quantile partitions of the family `P`. -/
noncomputable def bps (P : ι → β → ℝ) : Finset ℝ :=
  insert 0 (insert 1 (univ.biUnion fun j =>
    univ.image (cdfLo (P j)) ∪ univ.image (cdfHi (P j))))

/-- The common seed alphabet: left endpoints of the atoms of the refined partition. -/
noncomputable def atoms (P : ι → β → ℝ) : Finset ℝ := (bps P).filter (fun b => 0 ≤ b ∧ b < 1)

/-- The probability (length) of the atom with left endpoint `b`. -/
noncomputable def atomLen (P : ι → β → ℝ) (b : ℝ) : ℝ := nextBp (bps P) b - b

lemma zero_mem_bps (P : ι → β → ℝ) : (0 : ℝ) ∈ bps P := mem_insert_self _ _

lemma one_mem_bps (P : ι → β → ℝ) : (1 : ℝ) ∈ bps P :=
  mem_insert_of_mem (mem_insert_self _ _)

lemma cdfLo_mem_bps (P : ι → β → ℝ) (j : ι) (x : β) : cdfLo (P j) x ∈ bps P :=
  mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
    ⟨j, mem_univ _, mem_union_left _ (mem_image_of_mem _ (mem_univ x))⟩))

lemma cdfHi_mem_bps (P : ι → β → ℝ) (j : ι) (x : β) : cdfHi (P j) x ∈ bps P :=
  mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
    ⟨j, mem_univ _, mem_union_right _ (mem_image_of_mem _ (mem_univ x))⟩))

/-- Every atom has positive probability. -/
lemma atomLen_pos (P : ι → β → ℝ) {b : ℝ} (hb : b ∈ atoms P) : 0 < atomLen P b := by
  have hb' := mem_filter.mp hb
  have := (lt_nextBp (one_mem_bps P) hb'.2.2).1
  unfold atomLen; linarith

/-- The atom lengths form a probability vector on the common alphabet. -/
theorem sum_atomLen (P : ι → β → ℝ) : ∑ b ∈ atoms P, atomLen P b = 1 := by
  have := sum_filter_nextBp (bps P) (zero_mem_bps P) _ 1 (one_mem_bps P) zero_le_one rfl
  rw [sub_zero] at this
  exact this

/-- **Quantile mass**: for each endpoint pair `j`, the atoms decoding to `x` have total
probability `P j x`. -/
theorem sum_atomLen_qdec {P : ι → β → ℝ} (hP0 : ∀ j x, 0 ≤ P j x) (hP1 : ∀ j, ∑ x, P j x = 1)
    (j : ι) (x₀ x : β) :
    ∑ b ∈ (atoms P).filter (fun b => qdec (P j) x₀ b = x), atomLen P b = P j x := by
  have hset : (atoms P).filter (fun b => qdec (P j) x₀ b = x)
      = (bps P).filter (fun b => cdfLo (P j) x ≤ b ∧ b < cdfHi (P j) x) := by
    ext b
    simp only [atoms, mem_filter]
    constructor
    · rintro ⟨⟨hb, hb0, hb1⟩, hq⟩
      exact ⟨hb, (qdec_eq_iff (hP0 j) (hP1 j) hb0 hb1 x₀ x).mp hq⟩
    · rintro ⟨hb, hlo, hhi⟩
      have hb0 : 0 ≤ b := (cdfLo_nonneg (hP0 j) x).trans hlo
      have hb1 : b < 1 := lt_of_lt_of_le hhi (cdfHi_le_one (hP0 j) (hP1 j) x)
      exact ⟨⟨hb, hb0, hb1⟩, (qdec_eq_iff (hP0 j) (hP1 j) hb0 hb1 x₀ x).mpr ⟨hlo, hhi⟩⟩
  rw [hset]
  have hle : cdfLo (P j) x ≤ cdfHi (P j) x := by rw [cdfHi_eq]; linarith [hP0 j x]
  have := sum_filter_nextBp (bps P) (cdfLo_mem_bps P j x) _ _ (cdfHi_mem_bps P j x) hle rfl
  unfold atomLen
  rw [this, cdfHi_eq]
  ring

end CriticalCounting.Seeds

end
