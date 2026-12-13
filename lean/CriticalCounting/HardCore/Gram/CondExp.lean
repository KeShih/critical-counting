import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The method of conditional expectations with an approximate oracle

Paper (*Critical Ising and Hard-Core Counting: compact self-contained proof*), §2, "Finite
measures instead of a semidefinite program":

> "Thus by the finite-tape integration lemma (Appendix A) we can compute the mean of the vector
> `Φ` of all Gram entries on a single record, set to zero off the piece, also conditional on a
> prescribed nominal prefix: fix that prefix and generate the suffix by its original transitions.
> If `Φ` has dimension `D`, successively choose records to keep the squared norm of the centered
> partial sum small. At each step minimize its inner product with the next vector by conditional
> expectations, first fixing the path one slot at a time, then the conditionally independent
> seeds. Only the linear form is minimized; … even allowing additive one in each inner-product
> comparison with the unconditional mean."

This file is deliverable (a): one step of that construction, the derandomized choice of a single
record keeping a real linear form `f` at most its mean, plus the oracle errors.

## Model

* A finite record space `Ω` with nonnegative weights `w` (a record law; positive total mass).
* Decisions are made by fixing, one at a time, the values of *keys* `key 0, key 1, …, key (n-1)`
  (functions `Ω → β`; for seed records: the nominal path positions one slot at a time, then the
  seeds).  A prefix of decisions is a list `L : List β`; its cylinder `cyl key L` is the set of
  records whose first `L.length` keys are the entries of `L`.
* `cmean w f E = (Σ_{ω∈E} w ω f ω) / (Σ_{ω∈E} w ω)` is the conditional mean of `f` on `E`.
* An *oracle* is any function `g : List β → ℝ`; it is `ε`-accurate if
  `|g L − cmean w f (cyl key L)| ≤ ε` for every prefix `L` of length `≤ n` whose cylinder has
  positive weight (the paper's "mean … conditional on a prescribed prefix", computed in the paper by
  Appendix A).

## The algorithm

`mceStep key w g L`: among the values `b` of the next key that occur with positive weight in the
cylinder of `L` (`supVals`), choose one minimizing `g (L ++ [b])`.  `mcePrefix key w g k` is the
list of the first `k` decisions, and `mcePoint key w g n` a record of positive weight in the final
cylinder.  The algorithm reads only the keys, the support of `w` and the oracle `g` — never `f`.

## Main results

* `cmean_le_of_fibers` (averaging): splitting a cylinder by the next key, a value whose
  conditional mean is within `δ` of every other value's has conditional mean `≤` the cylinder's
  plus `δ`.
* `mcePrefix_spec`: every decision keeps positive weight, and after `k ≤ n` decisions the
  conditional mean is at most the unconditional mean plus `2 k ε`.
* `mcePoint_spec` (**the method of conditional expectations**): if the `n` keys determine the
  record on the support of `w`, then `mcePoint` has positive weight and
  `f (mcePoint) ≤ cmean w f univ + 2 n ε`.
* `cmean_sum_mul`: conditional means are linear, so an entrywise oracle for a vector `Φ` gives an
  oracle for every linear form `Σ_A c_A Φ_A` with accuracy `Σ_A |c_A| η`.

## Deviations

* The paper's oracle compares conditional means "within additive one"; here the oracle accuracy
  `ε` is arbitrary and the bound `2 n ε` is explicit (two oracle errors per decision).
* Decisions are fixed in the order of an arbitrary key sequence; that the paper's order (path
  first, then seeds) makes the oracle computable by Appendix A is not used here (no cost model).
* Real arithmetic; choices of minimizers use `Classical.choose` (comparisons of reals are not
  computable in Lean), as in `Integration/Greedy.lean`.
-/

noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace CriticalCounting.Gram

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]

/-! ### Cylinders and conditional means -/

/-- The cylinder of a prefix `L`: the records whose keys `0, …, L.length - 1` are the entries of
`L`. -/
def cyl (key : ℕ → Ω → β) (L : List β) : Finset Ω :=
  univ.filter fun ω => ∀ i (h : i < L.length), key i ω = L[i]

/-- The weight of a set of records. -/
def wsum (w : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, w ω

/-- The weighted integral of `f` over a set of records. -/
def isum (w f : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, w ω * f ω

/-- The conditional mean of `f` on `E` (`0` if `E` has weight `0`). -/
def cmean (w f : Ω → ℝ) (E : Finset Ω) : ℝ := isum w f E / wsum w E

/-- The values of key `k` occurring with positive weight in `E`. -/
def supVals (key : ℕ → Ω → β) (w : Ω → ℝ) (k : ℕ) (E : Finset Ω) : Finset β :=
  (E.filter fun ω => 0 < w ω).image (key k)

variable {key : ℕ → Ω → β} {w f : Ω → ℝ}

lemma mem_cyl {L : List β} {ω : Ω} :
    ω ∈ cyl key L ↔ ∀ i (h : i < L.length), key i ω = L[i] := by
  simp [cyl]

lemma cyl_nil (key : ℕ → Ω → β) : cyl key ([] : List β) = univ := by
  ext ω; simp [cyl]

lemma cyl_append (key : ℕ → Ω → β) (L : List β) (b : β) :
    cyl key (L ++ [b]) = (cyl key L).filter (fun ω => key L.length ω = b) := by
  ext ω
  simp only [mem_filter, mem_cyl, List.length_append, List.length_singleton]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by omega)
      rwa [List.getElem_append_left hi] at this
    · have := h L.length (by omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i L.length with h | h
    · rw [List.getElem_append_left h]; exact h1 i h
    · have hi' : i = L.length := by omega
      subst hi'
      simpa using h2

lemma wsum_eq_isum (w : Ω → ℝ) (E : Finset Ω) : wsum w E = isum w (fun _ => 1) E := by
  simp [wsum, isum]

lemma wsum_nonneg (hw : ∀ ω, 0 ≤ w ω) (E : Finset Ω) : 0 ≤ wsum w E :=
  Finset.sum_nonneg fun ω _ => hw ω

/-- A set of positive weight contains a record of positive weight. -/
lemma exists_pos_of_wsum_pos {E : Finset Ω} (hE : 0 < wsum w E) : ∃ ω ∈ E, 0 < w ω := by
  by_contra h
  push Not at h
  have : wsum w E ≤ 0 := Finset.sum_nonpos fun ω hω => h ω hω
  linarith

lemma supVals_nonempty {k : ℕ} {E : Finset Ω} (hE : 0 < wsum w E) :
    (supVals key w k E).Nonempty := by
  obtain ⟨ω, hω, hw⟩ := exists_pos_of_wsum_pos hE
  exact ⟨key k ω, mem_image_of_mem _ (mem_filter.mpr ⟨hω, hw⟩)⟩

lemma wsum_fiber_pos (hw : ∀ ω, 0 ≤ w ω) {k : ℕ} {E : Finset Ω} {b : β}
    (hb : b ∈ supVals key w k E) : 0 < wsum w (E.filter fun ω => key k ω = b) := by
  obtain ⟨ω, hω, rfl⟩ := mem_image.mp hb
  have hω' := mem_filter.mp hω
  have hmem : ω ∈ E.filter fun ω' => key k ω' = key k ω := mem_filter.mpr ⟨hω'.1, rfl⟩
  exact lt_of_lt_of_le hω'.2
    (Finset.single_le_sum (f := w) (fun ω' _ => hw ω') hmem)

/-- Records of weight `0` do not contribute. -/
lemma isum_filter_pos (hw : ∀ ω, 0 ≤ w ω) (f : Ω → ℝ) (E : Finset Ω) :
    isum w f (E.filter fun ω => 0 < w ω) = isum w f E := by
  unfold isum
  refine Finset.sum_filter_of_ne fun ω _ h => ?_
  rcases (hw ω).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (by rw [← h', zero_mul]) h

/-- **Splitting by the next key.** -/
lemma isum_eq_sum_fibers (hw : ∀ ω, 0 ≤ w ω) (f : Ω → ℝ) (k : ℕ) (E : Finset Ω) :
    isum w f E = ∑ b ∈ supVals key w k E, isum w f (E.filter fun ω => key k ω = b) := by
  rw [← isum_filter_pos hw f E]
  unfold isum supVals
  rw [← Finset.sum_fiberwise_of_maps_to (g := key k)
    (fun ω hω => mem_image_of_mem (key k) hω)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := isum_filter_pos hw f (E.filter fun ω => key k ω = b)
  unfold isum at h
  rw [← h, Finset.filter_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter]
  tauto

/-- **Averaging over the next key.** If the value `b₀` has conditional mean within `δ` of the
conditional mean of every value occurring with positive weight, then its conditional mean is at
most the conditional mean of the whole set plus `δ`. -/
lemma cmean_le_of_fibers (hw : ∀ ω, 0 ≤ w ω) {k : ℕ} {E : Finset Ω} (hE : 0 < wsum w E)
    {b₀ : β} {δ : ℝ}
    (hb : ∀ b ∈ supVals key w k E, cmean w f (E.filter fun ω => key k ω = b₀)
      ≤ cmean w f (E.filter fun ω => key k ω = b) + δ) :
    cmean w f (E.filter fun ω => key k ω = b₀) ≤ cmean w f E + δ := by
  set c := cmean w f (E.filter fun ω => key k ω = b₀)
  have hI := isum_eq_sum_fibers (key := key) hw f k E
  have hW := isum_eq_sum_fibers (key := key) hw (fun _ => 1) k E
  rw [← wsum_eq_isum] at hW
  simp only [← wsum_eq_isum] at hW
  have hfib : ∀ b ∈ supVals key w k E,
      (c - δ) * wsum w (E.filter fun ω => key k ω = b)
        ≤ isum w f (E.filter fun ω => key k ω = b) := by
    intro b hb'
    have hpos := wsum_fiber_pos hw hb'
    have hcm : isum w f (E.filter fun ω => key k ω = b)
        = cmean w f (E.filter fun ω => key k ω = b) * wsum w (E.filter fun ω => key k ω = b) := by
      unfold cmean; field_simp
    rw [hcm]
    exact mul_le_mul_of_nonneg_right (by linarith [hb b hb']) hpos.le
  have hsum : (c - δ) * wsum w E ≤ isum w f E := by
    rw [hW, hI, Finset.mul_sum]
    exact Finset.sum_le_sum hfib
  have : c - δ ≤ cmean w f E := by
    unfold cmean
    rw [le_div_iff₀ hE]
    exact hsum
  linarith

/-- Conditional means are linear in the function. -/
lemma cmean_sum_mul {κ : Type*} [Fintype κ] (c : κ → ℝ) (F : κ → Ω → ℝ) (E : Finset Ω) :
    cmean w (fun ω => ∑ A, c A * F A ω) E = ∑ A, c A * cmean w (F A) E := by
  unfold cmean isum
  have h : ∑ ω ∈ E, w ω * ∑ A, c A * F A ω = ∑ A, c A * ∑ ω ∈ E, w ω * F A ω := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun ω _ => ?_
    ring
  simp only
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [mul_div_assoc]

/-- For a probability weight the conditional mean on everything is the mean. -/
lemma cmean_univ_of_sum_one (hw1 : ∑ ω, w ω = 1) (f : Ω → ℝ) :
    cmean w f univ = ∑ ω, w ω * f ω := by
  unfold cmean isum wsum
  rw [hw1, div_one]

/-- An entrywise oracle for a vector of functions gives an oracle for each linear form. -/
lemma abs_linear_oracle_sub_le {κ : Type*} [Fintype κ] (c : κ → ℝ) (F : κ → Ω → ℝ)
    (E : Finset Ω) (o : κ → ℝ) {η : ℝ} (ho : ∀ A, |o A - cmean w (F A) E| ≤ η) :
    |∑ A, c A * o A - cmean w (fun ω => ∑ A, c A * F A ω) E| ≤ (∑ A, |c A|) * η := by
  rw [cmean_sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ho A) (abs_nonneg _)

/-! ### The algorithm -/

variable [Nonempty β]

/-- One decision: among the values of the next key occurring with positive weight in the current
cylinder, one minimizing the oracle value of the extended prefix. -/
def mceStep (key : ℕ → Ω → β) (w : Ω → ℝ) (g : List β → ℝ) (L : List β) : β :=
  if h : (supVals key w L.length (cyl key L)).Nonempty then
    Classical.choose ((supVals key w L.length (cyl key L)).exists_min_image
      (fun b => g (L ++ [b])) h)
  else Classical.arbitrary β

lemma mceStep_spec (g : List β → ℝ) (L : List β)
    (h : (supVals key w L.length (cyl key L)).Nonempty) :
    mceStep key w g L ∈ supVals key w L.length (cyl key L) ∧
      ∀ b ∈ supVals key w L.length (cyl key L), g (L ++ [mceStep key w g L]) ≤ g (L ++ [b]) := by
  have hs := Classical.choose_spec ((supVals key w L.length (cyl key L)).exists_min_image
      (fun b => g (L ++ [b])) h)
  unfold mceStep
  rw [dif_pos h]
  exact ⟨hs.1, hs.2⟩

/-- The first `k` decisions. -/
def mcePrefix (key : ℕ → Ω → β) (w : Ω → ℝ) (g : List β → ℝ) : ℕ → List β
  | 0 => []
  | k + 1 => mcePrefix key w g k ++ [mceStep key w g (mcePrefix key w g k)]

lemma length_mcePrefix (g : List β → ℝ) (k : ℕ) : (mcePrefix key w g k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mcePrefix, ih]

/-- **Decisions keep positive weight, and each costs at most two oracle errors.** -/
theorem mcePrefix_spec (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∑ ω, w ω) {g : List β → ℝ} {ε : ℝ}
    {n : ℕ} (hg : ∀ L : List β, L.length ≤ n → 0 < wsum w (cyl key L) →
      |g L - cmean w f (cyl key L)| ≤ ε) :
    ∀ k ≤ n, 0 < wsum w (cyl key (mcePrefix key w g k)) ∧
      cmean w f (cyl key (mcePrefix key w g k)) ≤ cmean w f univ + 2 * k * ε := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [mcePrefix, cyl_nil, Nat.cast_zero, mul_zero, zero_mul, add_zero, le_refl,
      and_true]
    exact hpos
  | succ k ih =>
    intro hk
    obtain ⟨hL, hLm⟩ := ih (by omega)
    set L := mcePrefix key w g k with hLdef
    have hlen : L.length = k := length_mcePrefix g k
    have hne : (supVals key w L.length (cyl key L)).Nonempty := supVals_nonempty hL
    obtain ⟨hmem, hmin⟩ := mceStep_spec g L hne
    set b₀ := mceStep key w g L
    have hpre : mcePrefix key w g (k + 1) = L ++ [b₀] := rfl
    rw [hpre, cyl_append]
    have hpos₀ := wsum_fiber_pos hw hmem
    refine ⟨hpos₀, ?_⟩
    have hacc : ∀ b ∈ supVals key w L.length (cyl key L),
        |g (L ++ [b]) - cmean w f ((cyl key L).filter fun ω => key L.length ω = b)| ≤ ε := by
      intro b hb
      have := hg (L ++ [b]) (by simp [hlen]; omega)
        (by rw [cyl_append]; exact wsum_fiber_pos hw hb)
      rwa [cyl_append] at this
    have hcmp : ∀ b ∈ supVals key w L.length (cyl key L),
        cmean w f ((cyl key L).filter fun ω => key L.length ω = b₀)
          ≤ cmean w f ((cyl key L).filter fun ω => key L.length ω = b) + 2 * ε := by
      intro b hb
      have h1 := abs_le.mp (hacc b₀ hmem)
      have h2 := abs_le.mp (hacc b hb)
      have h3 := hmin b hb
      linarith [h1.1, h2.2]
    have := cmean_le_of_fibers hw hL hcmp
    push_cast
    linarith

variable [Nonempty Ω]

/-- The chosen record: a record of positive weight in the cylinder of the `n` decisions. -/
def mcePoint (key : ℕ → Ω → β) (w : Ω → ℝ) (g : List β → ℝ) (n : ℕ) : Ω :=
  if h : ∃ ω, ω ∈ cyl key (mcePrefix key w g n) ∧ 0 < w ω then Classical.choose h
  else Classical.arbitrary Ω

/-- **The method of conditional expectations** (deliverable (a)). If the first `n` keys determine
the record on the support of `w` and the oracle `g` is `ε`-accurate for the conditional means of
`f` on the cylinders of prefixes of length `≤ n`, then the chosen record has positive weight and
`f (mcePoint) ≤ cmean w f univ + 2 n ε`. -/
theorem mcePoint_spec (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∑ ω, w ω) {g : List β → ℝ} {ε : ℝ}
    {n : ℕ} (hg : ∀ L : List β, L.length ≤ n → 0 < wsum w (cyl key L) →
      |g L - cmean w f (cyl key L)| ≤ ε)
    (hsep : ∀ ω ω', 0 < w ω → 0 < w ω' → (∀ i < n, key i ω = key i ω') → ω = ω') :
    0 < w (mcePoint key w g n) ∧ f (mcePoint key w g n) ≤ cmean w f univ + 2 * n * ε := by
  obtain ⟨hC, hCm⟩ := mcePrefix_spec hw hpos hg n le_rfl
  set C := cyl key (mcePrefix key w g n)
  have hex : ∃ ω, ω ∈ C ∧ 0 < w ω := by
    obtain ⟨ω, hω, h⟩ := exists_pos_of_wsum_pos hC
    exact ⟨ω, hω, h⟩
  have hpt : mcePoint key w g n = Classical.choose hex := by
    unfold mcePoint; rw [dif_pos hex]
  obtain ⟨hω₀C, hω₀⟩ := Classical.choose_spec hex
  set ω₀ := Classical.choose hex
  rw [hpt]
  refine ⟨hω₀, ?_⟩
  have hlen : (mcePrefix key w g n).length = n := length_mcePrefix g n
  have hzero : ∀ ω ∈ C, ω ≠ ω₀ → w ω = 0 := by
    intro ω hω hne
    rcases (hw ω).lt_or_eq with h | h
    · exfalso
      refine hne (hsep ω ω₀ h hω₀ fun i hi => ?_)
      have h1 := mem_cyl.mp hω i (by omega)
      have h2 := mem_cyl.mp hω₀C i (by omega)
      rw [h1, h2]
    · exact h.symm
  have hI : isum w f C = w ω₀ * f ω₀ := by
    unfold isum
    refine Finset.sum_eq_single ω₀ (fun ω hω hne => ?_) (fun h => absurd hω₀C h)
    rw [hzero ω hω hne, zero_mul]
  have hW : wsum w C = w ω₀ := by
    unfold wsum
    exact Finset.sum_eq_single ω₀ (fun ω hω hne => hzero ω hω hne) (fun h => absurd hω₀C h)
  have hm : cmean w f C = f ω₀ := by
    unfold cmean
    rw [hI, hW]
    field_simp
  rw [← hm]
  exact hCm

end CriticalCounting.Gram
