import CriticalCounting.Walks.HardCore.SampleRun
import CriticalCounting.Walks.HardCore.SampleList
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin

/-!
# Walks/HardCore/SampleGram: the prefix vectors and the Gram matrix (3.7)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §3.1,
"Computing the sample" (`paper/critical-counting-walks.tex` l. 257–268):

> Here is the vector used at depth `s ≤ t` for a live prefix `P` ending at the fixed dart. Let
> `D_P` contain the initial predecessor and all erasures through the departure just before `s`.
> Use the nominal random suffix from the current dart through time `t`. For each
> `R ⊆ {0, …, s}` of size at most `k` and each `I ⊆ {1, …, d}` take the coordinate vector of the
> tuple `P|_R`, multiplied by the two indicators below.
> 1. the suffix makes all its moves and no later arrival is in `D_P`,
> 2. the requested final slots in `I` exist and their endpoints avoid `D_P`.
> Use the sum of squared `L²` norms over `(R, I)` divided by `J_0 = 2^d B_k(H+1)` as squared
> norm. Thus norms are at most one. Give dead prefixes the zero vector.
>
> For two live prefixes agreeing in `m` positions, put `D' = D_P ∪ D_{P'}`. Their Gram entry is
>   `(B_k(m)/J_0) E[1_{A(D')} 2^{b(a_t, D')}]`,                                           (3.7)
> where `b(a_t, D')` counts available slots at the final dart `a_t` ignoring all erasures except
> `D'`. The event `A(D')` tests the suffix against missing moves and `D'`. This is one Markov
> product with forbidden vertices and a terminal weight.

## The Hilbert space

For a depth `s`, a suffix length `r = t − s` and a dart `a` (the current dart of the list), the
space is `EuclideanSpace ℝ (Pat V d s × Finset (Fin d) × Word d r)`: a pair `(R, P|_R)` is a
pattern `c` (a cylinder index of `Walks/HardCore/Cyl.lean`, whose specified positions are `R`),
`I` a set of slots, and the last factor the nominal suffix (uniform weight `d^{-r}`).  For a live
prefix `w` with alive set `S` (the complement of `D_P`):

  `vec w (c, I, ω) = [order c ≤ k] · √(d^{-r}/J₀) · cyl c w · indW S a I ω`,

where `indW S a I ω = 1` iff the nominal walk from `a` along `ω` makes all its moves with every
arrival in `S` (indicator 1) and every slot `i ∈ I` at its final dart exists and leads into `S`
(indicator 2).  Dead prefixes get `0`.

## Main results

* `markovC` (computable): the forward Markov product over darts with merging of equal darts,
  killed outside `S`, with terminal weight `2^{b(e, S)}`; `markovC_eq`: under `PortInj P` it is
  `markov P S a r = E_ω[1_{A} 2^{b(a_r, S)}]` (sum over the `d^r` suffix words).
* `gramC` (computable): the Gram entry (3.7), `B_k(m)/J₀ · markovC (S_w ∩ S_{w'}) a r`, or `0`
  if a prefix is dead.
* `inner_vec` and **`gramC_eq` ((3.7))**: `(gramC w w' : ℝ) = ⟪vec w, vec w'⟫`.
* `norm_vec_le`: `‖vec w‖ ≤ 1` whenever `B_k(s + 1) 2^d ≤ J₀` (in particular for
  `J₀ = 2^d B_k(H + 1)` and `s ≤ H`, `norm_vec_le_J0`).
* `inner_vec_uvec`: inner products with the test vectors `uvec c I h` (one coordinate pattern and
  slot set, an arbitrary suffix function `h`), and `norm_uvec_le`.
* (in `SampleSize.lean`: `gramC_den`, `gramC · J₀ · d^r` is a natural number when `J₀` is, the
  common scale of the reference implementation.)

## Deviations

* `D' = D_P ∪ D_{P'}` is encoded by the intersection of the alive sets.
* `B_k(m)`: `m` counts the agreeing positions among `0, …, s` (`agree`, `Cyl.lean`); for live
  prefixes this is the paper's `m`.
* The paper indexes the coordinates by `R` and the tuple `P|_R`; we index them by patterns of order
  `≤ k`, which is the same set (a pattern is a set `R` with an assignment on `R`).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.HardCore

open Finset Real CriticalCounting
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

namespace Sample

/-! ### List sums -/

lemma sum_map_flatMap {γ δ M : Type*} [AddCommMonoid M] (L : List γ) (F : γ → List δ)
    (h : δ → M) : ((L.flatMap F).map h).sum = (L.map fun x => ((F x).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.flatMap_cons, ih]

lemma sum_map_filterMap {γ δ M : Type*} [AddCommMonoid M] (L : List γ) (o : γ → Option δ)
    (h : δ → M) : ((L.filterMap o).map h).sum = (L.map fun x => (o x).elim 0 h).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.filterMap_cons]
    rcases hx : o x with _ | y
    · simp [ih, hx]
    · simp [ih, hx]

lemma sum_finRange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

/-- Merge equal keys by adding their rational weights. -/
def mergeQ {α : Type*} [DecidableEq α] (l : List (α × ℚ)) : List (α × ℚ) :=
  (groupK l).map fun aL => (aL.1, aL.2.sum)

lemma sum_mergeQ {α : Type*} [DecidableEq α] (l : List (α × ℚ)) (g : α → ℝ) :
    ((mergeQ l).map fun p => (p.2 : ℝ) * g p.1).sum = (l.map fun p => (p.2 : ℝ) * g p.1).sum := by
  have := sum_groupK l (fun a (x : ℚ) => (x : ℝ) * g a)
  rw [← this, mergeQ, List.map_map]
  congr 1
  refine List.map_congr_left fun aL _ => ?_
  simp [Rat.cast_list_sum, List.sum_map_mul_right]

variable (P : PortNumbering G d)

/-! ### The Markov product -/

/-- The number of available slots at `e` (existing, leading into `S`). -/
noncomputable def bcnt (S : Finset V) (e : Dart V d) : ℕ := #{i : Fin d | (stepS P S i e).isSome}

/-- Computable `bcnt`. -/
def bcntC (S : Finset V) (e : Dart V d) : ℕ := #{i : Fin d | (stepC P S i e).isSome}

lemma bcntC_eq (hP : PortInj P) (S : Finset V) (e : Dart V d) : bcntC P S e = bcnt P S e := by
  simp [bcntC, bcnt, stepC_eq P hP]

/-- `E_ω[1_{A(S)} 2^{b(a_r, S)}]` over the uniform suffix `ω` of length `r` from the dart `a`. -/
noncomputable def markov (S : Finset V) (a : Dart V d) (r : ℕ) : ℝ :=
  ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * (walkS P S a r ω).elim 0 fun e => (2 : ℝ) ^ bcnt P S e

/-- One step of the forward Markov product: move every weighted dart through every slot that
exists and leads into `S`, with weight `1/d`, and merge equal darts. -/
def mstep (S : Finset V) (row : List (Dart V d × ℚ)) : List (Dart V d × ℚ) :=
  mergeQ (row.flatMap fun ex =>
    (List.finRange d).filterMap fun k => (stepC P S k ex.1).map fun c => (c, ex.2 / d))

/-- The (sparse) law of the killed nominal walk after `r` steps. -/
def mrow (S : Finset V) (a : Dart V d) : ℕ → List (Dart V d × ℚ)
  | 0 => [(a, 1)]
  | r + 1 => mstep P S (mrow S a r)

/-- **The Markov product of (3.7)** (computable): `∑_e P(walk ends at e) 2^{b(e, S)}`. -/
def markovC (S : Finset V) (a : Dart V d) (r : ℕ) : ℚ :=
  ((mrow P S a r).map fun ex => ex.2 * 2 ^ bcntC P S ex.1).sum

theorem mrow_sum (hP : PortInj P) (S : Finset V) (a : Dart V d) :
    ∀ (r : ℕ) (g : Dart V d → ℝ), ((mrow P S a r).map fun ex => (ex.2 : ℝ) * g ex.1).sum
      = ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * (walkS P S a r ω).elim 0 g
  | 0, g => by simp [mrow, walkS]
  | r + 1, g => by
    set g' : Dart V d → ℝ := fun e => (d : ℝ)⁻¹ * ∑ k : Fin d, (stepS P S k e).elim 0 g with hg'
    have h1 : ((mrow P S a (r + 1)).map fun ex => (ex.2 : ℝ) * g ex.1).sum
        = ((mrow P S a r).map fun ex => (ex.2 : ℝ) * g' ex.1).sum := by
      simp only [mrow, mstep]
      rw [sum_mergeQ, sum_map_flatMap]
      congr 1
      refine List.map_congr_left fun ex _ => ?_
      rw [sum_map_filterMap, sum_finRange, stepC_eq P hP]
      show _ = (ex.2 : ℝ) * ((d : ℝ)⁻¹ * ∑ k : Fin d, (stepS P S k ex.1).elim 0 g)
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rcases stepS P S k ex.1 with _ | c
      · simp
      · simp only [Option.map_some, Option.elim_some]
        push_cast
        ring
    rw [h1, mrow_sum hP S a r g', ← sum_snoc]
    refine sum_congr rfl fun ω _ => ?_
    simp only [walkS_snoc]
    rcases walkS P S a r ω with _ | e
    · simp
    · simp only [hg', Option.elim_some, Option.bind_some, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring

theorem markovC_eq (hP : PortInj P) (S : Finset V) (a : Dart V d) (r : ℕ) :
    (markovC P S a r : ℝ) = markov P S a r := by
  unfold markovC markov
  rw [Rat.cast_list_sum, List.map_map]
  have := mrow_sum P hP S a r (fun e => (2 : ℝ) ^ bcnt P S e)
  rw [← this]
  congr 1
  refine List.map_congr_left fun ex _ => ?_
  simp [bcntC_eq P hP]

lemma sum_inv_pow_le (r : ℕ) : ∑ _ω : Word d r, ((d : ℝ)⁻¹) ^ r ≤ 1 := by
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  apply pow_le_one₀ (by positivity)
  rcases Nat.eq_zero_or_pos d with h | h
  · simp [h]
  · rw [mul_inv_cancel₀ (by exact_mod_cast h.ne')]

lemma markov_nonneg (S : Finset V) (a : Dart V d) (r : ℕ) : 0 ≤ markov P S a r := by
  unfold markov
  refine sum_nonneg fun ω _ => mul_nonneg (by positivity) ?_
  rcases walkS P S a r ω with _ | e <;> simp

lemma markov_le (S : Finset V) (a : Dart V d) (r : ℕ) : markov P S a r ≤ 2 ^ d := by
  unfold markov
  calc ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * (walkS P S a r ω).elim 0 (fun e => (2 : ℝ) ^ bcnt P S e)
      ≤ ∑ _ω : Word d r, ((d : ℝ)⁻¹) ^ r * 2 ^ d := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases walkS P S a r ω with _ | e
        · simp
        · simp only [Option.elim_some]
          apply pow_le_pow_right₀ (by norm_num)
          calc bcnt P S e ≤ #(univ : Finset (Fin d)) := card_le_card (filter_subset _ _)
            _ = d := by simp
    _ = (∑ _ω : Word d r, ((d : ℝ)⁻¹) ^ r) * 2 ^ d := by rw [sum_mul]
    _ ≤ 1 * 2 ^ d := mul_le_mul_of_nonneg_right (sum_inv_pow_le r) (by positivity)
    _ = 2 ^ d := one_mul _

/-! ### The indicators and the vectors -/

/-- Indicators 1 and 2: the nominal walk from `a` along `ω` makes all its moves with arrivals in
`S`, and every slot of `I` at its final dart exists and leads into `S`. -/
noncomputable def indW (S : Finset V) (a : Dart V d) {r : ℕ} (I : Finset (Fin d))
    (ω : Word d r) : ℝ :=
  (walkS P S a r ω).elim 0 fun e => if ∀ i ∈ I, (stepS P S i e).isSome then 1 else 0

lemma indW_mul (S S' : Finset V) (a : Dart V d) {r : ℕ} (I : Finset (Fin d)) (ω : Word d r) :
    indW P S a I ω * indW P S' a I ω = indW P (S ∩ S') a I ω := by
  unfold indW
  rw [walkS_inter]
  obtain ⟨o, ho⟩ : ∃ o, walkS P S a r ω = o := ⟨_, rfl⟩
  obtain ⟨o', ho'⟩ : ∃ o', walkS P S' a r ω = o' := ⟨_, rfl⟩
  rcases o with _ | e
  · simp [ho]
  rcases o' with _ | e'
  · simp [ho, ho']
  have he : e = e' := Option.some_injective _
    ((walkS_univ_of_eq_some P ho).symm.trans (walkS_univ_of_eq_some P ho'))
  subst he
  simp only [ho, ho', Option.bind_some, Option.isSome_some, if_true, Option.elim_some]
  have key : ∀ i, (stepS P (S ∩ S') i e).isSome
      = ((stepS P S i e).isSome && (stepS P S' i e).isSome) := by
    intro i
    rw [stepS_inter]
    unfold stepS
    rcases nom P e i with _ | c
    · simp
    · by_cases h1 : c.1 ∈ S <;> by_cases h2 : c.1 ∈ S' <;> simp [h1, h2]
  simp only [key, Bool.and_eq_true]
  have hc : (∀ i ∈ I, (stepS P S i e).isSome = true ∧ (stepS P S' i e).isSome = true) ↔
      ((∀ i ∈ I, (stepS P S i e).isSome = true) ∧ ∀ i ∈ I, (stepS P S' i e).isSome = true) :=
    ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
  simp only [hc]
  by_cases h1 : ∀ i ∈ I, (stepS P S i e).isSome = true
  · by_cases h2 : ∀ i ∈ I, (stepS P S' i e).isSome = true
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul]
    · rw [if_neg h2, if_neg (show ¬((∀ i ∈ I, (stepS P S i e).isSome = true) ∧
        ∀ i ∈ I, (stepS P S' i e).isSome = true) from fun h => h2 h.2), mul_zero]
  · rw [if_neg h1, if_neg (show ¬((∀ i ∈ I, (stepS P S i e).isSome = true) ∧
        ∀ i ∈ I, (stepS P S' i e).isSome = true) from fun h => h1 h.1), zero_mul]

lemma indW_sq (S : Finset V) (a : Dart V d) {r : ℕ} (I : Finset (Fin d)) (ω : Word d r) :
    indW P S a I ω * indW P S a I ω = indW P S a I ω := by
  rw [indW_mul, inter_self]

lemma indW_nonneg (S : Finset V) (a : Dart V d) {r : ℕ} (I : Finset (Fin d)) (ω : Word d r) :
    0 ≤ indW P S a I ω := by
  unfold indW
  rcases walkS P S a r ω with _ | e
  · simp
  · simp only [Option.elim_some]; split_ifs <;> norm_num

lemma sum_subsets_ind (p : Fin d → Prop) [DecidablePred p] :
    ∑ I : Finset (Fin d), (if ∀ i ∈ I, p i then (1 : ℝ) else 0) = 2 ^ #{i | p i} := by
  rw [Finset.sum_boole]
  have : ({I : Finset (Fin d) | ∀ i ∈ I, p i} : Finset (Finset (Fin d)))
      = (univ.filter p).powerset := by
    ext I
    simp [subset_iff]
  rw [this, card_powerset]
  push_cast
  ring

lemma sum_indW (S : Finset V) (a : Dart V d) {r : ℕ} (ω : Word d r) :
    ∑ I : Finset (Fin d), indW P S a I ω
      = (walkS P S a r ω).elim 0 fun e => (2 : ℝ) ^ bcnt P S e := by
  unfold indW
  rcases walkS P S a r ω with _ | e
  · simp
  · simp only [Option.elim_some]
    rw [sum_subsets_ind]
    rfl

/-- The index set of the Hilbert space at depth `s` and suffix length `r`. -/
abbrev Idx (V : Type*) (d s r : ℕ) := Pat V d s × Finset (Fin d) × Word d r

/-- The (unnormalised) coordinates of the vector of a prefix. -/
noncomputable def vecF (s0 : HState V d) (k : ℕ) (J0 : ℝ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (w : Word d s) (p : Idx V d s r) : ℝ :=
  (P.runF s0 s w).elim 0 fun st =>
    if order p.1 ≤ k then √(((d : ℝ)⁻¹) ^ r / J0) * (cyl P s0 p.1 w * indW P st.S a p.2.1 p.2.2)
    else 0

/-- **The vector of a prefix** in `EuclideanSpace ℝ (Pat × Finset (Fin d) × Word d r)`. -/
noncomputable def vec (s0 : HState V d) (k : ℕ) (J0 : ℝ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (w : Word d s) : EuclideanSpace ℝ (Idx V d s r) :=
  WithLp.toLp 2 (vecF P s0 k J0 a r w)

lemma inner_toLp_eq {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    ⟪(WithLp.toLp 2 f : EuclideanSpace ℝ ι), WithLp.toLp 2 g⟫ = ∑ i, f i * g i := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma vec_of_none (s0 : HState V d) (k : ℕ) (J0 : ℝ) (a : Dart V d) (r : ℕ) {s : ℕ}
    {w : Word d s} (hw : P.runF s0 s w = none) : vec P s0 k J0 a r w = 0 := by
  unfold vec vecF
  rw [hw]
  rfl

/-- The kernel sum over patterns of order `≤ k`. -/
lemma sum_order_cyl (s0 : HState V d) (k : ℕ) {s : ℕ} (w w' : Word d s) :
    ∑ c : Pat V d s, (if order c ≤ k then cyl P s0 c w * cyl P s0 c w' else 0)
      = (Bker k #(agree P s0 w w') : ℝ) := by
  rw [← kernel P s0 k w w', sum_filter]

/-- **The Gram entry (3.7)** as an inner product: for live prefixes with alive sets `S, S'`,
`⟪vec w, vec w'⟫ = B_k(m)/J₀ · markov (S ∩ S') a r`. -/
theorem inner_vec (s0 : HState V d) (k : ℕ) {J0 : ℝ} (hJ : 0 < J0) (a : Dart V d) (r : ℕ)
    {s : ℕ} {w w' : Word d s} {st st' : HState V d} (hw : P.runF s0 s w = some st)
    (hw' : P.runF s0 s w' = some st') :
    ⟪vec P s0 k J0 a r w, vec P s0 k J0 a r w'⟫
      = (Bker k #(agree P s0 w w') : ℝ) / J0 * markov P (st.S ∩ st'.S) a r := by
  unfold vec
  rw [inner_toLp_eq]
  set q : ℝ := ((d : ℝ)⁻¹) ^ r / J0 with hq
  have hq0 : 0 ≤ q := by positivity
  have hpt : ∀ p : Idx V d s r, vecF P s0 k J0 a r w p * vecF P s0 k J0 a r w' p
      = (if order p.1 ≤ k then cyl P s0 p.1 w * cyl P s0 p.1 w' else 0)
        * (q * indW P (st.S ∩ st'.S) a p.2.1 p.2.2) := by
    intro p
    simp only [vecF, hw, hw', Option.elim_some]
    split_ifs
    · rw [← indW_mul]
      have := Real.mul_self_sqrt hq0
      calc √q * (cyl P s0 p.1 w * indW P st.S a p.2.1 p.2.2)
            * (√q * (cyl P s0 p.1 w' * indW P st'.S a p.2.1 p.2.2))
          = (√q * √q) * (cyl P s0 p.1 w * cyl P s0 p.1 w'
              * (indW P st.S a p.2.1 p.2.2 * indW P st'.S a p.2.1 p.2.2)) := by ring
        _ = _ := by rw [this]; ring
    · simp
  rw [sum_congr rfl fun p _ => hpt p, Fintype.sum_prod_type]
  dsimp only
  have hsplit : ∀ (f : Pat V d s → ℝ) (g : Finset (Fin d) × Word d r → ℝ),
      ∑ x, ∑ y, f x * g y = (∑ x, f x) * ∑ y, g y := fun f g => by rw [sum_mul_sum]
  rw [hsplit (fun c => if order c ≤ k then cyl P s0 c w * cyl P s0 c w' else 0)
    (fun y => q * indW P (st.S ∩ st'.S) a y.1 y.2), sum_order_cyl]
  have hy : ∑ y : Finset (Fin d) × Word d r, q * indW P (st.S ∩ st'.S) a y.1 y.2
      = markov P (st.S ∩ st'.S) a r / J0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    unfold markov
    rw [sum_div]
    refine sum_congr rfl fun ω _ => ?_
    rw [← mul_sum, sum_indW, hq]
    ring
  rw [hy]
  ring

lemma inner_vec_of_none (s0 : HState V d) (k : ℕ) (J0 : ℝ) (a : Dart V d) (r : ℕ) {s : ℕ}
    {w w' : Word d s} (h : P.runF s0 s w = none ∨ P.runF s0 s w' = none) :
    ⟪vec P s0 k J0 a r w, vec P s0 k J0 a r w'⟫ = 0 := by
  rcases h with h | h
  · rw [vec_of_none P s0 k J0 a r h, inner_zero_left]
  · rw [vec_of_none P s0 k J0 a r h, inner_zero_right]

/-! ### The computable Gram matrix -/

/-- **The Gram entry (3.7)** (computable): `B_k(m)/J₀ · E[1_{A(D')} 2^{b(a_t, D')}]`, zero if a
prefix is dead.  `a` is the current dart of the list and `r = t − s` the suffix length. -/
def gramC (s0 : HState V d) (k : ℕ) (J0 : ℚ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (w w' : Word d s) : ℚ :=
  match runC P s0 s w, runC P s0 s w' with
  | some st, some st' => (Bker k (agreeC P s0 w w') : ℚ) / J0 * markovC P (st.S ∩ st'.S) a r
  | _, _ => 0

/-- **(3.7)**: the computable Gram entry is the inner product of the prefix vectors. -/
theorem gramC_eq (hP : PortInj P) (s0 : HState V d) (k : ℕ) {J0 : ℚ} (hJ : 0 < J0)
    (a : Dart V d) (r : ℕ) {s : ℕ} (w w' : Word d s) :
    (gramC P s0 k J0 a r w w' : ℝ) = ⟪vec P s0 k J0 a r w, vec P s0 k J0 a r w'⟫ := by
  have hJ' : (0 : ℝ) < J0 := by exact_mod_cast hJ
  unfold gramC
  rw [runC_eq P hP, runC_eq P hP]
  rcases hw : P.runF s0 s w with _ | st
  · rw [inner_vec_of_none P s0 k _ a r (Or.inl hw)]; simp
  rcases hw' : P.runF s0 s w' with _ | st'
  · rw [inner_vec_of_none P s0 k _ a r (Or.inr hw')]; simp
  rw [inner_vec P s0 k hJ' a r hw hw', agreeC_eq P hP]
  push_cast
  rw [markovC_eq P hP]

lemma card_agree_le (s0 : HState V d) {s : ℕ} (w w' : Word d s) :
    #(agree P s0 w w') ≤ s + 1 := by
  calc #(agree P s0 w w') ≤ #(univ : Finset (Fin (s + 1))) := card_le_card (filter_subset _ _)
    _ = s + 1 := by simp

lemma Bker_mono (h : ℕ) {m m' : ℕ} (hm : m ≤ m') : Bker h m ≤ Bker h m' := by
  rw [Bker_eq, Bker_eq]
  exact sum_le_sum fun j _ => Nat.choose_le_choose j hm

/-- Prefix vectors have norm at most one when `B_k(s + 1) 2^d ≤ J₀`. -/
theorem norm_vec_le (s0 : HState V d) (k : ℕ) {J0 : ℝ} (hJ : 0 < J0)
    (a : Dart V d) (r : ℕ) {s : ℕ} (hsJ : (Bker k (s + 1) : ℝ) * 2 ^ d ≤ J0) (w : Word d s) :
    ‖vec P s0 k J0 a r w‖ ≤ 1 := by
  rcases hw : P.runF s0 s w with _ | st
  · rw [vec_of_none P s0 k J0 a r hw, norm_zero]; norm_num
  have h2 : ‖vec P s0 k J0 a r w‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_vec P s0 k hJ a r hw hw, inter_self]
    have hB : (Bker k #(agree P s0 w w) : ℝ) ≤ Bker k (s + 1) := by
      exact_mod_cast Bker_mono k (card_agree_le P s0 w w)
    have hm := markov_le P st.S a r
    have hm0 := markov_nonneg P st.S a r
    rw [div_mul_eq_mul_div, div_le_one hJ]
    calc (Bker k #(agree P s0 w w) : ℝ) * markov P st.S a r ≤ Bker k (s + 1) * 2 ^ d :=
          mul_le_mul hB hm hm0 (by positivity)
      _ ≤ J0 := hsJ
  nlinarith [norm_nonneg (vec P s0 k J0 a r w)]

/-- The paper's constant `J₀ = 2^d B_k(H + 1)`. -/
def J0 (d k H : ℕ) : ℕ := 2 ^ d * Bker k (H + 1)

lemma Bker_pos (k m : ℕ) : 0 < Bker k m := by
  rw [Bker]
  exact lt_of_lt_of_le (by simp) (single_le_sum (fun j _ => Nat.zero_le _)
    (mem_range.mpr (Nat.succ_pos _)) : m.choose 0 ≤ _)

lemma J0_pos (d k H : ℕ) : 0 < J0 d k H := Nat.mul_pos (by positivity) (Bker_pos k _)

theorem norm_vec_le_J0 (s0 : HState V d) (k H : ℕ) (a : Dart V d) (r : ℕ) {s : ℕ}
    (hsH : s ≤ H) (w : Word d s) : ‖vec P s0 k (J0 d k H) a r w‖ ≤ 1 := by
  apply norm_vec_le P s0 k (by exact_mod_cast J0_pos d k H)
  have := Bker_mono k (by omega : s + 1 ≤ H + 1)
  unfold J0
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)

/-! ### Test vectors -/

/-- A test vector: one pattern `c`, one slot set `I`, and a suffix function `h`. -/
noncomputable def uvec {s : ℕ} (r : ℕ) (c : Pat V d s) (I : Finset (Fin d))
    (h : Word d r → ℝ) : EuclideanSpace ℝ (Idx V d s r) :=
  WithLp.toLp 2 fun p => if p.1 = c ∧ p.2.1 = I then √(((d : ℝ)⁻¹) ^ r) * h p.2.2 else 0

lemma norm_uvec_le {s r : ℕ} (c : Pat V d s) (I : Finset (Fin d)) (h : Word d r → ℝ)
    (hh : ∀ ω, |h ω| ≤ 1) : ‖(uvec r c I h : EuclideanSpace ℝ (Idx V d s r))‖ ≤ 1 := by
  have h2 : ‖(uvec r c I h : EuclideanSpace ℝ (Idx V d s r))‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq, uvec, inner_toLp_eq]
    have e : ∀ p : Idx V d s r,
        (if p.1 = c ∧ p.2.1 = I then √(((d : ℝ)⁻¹) ^ r) * h p.2.2 else 0)
          * (if p.1 = c ∧ p.2.1 = I then √(((d : ℝ)⁻¹) ^ r) * h p.2.2 else 0)
        = if p.1 = c ∧ p.2.1 = I then ((d : ℝ)⁻¹) ^ r * h p.2.2 ^ 2 else 0 := by
      intro p
      split_ifs
      · have := Real.mul_self_sqrt (show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ r by positivity)
        rw [show √(((d : ℝ)⁻¹) ^ r) * h p.2.2 * (√(((d : ℝ)⁻¹) ^ r) * h p.2.2)
          = (√(((d : ℝ)⁻¹) ^ r) * √(((d : ℝ)⁻¹) ^ r)) * h p.2.2 ^ 2 by ring, this]
      · simp
    rw [sum_congr rfl fun p _ => e p, Fintype.sum_prod_type]
    rw [sum_eq_single c (fun c' _ hc' => by simp [hc']) (by simp)]
    rw [Fintype.sum_prod_type, sum_eq_single I (fun I' _ hI' => by simp [hI']) (by simp)]
    simp only [true_and, if_true]
    calc ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * h ω ^ 2 ≤ ∑ _ω : Word d r, ((d : ℝ)⁻¹) ^ r := by
          refine sum_le_sum fun ω _ => ?_
          have : h ω ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hh ω)
          nlinarith [show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ r by positivity]
      _ ≤ 1 := sum_inv_pow_le r
  nlinarith [norm_nonneg (uvec r c I h : EuclideanSpace ℝ (Idx V d s r))]

lemma sqrt_aux {J x : ℝ} (hJ : 0 < J) (hx : 0 ≤ x) (Y : ℝ) :
    √J * (√(x / J) * √x * Y) = x * Y := by
  have hJs : √J ≠ 0 := (Real.sqrt_pos.mpr hJ).ne'
  rw [Real.sqrt_div hx]
  calc √J * (√x / √J * √x * Y) = (√J / √J) * (√x * √x) * Y := by ring
    _ = x * Y := by rw [div_self hJs, Real.mul_self_sqrt hx, one_mul]

/-- Inner product of a prefix vector with a test vector. -/
theorem inner_vec_uvec (s0 : HState V d) (k : ℕ) {J0 : ℝ} (hJ : 0 < J0) (a : Dart V d)
    (r : ℕ) {s : ℕ} {w : Word d s} {st : HState V d} (hw : P.runF s0 s w = some st)
    (c : Pat V d s) (hc : order c ≤ k) (I : Finset (Fin d)) (h : Word d r → ℝ) :
    √J0 * ⟪vec P s0 k J0 a r w, uvec r c I h⟫
      = ∑ ω : Word d r, ((d : ℝ)⁻¹) ^ r * (cyl P s0 c w * indW P st.S a I ω * h ω) := by
  unfold vec uvec
  rw [inner_toLp_eq]
  have e : ∀ p : Idx V d s r, vecF P s0 k J0 a r w p
        * (if p.1 = c ∧ p.2.1 = I then √(((d : ℝ)⁻¹) ^ r) * h p.2.2 else 0)
      = if p.1 = c ∧ p.2.1 = I then
          √(((d : ℝ)⁻¹) ^ r / J0) * √(((d : ℝ)⁻¹) ^ r)
            * (cyl P s0 c w * indW P st.S a I p.2.2 * h p.2.2) else 0 := by
    intro p
    by_cases hp : p.1 = c ∧ p.2.1 = I
    · rw [if_pos hp, if_pos hp]
      obtain ⟨h1, h2⟩ := hp
      simp only [vecF, hw, Option.elim_some, h1, h2, hc, if_true]
      ring
    · rw [if_neg hp, if_neg hp, mul_zero]
  rw [sum_congr rfl fun p _ => e p, Fintype.sum_prod_type]
  rw [sum_eq_single c (fun c' _ hc' => by simp [hc']) (by simp)]
  rw [Fintype.sum_prod_type, sum_eq_single I (fun I' _ hI' => by simp [hI']) (by simp)]
  simp only [true_and, if_true]
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  exact sqrt_aux hJ (by positivity) _

end Sample

end CriticalCounting.Walks.HardCore
