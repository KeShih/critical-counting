import CriticalCounting.Walks.Average
import CriticalCounting.Walks.Ising.Gram

/-!
# Walks/Ising/Table: the table of signed lists (§2.1, steps 1–3 and the compression)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2.1.

> Let `N = |V(H)|`. At level `h = |S|` store one mixture per dart and turn. All choices below form
> explicit weighted mixtures. The algorithm makes no random draws.
> 1. At `h = N` use the singleton `(a,+1)` multiplied by `r_a` for `F_a`. …
> 2. For `h = N−1, …, 1` start each `U_ab` at the empty list and iterate (2.4) for `J` steps. At
>    each iteration pair a list for `F_b` at level `h+1` with a list from the preceding iterate,
>    using product weights. Keep the first list up to but excluding the first arrival at `v`, or
>    all of it if absent. If that arrival is `(c,s)`, append the second list with its signs
>    multiplied by `−s` on a fraction `Q_cb` of the pair's mass. On the rest append nothing.
>    Retain first occurrences and compress to `M` lists.
> 3. Mix the final lists for `U_ab` with weights `Q_ab`, putting leftover mass on the empty list.
>    Prepend `(a,+1)` even to that empty list, retain first occurrences and multiply by `r_a` as
>    above. This gives `F_a`.
>
> **Compression.** … Thus the Gram matrix in Lemma 1.1 is computable.
>
> There are `O_Δ((M+1)²)` candidates per compression, each with at most `N` signed darts.
> Compression resets the weights to `1/M`.

## Definitions (all computable over `ℚ`)

* `compress N ds x b₀ h M m`: the greedy `herd` of Lemma 1.1 (`Walks/Average.lean`) on the mixture
  `m`, with the mixture weights and the Gram matrix of the lists in `L²(µ_h)`, computed once as the
  array `gramTab N ds x b₀ h m` of the values of the tabulated dynamic program `gramDP N ds x b₀ h`
  over the dart list `ds` (`Walks/Ising/Gram.lean`; it equals the specification `gram N x b₀ h`
  when every dart is in `ds`, `Lists.gramDP_eq`) and read by `gramAt` (`gramAt_gramTab`); the
  result is the `M` chosen lists with mass `1/M` each.
* `iterU N ds x b₀ h M a b Fb j`: the `j`th iterate of step 2 for the turn `(a,b)` at level `h`,
  with the mixture `Fb` for `F_b` at level `h+1`: `iterU 0 = [(1, [])]` (the empty list), and
  `iterU (j+1) = compress (splice N a b Fb (iterU j))` (`splice` retains first occurrences).
* `tblF N x b₀ M J ds h a`: the mixture for `F_a` at level `h`: `top N a` (step 1) for
  `h ≥ card V`, otherwise `assemble N ds a (fun b => tblU … h a b)` (step 3).
* `tblU N x b₀ M J ds h a b = iterU N ds x b₀ h M a b (tblF … (h+1) b) J` (step 2, final iterate).
* `Fh S a = mans (tblF S.card a) S`, `Uh S a b = mans (tblU S.card a b) S` (real answers).
* `tblStored N x b₀ M J ds h`: the same table stored level by level ("at level `h` store one
  mixture per dart"), computed from the stored level `h + 1`; `fetch_tblStored` proves that it
  agrees with `tblF`.

## Main results

* `assembled`: `(N.map (↑)).Assembled Fh Uh` (step 3 gives exactly the shape (2.3)).
* `isProb_tblF`, `isProb_tblU`: under `(N.map (↑)).Valid d` and `1 ≤ M`, every table mixture has
  nonnegative weights of total mass one; hence `l1_Fh_le : ‖Fh S a‖₁ ≤ 1` and
  `l1_Uh_le : ‖Uh S a b‖₁ ≤ 1`.
* Sizes: `length_tblU_le` (`≤ max M 1` lists; `length_tblU_le_M`: `≤ M` for `M ≥ 1`),
  `length_tblF_le` (`≤ 2 + #{b : Q_ab ≠ 0} · max M 1` lists; `length_tblF_le_of_deg` with a
  uniform departure bound `k`; `length_tblF_le_three`: `≤ 3M + 1` for `k = 2`, `M ≥ 1`),
  `length_splice_le` (a splice of `m₁` against `m₂` has at most `|m₁| (|m₂| + 1)` entries),
  `length_candidates_le`, `length_candidates_le_of_deg` (herd candidates per compression in the
  table: `≤ (k · max M 1 + 2)(max M 1 + 1) = O((M+1)²)`), and `length_le_card_tblF`,
  `length_le_card_tblU`, `length_le_card_splice` (every list, including every herd candidate, has
  at most `card V` signed darts).
* The error bound (2.6) and `δ ≤ 2` are in `Walks/Ising/TableError.lean`.

## Deviations

* The table is defined for every level `h` (for `h ≥ card V` it is step 1; level `0` is computed by
  the same rule as levels `1, …, card V − 1`, and is never used by the algorithm).  The paper's
  `N = |V(H)|` is `Fintype.card V`.
* Step 3 sums over a list `ds` of darts with `∀ b, b ∈ ds` (`Lists.assemble`).
* Only the greedy of Lemma 1.1 is used for compression (not the rounding variant); the result is
  stored as `M` entries of mass `1/M` (repetitions allowed, not merged).
* The specification `tblF` recurses without memoization (`tblF` at level `h` calls level `h+1`
  once for every turn); the tabulated version with the same values is `tblStored`
  (`fetch_tblStored`), which the algorithm (`Walks/Ising/Final.lean`) evaluates.  The compression
  uses the tabulated Gram matrix `Lists.gramDP` (one avoidance dynamic program of `O(h · |D|²)`
  operations per pair of positions) rather than the exponential specification `Lists.gram`, and
  stores it once per compression (`gramTab`, `s²` entries for `s` candidates), so the greedy reads
  Gram entries instead of recomputing them.
* `1 ≤ M` is assumed for the mass-one statements (with `M = 0` the compression returns the empty
  mixture).
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

namespace Table

open Lists

variable {V D : Type*} [DecidableEq V] [Fintype D] [DecidableEq D]

/-! ### Definitions -/

/-- The Gram matrix of the lists of `m` in `L²(µ_h)`, tabulated once: entry `(i, j)` is
`gramDP N ds x b₀ h m[i] m[j]`. -/
def gramTab (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) (m : Mix D) :
    Array (Array ℚ) :=
  Array.ofFn fun i : Fin m.length =>
    Array.ofFn fun j : Fin m.length => gramDP N ds x b₀ h m[i].2 m[j].2

/-- Lookup in a tabulated matrix (`0` out of range). -/
def gramAt (T : Array (Array ℚ)) (i j : ℕ) : ℚ := (T.getD i #[]).getD j 0

/-- **Compression** with the greedy of Lemma 1.1: the weights of `m` and the Gram matrix of its
lists in `L²(µ_h)`, computed once (`gramTab`) by the tabulated dynamic program `gramDP` over the
dart list `ds` (equal to the specification `gram` when every dart is in `ds`, `Lists.gramDP_eq`);
the `M` chosen lists get mass `1/M` each. -/
def compress (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (m : Mix D) : Mix D :=
  let T := gramTab N ds x b₀ h m
  (herd M (fun i : Fin m.length => m[i].1) (fun i j : Fin m.length => gramAt T i j)).map
    fun i => ((M : ℚ)⁻¹, m[i].2)

theorem gramAt_gramTab (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) (m : Mix D)
    (i j : Fin m.length) :
    gramAt (gramTab N ds x b₀ h m) i j = gramDP N ds x b₀ h m[i].2 m[j].2 := by
  simp [gramAt, gramTab, Array.getD, Array.size_ofFn, Array.getElem_ofFn]

/-- **Step 2.** The iterates of the pair-splice for the turn `(a,b)` at level `h`, starting at the
empty list, with the mixture `Fb` for `F_b` at level `h+1`. -/
def iterU (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (a b : D) (Fb : Mix D) :
    ℕ → Mix D
  | 0 => [(1, [])]
  | j + 1 => compress N ds x b₀ h M (splice N a b Fb (iterU N ds x b₀ h M a b Fb j))

variable [Fintype V]

/-- **The table**, `F` part: the mixture for `F_a` at level `h` (step 1 for `h ≥ card V`, step 3
from the final iterates of step 2 otherwise). -/
def tblF (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) (a : D) : Mix D :=
  if Fintype.card V ≤ h then top N a
  else assemble N ds a fun b => iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) J
termination_by Fintype.card V - h
decreasing_by omega

/-- **The table**, `U` part: the final iterate of step 2 for the turn `(a,b)` at level `h`. -/
def tblU (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) (a b : D) : Mix D :=
  iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) J

/-- The real answers `F̂_a(S)` of the table (level `|S|`). -/
noncomputable def Fh (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) :
    Finset V → D → D → ℝ :=
  fun S a => mans N (tblF N x b₀ M J ds S.card a) S

/-- The real answers `Û_ab(S)` of the table (level `|S|`). -/
noncomputable def Uh (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) :
    Finset V → D → D → D → ℝ :=
  fun S a b => mans N (tblU N x b₀ M J ds S.card a b) S

theorem tblF_of_le (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) {h : ℕ}
    (hh : Fintype.card V ≤ h) (a : D) : tblF N x b₀ M J ds h a = top N a := by
  rw [tblF, if_pos hh]

theorem tblF_of_lt (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) {h : ℕ}
    (hh : h < Fintype.card V) (a : D) :
    tblF N x b₀ M J ds h a = assemble N ds a fun b => tblU N x b₀ M J ds h a b := by
  rw [tblF, if_neg (not_le.2 hh)]
  rfl

/-! ### The stored table ("at level `h` store one mixture per dart")

`tblF` is the specification; evaluated naively, `tblF h a` recomputes level `h + 1` once for every
turn.  `tblStored h` stores level `h` as one mixture per dart (an association list over `ds`) and
computes it from the stored level `h + 1`. -/

/-- The table stored level by level: level `h` as the list of pairs `(a, F̂_a)` over `ds`. -/
def tblStored (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ) :
    List (D × Mix D) :=
  if Fintype.card V ≤ h then ds.map fun a => (a, top N a)
  else
    let T := tblStored N x b₀ M J ds (h + 1)
    ds.map fun a => (a, assemble N ds a fun b => iterU N ds x b₀ h M a b (fetch [] T b) J)
termination_by Fintype.card V - h
decreasing_by omega

/-- The stored table agrees with the specification `tblF`. -/
theorem fetch_tblStored (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) {ds : List D}
    (hds : ∀ b, b ∈ ds) (h : ℕ) (a : D) :
    fetch [] (tblStored N x b₀ M J ds h) a = tblF N x b₀ M J ds h a := by
  suffices H : ∀ k h, Fintype.card V - h = k → ∀ a,
      fetch [] (tblStored N x b₀ M J ds h) a = tblF N x b₀ M J ds h a from H _ h rfl a
  intro k
  induction k with
  | zero =>
    intro h hk a
    rw [tblStored, if_pos (by omega), tblF_of_le N x b₀ M J ds (by omega)]
    exact fetch_map _ ds _ (hds a)
  | succ k ih =>
    intro h hk a
    rw [tblStored, if_neg (by omega), tblF_of_lt N x b₀ M J ds (by omega)]
    simp only
    rw [fetch_map _ ds _ (hds a)]
    congr 1
    funext b
    rw [ih (h + 1) (by omega) b]
    rfl

/-! ### Step 3 gives the shape (2.3) -/

/-- **`Assembled`**: the table's answers have exactly the shape (2.3). -/
theorem assembled (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D)
    (hds : ∀ b, b ∈ ds) :
    (N.map ((↑) : ℚ → ℝ)).Assembled (Fh N x b₀ M J ds) (Uh N x b₀ M J ds) := by
  intro S a
  change mans N (tblF N x b₀ M J ds S.card a) S = _
  by_cases hc : Fintype.card V ≤ S.card
  · rw [tblF_of_le N x b₀ M J ds hc, mans_top]
    have hS : S = univ := Finset.eq_univ_of_card S (le_antisymm (card_le_univ S) hc)
    have ha : N.head a ∈ S := by rw [hS]; exact mem_univ _
    have ha' : (N.map ((↑) : ℚ → ℝ)).head a ∈ S := ha
    rw [if_pos ha, if_pos ha']
    rfl
  · rw [tblF_of_lt N x b₀ M J ds (not_le.1 hc), mans_assemble N ds hds]
    rfl

/-! ### Mass one and the `ℓ¹` bounds -/

section Prob

variable {N : TurnNet V D ℚ} {d : ℕ}

theorem Q_nonneg_of_valid (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (a b : D) : 0 ≤ N.Q a b := by
  have := hN.Q_nonneg a b
  simp only [TurnNet.map_Q] at this
  exact_mod_cast this

theorem row_le_of_valid (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (a : D) : ∑ b, N.Q a b ≤ 1 := by
  have := hN.row_le a
  simp only [TurnNet.map_Q] at this
  exact_mod_cast this

theorem Q_le_one_of_valid (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (a b : D) : N.Q a b ≤ 1 :=
  (Finset.single_le_sum (fun b _ => Q_nonneg_of_valid hN a b) (mem_univ b)).trans
    (row_le_of_valid hN a)

theorem r_abs_of_valid (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (a : D) : |N.r a| ≤ 1 := by
  have := hN.r_abs a
  simp only [TurnNet.map_r] at this
  exact_mod_cast this

end Prob

lemma mass_map_const {α : Type*} (c : ℚ) (f : α → SList D) (l : List α) :
    mass (l.map fun i => (c, f i)) = l.length * c := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, mass_cons, ih, List.length_cons]; push_cast; ring

lemma length_pos_of_isProb {m : Mix D} (hm : IsProb m) : 0 < m.length := by
  rcases m with _ | ⟨p, m⟩
  · simp [IsProb] at hm
  · simp

theorem length_compress (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) {m : Mix D}
    (hm : 0 < m.length) : (compress N ds x b₀ h M m).length = M := by
  simp only [compress, List.length_map, herd_length _ _ _ hm]

theorem length_compress_le (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (m : Mix D) :
    (compress N ds x b₀ h M m).length ≤ M := by
  simp only [compress, List.length_map]
  exact herd_length_le _ _ _

theorem isProb_compress (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) {M : ℕ} (hM : 1 ≤ M)
    {m : Mix D} (hm : IsProb m) : IsProb (compress N ds x b₀ h M m) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
    positivity
  · simp only [compress]
    rw [mass_map_const, herd_length _ _ _ (length_pos_of_isProb hm)]
    have : (M : ℚ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    field_simp

theorem isProb_iterU (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (a b : D) {Fb : Mix D} (hF : IsProb Fb)
    (hQ : ∀ c, c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1) (j : ℕ) :
    IsProb (iterU N ds x b₀ h M a b Fb j) := by
  induction j with
  | zero => exact ⟨by simp [iterU], by simp [iterU, mass]⟩
  | succ j ih => exact isProb_compress N ds x b₀ h hM (isProb_splice N a b hF ih hQ)

theorem isProb_tblF {N : TurnNet V D ℚ} {d : ℕ} (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V)
    (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) (a : D) :
    IsProb (tblF N x b₀ M J ds h a) := by
  have hQ : ∀ (a b c : D), c ≠ a → N.head c = N.head a → 0 ≤ N.Q c b ∧ N.Q c b ≤ 1 :=
    fun _ b c _ _ => ⟨Q_nonneg_of_valid hN c b, Q_le_one_of_valid hN c b⟩
  suffices H : ∀ k h, Fintype.card V - h = k → ∀ a, IsProb (tblF N x b₀ M J ds h a) from
    H _ h rfl a
  intro k
  induction k with
  | zero =>
    intro h hk a
    rw [tblF_of_le N x b₀ M J ds (by omega)]
    exact isProb_top N a (r_abs_of_valid hN a)
  | succ k ih =>
    intro h hk a
    rw [tblF_of_lt N x b₀ M J ds (by omega)]
    refine isProb_assemble N ds hds a _ (Q_nonneg_of_valid hN a) (row_le_of_valid hN a)
      (r_abs_of_valid hN a) fun b _ => ?_
    exact isProb_iterU N ds x b₀ h hM a b (ih (h + 1) (by omega) b) (hQ a b) J

theorem isProb_tblU {N : TurnNet V D ℚ} {d : ℕ} (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V)
    (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (h : ℕ) (a b : D) :
    IsProb (tblU N x b₀ M J ds h a b) :=
  isProb_iterU N ds x b₀ h hM a b (isProb_tblF hN x b₀ hM J hds (h + 1) b)
    (fun c _ _ => ⟨Q_nonneg_of_valid hN c b, Q_le_one_of_valid hN c b⟩) J

/-- `‖F̂_a(S)‖₁ ≤ 1`. -/
theorem l1_Fh_le {N : TurnNet V D ℚ} {d : ℕ} (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V)
    (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (S : Finset V)
    (a : D) : TurnNet.l1 (Fh N x b₀ M J ds S a) ≤ 1 :=
  l1_mans_le_one N (isProb_tblF hN x b₀ hM J hds _ a) S

/-- `‖Û_ab(S)‖₁ ≤ 1`. -/
theorem l1_Uh_le {N : TurnNet V D ℚ} {d : ℕ} (hN : (N.map ((↑) : ℚ → ℝ)).Valid d) (x : V)
    (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ) {ds : List D} (hds : ∀ b, b ∈ ds) (S : Finset V)
    (a b : D) : TurnNet.l1 (Uh N x b₀ M J ds S a b) ≤ 1 :=
  l1_mans_le_one N (isProb_tblU hN x b₀ hM J hds _ a b) S

/-! ### Sizes (for the cost) -/

section Sizes

theorem length_iterU_le (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (a b : D)
    (Fb : Mix D) (j : ℕ) : (iterU N ds x b₀ h M a b Fb j).length ≤ max M 1 := by
  cases j with
  | zero => simp [iterU]
  | succ j => exact (length_compress_le N ds x b₀ h M _).trans (le_max_left _ _)

theorem length_tblU_le (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ)
    (a b : D) : (tblU N x b₀ M J ds h a b).length ≤ max M 1 :=
  length_iterU_le N ds x b₀ h M a b _ J

lemma length_prune_le (m : Mix D) : (prune m).length ≤ m.length := List.length_filter_le _ _

lemma length_spliceOne_le (N : TurnNet V D ℚ) (a b : D) (W : ℚ) (m₂ : Mix D)
    (p : ℚ × SList D) : (spliceOne N a b W m₂ p).length ≤ m₂.length + 1 := by
  unfold spliceOne
  rcases (cutAt N (N.head a) p.2).2 with _ | ⟨c, σ⟩
  · simp
  · simp only
    split_ifs <;> simp

/-- **Herd candidates per compression**: the splice of `m₁` against `m₂` has at most
`|m₁| (|m₂| + 1)` entries. -/
theorem length_splice_le (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) :
    (splice N a b m₁ m₂).length ≤ m₁.length * (m₂.length + 1) := by
  rw [splice]
  refine (length_prune_le _).trans ?_
  rw [List.length_map, List.length_flatMap]
  induction m₁ with
  | nil => simp
  | cons p m₁ ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := length_spliceOne_le N a b (mass m₂) m₂ p
    omega

lemma length_mixU_le (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) (K : ℕ) (hU : ∀ b, N.Q a b ≠ 0 → (U b).length ≤ K) :
    (mixU N ds a U).length ≤ (univ.filter fun b => N.Q a b ≠ 0).card * K := by
  rw [mixU, List.length_flatMap]
  have h1 : (ds.dedup.map fun b => (if N.Q a b = 0 then ([] : Mix D) else
      (U b).map fun p => (N.Q a b * p.1, p.2)).length) =
      ds.dedup.map fun b => if N.Q a b = 0 then 0 else (U b).length := by
    refine List.map_congr_left fun b _ => ?_
    split_ifs <;> simp
  rw [h1, sum_dedup_eq_univ ds hds (fun b => if N.Q a b = 0 then 0 else (U b).length)]
  calc ∑ b, (if N.Q a b = 0 then 0 else (U b).length)
      ≤ ∑ b, (if N.Q a b = 0 then 0 else K) :=
        Finset.sum_le_sum fun b _ => by split_ifs with h <;> simp [hU b, h]
    _ = (univ.filter fun b => N.Q a b ≠ 0).card * K := by
        rw [Finset.sum_ite]; simp

lemma length_mulR_le (r : ℚ) (m : Mix D) : (mulR r m).length ≤ m.length + 1 := by
  rw [mulR]
  refine (length_prune_le _).trans ?_
  simp

theorem length_assemble_le (N : TurnNet V D ℚ) (ds : List D) (hds : ∀ b, b ∈ ds) (a : D)
    (U : D → Mix D) (K : ℕ) (hU : ∀ b, N.Q a b ≠ 0 → (U b).length ≤ K) :
    (assemble N ds a U).length ≤ (univ.filter fun b => N.Q a b ≠ 0).card * K + 2 := by
  rw [assemble]
  refine (length_mulR_le _ _).trans ?_
  have := length_mixU_le N ds hds a U K hU
  simp only [List.length_map, List.length_cons]
  omega

lemma length_top_le (N : TurnNet V D ℚ) (a : D) : (top N a).length ≤ 2 :=
  (length_mulR_le _ _).trans (by simp)

/-- **Lists per `F` mixture**: at most `2 + #{b : Q_ab ≠ 0} · max M 1`. -/
theorem length_tblF_le (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) {ds : List D}
    (hds : ∀ b, b ∈ ds) (h : ℕ) (a : D) :
    (tblF N x b₀ M J ds h a).length ≤ (univ.filter fun b => N.Q a b ≠ 0).card * max M 1 + 2 := by
  by_cases hh : Fintype.card V ≤ h
  · rw [tblF_of_le N x b₀ M J ds hh]
    exact (length_top_le N a).trans (Nat.le_add_left _ _)
  · rw [tblF_of_lt N x b₀ M J ds (not_le.1 hh)]
    exact length_assemble_le N ds hds a _ _ fun b _ => length_tblU_le N x b₀ M J ds h a b

/-- With `M ≥ 1`, every `U` mixture has at most `M` lists. -/
theorem length_tblU_le_M (N : TurnNet V D ℚ) (x : V) (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ)
    (ds : List D) (h : ℕ) (a b : D) : (tblU N x b₀ M J ds h a b).length ≤ M :=
  (length_tblU_le N x b₀ M J ds h a b).trans (by omega)

/-- **Lists per `F` mixture, uniform form**: if every dart has at most `k` departures of positive
weight, every `F` mixture has at most `k · max M 1 + 2` lists. -/
theorem length_tblF_le_of_deg (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) {ds : List D}
    (hds : ∀ b, b ∈ ds) {k : ℕ} (hk : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ k) (h : ℕ)
    (a : D) : (tblF N x b₀ M J ds h a).length ≤ k * max M 1 + 2 :=
  (length_tblF_le N x b₀ M J hds h a).trans (by have := Nat.mul_le_mul_right (max M 1) (hk a); omega)

/-- In a network with at most two departures per arrival (the port network: degree at most three,
no reversing turns) and `M ≥ 1`, every `F` mixture has at most `3M + 1` lists. -/
theorem length_tblF_le_three (N : TurnNet V D ℚ) (x : V) (b₀ : D) {M : ℕ} (hM : 1 ≤ M) (J : ℕ)
    {ds : List D} (hds : ∀ b, b ∈ ds) (hk : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ 2)
    (h : ℕ) (a : D) : (tblF N x b₀ M J ds h a).length ≤ 3 * M + 1 := by
  have := length_tblF_le_of_deg N x b₀ M J hds hk h a
  have hm : max M 1 = M := max_eq_left hM
  rw [hm] at this
  omega

/-- **Herd candidates per compression** in the table: the mixture compressed at iteration `j + 1`
of step 2 for the turn `(a, b)` at level `h` has at most
`(#{b' : Q_bb' ≠ 0} · max M 1 + 2) · (max M 1 + 1)` lists, i.e. `O((M+1)²)`. -/
theorem length_candidates_le (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) {ds : List D}
    (hds : ∀ b, b ∈ ds) (h : ℕ) (a b : D) (j : ℕ) :
    (splice N a b (tblF N x b₀ M J ds (h + 1) b)
        (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j)).length ≤
      ((univ.filter fun b' => N.Q b b' ≠ 0).card * max M 1 + 2) * (max M 1 + 1) :=
  (length_splice_le N a b _ _).trans (Nat.mul_le_mul (length_tblF_le N x b₀ M J hds (h + 1) b)
    (Nat.add_le_add_right (length_iterU_le N ds x b₀ h M a b _ j) 1))

/-- Herd candidates per compression, uniform form: at most `(k · max M 1 + 2)(max M 1 + 1)` when
every dart has at most `k` departures of positive weight. -/
theorem length_candidates_le_of_deg (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ)
    {ds : List D} (hds : ∀ b, b ∈ ds) {k : ℕ}
    (hk : ∀ a, (univ.filter fun b => N.Q a b ≠ 0).card ≤ k) (h : ℕ) (a b : D) (j : ℕ) :
    (splice N a b (tblF N x b₀ M J ds (h + 1) b)
        (iterU N ds x b₀ h M a b (tblF N x b₀ M J ds (h + 1) b) j)).length ≤
      (k * max M 1 + 2) * (max M 1 + 1) :=
  (length_splice_le N a b _ _).trans (Nat.mul_le_mul
    (length_tblF_le_of_deg N x b₀ M J hds hk (h + 1) b)
    (Nat.add_le_add_right (length_iterU_le N ds x b₀ h M a b _ j) 1))

/-! #### List lengths -/

/-- A list whose heads are pairwise distinct. -/
def HeadsNodup (N : TurnNet V D ℚ) (L : SList D) : Prop := (L.map fun p => N.head p.1).Nodup

/-- Every list of a mixture has pairwise distinct heads. -/
def AllNodup (N : TurnNet V D ℚ) (m : Mix D) : Prop := ∀ p ∈ m, HeadsNodup N p.2

lemma retainAux_spec (N : TurnNet V D ℚ) (L : SList D) :
    ∀ seen : List V, HeadsNodup N (retainAux N seen L) ∧
      ∀ p ∈ retainAux N seen L, N.head p.1 ∉ seen := by
  induction L with
  | nil => intro seen; simp [retainAux, HeadsNodup]
  | cons q L ih =>
    obtain ⟨a, σ⟩ := q
    intro seen
    simp only [retainAux]
    split_ifs with h
    · exact ih seen
    · obtain ⟨h1, h2⟩ := ih (N.head a :: seen)
      refine ⟨?_, ?_⟩
      · simp only [HeadsNodup, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, h1⟩
        obtain ⟨p, hp, hpa⟩ := List.mem_map.1 hm
        exact h2 p hp (by rw [hpa]; exact List.mem_cons_self)
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h
        · exact fun hs => h2 p hp (List.mem_cons_of_mem _ hs)

lemma headsNodup_retain (N : TurnNet V D ℚ) (L : SList D) : HeadsNodup N (retain N L) :=
  (retainAux_spec N L []).1

lemma headsNodup_signL (N : TurnNet V D ℚ) (σ : Bool) {L : SList D} (hL : HeadsNodup N L) :
    HeadsNodup N (signL σ L) := by
  unfold signL
  split_ifs
  · exact hL
  · simpa [HeadsNodup, List.map_map, Function.comp_def] using hL

lemma headsNodup_nil (N : TurnNet V D ℚ) : HeadsNodup N [] := List.nodup_nil

lemma allNodup_prune {N : TurnNet V D ℚ} {m : Mix D} (h : AllNodup N m) : AllNodup N (prune m) :=
  fun p hp => h p (mem_prune hp)

lemma allNodup_mulR (N : TurnNet V D ℚ) (r : ℚ) {m : Mix D} (h : AllNodup N m) :
    AllNodup N (mulR r m) := by
  intro p hp
  rcases List.mem_cons.1 (mem_prune hp) with rfl | hp
  · exact headsNodup_nil N
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact headsNodup_signL N _ (h q hq)

lemma allNodup_splice (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) :
    AllNodup N (splice N a b m₁ m₂) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 (mem_prune hp)
  exact headsNodup_retain N _

lemma allNodup_compress (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) {m : Mix D}
    (hm : AllNodup N m) : AllNodup N (compress N ds x b₀ h M m) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hp
  exact hm m[i.1] (List.getElem_mem i.2)

lemma allNodup_iterU (N : TurnNet V D ℚ) (ds : List D) (x : V) (b₀ : D) (h M : ℕ) (a b : D)
    (Fb : Mix D) (j : ℕ) : AllNodup N (iterU N ds x b₀ h M a b Fb j) := by
  cases j with
  | zero =>
    intro p hp
    simp only [iterU, List.mem_singleton] at hp
    rw [hp]; exact headsNodup_nil N
  | succ j => exact allNodup_compress N ds x b₀ h M (allNodup_splice N a b _ _)

lemma allNodup_assemble (N : TurnNet V D ℚ) (ds : List D) (a : D) (U : D → Mix D) :
    AllNodup N (assemble N ds a U) := by
  refine allNodup_mulR N _ fun p hp => ?_
  obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
  exact headsNodup_retain N _

lemma allNodup_top (N : TurnNet V D ℚ) (a : D) : AllNodup N (top N a) :=
  allNodup_mulR N _ fun p hp => by
    simp only [List.mem_singleton] at hp
    rw [hp]
    simp [HeadsNodup]

theorem allNodup_tblF (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ)
    (a : D) : AllNodup N (tblF N x b₀ M J ds h a) := by
  by_cases hh : Fintype.card V ≤ h
  · rw [tblF_of_le N x b₀ M J ds hh]; exact allNodup_top N a
  · rw [tblF_of_lt N x b₀ M J ds (not_le.1 hh)]; exact allNodup_assemble N ds a _

theorem allNodup_tblU (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D) (h : ℕ)
    (a b : D) : AllNodup N (tblU N x b₀ M J ds h a b) :=
  allNodup_iterU N ds x b₀ h M a b _ J

lemma length_le_card_of_headsNodup (N : TurnNet V D ℚ) {L : SList D} (hL : HeadsNodup N L) :
    L.length ≤ Fintype.card V := by
  have := hL.length_le_card
  rwa [List.length_map] at this

/-- **List lengths**: every list of an `F` mixture has at most `card V` signed darts. -/
theorem length_le_card_tblF (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D)
    (h : ℕ) (a : D) : ∀ p ∈ tblF N x b₀ M J ds h a, p.2.length ≤ Fintype.card V :=
  fun p hp => length_le_card_of_headsNodup N (allNodup_tblF N x b₀ M J ds h a p hp)

/-- **List lengths**: every list of a `U` mixture has at most `card V` signed darts. -/
theorem length_le_card_tblU (N : TurnNet V D ℚ) (x : V) (b₀ : D) (M J : ℕ) (ds : List D)
    (h : ℕ) (a b : D) : ∀ p ∈ tblU N x b₀ M J ds h a b, p.2.length ≤ Fintype.card V :=
  fun p hp => length_le_card_of_headsNodup N (allNodup_tblU N x b₀ M J ds h a b p hp)

/-- Every list of a spliced mixture (a herd candidate) has at most `card V` signed darts. -/
theorem length_le_card_splice (N : TurnNet V D ℚ) (a b : D) (m₁ m₂ : Mix D) :
    ∀ p ∈ splice N a b m₁ m₂, p.2.length ≤ Fintype.card V :=
  fun p hp => length_le_card_of_headsNodup N (allNodup_splice N a b m₁ m₂ p hp)

end Sizes

end Table

end CriticalCounting.Walks.Ising
