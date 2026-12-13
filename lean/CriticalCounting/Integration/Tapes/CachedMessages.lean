import CriticalCounting.Integration.Tapes.Binary

/-!
# Integer upward messages with a cached row per node

The real Markov forest supplies the reference only. The integer pass
takes its children, integer tables and an explicit list of parent-state
keys. At each step it tabulates one row and keeps the preceding ones.
The scale at a vertex is a product over its entire subtree. Disjointness
of the child subtrees, not the depth of the recursion, limits its size.

Integration notes (review). Scope (review). The theorems are exact equalities and a magnitude bound; no cost model is formalized. 'Caching' describes the intended evaluation only. In the logic, `cache dom f` agrees with `f` on `dom` (`cache_mem`), and no theorem would change without it. Tabulation, sharing of `prev`, and the time saving over naive recursion (exponential in depth) are not proved. `rows_cast` and `total_cast` determine `outMsg` and `mpValue` only when all scales are positive (0 < a, 0 < m, 0 < H w); otherwise both sides are 0. `rows_bound` bounds the stored row entries (and boundary entries) by `allScale a m H = (a*m)^N * ∏ w, H w`. That is exponential in the number of sites N in magnitude, so the bit length is at most ∑ w, Nat.size (a*m*H w). The bit-length bound is informal and is polynomial only when a, m and each H w have polynomially many bits; m = M inflates every site. The proof gives the sharper subtree bound |row at u| ≤ scale T a m H u internally. Intermediate summands, partial products and `total` obey the same bound, but this is not stated. The integer tables K, G, Z are hypotheses (`Data`). Building them from rational kernels, unary tables and leaf messages, including the binary Gram instantiation via `binGf`, belongs to other modules and is pending. Compare `GramBounds.Clears`/`tableScale` and `IntegerGreedy`.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-cached-messages (sha256 245244c6...); rechecked here.
-/

set_option linter.unusedSectionVars false
open Finset

namespace CriticalCounting.Integration.Tapes.Compact.DP

variable {N : ℕ} {σ : Type*} [Fintype σ]

/-- Total lookup, with a dummy value at keys that are not queried. -/
def fetch {α : Type*} [DecidableEq α] (x : α) : List (α × ℤ) → ℤ
  | [] => 0
  | (a,v) :: xs => if x = a then v else fetch x xs

/-- Tabulate the values first, then expose lookup. -/
def cache {α : Type*} [DecidableEq α] (dom : List α) (f : α → ℤ) : α → ℤ :=
  let pairs := dom.map fun i => (i, f i)
  fun i => fetch i pairs

lemma cache_mem {α : Type*} [DecidableEq α] (dom : List α) (f : α → ℤ) (i : α)
    (hi : i ∈ dom) : cache dom f i = f i := by
  induction dom with
  | nil => simp at hi
  | cons a xs ih =>
    by_cases h : i = a
    · simp [cache, fetch, h]
    · simpa [cache, fetch, h] using ih ((List.mem_cons.mp hi).resolve_left h)

/-- A single upward update. An extra integer multiplier m pays for an
unused uniform representative label; in an ordinary integral set m=1. -/
def updateRow (child : Fin N → Finset (Fin N)) (m : ℕ)
    (K : Fin N → Option σ → σ → ℤ) (G : Fin N → σ → ℤ)
    (prev : Fin N → Option σ → ℤ) (v : Fin N) (y : Option σ) : ℤ :=
  ∑ s, K v y s * (m : ℤ) * G v s * ∏ u ∈ child v, prev u (some s)

variable [DecidableEq σ]

/-- Step k+1 builds the row for node tc−1−k from the previously tabulated
rows. Nodes at or beyond the cutoff have boundary values. -/
def rows (child : Fin N → Finset (Fin N)) (dom : List (Option σ)) (m tc : ℕ)
    (K : Fin N → Option σ → σ → ℤ) (G : Fin N → σ → ℤ)
    (Z : Fin N → Option σ → ℤ) : ℕ → Fin N → Option σ → ℤ
  | 0 => Z
  | k+1 =>
    let prev := rows child dom m tc K G Z k
    if h : k < tc ∧ tc ≤ N then
      let v : Fin N := ⟨tc-1-k, by omega⟩
      let here := cache dom (updateRow child m K G prev v)
      fun u => if u = v then here else prev u
    else prev

def total (roots : Finset (Fin N)) (child : Fin N → Finset (Fin N)) (dom : List (Option σ))
    (m tc : ℕ) (K : Fin N → Option σ → σ → ℤ) (G : Fin N → σ → ℤ)
    (Z : Fin N → Option σ → ℤ) : ℤ :=
  let tab := rows child dom m tc K G Z tc
  ∏ u ∈ roots, tab u none

variable (T : MarkovForest N σ)

def below (v : Fin N) : Finset (Fin N) := univ.filter (fun w => T.anc v w = true)

lemma mem_below {v w : Fin N} : w ∈ below T v ↔ T.anc v w = true := by simp [below]

lemma fiber (v : Fin N) {u : Fin N} (hu : u ∈ T.children v) :
    ((below T v).erase v).filter (fun w => T.top (v.val+1) w = u) = below T u := by
  have hp := T.mem_children.mp hu
  have hv := T.lt_of_mem_children hu
  have hf : u ∈ T.front (v.val+1) := T.mem_front.mpr ⟨hv,(T.pidx_of_par hp).le⟩
  ext w
  simp only [mem_filter, mem_erase, mem_below]
  constructor
  · rintro ⟨⟨hne,ha⟩,het⟩
    rw [← het]
    exact T.anc_top (T.succ_le_of_anc_ne ha hne)
  · intro ha
    have hw := T.anc_le w ha
    exact ⟨⟨(by intro h; subst w; omega), T.anc_trans (T.anc_of_par hp) w ha⟩,
      T.top_unique hf w ha⟩

/-- Each site is counted exactly once by the local label and the child scales. -/
theorem below_prod {α : Type*} [CommMonoid α] (v : Fin N) (g : Fin N → α) :
    (∏ w ∈ below T v, g w) =
      g v * ∏ u ∈ T.children v, ∏ w ∈ below T u, g w := by
  have h (w : Fin N) (hw : w ∈ (below T v).erase v) :
      T.top (v.val+1) w ∈ T.children v :=
    T.mem_children.mpr (T.par_top_succ_of_anc ((mem_below T).mp (mem_erase.mp hw).2)
      (mem_erase.mp hw).1)
  rw [← mul_prod_erase (below T v) g ((mem_below T).mpr (T.anc_self v)),
    ← prod_fiberwise_of_maps_to h g]
  congr 1
  exact prod_congr rfl fun u hu => by rw [fiber T v hu]

lemma roots_prod {α : Type*} [CommMonoid α] (g : Fin N → α) :
    (∏ u ∈ T.front 0, ∏ w ∈ below T u, g w) = ∏ w, g w := by
  have h (w : Fin N) (_hw : w ∈ (univ : Finset (Fin N))) : T.top 0 w ∈ T.front 0 :=
    T.top_mem_front (Nat.zero_le _)
  rw [← prod_fiberwise_of_maps_to h g]
  refine prod_congr rfl fun u hu => ?_
  have he : univ.filter (fun w => T.top 0 w = u) = below T u := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_below]
    exact ⟨fun hw => hw ▸ T.anc_top (t := 0) (Nat.zero_le w.val), T.top_unique hu w⟩
  rw [he]

def scale (a m : ℕ) (H : Fin N → ℕ) (v : Fin N) : ℕ :=
  ∏ w ∈ below T v, (a * m * H w)

def allScale (a m : ℕ) (H : Fin N → ℕ) : ℕ := ∏ w, (a * m * H w)

theorem split_scale (a m : ℕ) (H : Fin N → ℕ) (v : Fin N) :
    scale T a m H v = a * m * H v * ∏ u ∈ T.children v, scale T a m H u :=
  below_prod T v (fun w => a * m * H w)

theorem scales_all (a m : ℕ) (H : Fin N → ℕ) :
    (∏ u ∈ T.front 0, scale T a m H u) = allScale a m H :=
  roots_prod T (fun w => a * m * H w)

theorem scale_le {a m : ℕ} {H : Fin N → ℕ} (ha : 0 < a) (hm : 0 < m)
    (hH : ∀ w, 0 < H w) (v : Fin N) : scale T a m H v ≤ allScale a m H :=
  Nat.le_of_dvd (Finset.prod_pos (fun w _ => Nat.mul_pos (Nat.mul_pos ha hm) (hH w)))
    (prod_dvd_prod_of_subset (below T v) univ (fun w => a * m * H w) (subset_univ _))

/-- The input tables, accompanied by their exact scaled semantics. No
division by the probability of a conditional event is required. -/
structure Data (f : Fin N → σ → ℝ) (bd : Fin N → Option σ → ℝ)
    (a m : ℕ) (H : Fin N → ℕ) where
  K : Fin N → Option σ → σ → ℤ
  G : Fin N → σ → ℤ
  Z : Fin N → Option σ → ℤ
  hK : ∀ v y s, (K v y s : ℝ) = T.κ v y s * a
  hG : ∀ v s, (G v s : ℝ) = f v s * H v
  hZ : ∀ v y, (Z v y : ℝ) = bd v y * scale T a m H v

namespace Data

variable {T : MarkovForest N σ} {f : Fin N → σ → ℝ} {bd : Fin N → Option σ → ℝ}
    {a m : ℕ} {H : Fin N → ℕ} (I : Data T f bd a m H) {tc : ℕ}

lemma update_cast (prev : Fin N → Option σ → ℤ) (v : Fin N) (hv : v.val < tc)
    (hp : ∀ u ∈ T.children v, ∀ y, (prev u y : ℝ) =
      T.outMsg f tc bd u y * scale T a m H u) (y : Option σ) :
    (updateRow T.children m I.K I.G prev v y : ℝ) =
      T.outMsg f tc bd v y * scale T a m H v := by
  rw [MarkovForest.outMsg, if_pos hv, split_scale]
  simp only [updateRow, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_prod,
    I.hK, I.hG, Nat.cast_mul, Nat.cast_prod, Finset.sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have he : (∏ u ∈ T.children v, (prev u (some s) : ℝ)) =
      ∏ u ∈ T.children v, T.outMsg f tc bd u (some s) * (scale T a m H u : ℝ) :=
    prod_congr rfl fun u hu => hp u hu _
  rw [he, prod_mul_distrib, T.nodeMsg_eq]
  ring

/-- Correctness at each computed row. The list need only cover the keys;
to tabulate each key exactly once, take a nodup enumeration. -/
theorem rows_cast (dom : List (Option σ)) (hall : ∀ y, y ∈ dom) (ht : tc ≤ N)
    (k : ℕ) (hk : k ≤ tc) (u : Fin N) (hu : tc-k ≤ u.val) (y : Option σ) :
    (rows T.children dom m tc I.K I.G I.Z k u y : ℝ) =
      T.outMsg f tc bd u y * scale T a m H u := by
  induction k generalizing u y with
  | zero =>
    rw [rows, I.hZ, MarkovForest.outMsg, if_neg (by omega)]
  | succ k ih =>
    let v : Fin N := ⟨tc-1-k, by omega⟩
    let old := rows T.children dom m tc I.K I.G I.Z k
    have step : rows T.children dom m tc I.K I.G I.Z (k+1) u =
        if u = v then cache dom (updateRow T.children m I.K I.G old v) else old u := by
      rw [rows, dif_pos (show k < tc ∧ tc ≤ N from ⟨hk,ht⟩)]
    rw [step]
    have hv : v.val = tc-1-k := rfl
    by_cases he : u = v
    · have rhs := congrArg (fun d => T.outMsg f tc bd d y * (scale T a m H d : ℝ)) he
      rw [if_pos he, cache_mem _ _ _ (hall y)]
      refine Eq.trans ?_ rhs.symm
      refine I.update_cast old v (by omega) ?_ y
      intro w hw z
      have := T.lt_of_mem_children hw
      exact ih (by omega) w (by omega) z
    · rw [if_neg he]
      have : u.val ≠ v.val := fun h => he (Fin.ext h)
      exact ih (by omega) u (by omega) y

/-- A single root product computes the message integral times the
product of all site scales. This does not enumerate root label vectors. -/
theorem total_cast (dom : List (Option σ)) (hall : ∀ y, y ∈ dom) (ht : tc ≤ N) :
    (total (T.front 0) T.children dom m tc I.K I.G I.Z : ℝ) =
      T.mpValue f tc bd * allScale a m H := by
  have he (u : Fin N) := I.rows_cast dom hall ht tc le_rfl u (by omega) none
  simp only [total, Int.cast_prod, he, prod_mul_distrib, ← Nat.cast_prod, scales_all]
  rw [T.front_zero, MarkovForest.mpValue]

end Data

/-- All real messages have magnitude at most one, for every parent state. -/
theorem out_abs (f : Fin N → σ → ℝ) (bd : Fin N → Option σ → ℝ)
    (hf : ∀ v s, |f v s| ≤ 1) (hb : ∀ v y, |bd v y| ≤ 1)
    (tc : ℕ) (v : Fin N) (y : Option σ) : |T.outMsg f tc bd v y| ≤ 1 := by
  suffices hs : ∀ k : ℕ, ∀ u : Fin N, N-u.val ≤ k → ∀ z, |T.outMsg f tc bd u z| ≤ 1 from
    hs N v (by omega) y
  intro k
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
    intro u hu z
    rw [MarkovForest.outMsg]
    split_ifs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (T.κ_sum u z).le)
      refine sum_le_sum fun s _ => ?_
      rw [abs_mul, abs_of_nonneg (T.κ_nonneg u z s), T.nodeMsg_eq, abs_mul, Finset.abs_prod]
      refine mul_le_of_le_one_right (T.κ_nonneg u z s) ?_
      refine mul_le_one₀ (hf u s) (prod_nonneg fun _ _ => abs_nonneg _) ?_
      refine prod_le_one (fun _ _ => abs_nonneg _) fun w hw => ?_
      have := T.lt_of_mem_children hw
      exact ih w (by omega) _
    · exact hb u z

/-- No intermediate message is larger in magnitude than the total scale. -/
theorem Data.rows_bound {T : MarkovForest N σ} {f : Fin N → σ → ℝ}
    {bd : Fin N → Option σ → ℝ} {a m : ℕ} {H : Fin N → ℕ} (I : Data T f bd a m H)
    (ha : 0 < a) (hm : 0 < m) (hH : ∀ w, 0 < H w)
    (hf : ∀ v s, |f v s| ≤ 1) (hb : ∀ v y, |bd v y| ≤ 1)
    (dom : List (Option σ)) (hall : ∀ y, y ∈ dom) {tc : ℕ} (ht : tc ≤ N)
    (k : ℕ) (hk : k ≤ tc) (u : Fin N) (hu : tc-k ≤ u.val) (y : Option σ) :
    (rows T.children dom m tc I.K I.G I.Z k u y).natAbs ≤ allScale a m H := by
  have h : |(rows T.children dom m tc I.K I.G I.Z k u y : ℝ)| ≤
      (scale T a m H u : ℝ) := by
    rw [I.rows_cast dom hall ht k hk u hu y, abs_mul,
      abs_of_nonneg (show 0 ≤ (scale T a m H u : ℝ) from Nat.cast_nonneg _)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (out_abs T f bd hf hb _ _ _)
  refine le_trans ?_ (scale_le T ha hm hH u)
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs]
  exact_mod_cast h

end CriticalCounting.Integration.Tapes.Compact.DP
