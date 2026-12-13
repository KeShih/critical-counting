import CriticalCounting.Ising.Tail.Main
import CriticalCounting.Integration.Tapes.Binary

/-!
# Conditional reduction from the retained binary tapes to the Ising algorithm

Each shape may have a different tape size, alphabet, signed outer multiplier and
number of pair tests. We budget half the coefficient tolerance for the combined
bias of the retained representation and half for the binary Gram procedure.

This is an exact-real composition theorem. Constructing the retained plans from
the graph with small bias, and the bit and work bounds, are separate tasks.
-/

noncomputable section
open Finset
namespace CriticalCounting.Ising
open CriticalCounting.Integration.Tapes WeightedMultigraph

namespace TapeBridge

/-- One weighted binary Markov-forest integral; no common tape size is required. -/
structure Atom where
  n : ℕ
  s : ℕ
  r : ℕ
  wt : ℝ
  tree : MarkovForest n (Fin (s + 1))
  fs : Fin r → PairFactor n (Fin (s + 1))

def Atom.val (a : Atom) : ℝ :=
  a.wt * a.tree.integralFactors (fun i => (a.fs i).toFactor)

def Atom.out (a : Atom) (M : ℕ) [NeZero M] : ℝ :=
  a.wt * a.tree.binaryOutput (M := M) a.fs

def Atom.load (a : Atom) : ℝ := |a.wt| * a.n

lemma Atom.err (a : Atom) (M : ℕ) [NeZero M] :
    |a.out M - a.val| ≤ a.load / √(M : ℝ) := by
  unfold Atom.out Atom.val Atom.load
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (a.tree.binaryOutput_error (M := M) a.fs) (abs_nonneg _)

def target (L : List Atom) : ℝ := (L.map Atom.val).sum

def estimate (L : List Atom) (M : ℕ) [NeZero M] : ℝ :=
  (L.map fun a => a.out M).sum

def load (L : List Atom) : ℝ := (L.map Atom.load).sum

lemma estimate_error (L : List Atom) (M : ℕ) [NeZero M] :
    |estimate L M - target L| ≤ load L / √(M : ℝ) := by
  induction L with
  | nil => simp [estimate, target, load]
  | cons a L ih =>
    simp only [estimate, target, load, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_sub_add_comm, add_div]
    exact (abs_add_le _ _).trans (add_le_add (a.err M) ih)

lemma load_nonneg (L : List Atom) : 0 ≤ load L := by
  induction L with
  | nil => simp [load]
  | cons a L ih =>
    simp only [load, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) ih

lemma load_le (L : List Atom) {W N : ℝ} (hW : 0 ≤ W)
    (hw : ∀ a ∈ L, |a.wt| ≤ W) (hn : ∀ a ∈ L, (a.n : ℝ) ≤ N) :
    load L ≤ L.length * (W * N) := by
  induction L with
  | nil => simp [load]
  | cons a L ih =>
    have ha : a.load ≤ W * N :=
      mul_le_mul (hw a List.mem_cons_self) (hn a List.mem_cons_self) (Nat.cast_nonneg _) hW
    have hb := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
      (fun b hb => hn b (List.mem_cons_of_mem _ hb))
    simp only [load, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at hb ⊢
    exact (add_le_add ha hb).trans_eq (add_comm _ _)

/-- A common count of representatives per parent state is enough for all shapes
of the query. The extra 1 handles the empty plan and all-zero weights. -/
def reps (L : List Atom) (η : ℝ) : ℕ := ⌈(2 * load L / η) ^ 2⌉₊ + 1

instance (L : List Atom) (η : ℝ) : NeZero (reps L η) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Concrete budget if the plan contains at most 4^k shapes and the absolute
multipliers are at most ξ⁻ᵏ. This concerns the representative count only. -/
lemma reps_le_of_shapes (L : List Atom) {η ξ N : ℝ} {k : ℕ}
    (hη : 0 < η) (hξ : 0 < ξ) (hN : 0 ≤ N) (hc : L.length ≤ 4 ^ k)
    (hw : ∀ a ∈ L, |a.wt| ≤ (ξ⁻¹) ^ k) (hn : ∀ a ∈ L, (a.n : ℝ) ≤ N) :
    reps L η ≤ ⌈(2 * (4 ^ k * ((ξ⁻¹) ^ k * N)) / η) ^ 2⌉₊ + 1 := by
  have hlen : (L.length : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast hc
  have hL := (load_le L (by positivity) hw hn).trans
    (mul_le_mul_of_nonneg_right hlen (by positivity))
  have h0 := load_nonneg L
  unfold reps
  exact Nat.add_le_add_right (Nat.ceil_mono (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 2))
      hη.le) 2)) 1

def approx (L : List Atom) (η : ℝ) : ℝ := estimate L (reps L η)

lemma approx_error (L : List Atom) {y η : ℝ} (hη : 0 < η)
    (hbias : |target L - y| ≤ η / 2) : |approx L η - y| ≤ η := by
  have hM : 0 < (reps L η : ℝ) := by unfold reps; positivity
  have hsq : (2 * load L / η) ^ 2 ≤ (reps L η : ℝ) := by
    unfold reps
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hδ := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hδ
  have hlin := (div_le_iff₀ hη).mp ((le_abs_self _).trans hδ)
  have hhalf : load L / √(reps L η : ℝ) ≤ η / 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hM)]
    linarith
  have ht : |approx L η - target L| ≤ η / 2 := (estimate_error L _).trans hhalf
  exact (abs_sub_le (approx L η) (target L) y).trans ((add_le_add ht hbias).trans_eq (by ring))

end TapeBridge

open TapeBridge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Binary tape plans of combined bias at most half the requested tolerance
suffice. In particular no accuracy premise on the *computed* oracle remains. -/
theorem portExpansion_algorithm_eps_of_tapes [Nonempty V]
    (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ) (hΔ : 3 ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (plan : Finset (V × Fin Δ) → V × Fin Δ → ℕ → List Atom)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order) :
    let K := truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    let η := oracleTol K (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)
    (∀ p ∈ queries univ order, ∀ k : ℕ, 1 ≤ k → k ≤ K →
      |target (plan p.1 p.2 k) - PowerSeries.coeff k ((portExpansion t P).Bser p.1 p.2)| ≤ η / 2) →
    let orc := fun U x k => approx (plan U x k) η
    0 < algorithm orc K order ∧
      |Real.log (algorithm orc K order) - Real.log (ZSimple G t)| ≤ ε := by
  intro K η hbias orc
  have hη : 0 < η := by
    have hρ := ratioConst_pos hΔ
    have hn := Fintype.card_pos (α := V)
    have hd : 0 < Δ := by omega
    unfold η oracleTol
    positivity
  apply portExpansion_algorithm_eps_of_oracle t P hΔ ht orc hε hε1 order hnd hall
  intro p hp k hk hk'
  exact approx_error _ hη (hbias p hp k hk hk')

end CriticalCounting.Ising
