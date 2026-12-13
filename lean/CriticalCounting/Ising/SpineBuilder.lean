import CriticalCounting.Ising.SpineJoint
import CriticalCounting.Integration.Tapes.IntegerGreedy

/-!
# Building the positive two-objective sweep and its pooled outputs

A local rule is called on the already-processed representatives only.
Its score uses the two touched products and the avoidance oracle. The
same choices determine both lists. The real-valued picker is a witness,
not an efficient evaluation algorithm. For a single root the compressed
output consists of exactly M weighted slots, with repetitions retained.

Integration notes (review). Scope. Everything here concerns an abstract positive-transition MarkovForest T, abstract Tests D, an abstract Exterior E and an avoidance oracle ψ with ∀ S, |ψ S − exactAvoid S| ≤ ζ (only pair unions are actually used). Nothing ties T, D, E or ψ to the Ising decoder, to row (a,x), to capLaw/rowIntegral, or to SpineScalar's φ. `tables_step`/`tables_supported` turn any picker that is greedy for the two-objective kernel U + V·ψ at every (i, W, v) into a Supported table whose every cut is a `Step`. `realPick` (noncomputable greedySeq) is one such picker. `integerPick` is another, but only given a caller-supplied `Archive`: denominator-cleared `Grid` certificates for every (i, W, v), with exact cleared U, V and pair values of ψ (see `cells`). No lemma derives an Archive from input clearing hypotheses, and nothing here is executable. This picker is distinct from, and not connected to, the executable `Integration.Tapes.Compact.DP.Input.picker` of Provider.lean, which targets the single-objective PairFactor Gram over all blocks. Grid carries its own enumeration bijection, so IntegerGreedy's 'pinned to Classical labels' major does not arise here. `Grid.minimizes` duplicates `Table.intPick_greedy`. For a single root, `component` proves the per-list `Pool.Bucket` for (M⁻¹ΣH − T.integral accept, M⁻¹ΣHF − T.integral observable), with H, F read at M decoded samples of positive law. `pool_change` only packages such components into a `Pool.Swap`. Both the decoder identity b − a = value H F − ΣJ/ΣQ and the floor γ ≤ ΣQ are hypotheses. Hence the `Pool.Hybrid` premise of `SpineLayer.canonical_query` is still NOT discharged. Four things remain open: the row-by-row Swap chain from mean(capLaw) to est s with the exterior recomputed per row, the identification of Q and J with the route's Q_{a,x} and N_x, the link of γ to `kept_cap`, and the instantiation of T, D, E, ψ. No cost model is formalized.

Review major: this module does not construct the `Pool.Hybrid` witnesses that `SpineLayer.canonical_query` / `SpineAnalytic.canonical_analytic` take as a premise; `pool_change` assumes the decoder identity and the floor `γ ≤ ΣQ`, and the forest, tests, exterior and oracle are abstract (not tied to the Ising decoder, `capLaw` or `kept_cap`).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-builder (sha256 33f69c12...; one `letI` → `let` lint fix on integration); rechecked here.
-/

/-- Combine integer cells for U, V and the exterior approximation. The
three denominators may differ. No ratio of parent masses is formed. -/
def CriticalCounting.Ising.Spine.Positive.combineCell
    (u v p : ℕ) (x y z : ℤ) : ℤ := x * v * p + y * z * u

noncomputable section
open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive

variable {N M K L : ℕ} [NeZero M] {σ Z A : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype Z] [DecidableEq A] (T : MarkovForest N σ) (t : Fin N) (y : Option σ)
  (D : Tests N K L σ A) (E : Exterior Z A) (R : Reps N σ M) (ψ : Finset A → ℝ)

def exactAvoid (S : Finset A) : ℝ := ∑ z, E.π z * avoid (E.blocked z) S

def Oracle (ζ : ℝ) : Prop := ∀ S, |ψ S - exactAvoid E S| ≤ ζ

def pairValue (c d : Choice T t y M) : ℝ :=
  ψ ((jointCut T t y D E R).right c ∪ (jointCut T t y D E R).right d)

def kernel : Choice T t y M → Choice T t y M → ℝ :=
  (jointCut T t y D E R).table (pairValue T t y D E R ψ)

theorem pair_accurate {ζ : ℝ} (h : Oracle E ψ ζ) :
    (jointCut T t y D E R).Accurate (pairValue T t y D E R ψ) ζ :=
  fun c d => h ((jointCut T t y D E R).right c ∪ (jointCut T t y D E R).right d)

/-- The score never reads an unprocessed representative. -/
theorem kernel_congr {R' : Reps N σ M} (ha : ∀ u : Fin N, t < u → R u = R' u) :
    kernel T t y D E R ψ = kernel T t y D E R' ψ := by
  have hd : ∀ x ι, T.decode (t.val + 1) R x ι = T.decode (t.val + 1) R' x ι :=
    fun x ι => T.decode_congr_reps (fun u hu => ha u (by show t.val < u.val; omega)) x ι
  funext c d
  simp only [kernel, Cut.table, Cut.U, Cut.V, pairValue, jointCut, blockG, hd,
    T.blockAsg_congr_reps ha]

abbrev Picker (m : ℕ) := (i : Fin N) → Reps N σ m → Picks T i m

def Minimizes (pick : Picker T M) : Prop :=
  ∀ i W v, IsGreedy (kernel T i v D E W ψ) (mixWt T i v) (pick i W v)

def tables (pick : Picker T M) : Reps N σ M :=
  Compact.mkReps T (fun i W v k => (pick i W v k).val)

theorem installed (pick : Picker T M) :
    Chosen T t (tables T pick) (pick t (restrictAbove t (tables T pick))) := by
  have ha : ∀ u : Fin N, t < u → restrictAbove t (tables T pick) u = tables T pick u :=
    fun u hu => restrictAbove_of_lt _ hu
  intro v i
  unfold unpack
  unfold tables at *
  rw [Compact.mkReps_eq, T.blockAsg_congr_reps ha]

theorem tables_supported (pick : Picker T M) : Supported T (tables T pick) :=
  fun i => ⟨_, installed T i pick⟩

theorem tables_step {ζ : ℝ} (ho : Oracle E ψ ζ) (pick : Picker T M)
    (hp : Minimizes T D E ψ pick) :
    Step T t D E (tables T pick) ζ := by
  let W := tables T pick
  have ha : ∀ u : Fin N, t < u → restrictAbove t W u = W u :=
    fun u hu => restrictAbove_of_lt _ hu
  refine ⟨_, installed T t pick, fun v => ⟨_, pair_accurate T t v D E W ψ ho, ?_⟩⟩
  have hg := hp t (restrictAbove t W) v
  rw [kernel_congr T t v D E (restrictAbove t W) ψ ha] at hg
  exact hg

theorem choice_nonempty : Nonempty (Choice T t y M) := by
  have h := mixWt_sum T t y (M := M)
  by_contra h0
  rw [not_nonempty_iff] at h0
  simp at h

def realPick (m : ℕ) [NeZero m] : Picker T m := fun i W v =>
  letI : Nonempty (Choice T i v m) := choice_nonempty T i v
  greedySeq (kernel T i v D E W ψ) (mixWt T i v)

theorem real_minimizes (m : ℕ) [NeZero m] :
    Minimizes T D E ψ (realPick T D E ψ m) := by
  intro i W v
  let : Nonempty (Choice T i v m) := choice_nonempty T i v
  exact greedySeq_isGreedy (kernel T i v D E W ψ) (mixWt T i v)

def numbering (h : (T.front 0).card = 1) (m : ℕ) : Fin m ≃ Compact.Slots (T.front 0) m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Compact.slots_card, h, pow_one])

def sample (h : (T.front 0).card = 1) (i : Fin M) : Fin N → σ :=
  T.decode 0 R x0 (Compact.fill (T.front 0) (numbering T h M i))

theorem sample_eq (h : (T.front 0).card = 1) (F : (Fin N → σ) → ℝ) :
    Compact.rootAvg T R F = (M:ℝ)⁻¹ * ∑ i : Fin M, F (sample T R h i) := by
  have hu : uw (T.front 0).card M = (M:ℝ)⁻¹ := by rw [uw, h, pow_one]
  unfold Compact.rootAvg
  rw [hu, ← Finset.mul_sum]
  refine congrArg (fun a => (M:ℝ)⁻¹ * a) ?_
  exact (Equiv.sum_comp (numbering T h M)
    (fun z => F (T.decode 0 R x0 (Compact.fill (T.front 0) z)))).symm

theorem sample_supported (h : (T.front 0).card = 1) (pick : Picker T M) (i : Fin M) :
    0 < T.law (sample T (tables T pick) h i) :=
  root_support T (tables T pick) (tables_supported T pick) (numbering T h M i)

/-- Padding is a numerical telescope of zero changes; it does not add
fake states or alter the physical Markov law. -/
theorem pad {m n l : ℕ} {ζ q j : ℝ} (h : Pool.Bucket n m ζ q j) (hn : n ≤ l) :
    Pool.Bucket l m ζ q j := by
  induction l, hn using Nat.le_induction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨dq, dj, hp, hq, hj⟩ := ih
    refine ⟨Fin.cons 0 dq, Fin.cons 0 dj, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, by simp, fun i => Fin.elim0 i,
          by simp, by simp⟩
      | succ i => simpa only [Fin.cons_succ] using hp i
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using hq
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using hj

/-- A fixed-length output component before pooling. -/
def Component (m l : ℕ) (ζ q j : ℝ) (H F : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ H i) ∧ (∀ i, |F i| ≤ 1) ∧
  Pool.Bucket l m ζ ((m:ℝ)⁻¹ * (∑ i, H i) - q) ((m:ℝ)⁻¹ * (∑ i, H i * F i) - j)

theorem component {ζ : ℝ} {l : ℕ} (hn : N ≤ l) (h : (T.front 0).card = 1)
    (ho : Oracle E ψ ζ) (pick : Picker T M) (hp : Minimizes T D E ψ pick) :
    Component M l ζ (T.integral (prodFactors D.accept)) (T.integral (observable D E))
      (fun i => prodFactors D.accept (sample T (tables T pick) h i))
      (fun i => factor D E (sample T (tables T pick) h i)) := by
  refine ⟨fun _ => accept_nonneg D _, fun _ => factor_bound D E _, ?_⟩
  have hb := bucket T D E (tables T pick) (fun i => tables_step T i D E ψ ho pick hp)
  rw [sample_eq T _ h, sample_eq T _ h] at hb
  exact pad hb hn

/-- The mass against which the joint list is normalized is a sum over
all lengths, not a per-length minimum. -/
theorem pool_change {m n l : ℕ} {ζ γ a b : ℝ} {Q J : Fin n → ℝ} {H F : Pool.Lists n m}
    (hQ : γ ≤ ∑ i, Q i) (hc : ∀ i, Component m l ζ (Q i) (J i) (H i) (F i))
    (he : b - a = Pool.value H F - (∑ i, J i) / (∑ i, Q i)) :
    Pool.Swap n m l ζ γ a b :=
  Or.inr ⟨Q, J, H, F, hQ, fun i => (hc i).1, fun i => (hc i).2.1,
    fun i => (hc i).2.2, he⟩

/-! ## Integer implementation of the supported comparison -/

/-- An enumeration of positive candidates and two denominator-cleared
tables. This is a local certificate, not a bit complexity assumption. -/
structure Grid {ι : Type} (Γ : ι → ι → ℝ) (w : ι → ℝ) where
  n : ℕ
  e : Fin (n+1) ≃ ι
  W : ℕ
  H : ℕ
  hW : 0 < W
  hH : 0 < H
  mass : Fin (n+1) → ℤ
  cell : Fin (n+1) → Fin (n+1) → ℤ
  hw : ∀ i, w (e i) * W = (mass i : ℝ)
  hh : ∀ i j, Γ (e i) (e j) * H = (cell i j : ℝ)

namespace Grid
variable {ι : Type} [Fintype ι] {Γ : ι → ι → ℝ} {w : ι → ℝ} (g : Grid Γ w)

def curve (i : Fin (g.n+1)) : ℚ := g.mass i / (g.W : ℚ)
def matrix (i j : Fin (g.n+1)) : ℚ := g.cell i j / (g.H : ℚ)
def pick (j : ℕ) := g.e (Compact.intPick g.W g.mass g.cell j)

lemma curve_cast (i : Fin (g.n+1)) : (g.curve i : ℝ) = w (g.e i) := by
  unfold curve
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr g.hW.ne')).mpr (g.hw i).symm

lemma matrix_cast (i j : Fin (g.n+1)) : (g.matrix i j : ℝ) = Γ (g.e i) (g.e j) := by
  unfold matrix
  push_cast
  exact (div_eq_iff (Nat.cast_ne_zero.mpr g.hH.ne')).mpr (g.hh i j).symm

lemma intPick_eq : Compact.intPick g.W g.mass g.cell = qSeq g.matrix g.curve := by
  funext j
  have h := TapeInt.prefix_eq g.matrix g.curve (w := g.mass) (G := g.cell)
    g.hW g.hH (fun _ => (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr g.hW.ne')).symm)
    (fun _ _ => (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr g.hH.ne')).symm) (j+1)
  rw [TapeInt.zPrefix, qPrefix] at h
  have he := congrArg List.getLast? h
  rw [List.getLast?_concat, List.getLast?_concat] at he
  exact Option.some.inj he

theorem minimizes : IsGreedy Γ w g.pick := by
  unfold pick
  rw [g.intPick_eq]
  let c := qSeq g.matrix g.curve
  have he (j : ℕ) (i : Fin (g.n+1)) :
      approxPhi Γ w (fun k => g.e (c k)) j (g.e i) =
        approxPhi (fun a b => (g.matrix a b : ℝ)) (fun a => (g.curve a : ℝ)) c j i := by
    have hs := Equiv.sum_comp g.e (fun b => w b * Γ b (g.e i))
    simp only [approxPhi, g.matrix_cast, g.curve_cast, hs]
  intro j z
  obtain ⟨i,rfl⟩ := g.e.surjective z
  exact (he j (c j)).le.trans ((qSeq_isGreedy g.matrix g.curve j i).trans (he j i).ge)

end Grid

/-- Three independently scaled arrays produce the correct joint score.
The tables are supplied for this one support enumeration, not the full
state × M^N array. -/
def cells {n W u v p : ℕ} (e : Fin (n+1) ≃ Choice T t y M)
    (hw : 0 < W) (hu : 0 < u) (hv : 0 < v) (hp : 0 < p)
    (w : Fin (n+1) → ℤ) (a b d : Fin (n+1) → Fin (n+1) → ℤ)
    (hw' : ∀ i, mixWt T t y (e i) * W = (w i : ℝ))
    (ha : ∀ i j, (jointCut T t y D E R).U (e i) (e j) * u = (a i j : ℝ))
    (hb : ∀ i j, (jointCut T t y D E R).V (e i) (e j) * v = (b i j : ℝ))
    (hd : ∀ i j, pairValue T t y D E R ψ (e i) (e j) * p = (d i j : ℝ)) :
    Grid (kernel T t y D E R ψ) (mixWt T t y) where
  n := n
  e := e
  W := W
  H := u*v*p
  hW := hw
  hH := by positivity
  mass := w
  cell i j := combineCell u v p (a i j) (b i j) (d i j)
  hw := hw'
  hh i j := by
    unfold kernel Cut.table combineCell
    push_cast
    rw [← ha, ← hb, ← hd]
    ring

abbrev Archive (m : ℕ) [NeZero m] :=
  ∀ i (W : Reps N σ m) v, Grid (kernel T i v D E W ψ) (mixWt T i v)

def integerPick (archive : Archive T D E ψ M) : Picker T M :=
  fun i W v => (archive i W v).pick

theorem integer_minimizes (archive : Archive T D E ψ M) :
    Minimizes T D E ψ (integerPick T D E ψ archive) :=
  fun i W v => (archive i W v).minimizes

end CriticalCounting.Ising.Spine.Positive
end
