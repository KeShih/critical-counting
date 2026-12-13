import CriticalCounting.Ising.PortEvents.Raw
import CriticalCounting.Ising.TapeBridge
import Mathlib.Data.Fintype.EquivFin

/-!
# Binary integral for a signed single cycle (Ising §1.4)

A bijective alphabet relabel does not modify the path probability or any pair factor.
For every fixed positive length we construct a TapeBridge.Atom. To cover all lengths,
enumerate them as a list of atoms rather than padding, and include lengths one and two:
no graph simplicity assumption is needed for this identity on oriented cycle words.

Integration notes (review). Scope and status (review). Each `atom n` is a concrete `TapeBridge.Atom`, not a placeholder of the kind in `tapeBridge_hypothesis_trivial`. Its weight is the constant `3d`. Its tree is the relabelled killed-dart proposal chain `Raw.tape` (rows `rootLaw`/`proposal`, leftover mass killed). Its factors are the `N²+1` acceptance checks (`Raw.checks`, including the endpoint acceptance `1/(d h(last))`) plus `N` unary signs `t/w`. `atom_val` evaluates it exactly. `plan_target` identifies the plan value with `∑_{c ∈ OCyc U x, Forward rank c, Clear c} ∏_{f∈c} t(f)` on the port expansion. This is a sum over oriented rooted words, not over polymers. To reach `PowerSeries.coeff 1 (Bser U x)` (`coeff_one_Bser`) one still needs three things: (i) a signed half-sum lemma `∑_{Forward} g = ½ ∑_{OCyc} g` for injective `rank` and reversal-invariant, possibly negative `g` (`orientOK_forward` gives only an inequality for `g ≥ 0`); (ii) the 2-to-1 bridge between oriented words and polymers on the loopless, subcubic simple-graph expansion; (iii) `blockV = blockE = ∅`. For a non-injective `rank`, `Forward` may reject both orientations. Deviations from §1.4: one deterministic atom per length `1..|Ṽ|` replaces the uniform length in `3..|Ṽ|` and its factor `|Ṽ|−2`. Lengths 1 and 2 contribute zero on the simple-graph expansion. This is the fixed-length, all-positions-decode tape, not the referee spine route's stopped path (first return to `x`). The module covers only the single-component term `k = 1`. It supplies no child batches, counters, ancestor masks, shape recursion, retained masses, `ξ` restoration or Tape 2. It therefore does not discharge the bias hypothesis of `portExpansion_algorithm_eps_of_tapes`, which concerns every `k ≤ K`. See also `Device/Assembly`, which argues that for `k ≥ 2` the paper's device is not a polynomial-cost sum of such single atoms. `estimate_plan` is an exact-real error bound for the deterministic sweep `binaryOutput` (exact Gram oracle, noncomputable greedy representatives). The module has no bit, rational or work bound, and `line_children`/`line_front` are recorded but not used in any bound.

Update: item (i) is closed by `PolymerSums.lean` (`Polymer.plan_first`: target = coeff 1 of `Bser` on the expansion, by an exact bijection). The word/polymer bridge is `FromWord.lean`/`ToWord.lean` (a bijection between forward words and polymers); the signed half-sum lemma turns out not to be needed for `plan_target` (which already sums over forward words), only for relating `WalkNorm.rR` to the simple-cycle sum. Originally open (review majors): (i) the identification of `plan_target` with `PowerSeries.coeff 1 (Bser U x)` needs a signed half-sum lemma for `Forward` (`orientOK_forward` is only an inequality for `h ≥ 0`, but the `t`-products are signed) and the 2-to-1 oriented-word/polymer bridge, with empty blocks; (ii) this is the `k = 1` (single component, no children) case only and does not discharge the hypothesis of `portExpansion_algorithm_eps_of_tapes` for `k ≥ 2` (see the objection in `Device/Assembly.lean`).

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-finite-tape (sha256 9a1a155b...); rechecked here.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Finset
open CriticalCounting.Integration.Tapes

namespace CriticalCounting.Ising.PortEvents.FiniteTape

open CriticalCounting.Ising.Proposal WalkNorm Raw TapeBridge

section Transport

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {N K : ℕ}
variable (e : σ ≃ τ) (T : MarkovForest N σ)

/-- Recode a common state alphabet, including the parent state. -/
def transport : MarkovForest N τ where
  par := T.par
  par_lt := T.par_lt
  κ i p s := T.κ i (p.map e.symm) (e.symm s)
  κ_nonneg _ _ _ := T.κ_nonneg _ _ _
  κ_sum i p := (Equiv.sum_comp e.symm (T.κ i (p.map e.symm))).trans (T.κ_sum _ _)

def transportPair (f : PairFactor N σ) : PairFactor N τ where
  a := f.a
  b := f.b
  φ s t := f.φ (e.symm s) (e.symm t)
  abs_le _ _ := f.abs_le _ _

theorem transport_law (z : Fin N → τ) :
    (transport e T).law z = T.law (fun i => e.symm (z i)) := by
  simp only [MarkovForest.law, MarkovForest.pst, transport, Option.map_map, Function.comp_def]

theorem transport_integral (fs : Fin K → PairFactor N σ) :
    (transport e T).integralFactors (fun i => (transportPair e (fs i)).toFactor) =
      T.integralFactors (fun i => (fs i).toFactor) := by
  let q : (Fin N → τ) ≃ (Fin N → σ) :=
    { toFun := fun z i => e.symm (z i)
      invFun := fun z i => e (z i)
      left_inv := by intro z; funext i; simp
      right_inv := by intro z; funext i; simp }
  unfold MarkovForest.integralFactors MarkovForest.integral
  refine Eq.trans ?_ (Equiv.sum_comp q (fun z =>
    T.law z * prodFactors (fun i => (fs i).toFactor) z))
  refine sum_congr rfl fun z _ => ?_
  rw [transport_law]
  rfl

end Transport

section Chain

variable {σ : Type*} [Fintype σ] {n : ℕ}
  (T : MarkovForest (n+1) σ) (hline : T.par = linePar)

include hline in
theorem line_pidx (u : Fin (n+1)) : T.pidx u = u.val := by
  refine Fin.cases ?_ (fun i => ?_) u
  · simp [MarkovForest.pidx, hline, linePar]
  · simp [MarkovForest.pidx, hline, linePar]

include hline in
theorem line_children (t : Fin (n+1)) : (T.children t).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => Fin.ext ?_
  exact (line_pidx T hline a).symm.trans
    (((T.pidx_eq_succ_iff a t).mpr (T.mem_children.mp ha)).trans
      (((T.pidx_eq_succ_iff b t).mpr (T.mem_children.mp hb)).symm.trans (line_pidx T hline b)))

include hline in
theorem line_front (k : ℕ) : (T.front k).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => Fin.ext ?_
  obtain ⟨h₁,h₂⟩ := T.mem_front.mp ha
  obtain ⟨h₃,h₄⟩ := T.mem_front.mp hb
  rw [line_pidx T hline] at h₂ h₄
  exact le_antisymm (h₂.trans h₃) (h₄.trans h₁)

end Chain

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Δ : ℕ}
  (H : WeightedMultigraph V E) (pf ps : E → Fin Δ)
  (U : Finset (V × Fin Δ)) (x : V × Fin Δ)
  (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
  (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)
  (rank : XDart V E Δ → ℕ)
  (blockV : Finset (V × Fin Δ)) (blockE : Finset (XEdge V E Δ))

local notation "A" => Option (XDart V E Δ)

def width (V E : Type*) [Fintype V] [Fintype E] (Δ : ℕ) : ℕ :=
  (Fintype.card V * (Δ - 1) + Fintype.card E) * 2

def code (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Δ : ℕ) :
    Option (XDart V E Δ) ≃ Fin (width V E Δ + 1) :=
  Fintype.equivFinOfCardEq (alphabet_size (V := V) (E := E) (Δ := Δ))

def signQuery (hΔ : 2 ≤ Δ) (ht : ∀ e, |H.t e| ≤ 1 / dR Δ)
    {N : ℕ} (i : Fin N) : PairFactor N A where
  a := i
  b := i
  φ a _ := signed H pf ps a
  abs_le a _ := signed_bound H pf ps hΔ ht a

/-- N²+1 acceptance checks and N unary signs. -/
def signedChecks (hΔ : 2 ≤ Δ) (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (n : ℕ) :
    Fin ((n+1)*(n+1)+1+(n+1)) → PairFactor (n+1) A :=
  Fin.append (checks H pf ps U x rank blockV blockE hΔ n) (signQuery H pf ps hΔ ht)

theorem signedChecks_eq (n : ℕ) (z : Fin (n+1) → A) :
    prodFactors (fun k => (signedChecks H pf ps U x rank blockV blockE hΔ ht n k).toFactor) z =
      prodFactors (fun k => (checks H pf ps U x rank blockV blockE hΔ n k).toFactor) z *
        ∏ i, signed H pf ps (z i) := by
  unfold prodFactors signedChecks
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-- One binary atom for a fixed positive length. -/
def atom (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) (n : ℕ) : Atom where
  n := n+1
  s := width V E Δ
  r := (n+1)*(n+1)+1+(n+1)
  wt := 3 * dR Δ
  tree := transport (code V E Δ) (tape H pf ps U x hΔ hinj n)
  fs k := transportPair (code V E Δ) (signedChecks H pf ps U x rank blockV blockE hΔ ht n k)

theorem atom_val (n : ℕ) :
    (atom H pf ps U x rank blockV blockE hΔ hinj ht n).val =
      ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n,
        (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod := by
  unfold Atom.val atom
  rw [transport_integral]
  unfold MarkovForest.integralFactors
  refine Eq.trans ?_ (integrate_signed H pf ps U x hΔ hinj rank blockV blockE n)
  exact congrArg (fun G : (Fin (n+1) → A) → ℝ =>
    3 * dR Δ * (tape H pf ps U x hΔ hinj n).integral G)
    (funext fun z => signedChecks_eq H pf ps U x hΔ ht rank blockV blockE n z)

theorem atom_load (n : ℕ) :
    (atom H pf ps U x rank blockV blockE hΔ hinj ht n).load =
      3 * dR Δ * ((n + 1 : ℕ) : ℝ) := by
  change |3 * dR Δ| * ((n + 1 : ℕ) : ℝ) = _
  rw [abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) (dR_pos hΔ))]

theorem atom_children (n : ℕ) (i : Fin (n+1)) :
    ((atom H pf ps U x rank blockV blockE hΔ hinj ht n).tree.children i).card ≤ 1 :=
  line_children _ rfl i

theorem atom_front (n k : ℕ) :
    ((atom H pf ps U x rank blockV blockE hΔ hinj ht n).tree.front k).card ≤ 1 :=
  line_front _ rfl k

open Classical in
/-- All accepted oriented words. Length is deliberately *not* hard-coded to start at 3. -/
def allWords : Finset (List (XDart V E Δ)) :=
  (OCyc H pf ps U x).filter (Accepted H pf ps U x rank blockV blockE)

theorem mem_allWords {c : List (XDart V E Δ)} :
    c ∈ allWords H pf ps U x rank blockV blockE ↔ Accepted H pf ps U x rank blockV blockE c := by
  classical
  rw [allWords, mem_filter]
  exact ⟨fun hc => hc.2, fun hc => ⟨(mem_OCyc H pf ps).mpr hc.1, hc⟩⟩

theorem sum_by_length (g : List (XDart V E Δ) → ℝ) :
    (∑ n ∈ range (Fintype.card (V × Fin Δ)),
      ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n, g c) =
      ∑ c ∈ allWords H pf ps U x rank blockV blockE, g c := by
  have hlen : ∀ c ∈ allWords H pf ps U x rank blockV blockE,
      c.length - 1 ∈ range (Fintype.card (V × Fin Δ)) := by
    intro c hc
    have ho := ((mem_allWords H pf ps U x rank blockV blockE).mp hc).1
    have hp := List.length_pos_of_ne_nil ho.ne_nil
    have hu := length_le_of_isOCyc H pf ps ho
    rw [mem_range]
    omega
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := fun c => c.length - 1) hlen g)
  refine sum_congr rfl fun n _ => sum_congr ?_ (fun _ _ => rfl)
  ext c
  rw [mem_wordsAt, mem_filter, mem_allWords]
  constructor
  · rintro ⟨hc,ha⟩
    exact ⟨ha, by omega⟩
  · rintro ⟨ha,hc⟩
    have hp := List.length_pos_of_ne_nil ha.1.ne_nil
    exact ⟨by omega, ha⟩

/-- A plan with one atom per allowed length; no padding states or length-dependent
multiplicity factors are needed. -/
def plan (hΔ : 2 ≤ Δ) (hinj : Function.Injective (H.endPort pf ps))
    (ht : ∀ e, |H.t e| ≤ 1 / dR Δ) : List Atom :=
  List.ofFn fun i : Fin (Fintype.card (V × Fin Δ)) =>
    atom H pf ps U x rank blockV blockE hΔ hinj ht i.val

theorem plan_target :
    target (plan H pf ps U x rank blockV blockE hΔ hinj ht) =
      ∑ c ∈ allWords H pf ps U x rank blockV blockE,
        (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod := by
  rw [target, plan, List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_apply, atom_val]
  refine Eq.trans ?_ (sum_by_length H pf ps U x rank blockV blockE
    (fun c => (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod))
  exact Fin.sum_univ_eq_sum_range (fun n =>
    ∑ c ∈ wordsAt H pf ps U x rank blockV blockE n,
      (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod) _

theorem plan_load :
    load (plan H pf ps U x rank blockV blockE hΔ hinj ht) ≤
      3 * dR Δ * (Fintype.card (V × Fin Δ) : ℝ) ^ 2 := by
  rw [load, plan, List.map_ofFn, Fin.sum_ofFn]
  simp only [Function.comp_apply, atom_load]
  have hp : 0 ≤ 3 * dR Δ := mul_nonneg (by norm_num) (dR_pos hΔ).le
  calc
    _ ≤ ∑ _i : Fin (Fintype.card (V × Fin Δ)), 3 * dR Δ * (Fintype.card (V × Fin Δ) : ℝ) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt) hp)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- A deterministic exact-real binary sweep for the accepted single-cycle sum. -/
theorem estimate_plan (M : ℕ) [NeZero M] :
    |estimate (plan H pf ps U x rank blockV blockE hΔ hinj ht) M -
      ∑ c ∈ allWords H pf ps U x rank blockV blockE,
        (c.map (fun f => (H.expand Δ pf ps).t f.1)).prod| ≤
      3 * dR Δ * (Fintype.card (V × Fin Δ) : ℝ) ^ 2 / √(M : ℝ) := by
  rw [← plan_target H pf ps U x hΔ hinj ht rank blockV blockE]
  exact (estimate_error _ M).trans (div_le_div_of_nonneg_right
    (plan_load H pf ps U x hΔ hinj ht rank blockV blockE) (Real.sqrt_nonneg _))

end CriticalCounting.Ising.PortEvents.FiniteTape

