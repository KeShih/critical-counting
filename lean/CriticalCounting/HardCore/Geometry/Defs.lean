import CriticalCounting.HardCore.Geometry.G3
import CriticalCounting.HardCore.Geometry.Score

/-!
# Raw scores, closed neighbourhoods and the bare run (Appendix C.2, definitions)

Paper, Appendix C.2:

> A bare run stops at its first missing or repeated pivot, at time `b∗`; an initial incoming
> edge is fixed unless the initial slot is loose. Loose first-step weights and directed ones
> differ by at most a constant. [...]
> For dyadic `j` let `B_j(x) = Σ_z G_{[j/4,2j]}(x, z)²`. [...] Take `j0` dyadic above
> `C_d log(2n)` and `B(x) = Σ_{j≥j0} B_j(x)/j`. [...] Let `b(D) = Σ_{z∈D} B(z)`.

## Definitions

* `nbhd G x = N[x]` (closed neighbourhood); `greenN G d y S = Σ_{z ∈ S} G(y, z)` for a vertex
  set `S` (the paper's `G(y, D)`).
* `greenIcc G d a b x z = G_{[a,b]}(x, z)`; `Bj G d j x = Σ_z G_{[j/4, 2j]}(x, z)²`;
  `Bsc G d k0 x = Σ_{k0 ≤ k < n+3} B_{2^k}(x)/2^k` (the paper's `B(x)` with `j0 = 2^{k0}`;
  dyadic `j ≥ 4n` contribute nothing); `bD G d k0 D = Σ_{z ∈ D} B(z)`.
* The **bare run** from an initial live state `q₀` (a simple path, head first; `q₀ = [x]` is a
  loose start, `q₀ = [x, u]` a start with fixed incoming edge `u x`, longer `q₀` a live prefix):
  - `slots d l = d + 1` if `l` is a single vertex (loose slot), else `d`;
  - `runW d q₀ l = Π 1/slots` along the steps from `q₀` to its extension `l` (the probability
    that the run follows `l`; missing or repeated pivots terminate it, so live prefixes are
    exactly the simple extensions `ext G t q₀`);
  - `runSum G d q₀ f = E Σ_{t<b∗} f(X_t)`;
  - `stopW G d q₀ l = runW · (1 − #fresh continuations / slots)`: the probability that the
    run's final simple word is `l` (`stopW_total`: these add up to one);
  - `runProb G d q₀ A = Pr[A(final word)]`;
  - `word q₀ l`: the run's positions `X_0, …, X_t` in chronological order.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real

namespace CriticalCounting.HardCore.Geometry

open CriticalCounting.HardCore.Walk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (d : ℕ)

/-! ### Neighbourhoods and set-valued Green sums -/

/-- The closed neighbourhood `N[x]`. -/
def nbhd (x : V) : Finset V := insert x (G.neighborFinset x)

/-- `G(y, S) = Σ_{z ∈ S} G(y, z)`. -/
def greenN (y : V) (S : Finset V) : ℝ := ∑ z ∈ S, green G d y z

/-- `G_{[a,b]}(x, z)`. -/
abbrev greenIcc (a b : ℕ) (x z : V) : ℝ := greenS G d (Icc a b) x z

/-! ### Raw scores -/

/-- `B_j(x) = Σ_z G_{[j/4, 2j]}(x, z)²`. -/
def Bj (j : ℕ) (x : V) : ℝ := ∑ z, greenIcc G d (j / 4) (2 * j) x z ^ 2

/-- `B(x) = Σ_{j ≥ j0 dyadic} B_j(x)/j` with `j0 = 2^{k0}` (terms with `2^k ≥ 4n` vanish). -/
def Bsc (k0 : ℕ) (x : V) : ℝ :=
  ∑ k ∈ Ico k0 (Fintype.card V + 3), Bj G d (2 ^ k) x / 2 ^ k

/-- `b(D) = Σ_{z ∈ D} B(z)`. -/
def bD (k0 : ℕ) (D : Finset V) : ℝ := ∑ z ∈ D, Bsc G d k0 z

/-! ### The bare run -/

/-- Slots at a state: `d + 1` at a loose start (single vertex), `d` otherwise. -/
def slots (l : List V) : ℝ := if l.length ≤ 1 then (d : ℝ) + 1 else d

/-- The probability that the bare run from `q₀` follows its extension `l`:
`Π_{i < t} 1/slots(l.drop (i + 1))`, `t = |l| − |q₀|`. -/
def runW (q₀ l : List V) : ℝ :=
  ∏ i ∈ range (l.length - q₀.length), (slots d (l.drop (i + 1)))⁻¹

/-- `E Σ_{t<b∗} f(X_t)` for the bare run from `q₀`. -/
def runSum (q₀ : List V) (f : V → ℝ) : ℝ :=
  ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q₀, runW d q₀ l * (l.head?.map f).getD 0

/-- The probability that the final simple word of the bare run from `q₀` is `l`. -/
def stopW (q₀ l : List V) : ℝ := runW d q₀ l * (1 - (step G l).card / slots d l)

/-- `Pr[A(final simple word)]` for the bare run from `q₀`. -/
def runProb (q₀ : List V) (A : List V → Prop) [DecidablePred A] : ℝ :=
  ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q₀, if A l then stopW G d q₀ l else 0

/-- The run's positions `X_0, …, X_t` (chronological) on its extension `l` of `q₀`. -/
def word (q₀ l : List V) : List V := (l.take (l.length - q₀.length + 1)).reverse

variable {G d}

lemma slots_pos (hd : 1 ≤ d) (l : List V) : 0 < slots d l := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  unfold slots; split_ifs <;> linarith

lemma runW_nonneg (hd : 1 ≤ d) (q₀ l : List V) : 0 ≤ runW d q₀ l :=
  prod_nonneg fun _ _ => (inv_pos.2 (slots_pos hd _)).le

/-- One more step multiplies the run weight by `1/slots`. -/
lemma runW_cons {q₀ l : List V} (hl : q₀.length ≤ l.length) (w : V) :
    runW d q₀ (w :: l) = runW d q₀ l * (slots d l)⁻¹ := by
  simp only [runW, List.length_cons]
  rw [show l.length + 1 - q₀.length = (l.length - q₀.length) + 1 by omega, prod_range_succ']
  simp [List.drop_succ_cons]

lemma runW_self (q₀ : List V) : runW d q₀ q₀ = 1 := by simp [runW]

lemma length_le_of_mem_ext {q₀ l : List V} {t : ℕ} (h : l ∈ ext G t q₀) :
    q₀.length ≤ l.length := by
  have := length_of_mem_ext h; omega

/-- The run mass at time `t`: `M_{t+1} = Σ_{l ∈ ext t} runW(l) · #fresh(l)/slots(l)`. -/
lemma sum_runW_succ (q₀ : List V) (t : ℕ) :
    ∑ l ∈ ext G (t + 1) q₀, runW d q₀ l =
      ∑ l ∈ ext G t q₀, runW d q₀ l * ((step G l).card / slots d l) := by
  rw [ext_succ, sum_biUnion (step_pairwiseDisjoint _)]
  refine sum_congr rfl fun l hl => ?_
  have hlen := length_le_of_mem_ext hl
  rw [show ∑ l' ∈ step G l, runW d q₀ l' = ∑ _l' ∈ step G l, runW d q₀ l * (slots d l)⁻¹ from
    sum_congr rfl fun l' hl' => by
      obtain ⟨v, p, w, rfl, -, -, rfl⟩ := mem_step.1 hl'
      exact runW_cons hlen w]
  rw [sum_const, nsmul_eq_mul]; ring

/-- **The stopped law is a probability**: from a nonempty initial state the final-word
probabilities `stopW` add up to one. -/
theorem stopW_total {q₀ : List V} (hq : q₀ ∈ SP G) :
    ∑ t ∈ range (Fintype.card V), ∑ l ∈ ext G t q₀, stopW G d q₀ l = 1 := by
  have hM : ∀ t, ∑ l ∈ ext G t q₀, stopW G d q₀ l =
      ∑ l ∈ ext G t q₀, runW d q₀ l - ∑ l ∈ ext G (t + 1) q₀, runW d q₀ l := by
    intro t
    rw [sum_runW_succ, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [stopW]; ring
  rw [sum_congr rfl fun t _ => hM t, sum_range_sub' (fun t => ∑ l ∈ ext G t q₀, runW d q₀ l)]
  have h0 : ∑ l ∈ ext G 0 q₀, runW d q₀ l = 1 := by simp [ext_zero, runW_self]
  -- no extension has `n` more vertices
  have hn : ext G (Fintype.card V) q₀ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro l hl
    obtain ⟨hne, hnd, hc⟩ := mem_SP.1 hq
    obtain ⟨hlen, -, hlnd, -⟩ := (mem_ext hne hnd hc).1 hl
    have := hlnd.length_le_card
    have := List.length_pos_of_ne_nil hne
    omega
  rw [h0, hn, sum_empty, sub_zero]

end CriticalCounting.HardCore.Geometry
