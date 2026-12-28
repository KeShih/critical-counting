import CritFPTAS.InterWalk
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.NNReal.Basic

/-!
# SCGEN: DART-ENERGY (the energy computation shared by positive (F5) and cuts (P17))

Obligation `sngen`, generic shared node **DART-ENERGY** = merge M-7
(`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.2 row M-7 [RIGOROUS]; `phase0/CORRECTED-DAG.md` §2.5,
consumers POSITIVE ((F5)) and CUTS-SPARSE ((P17))). Design log: `reports/SCGEN-design.md`.

## Sources (quoted)

* `proof/positive.md` §2 (F5): "On the ambient darts let N be the substochastic nonreversing
  transition. Put f(v)=b(v)+max_{a:head(a)=v}u_a … Then u+cu³ ≤ C b_head+(N u^q)^{1/q} by forgetting
  the exclusions of the first step. Consequently 𝓔(f)+Σ m f²+Σ f⁴ ≤ C M. (F5) Indeed
  u^q−N u^q+c′u^{q+2} ≤ C b_head u^{q−1} by boundedness. Multiply by u^{2−q} and sum. The deficit in
  s^{2−q}t^q ≤ (1−q/2)s²+(q/2)t² is at least c_q(s−t)² … The row and column deficits of N control the
  incoming and outgoing squares at deficient vertices. At a full vertex the bipartite graph of
  allowed transitions is connected since d ≥ 2, so the losses control squared differences of any two
  incident dart values. This proves (F5) for the maximum."
* `proof/cuts.md` §4.2 (P17): "All directed displacements are dominated by a common solution on the
  graph u+cu³=h+(Nu^q)^{1/q} where N is the substochastic nonreversing walk without padding on darts
  … Multiply u^q−Nu^q+c′u^{q+2} ≤ Chu^{q−1} by u^{2−q} and sum. … Thus the sum controls squared
  changes of u across dart transitions, incident squares at deficient vertices by the row and column
  deficits, and Σ_e u_e⁴. At every full vertex the graph joining incoming to admissible outgoing darts
  is connected since Δ ≥ 3. Hence f(z)=max_{e incident to z} u_e, zero at isolated sites, has
  𝓔(f)+Σ_z f(z)⁴ ≤ C Σ_z h_z f(z)."
* `G2-transport-positive-large.md` §3.4 S3: "State one lemma DART-ENERGY on the padded dart graph,
  for arbitrary bounded u ≥ 0 satisfying the inequality. Inputs: the exponent q ∈ (1,2), c > 0 and
  the bound on u. … (F5) and (P17) instantiate it with q = p′/(p′−1) and q = b/(b−1)."

## Generic form

A finite simple graph `G` of maximum degree `≤ d+1` (`d ≥ 2`, so full vertices have degree `≥ 3`),
dart values `u x y` (dart `x → y`, head `y`) in `[0,U]`, a source `h ≥ 0` on heads, and the dart
inequality `IsDartSuper`: `u + c u³ ≤ h_head + (N u^q)^{1/q}` with `N` the nonreversing transition
`(x,y) → (y,w)`, `w ∼ y`, `w ≠ x`, weight `1/d` (`nbr G x y` of `InterWalk`).  `P₀` is the symmetric
walk with holding at missing slots, `𝓔(f) = fᵀ(I−P₀)f`, `m(x) = 1 − deg x/(d+1)`.
Constants first: `C` depends only on `(d, q, c, U)` and is chosen before the graph and all data.

Reused: `CritFPTAS.IntersectionBound.nbr`, `mem_nbr`, `card_nbr_le` (`InterWalk`, main line);
Mathlib `Real.geom_mean_le_arith_mean2_weighted` (Young deficit), `one_add_mul_self_le_rpow_one_add`
(Bernoulli), `Matrix.mulVec`, `dotProduct`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCGen

open Finset Real CritFPTAS.IntersectionBound

universe u

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree defect `m(x) = 1 − deg(x)/(d+1)` (`positive.md` preamble). -/
def degDefect (d : ℕ) (x : V) : ℝ := 1 - (G.degree x : ℝ) / ((d : ℝ) + 1)

/-- The symmetric walk `P₀` with holding at missing slots: `1/(d+1)` on edges, `m(x)` on the
diagonal. -/
def holdP0 (d : ℕ) : Matrix V V ℝ := fun x y =>
  if x = y then degDefect G d x else if G.Adj x y then 1 / ((d : ℝ) + 1) else 0

/-- The Dirichlet form `𝓔(f) = fᵀ(I − P₀)f`. -/
def energyP0 (d : ℕ) (f : V → ℝ) : ℝ := dotProduct f (Matrix.mulVec (1 - holdP0 G d) f)

/-- The nonreversing average `(N u^q)(x,y) = d⁻¹ Σ_{w ∼ y, w ≠ x} u(y,w)^q` (no padding). -/
def nbAvg (d : ℕ) (q : ℝ) (u : V → V → ℝ) (x y : V) : ℝ :=
  (d : ℝ)⁻¹ * ∑ w ∈ nbr G x y, u y w ^ q

/-- **The dart inequality** of (F5)/(P17): `u + c u³ ≤ h_head + (N u^q)^{1/q}` on every dart. -/
def IsDartSuper (d : ℕ) (q c : ℝ) (h : V → ℝ) (u : V → V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → u x y + c * u x y ^ 3 ≤ h y + nbAvg G d q u x y ^ (1 / q)

/-- `f(v) = max_{a : head(a) = v} u_a`, zero at isolated sites ((F5) form). -/
def inMax (u : V → V → ℝ) (v : V) : ℝ :=
  (((G.neighborFinset v).sup fun x => (u x v).toNNReal : NNReal) : ℝ)

/-- `f(z) = max_{e incident to z} u_e`, zero at isolated sites ((P17) form). -/
def incMax (u : V → V → ℝ) (v : V) : ℝ :=
  (((G.neighborFinset v).sup fun x => max (u x v).toNNReal (u v x).toNNReal : NNReal) : ℝ)

/-- The local deficit at a vertex `y`: row deficits of incoming darts, column deficits of outgoing
darts (both equal `(d+1−deg y)/d`), and the squared changes across the transitions through `y`. -/
def locQ (d : ℕ) (u : V → V → ℝ) (y : V) : ℝ :=
  (∑ x ∈ G.neighborFinset y, ((d : ℝ) + 1 - G.degree y) / d * u x y ^ 2) +
  (∑ w ∈ G.neighborFinset y, ((d : ℝ) + 1 - G.degree y) / d * u y w ^ 2) +
  ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y, (d : ℝ)⁻¹ * (u x y - u y w) ^ 2

end Defs

/-! ## Nodes -/

/-- **DE-SWAP** (bookkeeping) summing over darts by tail or by head. -/
theorem sum_nbr_swap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : V → V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, g x y = ∑ y, ∑ x ∈ G.neighborFinset y, g x y := by
  have h : ∀ x, ∑ y ∈ G.neighborFinset x, g x y = ∑ y, if G.Adj x y then g x y else 0 := by
    intro x
    rw [← sum_filter]
    congr 1
    ext y
    simp
  have h' : ∀ y, ∑ x ∈ G.neighborFinset y, g x y = ∑ x, if G.Adj x y then g x y else 0 := by
    intro y
    rw [← sum_filter]
    congr 1
    ext x
    simp [SimpleGraph.adj_comm]
  simp_rw [h, h']
  exact sum_comm

/-- **DE-NONNEG** the local deficit is nonnegative when `deg ≤ d+1`. -/
theorem locQ_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (u : V → V → ℝ) (y : V) : 0 ≤ locQ G d u y := by
  unfold locQ
  have hdeg' : (G.degree y : ℝ) ≤ d + 1 := by exact_mod_cast hdeg y
  have hc : 0 ≤ ((d : ℝ) + 1 - G.degree y) / d := div_nonneg (by linarith) (Nat.cast_nonneg d)
  refine add_nonneg (add_nonneg (sum_nonneg fun x _ => mul_nonneg hc (sq_nonneg _))
    (sum_nonneg fun x _ => mul_nonneg hc (sq_nonneg _)))
    (sum_nonneg fun x _ => sum_nonneg fun w _ =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (sq_nonneg _))

/-- **DE-YOUNG** "The deficit in s^{2−q}t^q ≤ (1−q/2)s²+(q/2)t² is at least c_q(s−t)²", with the
explicit `c_q = (2−q)/2` (from weighted AM–GM `(st)^{2−q}(t²)^{q−1} ≤ (2−q)st + (q−1)t²`). -/
theorem young_deficit {q s t : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s ^ (2 - q) * t ^ q + (2 - q) / 2 * (s - t) ^ 2 ≤ (1 - q / 2) * s ^ 2 + q / 2 * t ^ 2 := by
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 - q) (w₂ := q - 1) (p₁ := s * t)
    (p₂ := t ^ 2) (by linarith) (by linarith) hst (sq_nonneg t) (by ring)
  have e : (s * t) ^ (2 - q) * (t ^ 2) ^ (q - 1) = s ^ (2 - q) * t ^ q := by
    rw [Real.mul_rpow hs ht]
    have : (t ^ 2) ^ (q - 1) = t ^ (2 * (q - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
    rw [this, mul_assoc, ← Real.rpow_add' ht (by linarith)]
    congr 2; ring
  rw [e] at h
  have e2 : (1 - q / 2) * s ^ 2 + q / 2 * t ^ 2 - (2 - q) / 2 * (s - t) ^ 2 =
      (2 - q) * (s * t) + (q - 1) * t ^ 2 := by ring
  linarith

/-- **DE-POW** "u^q−N u^q+c′u^{q+2} ≤ C b_head u^{q−1} by boundedness. Multiply by u^{2−q}":
from `u + c u³ ≤ h + B` (`0 ≤ u ≤ U`, `B ≥ 0`) one gets
`u² + q c u⁴ ≤ u^{2−q} B^q + q(1+cU²)^{q−1} h u`. -/
theorem dart_pow_step {q c U x h B : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hxU : x ≤ U) (hh : 0 ≤ h) (hB : 0 ≤ B) (hineq : x + c * x ^ 3 ≤ h + B) :
    x ^ 2 + q * c * x ^ 4 ≤ x ^ (2 - q) * B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * x := by
  have hq0 : 0 ≤ q := by linarith
  have hBq : 0 ≤ B ^ q := Real.rpow_nonneg hB q
  rcases hx0.eq_or_lt with hx | hx
  · subst hx
    have : 0 ≤ (0 : ℝ) ^ (2 - q) * B ^ q := mul_nonneg (Real.rpow_nonneg le_rfl _) hBq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith
  · set A := x + c * x ^ 3 with hAdef
    have hA : A = x * (1 + c * x ^ 2) := by rw [hAdef]; ring
    have hcx : 0 ≤ c * x ^ 2 := by positivity
    have hApos : 0 < A := by rw [hA]; positivity
    -- Bernoulli: `(1 + c x²)^q ≥ 1 + q c x²`
    have hbern : 1 + q * (c * x ^ 2) ≤ (1 + c * x ^ 2) ^ q :=
      one_add_mul_self_le_rpow_one_add (by linarith) hq1
    have hAq : x ^ q * (1 + q * c * x ^ 2) ≤ A ^ q := by
      rw [hA, Real.mul_rpow hx0 (by positivity)]
      have := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hx0 q)
      calc x ^ q * (1 + q * c * x ^ 2) = x ^ q * (1 + q * (c * x ^ 2)) := by ring
        _ ≤ _ := this
    have hAq1pos : 0 ≤ A ^ (q - 1) := Real.rpow_nonneg hApos.le _
    -- `A^q − B^q ≤ q A^{q−1} h`
    have hdiff : A ^ q ≤ B ^ q + q * A ^ (q - 1) * h := by
      by_cases hAB : A ≤ B
      · have := Real.rpow_le_rpow hApos.le hAB hq0
        have : 0 ≤ q * A ^ (q - 1) * h := mul_nonneg (mul_nonneg hq0 hAq1pos) hh
        linarith
      · push_neg at hAB
        have hBA : -1 ≤ B / A - 1 := by have := div_nonneg hB hApos.le; linarith
        have hb := one_add_mul_self_le_rpow_one_add hBA hq1
        rw [add_sub_cancel, Real.div_rpow hB hApos.le] at hb
        have hAqpos : 0 < A ^ q := Real.rpow_pos_of_pos hApos q
        rw [le_div_iff₀ hAqpos] at hb
        have e : A ^ q * (B / A - 1) = A ^ (q - 1) * (B - A) := by
          rw [Real.rpow_sub_one hApos.ne']; field_simp
        have hAB' : A - B ≤ h := by linarith
        have : q * A ^ (q - 1) * (A - B) ≤ q * A ^ (q - 1) * h :=
          mul_le_mul_of_nonneg_left hAB' (mul_nonneg hq0 hAq1pos)
        nlinarith [hb, e]
    -- `A^{q−1} ≤ x^{q−1}(1+cU²)^{q−1}`
    have hAq1 : A ^ (q - 1) ≤ x ^ (q - 1) * (1 + c * U ^ 2) ^ (q - 1) := by
      rw [hA, Real.mul_rpow hx0 (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hx0 _)
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      have : x ^ 2 ≤ U ^ 2 := by nlinarith
      nlinarith
    have key : x ^ q * (1 + q * c * x ^ 2) ≤
        B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * x ^ (q - 1) := by
      have := mul_le_mul_of_nonneg_left hAq1 (mul_nonneg hq0 hh)
      nlinarith [this, hAq, hdiff]
    have hm := mul_le_mul_of_nonneg_left key (Real.rpow_nonneg hx0 (2 - q))
    have e1 : x ^ (2 - q) * x ^ q = x ^ 2 := by
      rw [← Real.rpow_add hx, show (2 - q) + q = (2 : ℝ) by ring, Real.rpow_two]
    have e2 : x ^ (2 - q) * x ^ (q - 1) = x := by
      rw [← Real.rpow_add hx, show (2 - q) + (q - 1) = (1 : ℝ) by ring, Real.rpow_one]
    have e3 : x ^ (2 - q) * (x ^ q * (1 + q * c * x ^ 2)) = x ^ 2 + q * c * x ^ 4 := by
      rw [← mul_assoc, e1]; ring
    have e4 : x ^ (2 - q) * (B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * x ^ (q - 1)) =
        x ^ (2 - q) * B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * x := by
      have : x ^ (2 - q) * (B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * x ^ (q - 1)) =
          x ^ (2 - q) * B ^ q + q * (1 + c * U ^ 2) ^ (q - 1) * h * (x ^ (2 - q) * x ^ (q - 1)) := by
        ring
      rw [this, e2]
    rw [e3, e4] at hm
    exact hm

/-- **DE-GLOBAL** "Multiply by u^{2−q} and sum": the summed local deficits and fourth powers are
controlled by the source pairing `Σ_{darts} h_head u`. -/
theorem dart_global {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q c U : ℝ}
    (hq1 : 1 < q) (hq2 : q < 2) (hc : 0 ≤ c) (u : V → V → ℝ) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v)
    (hu : ∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) (hS : IsDartSuper G d q c h u) :
    (2 - q) / 2 * ∑ y, locQ G d u y + q * c * ∑ y, ∑ x ∈ G.neighborFinset y, u x y ^ 4 ≤
      q * (1 + c * U ^ 2) ^ (q - 1) * ∑ y, ∑ x ∈ G.neighborFinset y, h y * u x y := by
  have hq0 : 0 ≤ q := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set D : ℝ := q * (1 + c * U ^ 2) ^ (q - 1) with hDdef
  set In : V → ℝ := fun y => ∑ x ∈ G.neighborFinset y, u x y ^ 2 with hIn
  set Out : V → ℝ := fun y => ∑ w ∈ G.neighborFinset y, u y w ^ 2 with hOut
  set Tr : V → ℝ := fun y => ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y, (u x y - u y w) ^ 2
    with hTr
  set cf : V → ℝ := fun y => ((d : ℝ) + 1 - G.degree y) / d with hcf
  set U4 : V → ℝ := fun y => ∑ x ∈ G.neighborFinset y, u x y ^ 4 with hU4
  set Rh : V → ℝ := fun y => ∑ x ∈ G.neighborFinset y, h y * u x y with hRh
  -- the transitions through `y` from the dart `x → y`
  have hnbr : ∀ y, ∀ x ∈ G.neighborFinset y, nbr G x y = (G.neighborFinset y).erase x := by
    intro y x _; ext w
    simp only [mem_nbr, mem_erase, SimpleGraph.mem_neighborFinset]; tauto
  have hdeg1 : ∀ y, ∀ x ∈ G.neighborFinset y, ((nbr G x y).card : ℝ) = (G.degree y : ℝ) - 1 := by
    intro y x hx
    rw [hnbr y x hx, card_erase_of_mem hx, SimpleGraph.card_neighborFinset_eq_degree]
    have : 1 ≤ G.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨x, hx⟩
    push_cast [this]; ring
  have hcnt1 : ∀ y, ∑ x ∈ G.neighborFinset y, ∑ _w ∈ nbr G x y, u x y ^ 2 =
      ((G.degree y : ℝ) - 1) * In y := by
    intro y; simp only [hIn]; rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_const, nsmul_eq_mul, hdeg1 y x hx]
  have hcnt2 : ∀ y, ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y, u y w ^ 2 =
      ((G.degree y : ℝ) - 1) * Out y := by
    intro y
    have hswap : ∑ x ∈ G.neighborFinset y, ∑ w ∈ (G.neighborFinset y).erase x, u y w ^ 2 =
        ∑ w ∈ G.neighborFinset y, ∑ _x ∈ (G.neighborFinset y).erase w, u y w ^ 2 := by
      refine Finset.sum_comm' fun x w => ?_
      simp only [mem_erase]; tauto
    rw [sum_congr rfl fun x hx => by rw [hnbr y x hx], hswap]
    simp only [hOut]; rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hw, SimpleGraph.card_neighborFinset_eq_degree]
    have : 1 ≤ G.degree y := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_pos.2 ⟨w, hw⟩
    push_cast [this]; ring
  -- per dart
  have hdart : ∀ y, ∀ x ∈ G.neighborFinset y,
      u x y ^ 2 + q * c * u x y ^ 4 ≤
        (d : ℝ)⁻¹ * ∑ w ∈ nbr G x y, ((1 - q / 2) * u x y ^ 2 + q / 2 * u y w ^ 2 -
          (2 - q) / 2 * (u x y - u y w) ^ 2) + D * (h y * u x y) := by
    intro y x hx
    have hxy : G.Adj x y := ((G.mem_neighborFinset y x).1 hx).symm
    obtain ⟨hu0, huU⟩ := hu x y hxy
    have hN0 : 0 ≤ nbAvg G d q u x y :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d))
        (sum_nonneg fun w hw => Real.rpow_nonneg (hu y w (mem_nbr.1 hw).1).1 q)
    have hB0 : 0 ≤ nbAvg G d q u x y ^ (1 / q) := Real.rpow_nonneg hN0 _
    have hstep := dart_pow_step hq1.le hq2.le hc hu0 huU (hh y) hB0 (hS x y hxy)
    have hBq : (nbAvg G d q u x y ^ (1 / q)) ^ q = nbAvg G d q u x y := by
      rw [one_div, Real.rpow_inv_rpow hN0 (by linarith)]
    rw [hBq] at hstep
    have hy : u x y ^ (2 - q) * nbAvg G d q u x y ≤ (d : ℝ)⁻¹ * ∑ w ∈ nbr G x y,
        ((1 - q / 2) * u x y ^ 2 + q / 2 * u y w ^ 2 - (2 - q) / 2 * (u x y - u y w) ^ 2) := by
      unfold nbAvg
      rw [mul_left_comm, mul_sum]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg d))
      refine sum_le_sum fun w hw => ?_
      have := young_deficit hq1.le hq2.le hu0 (hu y w (mem_nbr.1 hw).1).1
      linarith
    have e : q * (1 + c * U ^ 2) ^ (q - 1) * h y * u x y = D * (h y * u x y) := by
      rw [hDdef]; ring
    linarith
  -- per vertex
  have hperY : ∀ y, (2 - q) / 2 * locQ G d u y + q * c * U4 y + q / 2 * (In y - Out y) ≤
      D * Rh y := by
    intro y
    have hsum := sum_le_sum fun x hx => hdart y x hx
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
    have hsplit : ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y,
        ((1 - q / 2) * u x y ^ 2 + q / 2 * u y w ^ 2 - (2 - q) / 2 * (u x y - u y w) ^ 2) =
        (1 - q / 2) * (((G.degree y : ℝ) - 1) * In y) + q / 2 * (((G.degree y : ℝ) - 1) * Out y) -
          (2 - q) / 2 * Tr y := by
      rw [← hcnt1, ← hcnt2]
      simp only [hTr, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    rw [hsplit] at hsum
    have hloc : locQ G d u y = cf y * In y + cf y * Out y + (d : ℝ)⁻¹ * Tr y := by
      simp only [locQ, hcf, hIn, hOut, hTr, mul_sum]
    have hcfd : (d : ℝ)⁻¹ * ((G.degree y : ℝ) - 1) = 1 - cf y := by
      simp only [hcf]; field_simp; ring
    have hcf0 : 0 ≤ cf y := by
      simp only [hcf]
      have : (G.degree y : ℝ) ≤ d + 1 := by exact_mod_cast hdeg y
      exact div_nonneg (by linarith) hdR.le
    have hOut0 : 0 ≤ Out y := sum_nonneg fun _ _ => sq_nonneg _
    have hco : 0 ≤ (q - 1) * (cf y * Out y) := mul_nonneg (by linarith) (mul_nonneg hcf0 hOut0)
    rw [hloc]
    have expand : (d : ℝ)⁻¹ * ((1 - q / 2) * (((G.degree y : ℝ) - 1) * In y) +
        q / 2 * (((G.degree y : ℝ) - 1) * Out y) - (2 - q) / 2 * Tr y) =
        (1 - q / 2) * ((1 - cf y) * In y) + q / 2 * ((1 - cf y) * Out y) -
          (2 - q) / 2 * ((d : ℝ)⁻¹ * Tr y) := by
      rw [← hcfd]; ring
    rw [expand] at hsum
    simp only [hU4, hRh] at hsum ⊢
    nlinarith [hsum, hco]
  -- sum over vertices; the in/out squares cancel
  have hio : ∑ y, In y = ∑ y, Out y := (sum_nbr_swap G (fun x y => u x y ^ 2)).symm
  have htot := sum_le_sum fun y (_ : y ∈ univ) => hperY y
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_sub_distrib, hio, sub_self, mul_zero, add_zero] at htot
  exact htot

/-- **DE-LOCAL (deficient vertex)** "The row and column deficits of N control the incoming and
outgoing squares at deficient vertices": at `deg y ≤ d`, every incident dart value has
`u² ≤ d · locQ y`. -/
theorem local_deficient {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (u : V → V → ℝ) {y : V} (hy : G.degree y ≤ d)
    {x : V} (hx : G.Adj x y) : u x y ^ 2 ≤ d * locQ G d u y ∧ u y x ^ 2 ≤ d * locQ G d u y := by
  have hx' : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 hx.symm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hy' : (G.degree y : ℝ) ≤ d := by exact_mod_cast hy
  have hcoef : (1 : ℝ) / d ≤ ((d : ℝ) + 1 - G.degree y) / d :=
    div_le_div_of_nonneg_right (by linarith) hdR.le
  have hc0 : 0 ≤ ((d : ℝ) + 1 - G.degree y) / d := le_trans (by positivity) hcoef
  have T1 := sum_nonneg (s := G.neighborFinset y)
    (f := fun x => ((d : ℝ) + 1 - G.degree y) / d * u x y ^ 2)
    (fun x _ => mul_nonneg hc0 (sq_nonneg _))
  have T2 := sum_nonneg (s := G.neighborFinset y)
    (f := fun w => ((d : ℝ) + 1 - G.degree y) / d * u y w ^ 2)
    (fun x _ => mul_nonneg hc0 (sq_nonneg _))
  have T3 : 0 ≤ ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y, (d : ℝ)⁻¹ * (u x y - u y w) ^ 2 :=
    sum_nonneg fun x _ => sum_nonneg fun w _ =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg d)) (sq_nonneg _)
  have hS1 := single_le_sum (f := fun x => ((d : ℝ) + 1 - G.degree y) / d * u x y ^ 2)
    (fun x _ => mul_nonneg hc0 (sq_nonneg _)) hx'
  have hS2 := single_le_sum (f := fun w => ((d : ℝ) + 1 - G.degree y) / d * u y w ^ 2)
    (fun x _ => mul_nonneg hc0 (sq_nonneg _)) hx'
  have hL : locQ G d u y = (∑ x ∈ G.neighborFinset y, ((d : ℝ) + 1 - G.degree y) / d * u x y ^ 2) +
      (∑ w ∈ G.neighborFinset y, ((d : ℝ) + 1 - G.degree y) / d * u y w ^ 2) +
      ∑ x ∈ G.neighborFinset y, ∑ w ∈ nbr G x y, (d : ℝ)⁻¹ * (u x y - u y w) ^ 2 := rfl
  constructor
  · calc u x y ^ 2 = d * (1 / d * u x y ^ 2) := by field_simp
      _ ≤ d * (((d : ℝ) + 1 - G.degree y) / d * u x y ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hdR.le
      _ ≤ d * locQ G d u y := mul_le_mul_of_nonneg_left (by rw [hL]; linarith) hdR.le
  · calc u y x ^ 2 = d * (1 / d * u y x ^ 2) := by field_simp
      _ ≤ d * (((d : ℝ) + 1 - G.degree y) / d * u y x ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hdR.le
      _ ≤ d * locQ G d u y := mul_le_mul_of_nonneg_left (by rw [hL]; linarith) hdR.le

/-- **DE-LOCAL (full vertex)** "At a full vertex the bipartite graph of allowed transitions is
connected since d ≥ 2, so the losses control squared differences of any two incident dart
values": at `deg y = d+1 ≥ 3`, any two incident dart values `a, b ∈ {u(x,y), u(y,x) : x ∼ y}`
have `(a − b)² ≤ 9 d · locQ y`. -/
theorem local_full {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (u : V → V → ℝ) {y : V} (hy : G.degree y = d + 1)
    {x x' : V} (hx : G.Adj x y) (hx' : G.Adj x' y) :
    ∀ a ∈ ({u x y, u y x} : Finset ℝ), ∀ b ∈ ({u x' y, u y x'} : Finset ℝ),
      (a - b) ^ 2 ≤ 9 * d * locQ G d u y := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hcf : ((d : ℝ) + 1 - G.degree y) = 0 := by rw [hy]; push_cast; ring
  have hL : locQ G d u y = ∑ p ∈ G.neighborFinset y, ∑ w ∈ nbr G p y,
      (d : ℝ)⁻¹ * (u p y - u y w) ^ 2 := by
    unfold locQ; rw [hcf]; simp
  have hL0 : 0 ≤ locQ G d u y := by
    rw [hL]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have htr : ∀ p w, G.Adj p y → G.Adj w y → p ≠ w →
      (u p y - u y w) ^ 2 ≤ d * locQ G d u y := by
    intro p w hp hw hpw
    have hp' : p ∈ G.neighborFinset y := (G.mem_neighborFinset y p).2 hp.symm
    have hw' : w ∈ nbr G p y := mem_nbr.2 ⟨hw.symm, fun h => hpw h.symm⟩
    have h1 := single_le_sum (f := fun w => (d : ℝ)⁻¹ * (u p y - u y w) ^ 2)
      (fun _ _ => by positivity) hw'
    have h2 := single_le_sum
      (f := fun p => ∑ w ∈ nbr G p y, (d : ℝ)⁻¹ * (u p y - u y w) ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => by positivity) hp'
    calc (u p y - u y w) ^ 2 = d * ((d : ℝ)⁻¹ * (u p y - u y w) ^ 2) := by field_simp
      _ ≤ d * locQ G d u y := mul_le_mul_of_nonneg_left (by rw [hL]; exact h1.trans h2) hdR.le
  have hthird : ∀ p p', ∃ z, G.Adj z y ∧ z ≠ p ∧ z ≠ p' := by
    intro p p'
    have hc : 3 ≤ (G.neighborFinset y).card := by
      rw [G.card_neighborFinset_eq_degree, hy]; omega
    have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset y) (a := p)
    have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset y).erase p) (a := p')
    have : 0 < (((G.neighborFinset y).erase p).erase p').card := by omega
    obtain ⟨z, hz⟩ := card_pos.1 this
    simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨z, hz.2.2.symm, hz.2.1, hz.1⟩
  set L := locQ G d u y with hLdef
  have hdL : 0 ≤ (d : ℝ) * L := mul_nonneg hdR.le hL0
  have hio : ∀ p w, G.Adj p y → G.Adj w y → (u p y - u y w) ^ 2 ≤ 9 * d * L := by
    intro p w hp hw
    by_cases hpw : p = w
    · subst hpw
      obtain ⟨z, hz, hzp, -⟩ := hthird p p
      obtain ⟨t, ht, htp, htz⟩ := hthird p z
      have a1 := htr p z hp hz (Ne.symm hzp)
      have a2 := htr t z ht hz htz
      have a3 := htr t p ht hp htp
      have e : u p y - u y p = (u p y - u y z) - (u t y - u y z) + (u t y - u y p) := by ring
      rw [e]
      nlinarith [sq_nonneg ((u p y - u y z) + (u t y - u y z)),
        sq_nonneg ((u p y - u y z) - (u t y - u y p)),
        sq_nonneg ((u t y - u y z) + (u t y - u y p))]
    · have := htr p w hp hw hpw; nlinarith
  have hii : ∀ p p', G.Adj p y → G.Adj p' y → (u p y - u p' y) ^ 2 ≤ 9 * d * L := by
    intro p p' hp hp'
    obtain ⟨w, hw, hwp, hwp'⟩ := hthird p p'
    have a1 := htr p w hp hw (Ne.symm hwp)
    have a2 := htr p' w hp' hw (Ne.symm hwp')
    have e : u p y - u p' y = (u p y - u y w) - (u p' y - u y w) := by ring
    rw [e]
    nlinarith [sq_nonneg ((u p y - u y w) + (u p' y - u y w))]
  have hoo : ∀ w w', G.Adj w y → G.Adj w' y → (u y w - u y w') ^ 2 ≤ 9 * d * L := by
    intro w w' hw hw'
    obtain ⟨p, hp, hpw, hpw'⟩ := hthird w w'
    have a1 := htr p w hp hw hpw
    have a2 := htr p w' hp hw' hpw'
    have e : u y w - u y w' = (u p y - u y w') - (u p y - u y w) := by ring
    rw [e]
    nlinarith [sq_nonneg ((u p y - u y w') + (u p y - u y w))]
  intro a ha b hb
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact hii x x' hx hx'
  · exact hio x x' hx hx'
  · have := hio x' x hx' hx
    have e : (u y x - u x' y) ^ 2 = (u x' y - u y x) ^ 2 := by ring
    rw [e]; exact this
  · exact hoo x x' hx hx'

/-- **DE-ENERGY-FORM** `𝓔(f) = fᵀ(I − P₀)f = Σ_x Σ_{y ∼ x} (f x − f y)² / (2(d+1))`. -/
theorem energyP0_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) :
    energyP0 G d f = ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) := by
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hfilt : ∀ x, (univ.erase x).filter (G.Adj x) = G.neighborFinset x := by
    intro x; ext y
    simp only [mem_filter, mem_erase, mem_univ, SimpleGraph.mem_neighborFinset, and_true]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  have hP : ∀ x, Matrix.mulVec (holdP0 G d) f x =
      degDefect G d x * f x + ∑ y ∈ G.neighborFinset x, f y / ((d : ℝ) + 1) := by
    intro x
    simp only [Matrix.mulVec, dotProduct, holdP0]
    rw [← add_sum_erase univ _ (mem_univ x)]
    simp only [if_true]
    congr 1
    rw [← hfilt x, sum_filter]
    refine sum_congr rfl fun y hy => ?_
    rw [if_neg (ne_of_mem_erase hy).symm]
    split_ifs <;> ring
  have hL : energyP0 G d f = ∑ x, ((G.degree x : ℝ) / ((d : ℝ) + 1) * f x ^ 2 -
      ∑ y ∈ G.neighborFinset x, f x * f y / ((d : ℝ) + 1)) := by
    unfold energyP0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Pi.sub_apply, hP]
    refine sum_congr rfl fun x _ => ?_
    unfold degDefect
    rw [show ∑ y ∈ G.neighborFinset x, f x * f y / ((d : ℝ) + 1) =
        f x * ∑ y ∈ G.neighborFinset x, f y / ((d : ℝ) + 1) by
      rw [mul_sum]; exact sum_congr rfl fun y _ => by ring]
    ring
  have hswap := sum_nbr_swap G (fun _ y => f y ^ 2 / (2 * ((d : ℝ) + 1)))
  have hdeg : ∀ g : V → ℝ, ∑ x, ∑ _y ∈ G.neighborFinset x, g x = ∑ x, (G.degree x : ℝ) * g x := by
    intro g; refine sum_congr rfl fun x _ => ?_
    rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  have hR : ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) =
      ∑ x, ∑ _y ∈ G.neighborFinset x, f x ^ 2 / (2 * ((d : ℝ) + 1)) +
      ∑ x, ∑ y ∈ G.neighborFinset x, f y ^ 2 / (2 * ((d : ℝ) + 1)) -
      ∑ x, ∑ y ∈ G.neighborFinset x, f x * f y / ((d : ℝ) + 1) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by field_simp; ring
  rw [hR, hswap, hdeg (fun x => f x ^ 2 / (2 * ((d : ℝ) + 1))), hL, sum_sub_distrib]
  have : ∑ x, (G.degree x : ℝ) / ((d : ℝ) + 1) * f x ^ 2 =
      ∑ x, (G.degree x : ℝ) * (f x ^ 2 / (2 * ((d : ℝ) + 1))) +
      ∑ x, (G.degree x : ℝ) * (f x ^ 2 / (2 * ((d : ℝ) + 1))) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by field_simp; ring
  rw [this]

/-- Attainment and domination for the two maxima (helper of DE-MAX-LOCAL). -/
theorem max_attain {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V → V → ℝ) (hu : ∀ x y, G.Adj x y → 0 ≤ u x y)
    (f : (V → V → ℝ) → V → ℝ) (hf : f = inMax G ∨ f = incMax G) (y : V) :
    0 ≤ f u y ∧ (∀ x, G.Adj x y → u x y ≤ f u y) ∧
    ((G.neighborFinset y = ∅ → f u y = 0) ∧
      (∀ x, G.Adj x y → ∃ p, G.Adj p y ∧ (f u y = u p y ∨ f u y = u y p))) := by
  rcases hf with rfl | rfl
  · refine ⟨NNReal.coe_nonneg _, fun x hx => ?_, fun he => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 hx.symm
      have h1 := Finset.le_sup (f := fun x => (u x y).toNNReal) hx'
      have h2 : ((u x y).toNNReal : ℝ) ≤ inMax G u y := NNReal.coe_le_coe.2 h1
      rwa [Real.coe_toNNReal _ (hu x y hx)] at h2
    · unfold inMax; rw [he]; simp
    · have hne : (G.neighborFinset y).Nonempty := ⟨x, (G.mem_neighborFinset y x).2 hx.symm⟩
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun x => (u x y).toNNReal)
      have hpy : G.Adj p y := ((G.mem_neighborFinset y p).1 hp).symm
      refine ⟨p, hpy, Or.inl ?_⟩
      unfold inMax; rw [hpe, Real.coe_toNNReal _ (hu p y hpy)]
  · refine ⟨NNReal.coe_nonneg _, fun x hx => ?_, fun he => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 hx.symm
      have h1 := Finset.le_sup (f := fun x => max (u x y).toNNReal (u y x).toNNReal) hx'
      have h2 : (((u x y).toNNReal) : ℝ) ≤ incMax G u y :=
        NNReal.coe_le_coe.2 (le_trans (le_max_left _ _) h1)
      rwa [Real.coe_toNNReal _ (hu x y hx)] at h2
    · unfold incMax; rw [he]; simp
    · have hne : (G.neighborFinset y).Nonempty := ⟨x, (G.mem_neighborFinset y x).2 hx.symm⟩
      obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne
        (fun x => max (u x y).toNNReal (u y x).toNNReal)
      have hpy : G.Adj p y := ((G.mem_neighborFinset y p).1 hp).symm
      refine ⟨p, hpy, ?_⟩
      unfold incMax; rw [hpe, NNReal.coe_max, Real.coe_toNNReal _ (hu p y hpy),
        Real.coe_toNNReal _ (hu y p hpy.symm)]
      rcases le_total (u p y) (u y p) with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h

/-- **DE-MAX-LOCAL** (from DE-LOCAL): along an edge the maxima differ by the local deficits,
`(f x − f y)² ≤ 36 d (locQ x + locQ y)`; at deficient sites `f² ≤ 4 d locQ`; `f⁴` is dominated by
the incident fourth powers.  Stated for both `f = inMax` and `f = incMax`. -/
theorem max_local {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (u : V → V → ℝ) (hu : ∀ x y, G.Adj x y → 0 ≤ u x y)
    (f : (V → V → ℝ) → V → ℝ) (hf : f = inMax G ∨ f = incMax G) :
    (∀ x y, G.Adj x y → (f u x - f u y) ^ 2 ≤ 36 * d * (locQ G d u x + locQ G d u y)) ∧
    (∀ y, G.degree y ≤ d → f u y ^ 2 ≤ 4 * d * locQ G d u y) ∧
    (∀ y, f u y ^ 4 ≤ ∑ x ∈ G.neighborFinset y, (u x y ^ 4 + u y x ^ 4)) ∧
    (∀ y, 0 ≤ f u y) ∧ (∀ x y, G.Adj x y → u x y ≤ f u y) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hlq : ∀ z, 0 ≤ locQ G d u z := locQ_nonneg G hd1 hdeg u
  have hsp := max_attain G u hu f hf
  -- local comparisons of incident values
  have hloc : ∀ z p p', G.Adj p z → G.Adj p' z → ∀ a ∈ ({u p z, u z p} : Finset ℝ),
      ∀ b ∈ ({u p' z, u z p'} : Finset ℝ), (a - b) ^ 2 ≤ 9 * d * locQ G d u z := by
    intro z p p' hp hp' a ha b hb
    rcases Nat.lt_or_ge (G.degree z) (d + 1) with hlt | hge
    · have h1 := local_deficient G hd1 u (show G.degree z ≤ d by omega) hp
      have h2 := local_deficient G hd1 u (show G.degree z ≤ d by omega) hp'
      have ha2 : a ^ 2 ≤ d * locQ G d u z := by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact h1.1
        · exact h1.2
      have hb2 : b ^ 2 ≤ d * locQ G d u z := by
        simp only [mem_insert, mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact h2.1
        · exact h2.2
      have := mul_nonneg hdR.le (hlq z)
      nlinarith [sq_nonneg (a + b)]
    · exact local_full G hd u (le_antisymm (hdeg z) hge) hp hp' a ha b hb
  have hmemA : ∀ z p, (f u z = u p z ∨ f u z = u z p) → f u z ∈ ({u p z, u z p} : Finset ℝ) := by
    intro z p h
    simp only [mem_insert, mem_singleton]; exact h
  refine ⟨fun x y hxy => ?_, fun y hy => ?_, fun y => ?_, fun y => (hsp y).1,
    fun x y hxy => (hsp y).2.1 x hxy⟩
  · obtain ⟨p, hp, hfp⟩ := (hsp x).2.2.2 y hxy.symm
    obtain ⟨p', hp', hfp'⟩ := (hsp y).2.2.2 x hxy
    have h1 := hloc x p y hp hxy.symm (f u x) (hmemA x p hfp) (u y x) (by simp)
    have h2 := hloc y p' x hp' hxy (f u y) (hmemA y p' hfp') (u y x) (by simp)
    have := hlq x
    have := hlq y
    nlinarith [sq_nonneg ((f u x - u y x) + (f u y - u y x))]
  · rcases (G.neighborFinset y).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [(hsp y).2.2.1 he]
      have := hlq y
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hxy : G.Adj x y := ((G.mem_neighborFinset y x).1 hx).symm
      obtain ⟨p, hp, hfp⟩ := (hsp y).2.2.2 x hxy
      have h1 := local_deficient G hd1 u hy hp
      have := mul_nonneg hdR.le (hlq y)
      rcases hfp with h | h <;> rw [h] <;> nlinarith [h1.1, h1.2]
  · rcases (G.neighborFinset y).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [(hsp y).2.2.1 he]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sum_nonneg fun _ _ => by positivity
    · have hxy : G.Adj x y := ((G.mem_neighborFinset y x).1 hx).symm
      obtain ⟨p, hp, hfp⟩ := (hsp y).2.2.2 x hxy
      have hp' : p ∈ G.neighborFinset y := (G.mem_neighborFinset y p).2 hp.symm
      have hs := single_le_sum (f := fun x => u x y ^ 4 + u y x ^ 4)
        (fun _ _ => by positivity) hp'
      have h4a := pow_nonneg (pow_nonneg (sq_nonneg (u p y)) 1) 2
      rcases hfp with h | h <;> rw [h] <;> nlinarith [hs, sq_nonneg (u p y ^ 2), sq_nonneg (u y p ^ 2)]

/-! ## Targets -/

/-- **DART-ENERGY (assembly, both maxima)**: the common form of the two targets. -/
theorem dart_energy_gen (d : ℕ) (hd : 2 ≤ d) {q c U : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hc : 0 < c)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (u : V → V → ℝ) (h : V → ℝ),
      (∀ v, 0 ≤ h v) → (∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) →
      IsDartSuper G d q c h u → ∀ f : (V → V → ℝ) → V → ℝ, (f = inMax G ∨ f = incMax G) →
      energyP0 G d (f u) + ∑ v, degDefect G d v * f u v ^ 2 + ∑ v, f u v ^ 4 ≤
        C * ∑ v, h v * f u v := by
  set A : ℝ := (2 - q) / 2 with hAdef
  set B : ℝ := q * c with hBdef
  set D : ℝ := q * (1 + c * U ^ 2) ^ (q - 1) with hDdef
  have hA : 0 < A := by rw [hAdef]; linarith
  have hB : 0 < B := by rw [hBdef]; exact mul_pos (by linarith) hc
  have hD : 0 ≤ D := by
    rw [hDdef]; exact mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(40 * d / A + 2 / B) * D * ((d : ℝ) + 1) + 1, by positivity, ?_⟩
  intro V _ _ G _ hdeg u h hh hu hS f hf
  have hd1 : 1 ≤ d := by omega
  have hlq : ∀ y, 0 ≤ locQ G d u y := locQ_nonneg G hd1 hdeg u
  obtain ⟨hedge, hdef, hfour, hf0, hfge⟩ :=
    max_local G hd hdeg u (fun x y hxy => (hu x y hxy).1) f hf
  have hglob := dart_global G hd1 hdeg hq1 hq2 hc.le u h hh hu hS
  set L : ℝ := ∑ y, locQ G d u y with hLdef
  set Q4 : ℝ := ∑ y, ∑ x ∈ G.neighborFinset y, u x y ^ 4 with hQ4def
  set M : ℝ := ∑ v, h v * f u v with hMdef
  have hL0 : 0 ≤ L := sum_nonneg fun y _ => hlq y
  have hQ40 : 0 ≤ Q4 := sum_nonneg fun y _ => sum_nonneg fun x _ => by positivity
  have hM0 : 0 ≤ M := sum_nonneg fun v _ => mul_nonneg (hh v) (hf0 v)
  -- the source pairing
  have hrhs : ∑ y, ∑ x ∈ G.neighborFinset y, h y * u x y ≤ ((d : ℝ) + 1) * M := by
    rw [hMdef, mul_sum]
    refine sum_le_sum fun y _ => ?_
    calc ∑ x ∈ G.neighborFinset y, h y * u x y
        ≤ ∑ _x ∈ G.neighborFinset y, h y * f u y :=
          sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
            (hfge x y ((G.mem_neighborFinset y x).1 hx).symm) (hh y)
      _ = (G.degree y : ℝ) * (h y * f u y) := by
          rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ((d : ℝ) + 1) * (h y * f u y) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg y) (mul_nonneg (hh y) (hf0 y))
  have hglob' : A * L + B * Q4 ≤ D * (((d : ℝ) + 1) * M) := by
    have := mul_le_mul_of_nonneg_left hrhs hD
    calc A * L + B * Q4 ≤ D * ∑ y, ∑ x ∈ G.neighborFinset y, h y * u x y := hglob
      _ ≤ _ := this
  have hLle : L ≤ D * (((d : ℝ) + 1) * M) / A := by
    rw [le_div_iff₀ hA]; nlinarith
  have hQle : Q4 ≤ D * (((d : ℝ) + 1) * M) / B := by
    rw [le_div_iff₀ hB]; nlinarith
  -- energy
  have hE : energyP0 G d (f u) ≤ 36 * d * L := by
    rw [energyP0_eq]
    have h1 : ∀ x, ∑ y ∈ G.neighborFinset x, (f u x - f u y) ^ 2 / (2 * ((d : ℝ) + 1)) ≤
        ∑ y ∈ G.neighborFinset x,
          36 * d * (locQ G d u x + locQ G d u y) / (2 * ((d : ℝ) + 1)) :=
      fun x => sum_le_sum fun y hy => div_le_div_of_nonneg_right
        (hedge x y ((G.mem_neighborFinset x y).1 hy)) (by positivity)
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    have hsplit : ∑ x, ∑ y ∈ G.neighborFinset x,
        36 * d * (locQ G d u x + locQ G d u y) / (2 * ((d : ℝ) + 1)) =
        36 * d / (2 * ((d : ℝ) + 1)) * (∑ x, ∑ _y ∈ G.neighborFinset x, locQ G d u x +
          ∑ x, ∑ y ∈ G.neighborFinset x, locQ G d u y) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [hsplit, sum_nbr_swap G (fun _ y => locQ G d u y)]
    have hdegsum : ∑ y, ∑ _x ∈ G.neighborFinset y, locQ G d u y ≤ ((d : ℝ) + 1) * L := by
      rw [hLdef, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg y) (hlq y)
    have hpos : 0 ≤ 36 * (d : ℝ) / (2 * ((d : ℝ) + 1)) := by positivity
    calc 36 * (d : ℝ) / (2 * ((d : ℝ) + 1)) *
          (∑ y, ∑ _x ∈ G.neighborFinset y, locQ G d u y +
            ∑ y, ∑ _x ∈ G.neighborFinset y, locQ G d u y)
        ≤ 36 * (d : ℝ) / (2 * ((d : ℝ) + 1)) * (((d : ℝ) + 1) * L + ((d : ℝ) + 1) * L) :=
          mul_le_mul_of_nonneg_left (add_le_add hdegsum hdegsum) hpos
      _ = 36 * d * L := by field_simp; ring
  -- degree defect term
  have hm : ∑ v, degDefect G d v * f u v ^ 2 ≤ 4 * d * L := by
    rw [hLdef, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rcases (Nat.lt_or_ge (G.degree y) (d + 1)) with hlt | hge
    · have hdy : G.degree y ≤ d := by omega
      have hm1 : degDefect G d y ≤ 1 := by
        unfold degDefect
        have : (0 : ℝ) ≤ (G.degree y : ℝ) / ((d : ℝ) + 1) := by positivity
        linarith
      have hm0 : 0 ≤ degDefect G d y := by
        unfold degDefect
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast (hdeg y)
      calc degDefect G d y * f u y ^ 2 ≤ 1 * f u y ^ 2 :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ ≤ 4 * d * locQ G d u y := by rw [one_mul]; exact hdef y hdy
    · have hdy : G.degree y = d + 1 := le_antisymm (hdeg y) hge
      have : degDefect G d y = 0 := by
        unfold degDefect; rw [hdy]; push_cast; field_simp; ring
      rw [this, zero_mul]
      exact mul_nonneg (by positivity) (hlq y)
  -- fourth powers
  have h4 : ∑ v, f u v ^ 4 ≤ 2 * Q4 := by
    calc ∑ v, f u v ^ 4 ≤ ∑ y, ∑ x ∈ G.neighborFinset y, (u x y ^ 4 + u y x ^ 4) :=
          sum_le_sum fun y _ => hfour y
      _ = Q4 + ∑ y, ∑ x ∈ G.neighborFinset y, u y x ^ 4 := by
          rw [hQ4def, ← sum_add_distrib]; exact sum_congr rfl fun y _ => sum_add_distrib
      _ = 2 * Q4 := by
          rw [sum_nbr_swap G (fun y x => u y x ^ 4)]; ring
  -- combine
  have hfin : energyP0 G d (f u) + ∑ v, degDefect G d v * f u v ^ 2 + ∑ v, f u v ^ 4 ≤
      (40 * d / A + 2 / B) * D * ((d : ℝ) + 1) * M := by
    have e1 : 40 * (d : ℝ) * L ≤ 40 * d * (D * (((d : ℝ) + 1) * M) / A) :=
      mul_le_mul_of_nonneg_left hLle (by positivity)
    have e2 : 2 * Q4 ≤ 2 * (D * (((d : ℝ) + 1) * M) / B) :=
      mul_le_mul_of_nonneg_left hQle (by norm_num)
    calc energyP0 G d (f u) + ∑ v, degDefect G d v * f u v ^ 2 + ∑ v, f u v ^ 4
        ≤ 36 * d * L + 4 * d * L + 2 * Q4 := by linarith
      _ = 40 * d * L + 2 * Q4 := by ring
      _ ≤ 40 * d * (D * (((d : ℝ) + 1) * M) / A) + 2 * (D * (((d : ℝ) + 1) * M) / B) := by
          linarith
      _ = (40 * d / A + 2 / B) * D * ((d : ℝ) + 1) * M := by field_simp
  calc _ ≤ (40 * d / A + 2 / B) * D * ((d : ℝ) + 1) * M := hfin
    _ ≤ ((40 * d / A + 2 / B) * D * ((d : ℝ) + 1) + 1) * M := by nlinarith

/-- **DART-ENERGY, (F5) form** (`positive.md` (F5), quoted in the module docstring): for
`d ≥ 2`, `1 < q < 2`, `c > 0`, `U ≥ 0` there is `C` such that on every graph of maximum degree
`≤ d+1`, for every source `h ≥ 0` and dart values `u ∈ [0,U]` satisfying the dart inequality,
`f = max over incoming darts` has `𝓔(f) + Σ m f² + Σ f⁴ ≤ C Σ h f`. -/
theorem dart_energy (d : ℕ) (hd : 2 ≤ d) {q c U : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hc : 0 < c)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (u : V → V → ℝ) (h : V → ℝ),
      (∀ v, 0 ≤ h v) → (∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) →
      IsDartSuper G d q c h u →
      energyP0 G d (inMax G u) + ∑ v, degDefect G d v * inMax G u v ^ 2 +
          ∑ v, inMax G u v ^ 4 ≤ C * ∑ v, h v * inMax G u v := by
  obtain ⟨C, hC, hall⟩ := dart_energy_gen.{u} d hd hq1 hq2 hc hU
  exact ⟨C, hC, fun G _ hdeg u h hh hu hS => hall G hdeg u h hh hu hS (inMax G) (Or.inl rfl)⟩

/-- **DART-ENERGY, (P17) form** (`cuts.md` §4.2, quoted in the module docstring): the same with
`f(z) = max_{e incident to z} u_e`. -/
theorem dart_energy_inc (d : ℕ) (hd : 2 ≤ d) {q c U : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hc : 0 < c)
    (hU : 0 ≤ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (u : V → V → ℝ) (h : V → ℝ),
      (∀ v, 0 ≤ h v) → (∀ x y, G.Adj x y → 0 ≤ u x y ∧ u x y ≤ U) →
      IsDartSuper G d q c h u →
      energyP0 G d (incMax G u) + ∑ v, degDefect G d v * incMax G u v ^ 2 +
          ∑ v, incMax G u v ^ 4 ≤ C * ∑ v, h v * incMax G u v := by
  obtain ⟨C, hC, hall⟩ := dart_energy_gen.{u} d hd hq1 hq2 hc hU
  exact ⟨C, hC, fun G _ hdeg u h hh hu hS => hall G hdeg u h hh hu hS (incMax G) (Or.inr rfl)⟩

end CritFPTAS.SCGen
