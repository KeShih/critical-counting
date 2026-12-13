import CriticalCounting.HardCore.Seeds.Dyadic
import CriticalCounting.HardCore.Seeds.Records

/-!
# Seed literals given the path: products of factors of arity at most three

Paper, §2, "Finite measures instead of a semidefinite program":

> "Here is the construction. Given the path each seed literal contributes a factor on at most
> three time positions: the compatible quantile atom length divided by the realized conditional
> midpoint probability, or zero if incompatible. Merge repeated specifications on the same vector;
> use the same formula for appended paths. … The resulting products have bounded arity on the
> Markov path."

and Appendix E ("Independent midpoint coordinates"): "Given the path the seeds are independent,
each subject to one quantile restriction."

This file is deliverable (c), for the dyadic seed construction of `Seeds/Dyadic.lean` (any finite
time-inhomogeneous chain `Q` started at `x0`, window `[0, 2^m]`; the nominal seeds at time `t` are
the case `Q = padQ t`, and next-time seeds given the extended path the case `padQ (t+1)`).

## Definitions

* `lpos m c`, `rpos m c`: the endpoints of the dyadic interval whose midpoint is position `c`,
  `c ∓ 2^{v(c)}` with `v = padicValNat 2`; both `0` for the endpoint seed `c = 2^m` (it is drawn
  from the start state `X_0 = x0`).  Seed index `j` sits at position `j + 1`.
* `compat j b p`: the literal "seed `j` equals the atom `b`" is compatible with the path `p`: the
  atom decodes, given the path at the two endpoints, to the path at the midpoint.
* `famAt j p`: the realized conditional midpoint probability (the endpoint law at `c = 2^m`).
* `litFac j b p = atomLen(b) · [compat j b p] / famAt j p`: **the factor of the literal**; it reads
  `p` only at the three positions `lpos, j + 1, rpos` (`litFac_congr`).

## Main results

* `fill_eq_iff`, `decodePath_eq_iff`: the seeds decode to the path `p` iff `p 0 = x0` and every
  seed is compatible with `p` (pointwise, for every seed vector).
* `pathW_eq_prod_famAt`: the path weight is the product of the realized conditional midpoint
  probabilities and the endpoint probability (telescoping).
* `seed_cond_law` (**conditional law of the seeds given the path**): for a path of positive
  weight, `P(σ) [σ decodes to p] = pathW(p) · ∏_j litFac j (σ j) p`; the seeds are conditionally
  independent with the literal factors as their laws (`sum_litFac`).
* `cond_testFn` (**base tests**): the conditional mean of a base test `D_t(h)` (indicator of a
  partial specification `τ`) given the path is `∏_{j specified} litFac j (τ j) p`, a product of
  factors of arity `≤ 3` on the path.
* `pexp_testFn_eq_pathSum`: the mean of a base test under the seed law is the Markov path
  integral `Σ_q [q_0 = x0] pathW(q) ∏_{j specified} litFac j (τ j) q` of that product (the input
  format of the Markov integral of Appendix A).
* `testFn_mul_of_compat`, `testFn_mul_of_not_compat` ("merge repeated specifications on the same
  vector"): the product of two base tests on the same seed vector is the test of the merged
  specification, or `0` if they conflict.

On the record model of `Seeds/Records.lean`:

* `nom_seed_cond_law`: the current seeds given the nominal path `p` on `[0, t]` (of positive
  probability): `P(σ) [σ decodes to p] = nomLaw(p) ∏_j litFac j (σ j) p̄` (`p̄`: padded by stays).
* `kap_eq_prod_litFac` ("use the same formula for appended paths"): on a live slot the next-time
  seed law `kap` is `∏_j litFac j (σ' j)` along the extended path.

## Deviations

* Base tests are treated one seed vector at a time; products of tests on different vectors
  (current and next-time, or two slots) factor by the conditional independence of the vectors
  given the path (built into `recLaw`), which is not restated.  Live status and the
  inclusion–exclusion over failed slots (functions of the path only) are not formalized here.
* Factors are real (the paper's are rational); on paths of weight `0` the factors are
  meaningless (division by `0` gives `0` in Lean) and every statement carries the weight
  `pathW(p)` or assumes it positive.
-/

noncomputable section

open Finset Function

set_option linter.unusedSectionVars false

namespace CriticalCounting.Seeds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The decoded bridge equals `p` iff every midpoint seed is compatible -/

section Fill

variable (D : ℕ → α → α → ℝ → α)

/-- The midpoint condition at position `c`: the seed value `u c` decodes, given the path at the
endpoints of the dyadic interval of `c`, to the path at `c`. -/
def midOK (u : ℕ → ℝ) (p : ℕ → α) (c : ℕ) : Prop :=
  D c (p (c - 2 ^ padicValNat 2 c)) (p (c + 2 ^ padicValNat 2 c)) (u c) = p c

/-- **Pointwise factorization of the bridge event**: on an aligned dyadic window, the decoded
bridge with endpoints `y, z` equals `p` iff `p` has these endpoints and every interior seed is
compatible with `p`. -/
theorem fill_eq_iff (u : ℕ → ℝ) (r : ℕ) : ∀ (a : ℕ) (y z : α) (p : ℕ → α), 2 ^ r ∣ a →
    ((∀ i ≤ 2 ^ r, fill D u a r y z (a + i) = p (a + i)) ↔
      (p a = y ∧ p (a + 2 ^ r) = z ∧ ∀ c, a < c → c < a + 2 ^ r → midOK D u p c)) := by
  induction r with
  | zero =>
    intro a y z p _
    simp only [pow_zero]
    constructor
    · intro H
      have h0 := H 0 (by norm_num)
      have h1 := H 1 le_rfl
      simp only [fill_zero, add_zero, le_refl, if_true] at h0
      simp only [fill_zero, show ¬ (a + 1 ≤ a) by omega, if_false] at h1
      exact ⟨h0.symm, h1.symm, fun c hc1 hc2 => absurd hc2 (by omega)⟩
    · rintro ⟨h0, h1, -⟩ i hi
      interval_cases i
      · simp [fill_zero, h0]
      · simp [fill_zero, h1]
  | succ r ih =>
    intro a y z p ha
    have hp : 0 < 2 ^ r := by positivity
    have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
    have har : 2 ^ r ∣ a := (pow_dvd_pow 2 (Nat.le_succ r)).trans ha
    have har' : 2 ^ r ∣ a + 2 ^ r := Nat.dvd_add har dvd_rfl
    have hv : padicValNat 2 (a + 2 ^ r) = r := padicValNat_two_aligned ha
    rw [fill_succ_iff D u a r y z p, ih a y (p (a + 2 ^ r)) p har,
      ih (a + 2 ^ r) (p (a + 2 ^ r)) z p har']
    have hmid : midOK D u p (a + 2 ^ r)
        ↔ D (a + 2 ^ r) (p a) (p (a + 2 ^ (r + 1))) (u (a + 2 ^ r)) = p (a + 2 ^ r) := by
      unfold midOK
      rw [hv, show a + 2 ^ r - 2 ^ r = a by omega,
        show a + 2 ^ r + 2 ^ r = a + 2 ^ (r + 1) by omega]
    have hend : a + 2 ^ r + 2 ^ r = a + 2 ^ (r + 1) := by omega
    constructor
    · rintro ⟨hD, ⟨hy, -, hL⟩, ⟨-, hz, hR⟩⟩
      rw [hend] at hz hR
      refine ⟨hy, hz, fun c hc1 hc2 => ?_⟩
      rcases lt_trichotomy c (a + 2 ^ r) with h | h | h
      · exact hL c hc1 h
      · rw [h, hmid, hy, hz]; exact hD
      · exact hR c h hc2
    · rintro ⟨hy, hz, H⟩
      refine ⟨?_, ⟨hy, rfl, fun c hc1 hc2 => H c hc1 (by omega)⟩,
        ⟨rfl, by rw [hend]; exact hz, fun c hc1 hc2 => H c (by omega) (by omega)⟩⟩
      have := hmid.mp (H (a + 2 ^ r) (by omega) (by omega))
      rwa [hy, hz] at this

end Fill

/-! ### Seed literals -/

section Literals

variable (Q : ℕ → α → α → ℝ) (x0 : α) (m : ℕ)

/-- Left endpoint of the dyadic interval of seed position `c` (`0` for the endpoint seed). -/
def lpos (m c : ℕ) : ℕ := if c = 2 ^ m then 0 else c - 2 ^ padicValNat 2 c

/-- Right endpoint of the dyadic interval of seed position `c` (`0` for the endpoint seed). -/
def rpos (m c : ℕ) : ℕ := if c = 2 ^ m then 0 else c + 2 ^ padicValNat 2 c

/-- The literal "seed `j` is the atom `b`" is compatible with the path `p`. -/
abbrev compat (j : Fin (2 ^ m)) (b : ℝ) (p : ℕ → α) : Prop :=
  dec Q x0 m (j.val + 1) (p (lpos m (j.val + 1))) (p (rpos m (j.val + 1))) b = p (j.val + 1)

/-- The realized conditional midpoint probability of seed `j` along `p` (the endpoint
probability for the endpoint seed). -/
def famAt (j : Fin (2 ^ m)) (p : ℕ → α) : ℝ :=
  fam Q x0 m (j.val + 1) (p (lpos m (j.val + 1)), p (rpos m (j.val + 1))) (p (j.val + 1))

/-- **The factor of a seed literal given the path**: the compatible atom length divided by the
realized conditional midpoint probability, or zero if incompatible. -/
def litFac (j : Fin (2 ^ m)) (b : SAlph Q x0 m j) (p : ℕ → α) : ℝ :=
  seedLaw Q x0 m j b * (if compat Q x0 m j b.1 p then 1 else 0) / famAt Q x0 m j p

/-- **Arity `≤ 3`**: the factor reads the path only at `lpos`, the seed position and `rpos`. -/
lemma litFac_congr (j : Fin (2 ^ m)) (b : SAlph Q x0 m j) {p p' : ℕ → α}
    (h1 : p (lpos m (j.val + 1)) = p' (lpos m (j.val + 1)))
    (h2 : p (j.val + 1) = p' (j.val + 1))
    (h3 : p (rpos m (j.val + 1)) = p' (rpos m (j.val + 1))) :
    litFac Q x0 m j b p = litFac Q x0 m j b p' := by
  simp only [litFac, famAt, compat, h1, h2, h3]

lemma seedVal_eq (σ : SeedVec Q x0 m) (j : Fin (2 ^ m)) {c : ℕ} (hc : j.val + 1 = c) :
    seedVal Q x0 m σ c = (σ j).1 := by
  subst hc
  simp [seedVal, j.isLt]

/-- **The seeds decode to `p` iff `p` starts at `x0` and every seed literal is compatible.** -/
theorem decodePath_eq_iff (σ : SeedVec Q x0 m) (p : ℕ → α) :
    (∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i) ↔
      (p 0 = x0 ∧ ∀ j : Fin (2 ^ m), compat Q x0 m j (σ j).1 p) := by
  have hp : 0 < 2 ^ m := by positivity
  set zT := dec Q x0 m (2 ^ m) x0 x0 (seedVal Q x0 m σ (2 ^ m))
  have h := fill_eq_iff (dec Q x0 m) (seedVal Q x0 m σ) m 0 x0 zT p (dvd_zero _)
  simp only [zero_add] at h
  have hdec : decodePath Q x0 m σ = fill (dec Q x0 m) (seedVal Q x0 m σ) 0 m x0 zT := rfl
  rw [hdec, h]
  constructor
  · rintro ⟨hp0, hT, hmid⟩
    refine ⟨hp0, fun j => ?_⟩
    have hsv := seedVal_eq Q x0 m σ j rfl
    by_cases hj : j.val + 1 = 2 ^ m
    · simp only [compat, lpos, rpos, if_pos hj, hp0]
      rw [← hsv, hj, hT]
    · simp only [compat, lpos, rpos, if_neg hj]
      have := hmid (j.val + 1) (by omega) (by omega)
      unfold midOK at this
      rw [hsv] at this
      exact this
  · rintro ⟨hp0, hc⟩
    refine ⟨hp0, ?_, fun c hc1 hc2 => ?_⟩
    · have hj0 : (⟨2 ^ m - 1, by omega⟩ : Fin (2 ^ m)).val + 1 = 2 ^ m := by simp; omega
      have := hc ⟨2 ^ m - 1, by omega⟩
      simp only [compat] at this
      rw [← seedVal_eq Q x0 m σ _ hj0, hj0] at this
      rw [show lpos m (2 ^ m) = 0 by simp [lpos], show rpos m (2 ^ m) = 0 by simp [rpos],
        hp0] at this
      exact this.symm
    · have hj : (⟨c - 1, by omega⟩ : Fin (2 ^ m)).val + 1 = c := by simp; omega
      have := hc ⟨c - 1, by omega⟩
      simp only [compat] at this
      rw [← seedVal_eq Q x0 m σ _ hj, hj] at this
      simp only [lpos, rpos, if_neg (show c ≠ 2 ^ m by omega)] at this
      exact this

/-- The decoded-path indicator is the product of the literal indicators. -/
theorem ind_decodePath (σ : SeedVec Q x0 m) {p : ℕ → α} (hp0 : p 0 = x0) :
    (if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = ∏ j, (if compat Q x0 m j (σ j).1 p then (1 : ℝ) else 0) := by
  rw [Finset.prod_boole]
  congr 1
  apply propext
  rw [decodePath_eq_iff]
  simp [hp0]

end Literals

/-! ### Product laws of coordinatewise products -/

lemma pexp_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (μ : ∀ i, Ω i → ℝ) (g : ∀ i, Ω i → ℝ) :
    pexp μ (fun x => ∏ i, g i (x i)) = ∏ i, ∑ b, μ i b * g i b := by
  unfold pexp pmass
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]

/-! ### The conditional law of the seeds given the path -/

section Law

variable {Q : ℕ → α → α → ℝ} (hQ : ∀ i x y, 0 ≤ Q i x y) (hQ1 : ∀ i x, ∑ y, Q i x y = 1)
  (x0 : α) (m : ℕ)
include hQ hQ1

/-- The one-seed law of compatibility: the atoms of seed `j` compatible with `p` have total
probability `famAt j p` (quantile mass). -/
lemma sum_seedLaw_compat (j : Fin (2 ^ m)) (p : ℕ → α) :
    ∑ b, seedLaw Q x0 m j b * (if compat Q x0 m j b.1 p then 1 else 0) = famAt Q x0 m j p := by
  have h := pexp_dec hQ hQ1 x0 m j rfl (p (lpos m (j.val + 1))) (p (rpos m (j.val + 1)))
    (p (j.val + 1))
  have hfun : (fun σ : SeedVec Q x0 m =>
      if dec Q x0 m (j.val + 1) (p (lpos m (j.val + 1))) (p (rpos m (j.val + 1)))
        (seedVal Q x0 m σ (j.val + 1)) = p (j.val + 1) then (1 : ℝ) else 0)
      = fun σ => (fun b : SAlph Q x0 m j => if compat Q x0 m j b.1 p then (1 : ℝ) else 0)
          (σ j) := by
    funext σ
    rw [seedVal_eq Q x0 m σ j rfl]
  rw [hfun, pexp_coord (sum_seedLaw (Q := Q) x0 m) j
    (fun b : SAlph Q x0 m j => if compat Q x0 m j b.1 p then (1 : ℝ) else 0)] at h
  exact h

/-- **Telescoping**: the path weight is the product over the seeds of the realized conditional
midpoint probabilities (and the endpoint probability). -/
theorem pathW_eq_prod_famAt {p : ℕ → α} (hp0 : p 0 = x0) :
    pathW Q 0 (2 ^ m) p = ∏ j, famAt Q x0 m j p := by
  have h := seed_path_law hQ hQ1 x0 m p
  rw [if_pos hp0, one_mul] at h
  rw [← h]
  have hfun : (fun σ : SeedVec Q x0 m =>
      if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then (1 : ℝ) else 0)
      = fun σ => ∏ j, (fun j (b : SAlph Q x0 m j) =>
          if compat Q x0 m j b.1 p then (1 : ℝ) else 0) j (σ j) := by
    funext σ
    exact ind_decodePath Q x0 m σ hp0
  rw [hfun, pexp_prod (seedLaw Q x0 m)
    (fun j (b : SAlph Q x0 m j) => if compat Q x0 m j b.1 p then (1 : ℝ) else 0)]
  exact Finset.prod_congr rfl fun j _ => sum_seedLaw_compat hQ hQ1 x0 m j p

lemma famAt_ne_zero {p : ℕ → α} (hp0 : p 0 = x0) (hpos : 0 < pathW Q 0 (2 ^ m) p)
    (j : Fin (2 ^ m)) : famAt Q x0 m j p ≠ 0 := by
  rw [pathW_eq_prod_famAt hQ hQ1 x0 m hp0] at hpos
  exact Finset.prod_ne_zero_iff.mp hpos.ne' j (mem_univ j)

/-- Given a path of positive weight, the literal factors of each seed form a probability
vector. -/
lemma sum_litFac {p : ℕ → α} (hp0 : p 0 = x0) (hpos : 0 < pathW Q 0 (2 ^ m) p)
    (j : Fin (2 ^ m)) : ∑ b, litFac Q x0 m j b p = 1 := by
  unfold litFac
  rw [← Finset.sum_div, sum_seedLaw_compat hQ hQ1 x0 m j p,
    div_self (famAt_ne_zero hQ hQ1 x0 m hp0 hpos j)]

/-- **The conditional law of the seeds given the path** (deliverable (c)): for a path of positive
weight, `P(σ) · [σ decodes to p] = pathW(p) · ∏_j litFac j (σ j) p`; given the path the seeds
are independent, seed `j` with law `litFac j · p`. -/
theorem seed_cond_law {p : ℕ → α} (hp0 : p 0 = x0) (hpos : 0 < pathW Q 0 (2 ^ m) p)
    (σ : SeedVec Q x0 m) :
    pmass (seedLaw Q x0 m) σ * (if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then 1 else 0)
      = pathW Q 0 (2 ^ m) p * ∏ j, litFac Q x0 m j (σ j) p := by
  rw [ind_decodePath Q x0 m σ hp0, pathW_eq_prod_famAt hQ hQ1 x0 m hp0, pmass,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hne := famAt_ne_zero hQ hQ1 x0 m hp0 hpos j
  unfold litFac
  field_simp

/-- **Conditional mean of a base test given the path** (deliverable (c)): the base test of a
partial specification `τ` has conditional mean `∏_{j specified} litFac j (τ j) p`, a product of
factors each reading at most three positions of the path. -/
theorem cond_testFn (τ : ∀ j, Option (SAlph Q x0 m j)) {p : ℕ → α} (hp0 : p 0 = x0)
    (hpos : 0 < pathW Q 0 (2 ^ m) p) :
    ∑ σ, pmass (seedLaw Q x0 m) σ
        * (if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = p i then 1 else 0) * testFn τ σ
      = pathW Q 0 (2 ^ m) p * ∏ j, (τ j).elim 1 (fun b => litFac Q x0 m j b p) := by
  simp_rw [seed_cond_law hQ hQ1 x0 m hp0 hpos, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have hfun : ∀ σ : SeedVec Q x0 m, (∏ j, litFac Q x0 m j (σ j) p) * testFn τ σ
      = ∏ j, (fun j (b : SAlph Q x0 m j) => litFac Q x0 m j b p
          * (τ j).elim 1 (fun b' => if b = b' then 1 else 0)) j (σ j) := by
    intro σ
    rw [testFn, ← Finset.prod_mul_distrib]
  simp_rw [hfun]
  have key := Fintype.prod_sum (fun j (b : SAlph Q x0 m j) => litFac Q x0 m j b p
    * (τ j).elim 1 (fun b' => if b = b' then 1 else 0))
  rw [← key]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases hτ : τ j with _ | b'
  · simp only [Option.elim, mul_one]
    exact sum_litFac hQ hQ1 x0 m hp0 hpos j
  · simp only [Option.elim, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp

/-- Extension of a path on `[0, 2^m]` to `ℕ` (constant afterwards). -/
def extQ (q : Fin (2 ^ m + 1) → α) (i : ℕ) : α := q ⟨min i (2 ^ m), by omega⟩

omit hQ hQ1 in
lemma sum_ind_extQ (X : ℕ → α) :
    ∑ q : Fin (2 ^ m + 1) → α, (if ∀ i ≤ 2 ^ m, X i = extQ m q i then (1 : ℝ) else 0) = 1 := by
  have hiff : ∀ q : Fin (2 ^ m + 1) → α,
      (∀ i ≤ 2 ^ m, X i = extQ m q i) ↔ (fun i : Fin (2 ^ m + 1) => X i) = q := by
    intro q
    constructor
    · intro h
      funext i
      rw [h i (by omega)]
      simp [extQ, min_eq_left (show (i : ℕ) ≤ 2 ^ m by omega)]
    · intro h i hi
      rw [← h]
      simp [extQ, min_eq_left hi]
  simp_rw [hiff]
  rw [Finset.sum_ite_eq]
  simp

/-- **The mean of a base test is a Markov path integral of a product of literal factors**:
`E[testFn τ] = Σ_q [q_0 = x0] pathW(q) ∏_{j specified} litFac j (τ j) q` over paths `q` on
`[0, 2^m]` (each factor reads at most three positions of `q`). -/
theorem pexp_testFn_eq_pathSum (τ : ∀ j, Option (SAlph Q x0 m j)) :
    pexp (seedLaw Q x0 m) (testFn τ)
      = ∑ q : Fin (2 ^ m + 1) → α, (if q 0 = x0 then 1 else 0) * pathW Q 0 (2 ^ m) (extQ m q)
          * ∏ j, (τ j).elim 1 (fun b => litFac Q x0 m j b (extQ m q)) := by
  have hins : ∀ σ : SeedVec Q x0 m, pmass (seedLaw Q x0 m) σ * testFn τ σ
      = ∑ q : Fin (2 ^ m + 1) → α, pmass (seedLaw Q x0 m) σ
          * (if ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = extQ m q i then 1 else 0) * testFn τ σ := by
    intro σ
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_ind_extQ, mul_one]
  unfold pexp
  simp_rw [hins]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq0 : extQ m q 0 = q 0 := by simp [extQ]
  by_cases h0 : q 0 = x0
  · rw [if_pos h0, one_mul]
    have hp0 : extQ m q 0 = x0 := hq0.trans h0
    rcases (pathW_nonneg hQ 0 (2 ^ m) (extQ m q)).lt_or_eq with hpos | hzero
    · exact cond_testFn hQ hQ1 x0 m τ hp0 hpos
    · rw [← hzero, zero_mul]
      have hlaw := seed_path_law hQ hQ1 x0 m (extQ m q)
      rw [if_pos hp0, one_mul, ← hzero] at hlaw
      unfold pexp at hlaw
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_nonneg
        (pmass_nonneg (fun j b => (seedLaw_pos x0 m j b).le) σ)
        (by split_ifs <;> norm_num))).mp hlaw
      refine Finset.sum_eq_zero fun σ hσ => ?_
      rw [hterm σ hσ, zero_mul]
  · rw [if_neg h0, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have : ¬ ∀ i ≤ 2 ^ m, decodePath Q x0 m σ i = extQ m q i := by
      intro H
      have := H 0 (Nat.zero_le _)
      rw [hq0, show decodePath Q x0 m σ 0 = x0 from fill_left _ _ m 0 _ _] at this
      exact h0 this.symm
    rw [if_neg this, mul_zero, zero_mul]

end Law

/-! ### Merging repeated specifications on the same vector -/

section Merge

variable {M : ℕ} {Ω : Fin M → Type*} [∀ i, DecidableEq (Ω i)]

/-- Two partial specifications agree wherever both specify a value. -/
def SpecCompat (τ τ' : ∀ i, Option (Ω i)) : Prop :=
  ∀ i b b', τ i = some b → τ' i = some b' → b = b'

/-- The merged specification. -/
def mergeSpec (τ τ' : ∀ i, Option (Ω i)) : ∀ i, Option (Ω i) := fun i => (τ i).or (τ' i)

/-- "Merge repeated specifications on the same vector": the product of two compatible base tests
is the base test of the merged specification. -/
lemma testFn_mul_of_compat {τ τ' : ∀ i, Option (Ω i)} (h : SpecCompat τ τ') (x : ∀ i, Ω i) :
    testFn τ x * testFn τ' x = testFn (mergeSpec τ τ') x := by
  rw [testFn_eq_ind, testFn_eq_ind, testFn_eq_ind]
  have hiff : ((∀ i b, τ i = some b → x i = b) ∧ (∀ i b, τ' i = some b → x i = b))
      ↔ ∀ i b, mergeSpec τ τ' i = some b → x i = b := by
    constructor
    · rintro ⟨h1, h2⟩ i b hb
      unfold mergeSpec at hb
      rcases hτ : τ i with _ | c
      · rw [hτ, Option.none_or] at hb; exact h2 i b hb
      · rw [hτ, Option.some_or] at hb
        rw [← Option.some_injective _ hb]
        exact h1 i c hτ
    · intro H
      refine ⟨fun i b hb => H i b (by simp [mergeSpec, hb]), fun i b hb => ?_⟩
      rcases hτ : τ i with _ | c
      · exact H i b (by simp [mergeSpec, hτ, hb])
      · rw [← h i c b hτ hb]
        exact H i c (by simp [mergeSpec, hτ])
  by_cases h1 : ∀ i b, τ i = some b → x i = b
  · by_cases h2 : ∀ i b, τ' i = some b → x i = b
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun H => h2 (hiff.mpr H).2), mul_zero]
  · rw [if_neg h1, if_neg (fun H => h1 (hiff.mpr H).1), zero_mul]

/-- Conflicting specifications on the same vector give the zero product. -/
lemma testFn_mul_of_not_compat {τ τ' : ∀ i, Option (Ω i)} (h : ¬ SpecCompat τ τ')
    (x : ∀ i, Ω i) : testFn τ x * testFn τ' x = 0 := by
  unfold SpecCompat at h
  push Not at h
  obtain ⟨i, b, b', hb, hb', hne⟩ := h
  rw [testFn_eq_ind, testFn_eq_ind]
  by_cases h1 : ∀ i b, τ i = some b → x i = b
  · have h2 : ¬ ∀ i b, τ' i = some b → x i = b := fun H =>
      hne ((h1 i b hb).symm.trans (H i b' hb'))
    rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul]

end Merge

end CriticalCounting.Seeds

/-! ### The record model: current seeds given the path, next-time seeds given the extended path -/

namespace CriticalCounting.PortNumbering

open Seeds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- A path on `[0, t]`, padded by stays (the padded nominal path). -/
def stayPad (t : ℕ) (p : ℕ → NState V d) (i : ℕ) : NState V d := p (min i t)

/-- Decoded nominal paths stay put after time `t` (padding by deterministic stays). -/
lemma nomDecode_stay (hd : 1 ≤ d) (q0 : NState V d) (t : ℕ) (σ : P.NomSeeds q0 t) :
    ∀ k, t + k ≤ 2 ^ padExp t → P.nomDecode q0 t σ (t + k) = P.nomDecode q0 t σ t := by
  have hpos := pathW_decodePath_pos (P.padQ_nonneg t) (P.sum_padQ hd t) q0 (padExp t) σ
  have hfac : ∀ i < 2 ^ padExp t, P.padQ t i (P.nomDecode q0 t σ i)
      (P.nomDecode q0 t σ (i + 1)) ≠ 0 := by
    intro i hi
    have := Finset.prod_ne_zero_iff.mp (ne_of_gt hpos) i (mem_range.mpr hi)
    simpa [nomDecode] using this
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := hfac (t + k) (by omega)
    simp only [padQ, show ¬ (t + k < t) by omega, if_false] at h1
    have h2 : P.nomDecode q0 t σ (t + k) = P.nomDecode q0 t σ (t + k + 1) := by
      by_contra hne; exact h1 (if_neg hne)
    rw [← Nat.add_assoc, ← h2, ih (by omega)]

/-- **Current seeds given the nominal path** (deliverable (c) on the record model): for a path of
positive nominal probability, `P(σ) [σ decodes to p on [0, t]] = nomLaw(p) ∏_j litFac j (σ j) p̄`,
`p̄` the path padded by stays: given the path, the seeds are independent with the literal factors
of arity `≤ 3` as their laws. -/
theorem nom_seed_cond_law (hd : 1 ≤ d) (q0 : NState V d) (t : ℕ) {p : ℕ → NState V d}
    (hp0 : p 0 = q0) (hpos : 0 < P.nomLaw q0 t p) (σ : P.NomSeeds q0 t) :
    pmass (P.nomSeedLaw q0 t) σ * (if ∀ i ≤ t, P.nomDecode q0 t σ i = p i then 1 else 0)
      = P.nomLaw q0 t p * ∏ j, litFac (P.padQ t) q0 (padExp t) j (σ j) (stayPad t p) := by
  have ht := le_two_pow_padExp t
  have hind : (∀ i ≤ t, P.nomDecode q0 t σ i = p i)
      ↔ (∀ i ≤ 2 ^ padExp t, P.nomDecode q0 t σ i = stayPad t p i) := by
    constructor
    · intro H i hi
      by_cases hit : i ≤ t
      · rw [stayPad, min_eq_left hit]; exact H i hit
      · have := P.nomDecode_stay hd q0 t σ (i - t) (by omega)
        rw [show t + (i - t) = i by omega] at this
        rw [this, stayPad, min_eq_right (show t ≤ i by omega)]
        exact H t le_rfl
    · intro H i hi
      rw [H i (by omega), stayPad, min_eq_left hi]
  have hW : pathW (P.padQ t) 0 (2 ^ padExp t) (stayPad t p) = P.nomLaw q0 t p := by
    rw [show 2 ^ padExp t = t + (2 ^ padExp t - t) by omega, pathW_add]
    have hA : pathW (P.padQ t) 0 t (stayPad t p) = pathW P.nomQ 0 t p := by
      unfold pathW
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      simp only [stayPad, padQ, nomQ, zero_add, min_eq_left hi'.le,
        min_eq_left (show i + 1 ≤ t by omega), if_pos hi']
    have hB : pathW (P.padQ t) (0 + t) (2 ^ padExp t - t) (stayPad t p) = 1 := by
      unfold pathW
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [padQ, show ¬ (0 + t + i < t) by omega, if_false, stayPad,
        min_eq_right (show t ≤ 0 + t + i by omega), min_eq_right (show t ≤ 0 + t + i + 1 by omega),
        if_true]
    rw [hA, hB, mul_one, nomLaw, if_pos hp0, one_mul]
  have hp0' : stayPad t p 0 = q0 := by simp [stayPad, hp0]
  have h := seed_cond_law (P.padQ_nonneg t) (P.sum_padQ hd t) q0 (padExp t) hp0'
    (by rw [hW]; exact hpos) σ
  rw [hW] at h
  unfold nomSeedLaw nomDecode
  rw [← h]
  congr 1
  exact if_congr hind rfl rfl

/-- **Next-time seeds given the extended path** ("use the same formula for appended paths"): on a
live slot, the next-time seed law `kap` is the product of the literal factors along the extended
path (padded by stays). -/
theorem kap_eq_prod_litFac (hd : 1 ≤ d) (s : HState V d) (t : ℕ) (σ : P.Sd s t) (k : Fin d)
    (hk : P.liveK s t σ k = true) (σ' : P.Sd s (t + 1)) :
    P.kap s t σ k σ' = ∏ j, litFac (P.padQ (t + 1)) (rootDart s) (padExp (t + 1)) j (σ' j)
      (stayPad (t + 1) (P.extNext (P.Xs s t σ) t k)) := by
  have hpos := P.extNext_nomLaw_pos s hd t σ k
  have hp0 : P.extNext (P.Xs s t σ) t k 0 = rootDart s := by
    simp only [extNext, Nat.zero_le, if_true]
    exact P.Xs_zero s t σ
  have h := P.nom_seed_cond_law hd (rootDart s) (t + 1) hp0 hpos σ'
  unfold kap
  rw [if_pos hk]
  have hw : P.wS s (t + 1) σ' * (if ∀ i ≤ t + 1, P.Xs s (t + 1) σ' i
      = P.extNext (P.Xs s t σ) t k i then 1 else 0)
      = P.nomLaw (rootDart s) (t + 1) (P.extNext (P.Xs s t σ) t k)
        * ∏ j, litFac (P.padQ (t + 1)) (rootDart s) (padExp (t + 1)) j (σ' j)
          (stayPad (t + 1) (P.extNext (P.Xs s t σ) t k)) := h
  rw [hw]
  field_simp

end CriticalCounting.PortNumbering
