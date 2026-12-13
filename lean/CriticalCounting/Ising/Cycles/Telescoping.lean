import CriticalCounting.Ising.Series

/-!
# Identity (1) and its telescoping

Section 1.2 of *Critical Ising and Hard-Core Counting: compact self-contained proof* states:

> For residual `H` of the expanded graph, place a fugacity `z` on each nonempty connected even
> subgraph. These are simple cycles, since the residual is subcubic. Set
> `B_H(x) = Z_H(z)/Z_{H−x}(z) − 1`. For an oriented root cycle `C`, let `H_v` remove the strict
> prefix of its vertex sequence up to `v`. Then
> $$ B_H(x) = z \sum_{C \ni x} \Big(\prod_{e \in C} t_e\Big)
>      \prod_{v \in C \setminus \{x\}} (1 + B_{H_v}(v))^{-1}. \qquad (1) $$
> The product telescopes to `Z_{H−V(C)}(z)/Z_{H−x}(z)`, independent of orientation.

This file proves (1) in the ring of formal power series `ℝ⟦z⟧`, for every weighted multigraph,
every induced residual `H[U]`, every root `x`, and every choice of vertex orders of the cycles.

## Main results

* `ZPolyP_eq_add_sum` (target (a)): the deletion identity as an identity of **polynomials**,
  `Z_U = Z_{U−x} + X ∑_{C ∈ polymersThrough x U} C(w(C)) Z_{U∖V(C)}`, `w(C) = ∏_{e∈C} t_e`
  (lifted from the real-valued `ZPoly_eq_add_sum` by `Polynomial.funext`);
  `coe_ZPolyP_eq_add_sum` is the same identity in `ℝ⟦z⟧`.
* `stackProd W [c₁, …, c_m] = ∏_j (1 + B_{W_j}(c_j))⁻¹` with `W_j = W ∖ {c₁, …, c_{j−1}}`
  (recursive definition; `stackProd_eq_prod` is the closed form `∏_{j : Fin m}`).
* `stackProd_eq` (the telescoping): `stackProd W l = Z_{W ∖ l} · Z_W⁻¹` for **every** list `l`.
* `ratio_eq_prod` (target (b), telescoping): for `x ∈ V(C)` and any list `c₁, …, c_m` with
  `{c₁, …, c_m} = V(C) ∖ {x}`, with `U_j = (U − x) ∖ {c₁, …, c_{j−1}}`,
  `Z_{U∖V(C)} / Z_{U−x} = ∏_j (1 + B_{U_j}(c_j))⁻¹`; `stackProd_indep` (independence of the order).
* `Bser_eq_sum_prod` (target (b), identity (1)): for every choice `ord C` of such lists,
  `B_U(x) = X ∑_{C ∈ polymersThrough x U} C(w(C)) ∏_j (1 + B_{U_j}(c_j))⁻¹`.
  `Bser_eq_sum_ratio` is the untelescoped form `B_U(x) = X ∑_C C(w(C)) Z_{U∖V(C)} Z_{U−x}⁻¹`.
* Target (c): `coeff_zero_Bser_of_one` (`[z⁰]B_U(x) = 0`, re-derived from (1)), `coeff_one_Bser`
  (`[z¹]B_U(x) = ∑_{C ∈ polymersThrough x U} ∏_{e∈C} t_e`) and `coeff_one_Bser_nonneg`
  (`[z¹]B_U(x) ≥ 0` when all `t_e ≥ 0`).

## Deviations from the paper's wording

* `Z_H(z)` is `ZPolyP` (sums over even edge sets with weight `z ^ (number of components)`,
  as in `CriticalCounting.Ising.ZPoly`), and `B_H(x)` is the formal power series `Bser`; all
  identities are identities in `ℝ⟦z⟧` (the factors `1 + B` have constant coefficient `1`, so their
  inverses are formal inverses).  The residual `H` is the induced subgraph `H[U]`.
* The sum runs over `polymersThrough x U` (nonempty connected even edge sets through `x`), for an
  arbitrary weighted multigraph; in the subcubic case these are the cycles through `x`
  (`polymersThrough_degIn`), but subcubicity is not needed for (1).
* "An oriented root cycle and the strict prefix of its vertex sequence" is generalised to: an
  arbitrary list `c₁, …, c_m` whose set of entries is `V(C) ∖ {x}`.  The vertex sequence after `x`
  of either orientation of a cycle is such a list (without repetitions), so the paper's statement
  is the special case; repetitions are allowed, since a repeated `c_j` contributes the factor `1`.
  The paper's `H_v` for `v = c_j` is `H[U_j]`, `U_j = (U − x) ∖ {c₁, …, c_{j−1}}`.
* The orientation is fixed by an arbitrary function `ord : Finset E → List V` (one list per
  polymer); only its values on `polymersThrough x U` matter.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E) [Fintype V] [DecidableEq V] [Fintype E]

/-! ### (a) The deletion identity as polynomials -/

/-- **Deletion identity, polynomial form.**
`Z_U(z) = Z_{U−x}(z) + z ∑_{C ∋ x} w(C) Z_{U∖V(C)}(z)` as polynomials in `z`. -/
theorem ZPolyP_eq_add_sum (x : V) (U : Finset V) :
    H.ZPolyP U = H.ZPolyP (U.erase x) +
      Polynomial.X * ∑ C ∈ H.polymersThrough x U,
        Polynomial.C (∏ e ∈ C, H.t e) * H.ZPolyP (U \ H.support C) := by
  refine Polynomial.funext fun z => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_C, eval_ZPolyP]
  exact H.ZPoly_eq_add_sum z x U

/-- **Deletion identity in `ℝ⟦z⟧`.** -/
theorem coe_ZPolyP_eq_add_sum (x : V) (U : Finset V) :
    (H.ZPolyP U : PowerSeries ℝ) = (H.ZPolyP (U.erase x) : PowerSeries ℝ) +
      PowerSeries.X * ∑ C ∈ H.polymersThrough x U,
        PowerSeries.C (∏ e ∈ C, H.t e) * (H.ZPolyP (U \ H.support C) : PowerSeries ℝ) := by
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) (H.ZPolyP_eq_add_sum x U)
  simp only [map_add, map_mul, map_sum] at h
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
    using h

/-! ### The factors `(1 + B)⁻¹` and the cycle stack -/

lemma constantCoeff_one_add_Bser (W : Finset V) (c : V) :
    PowerSeries.constantCoeff (1 + H.Bser W c) = 1 := by
  rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Bser_zero,
    add_zero]

lemma constantCoeff_one_add_Bser_ne_zero (W : Finset V) (c : V) :
    PowerSeries.constantCoeff (1 + H.Bser W c) ≠ 0 := by
  rw [constantCoeff_one_add_Bser]
  exact one_ne_zero

lemma constantCoeff_ZPolyP_ne_zero (U : Finset V) :
    PowerSeries.constantCoeff (H.ZPolyP U : PowerSeries ℝ) ≠ 0 := by
  rw [constantCoeff_ZPolyP]
  exact one_ne_zero

/-- One factor of the telescoping: `(1 + B_W(c))⁻¹ Z_W = Z_{W − c}`. -/
lemma inv_one_add_Bser_mul (W : Finset V) (c : V) :
    (1 + H.Bser W c)⁻¹ * (H.ZPolyP W : PowerSeries ℝ) = H.ZPolyP (W.erase c) := by
  rw [← H.ZPolyP_mul_one_add_Bser W c, mul_left_comm,
    PowerSeries.inv_mul_cancel _ (H.constantCoeff_one_add_Bser_ne_zero W c), mul_one]

/-- The cycle-stack product `∏_{j} (1 + B_{W_j}(c_j))⁻¹` along a list `c₁, …, c_m`, where
`W₁ = W` and `W_{j+1} = W_j − c_j` (so `W_j = W ∖ {c₁, …, c_{j−1}}`, see `stackProd_eq_prod`). -/
def stackProd : Finset V → List V → PowerSeries ℝ
  | _, [] => 1
  | W, c :: cs => (1 + H.Bser W c)⁻¹ * stackProd (W.erase c) cs

@[simp] lemma stackProd_nil (W : Finset V) : H.stackProd W [] = 1 := rfl

lemma stackProd_cons (W : Finset V) (c : V) (cs : List V) :
    H.stackProd W (c :: cs) = (1 + H.Bser W c)⁻¹ * H.stackProd (W.erase c) cs := rfl

/-- **Telescoping**, multiplied out: `stackProd W l · Z_W = Z_{W ∖ l}` for every list `l`. -/
theorem stackProd_mul_ZPolyP (W : Finset V) (l : List V) :
    H.stackProd W l * (H.ZPolyP W : PowerSeries ℝ) = H.ZPolyP (W \ l.toFinset) := by
  induction l generalizing W with
  | nil => simp
  | cons c cs ih =>
    rw [stackProd_cons, mul_comm (1 + H.Bser W c)⁻¹, mul_assoc, inv_one_add_Bser_mul, ih,
      List.toFinset_cons, sdiff_insert, erase_sdiff_comm]

/-- **Telescoping**: `∏_j (1 + B_{W_j}(c_j))⁻¹ = Z_{W ∖ {c₁,…,c_m}} / Z_W`. -/
theorem stackProd_eq (W : Finset V) (l : List V) :
    H.stackProd W l =
      (H.ZPolyP (W \ l.toFinset) : PowerSeries ℝ) * (H.ZPolyP W : PowerSeries ℝ)⁻¹ := by
  rw [← H.stackProd_mul_ZPolyP W l, mul_assoc,
    PowerSeries.mul_inv_cancel _ (H.constantCoeff_ZPolyP_ne_zero W), mul_one]

/-- **Independence of the order**: the stack product depends only on the set of entries. -/
theorem stackProd_indep (W : Finset V) {l l' : List V} (h : l.toFinset = l'.toFinset) :
    H.stackProd W l = H.stackProd W l' := by
  rw [stackProd_eq, stackProd_eq, h]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Splitting off the first factor of a product indexed by the positions of a list. -/
lemma prod_fin_length_cons {M : Type*} [CommMonoid M] (c : V) (cs : List V) (f : ℕ → V → M) :
    ∏ j : Fin (c :: cs).length, f j (c :: cs)[j] = f 0 c * ∏ j : Fin cs.length, f (j + 1) cs[j] :=
  Fin.prod_univ_succ (n := cs.length) (fun j => f j (c :: cs)[j])

/-- The closed form of the stack product:
`stackProd W l = ∏_{j < m} (1 + B_{W ∖ {c₁,…,c_j}}(c_{j+1}))⁻¹` (0-indexed `j`). -/
theorem stackProd_eq_prod (W : Finset V) (l : List V) :
    H.stackProd W l = ∏ j : Fin l.length, (1 + H.Bser (W \ (l.take j).toFinset) l[j])⁻¹ := by
  induction l generalizing W with
  | nil => simp
  | cons c cs ih =>
    rw [stackProd_cons, ih,
      prod_fin_length_cons c cs (fun j v => (1 + H.Bser (W \ ((c :: cs).take j).toFinset) v)⁻¹)]
    simp [List.take_succ_cons, sdiff_insert, erase_sdiff_comm]

/-! ### (b) The telescoped product and identity (1) -/

omit [Fintype V] in
lemma erase_sdiff_erase_of_mem {U S : Finset V} {x : V} (hx : x ∈ S) :
    U.erase x \ S.erase x = U \ S := by
  ext v
  simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨_, hvU⟩, h⟩
    by_cases hvx : v = x
    · exact absurd (hvx ▸ hvU) (by simp_all)
    · exact ⟨hvU, fun hvS => h ⟨hvx, hvS⟩⟩
  · rintro ⟨hvU, hvS⟩
    exact ⟨⟨fun h => hvS (h ▸ hx), hvU⟩, fun h => hvS h.2⟩

/-- **The product in (1) telescopes** (stack form): if `x ∈ V(C)` and the entries of `l` are
exactly `V(C) ∖ {x}`, then `Z_{U ∖ V(C)} / Z_{U − x} = stackProd (U − x) l`. -/
theorem ratio_eq_stackProd {x : V} {U : Finset V} {C : Finset E} (hx : x ∈ H.support C)
    {l : List V} (hl : l.toFinset = (H.support C).erase x) :
    (H.ZPolyP (U \ H.support C) : PowerSeries ℝ) * (H.ZPolyP (U.erase x) : PowerSeries ℝ)⁻¹ =
      H.stackProd (U.erase x) l := by
  rw [stackProd_eq, hl, erase_sdiff_erase_of_mem hx]

/-- **The product in (1) telescopes** (paper form): if `x ∈ V(C)` and `c₁, …, c_m` is any list
whose entries are exactly `V(C) ∖ {x}` (e.g. the vertex sequence after `x` of an orientation of
the cycle `C`), then with `U_j = (U − x) ∖ {c₁, …, c_{j−1}}`,
`Z_{U ∖ V(C)}(z) / Z_{U − x}(z) = ∏_j (1 + B_{U_j}(c_j))⁻¹` in `ℝ⟦z⟧`.  In particular the
product does not depend on the orientation (`stackProd_indep`). -/
theorem ratio_eq_prod {x : V} {U : Finset V} {C : Finset E} (hx : x ∈ H.support C)
    {l : List V} (hl : l.toFinset = (H.support C).erase x) :
    (H.ZPolyP (U \ H.support C) : PowerSeries ℝ) * (H.ZPolyP (U.erase x) : PowerSeries ℝ)⁻¹ =
      ∏ j : Fin l.length, (1 + H.Bser (U.erase x \ (l.take j).toFinset) l[j])⁻¹ := by
  rw [H.ratio_eq_stackProd hx hl, stackProd_eq_prod]

/-- Identity (1) before telescoping:
`B_U(x) = z ∑_{C ∋ x} w(C) Z_{U ∖ V(C)}(z) / Z_{U − x}(z)`. -/
theorem Bser_eq_sum_ratio (x : V) (U : Finset V) :
    H.Bser U x = PowerSeries.X * ∑ C ∈ H.polymersThrough x U, PowerSeries.C (∏ e ∈ C, H.t e) *
      ((H.ZPolyP (U \ H.support C) : PowerSeries ℝ) *
        (H.ZPolyP (U.erase x) : PowerSeries ℝ)⁻¹) := by
  rw [Bser, H.coe_ZPolyP_eq_add_sum x U, add_mul,
    PowerSeries.mul_inv_cancel _ (H.constantCoeff_ZPolyP_ne_zero _), add_sub_cancel_left,
    mul_assoc, sum_mul]
  simp only [mul_assoc]

/-- **Identity (1)**, stack form: for every choice of lists `ord C` whose entries are exactly
`V(C) ∖ {x}`, `B_U(x) = z ∑_{C ∋ x} w(C) · stackProd (U − x) (ord C)`. -/
theorem Bser_eq_sum_stackProd (x : V) (U : Finset V) (ord : Finset E → List V)
    (hord : ∀ C ∈ H.polymersThrough x U, (ord C).toFinset = (H.support C).erase x) :
    H.Bser U x = PowerSeries.X * ∑ C ∈ H.polymersThrough x U,
      PowerSeries.C (∏ e ∈ C, H.t e) * H.stackProd (U.erase x) (ord C) := by
  rw [Bser_eq_sum_ratio]
  congr 1
  refine sum_congr rfl fun C hC => ?_
  rw [H.ratio_eq_stackProd (mem_polymersThrough.1 hC).2.2.1 (hord C hC)]

/-- **Identity (1).** For every vertex `x`, residual `U` and every choice of lists `ord C`
(`C ∈ polymersThrough x U`) whose entries are exactly `V(C) ∖ {x}` — for instance the vertex
sequence after `x` of an orientation of the cycle `C` — writing `c_j` for the `j`-th entry and
`U_j = (U − x) ∖ {c₁, …, c_{j−1}}`:
`B_U(x) = z ∑_{C ∋ x} (∏_{e ∈ C} t_e) ∏_j (1 + B_{U_j}(c_j))⁻¹` in `ℝ⟦z⟧`. -/
theorem Bser_eq_sum_prod (x : V) (U : Finset V) (ord : Finset E → List V)
    (hord : ∀ C ∈ H.polymersThrough x U, (ord C).toFinset = (H.support C).erase x) :
    H.Bser U x = PowerSeries.X * ∑ C ∈ H.polymersThrough x U,
      PowerSeries.C (∏ e ∈ C, H.t e) *
        ∏ j : Fin (ord C).length,
          (1 + H.Bser (U.erase x \ ((ord C).take j).toFinset) (ord C)[j])⁻¹ := by
  rw [H.Bser_eq_sum_stackProd x U ord hord]
  simp only [stackProd_eq_prod]

/-! ### (c) The first coefficients -/

/-- `[z⁰] B_U(x) = 0`, read off from (1). -/
theorem coeff_zero_Bser_of_one (x : V) (U : Finset V) : PowerSeries.coeff 0 (H.Bser U x) = 0 := by
  rw [Bser_eq_sum_ratio, PowerSeries.coeff_zero_X_mul]

/-- **`[z¹] B_U(x) = ∑_{C ∋ x} w(C)`**: the first coefficient is the total weight of the polymers
(cycles, in the subcubic case) through `x`. -/
theorem coeff_one_Bser (x : V) (U : Finset V) :
    PowerSeries.coeff 1 (H.Bser U x) = ∑ C ∈ H.polymersThrough x U, ∏ e ∈ C, H.t e := by
  rw [Bser_eq_sum_ratio, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, map_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_inv, constantCoeff_ZPolyP, constantCoeff_ZPolyP]
  norm_num

/-- For nonnegative parameters, `[z¹] B_U(x) ≥ 0`. -/
theorem coeff_one_Bser_nonneg (ht : ∀ e, 0 ≤ H.t e) (x : V) (U : Finset V) :
    0 ≤ PowerSeries.coeff 1 (H.Bser U x) := by
  rw [coeff_one_Bser]
  exact sum_nonneg fun C _ => prod_nonneg fun e _ => ht e

end WeightedMultigraph

end CriticalCounting.Ising
