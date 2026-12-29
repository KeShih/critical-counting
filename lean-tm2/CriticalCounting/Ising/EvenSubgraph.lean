import CriticalCounting.Ising.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The even-subgraph (high-temperature) expansion

Section 1.2 ("The coefficient tail: a cycle stack suffices") of
*Critical Ising and Hard-Core Counting: compact self-contained proof* uses the high-temperature
expansion of the normalized partition function of Section 1.1:

> For residual `H` of the expanded graph, place a fugacity `z` on each nonempty connected even
> subgraph. These are simple cycles, since the residual is subcubic.

The expansion behind this sentence (standard, and only implicit in the paper) is
$$ Z_I(H) = \sum_{F \subseteq E,\ F \text{ even}} \prod_{e \in F} t_e , $$
where `F` is *even* if every vertex has even degree in the spanning subgraph `(V, F)`.

We formalize, for a weighted multigraph `H` (`WeightedMultigraph`):

* `degIn H F x`: the degree of `x` in the spanning subgraph with edge set `F` (a loop counts twice,
  so loops never affect parity);
* `IsEven H F`: every vertex has even degree in `F`;
* `Z_eq_sum_isEven`: the expansion `H.Z = ∑_{F even} ∏_{e ∈ F} t e`;
* `degIn_eq_zero_or_two`: if every vertex of `H` has degree at most `3`, every vertex has degree
  `0` or `2` in every even `F` (no looplessness is needed for this).

Deviation from the paper's wording: the paper's statement "these are simple cycles" is formalized
here only as the degree statement (every vertex of an even subgraph of a subcubic multigraph has
degree `0` or `2`); the connected even subgraphs are treated in `CriticalCounting.Ising.CycleRecursion`.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E) [DecidableEq V]

/-- The degree of `x` in the spanning subgraph with edge set `F` (a loop counts twice). -/
def degIn (F : Finset E) (x : V) : ℕ := #{e ∈ F | H.fst e = x} + #{e ∈ F | H.snd e = x}

/-- An edge set is even if every vertex has even degree in it. -/
def IsEven (F : Finset E) : Prop := ∀ x, Even (H.degIn F x)

instance [Fintype V] : DecidablePred H.IsEven := fun _ => Fintype.decidableForallFintype

lemma degIn_mono {F F' : Finset E} (h : F ⊆ F') (x : V) : H.degIn F x ≤ H.degIn F' x :=
  Nat.add_le_add (card_le_card (filter_subset_filter _ h)) (card_le_card (filter_subset_filter _ h))

lemma degIn_univ [Fintype E] (x : V) : H.degIn univ x = H.degree x := rfl

lemma degIn_le_degree [Fintype E] (F : Finset E) (x : V) : H.degIn F x ≤ H.degree x :=
  H.degIn_univ x ▸ H.degIn_mono (subset_univ F) x

lemma degIn_empty (x : V) : H.degIn ∅ x = 0 := by
  simp [degIn]

lemma isEven_empty : H.IsEven ∅ := fun x => by simp [degIn_empty]

/-- **Subcubic even subgraphs.** If all degrees are at most `3`, then in an even edge set every
vertex has degree `0` or `2`. -/
theorem degIn_eq_zero_or_two [Fintype E] (hdeg : ∀ x, H.degree x ≤ 3) {F : Finset E}
    (hF : H.IsEven F) (x : V) : H.degIn F x = 0 ∨ H.degIn F x = 2 := by
  have h1 := H.degIn_le_degree F x
  have h2 := hdeg x
  obtain ⟨k, hk⟩ := hF x
  omega

/-- The product of the edge spins over `F` is the product of vertex spins raised to the
`F`-degrees. -/
lemma prod_spin_eq [Fintype V] (σ : V → Bool) (F : Finset E) :
    ∏ e ∈ F, (spin (σ (H.fst e)) * spin (σ (H.snd e))) = ∏ x, spin (σ x) ^ H.degIn F x := by
  have hfib : ∀ g : E → V, ∏ e ∈ F, spin (σ (g e)) = ∏ x, spin (σ x) ^ #{e ∈ F | g e = x} := by
    intro g
    rw [← Finset.prod_fiberwise' F g (fun x => spin (σ x))]
    simp [prod_const]
  simp only [prod_mul_distrib, degIn, pow_add, hfib]

/-- Averaging a product of powers of independent fair spins: the result is `1` if all exponents
are even and `0` otherwise. -/
lemma sum_prod_spin_pow [Fintype V] (d : V → ℕ) :
    ∑ σ : V → Bool, ∏ x, spin (σ x) ^ d x
      = if ∀ x, Even (d x) then (2 : ℝ) ^ Fintype.card V else 0 := by
  rw [← Fintype.prod_sum (fun x b => spin b ^ d x)]
  have h1 : ∀ x, ∑ b : Bool, spin b ^ d x = if Even (d x) then 2 else 0 := by
    intro x
    rcases Nat.even_or_odd (d x) with h | h
    · simp [h, h.neg_one_pow, one_add_one_eq_two]
    · simp [Nat.not_even_iff_odd.mpr h, h.neg_one_pow]
  simp_rw [h1]
  rw [Fintype.prod_ite_zero, prod_const, card_univ]

/-- **High-temperature (even-subgraph) expansion.**
`Z_I(H) = ∑_{F ⊆ E even} ∏_{e ∈ F} t_e`. -/
theorem Z_eq_sum_isEven [Fintype V] [Fintype E] :
    H.Z = ∑ F ∈ (univ : Finset (Finset E)).filter H.IsEven, ∏ e ∈ F, H.t e := by
  have hexp : ∀ σ : V → Bool, ∏ e, H.edgeFactor σ e
      = ∑ F : Finset E, (∏ e ∈ F, H.t e) * ∏ x, spin (σ x) ^ H.degIn F x := by
    intro σ
    simp only [edgeFactor, mul_assoc]
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun F _ => ?_
    rw [prod_mul_distrib, prod_spin_eq]
  unfold Z
  simp_rw [hexp]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_prod_spin_pow]
  change _ = if (∀ x, Even (H.degIn F x)) then _ else _
  split_ifs
  · field_simp
  · simp

end WeightedMultigraph

end CriticalCounting.Ising
