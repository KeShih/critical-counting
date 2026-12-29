import CriticalCounting.Ising.Algorithm

/-!
# Bounds on the true ratios `Z_{H[U]} / Z_{H[U] − x}`

The end of Section 1.4 of *Critical Ising and Hard-Core Counting: compact self-contained proof*:

> Finally telescope physical vertex removal on `G̃`. The true ratio is at most 8, and is uniformly
> bounded below even though the gadget uses parameter 1. Contract each remaining equality piece to
> one fair spin; each has at most `Δ` external couplings of magnitude at most `1/d`. Any prescribed
> sign of one such spin, conditional on all other pieces, has probability bounded below by a
> constant depending only on `Δ`. In `H − x`, require the at most two pieces adjacent to `x` by
> equality edges to have positive spin, and then integrate the positive case for the new spin at
> `x`. All internal factors on this event are 2, and external factors are at least `1 − 1/d`.

This file proves both bounds, which removes the ratio hypothesis `RatioLB` of
`CriticalCounting.Ising.Algorithm` in the paper's instance.

## Main results

* `ZPoly_one_eq_avg`: `Z_{H[U]}(1) = 2^{-|V|} ∑_σ ∏_{e ∈ E(H[U])} (1 + t_e σ_{fst e} σ_{snd e})`,
  the spin sum over **all** vertices (vertices outside `U` are free).
* `ZPoly_one_le`: if `|t_e| ≤ 1` for all edges, `Z_{H[U]} ≤ 2^{deg x} Z_{H[U] − x}`; in the port
  expansion (`portExpansion_ratio_le`) the ratio is at most `8`.
* `ZPoly_one_ge_of_flips`: an abstract lower bound by spin flips of two vertex sets `S₁, S₂`.
* `portExpansion_ratio_ge`, `portExpansion_ratioLB`: in the port expansion of a graph with a port
  assignment into `Δ ≥ 3` ports and `|t_e| ≤ 1/d`, `d = Δ − 1`, every ratio is at least
  `ratioConst Δ = ((1 − 1/d)/(1 + 1/d))^{6Δ} (1 − 1/d)^3 > 0` (`ratioConst_pos`), for every
  residual `U` and every port `x`.
* `portExpansion_algorithm_eps_of_coeffTail`: the explicit-parameter correctness theorem of
  `CriticalCounting.Ising.Algorithm` for the paper's instance with `ρ = ratioConst Δ`; the only
  remaining hypotheses are the coefficient bound (2) (`CoeffTail`) and the oracle accuracy
  (`OracleAccurate`) at the queried pairs.

Deviation from the paper's argument: instead of contracting pieces and conditioning, we compare
configurations by flipping all spins of the ports of `v` on one side of `x = (v, i)` (the sets
`L = {(v, j) : j < i}` and `R = {(v, j) : j > i}`).  A flip changes only the external couplings
leaving the flipped set, each by a factor at least `β = (1 − 1/d)/(1 + 1/d)`; of the four flips
`∅, L, R, L ∪ R` the sum of the weights at `x` is at least `4(1 − 1/d)^3`.  The constant obtained,
`β^{6Δ}(1 − 1/d)^3`, depends only on `Δ`, as in the paper, but is not optimized.
-/

noncomputable section

open Finset

namespace CriticalCounting.Ising

namespace WeightedMultigraph

variable {V E : Type*} (H : WeightedMultigraph V E)

/-! ### Spin sums over all vertices -/

lemma abs_edgeFactor_sub_one (σ : V → Bool) (e : E) : |H.edgeFactor σ e - 1| = |H.t e| := by
  unfold edgeFactor
  cases σ (H.fst e) <;> cases σ (H.snd e) <;> simp [spin, abs_neg]

lemma edgeFactor_le_two {σ : V → Bool} {e : E} (h : |H.t e| ≤ 1) : H.edgeFactor σ e ≤ 2 := by
  have := (abs_le.1 ((H.abs_edgeFactor_sub_one σ e).le.trans h)).2
  linarith

variable [Fintype V] [DecidableEq V] [Fintype E]

omit [Fintype E] in
/-- The even-subgraph expansion for an arbitrary set `S` of edges, summed over all spins. -/
lemma sum_prod_edgeFactor (S : Finset E) :
    ∑ σ : V → Bool, ∏ e ∈ S, H.edgeFactor σ e =
      2 ^ Fintype.card V * ∑ F ∈ S.powerset.filter H.IsEven, ∏ e ∈ F, H.t e := by
  have hexp : ∀ σ : V → Bool, ∏ e ∈ S, H.edgeFactor σ e
      = ∑ F ∈ S.powerset, (∏ e ∈ F, H.t e) * ∏ x, spin (σ x) ^ H.degIn F x := by
    intro σ
    simp only [edgeFactor, mul_assoc]
    rw [prod_one_add]
    refine sum_congr rfl fun F _ => ?_
    rw [prod_mul_distrib, prod_spin_eq]
  simp_rw [hexp]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [← mul_sum, sum_prod_spin_pow]
  change _ = _ * if (∀ x, Even (H.degIn F x)) then _ else _
  split_ifs <;> ring

/-- `Z_{H[U]}(1)` as a normalized spin sum over all vertices. -/
theorem ZPoly_one_eq_avg (U : Finset V) :
    H.ZPoly 1 U = ((2 : ℝ) ^ Fintype.card V)⁻¹ *
      ∑ σ : V → Bool, ∏ e ∈ H.inside U, H.edgeFactor σ e := by
  rw [sum_prod_edgeFactor, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ZPoly_one,
    ZEven]

/-- The edges of `H[U]` at `x` (incident to `x`). -/
def atVertex (U : Finset V) (x : V) : Finset E :=
  (H.inside U).filter fun e => H.fst e = x ∨ H.snd e = x

omit [Fintype V] in
lemma inside_erase_eq_filter (U : Finset V) (x : V) :
    H.inside (U.erase x) = (H.inside U).filter fun e => ¬ (H.fst e = x ∨ H.snd e = x) := by
  ext e
  simp only [mem_inside, mem_erase, mem_filter]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h2, h4⟩, fun h => h.elim (fun h' => h1 h') fun h' => h3 h'⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨fun h => h3 (Or.inl h), h1⟩, fun h => h3 (Or.inr h), h2⟩

omit [Fintype V] in
/-- The weight of `H[U]` splits as the weight at `x` times the weight of `H[U] − x`. -/
lemma prod_inside_eq (σ : V → Bool) (U : Finset V) (x : V) :
    ∏ e ∈ H.inside U, H.edgeFactor σ e =
      (∏ e ∈ H.atVertex U x, H.edgeFactor σ e) * ∏ e ∈ H.inside (U.erase x), H.edgeFactor σ e := by
  rw [inside_erase_eq_filter, atVertex, prod_filter_mul_prod_filter_not]

omit [Fintype V] in
lemma card_atVertex_le (U : Finset V) (x : V) : #(H.atVertex U x) ≤ H.degree x := by
  classical
  calc #(H.atVertex U x)
      ≤ #((univ.filter fun e => H.fst e = x) ∪ univ.filter fun e => H.snd e = x) :=
        card_le_card fun e he => by
          simp only [atVertex, mem_filter] at he
          simp only [mem_union, mem_filter, mem_univ, true_and]
          exact he.2
    _ ≤ _ := card_union_le _ _

/-! ### Upper bound -/

/-- **Upper bound on the ratio.** If `|t_e| ≤ 1` for all edges then
`Z_{H[U]}(1) ≤ 2^{deg x} Z_{H[U] − x}(1)`. -/
theorem ZPoly_one_le (h1 : ∀ e, |H.t e| ≤ 1) (U : Finset V) (x : V) :
    H.ZPoly 1 U ≤ 2 ^ H.degree x * H.ZPoly 1 (U.erase x) := by
  rw [ZPoly_one_eq_avg, ZPoly_one_eq_avg, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [prod_inside_eq H σ U x]
  refine mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun e _ => H.edgeFactor_nonneg (h1 e))
  calc ∏ e ∈ H.atVertex U x, H.edgeFactor σ e ≤ ∏ _e ∈ H.atVertex U x, (2 : ℝ) :=
        prod_le_prod₀ (fun e _ => H.edgeFactor_nonneg (h1 e)) fun e _ => H.edgeFactor_le_two (h1 e)
    _ = 2 ^ #(H.atVertex U x) := prod_const _
    _ ≤ 2 ^ H.degree x := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (H.card_atVertex_le U x)

/-! ### Spin flips -/

/-- Flip the spins on `S`. -/
def flipOn (S : Finset V) (σ : V → Bool) : V → Bool := fun y => if y ∈ S then !σ y else σ y

omit [Fintype V] [Fintype E] in
lemma flipOn_involutive (S : Finset V) : Function.Involutive (flipOn S) := by
  intro σ
  funext y
  by_cases h : y ∈ S <;> simp [flipOn, h]

omit [Fintype V] [Fintype E] in
lemma flipOn_empty (σ : V → Bool) : flipOn ∅ σ = σ := by
  funext y
  simp [flipOn]

/-- The edge `e` crosses `S`: exactly one endpoint lies in `S`. -/
def Crosses (S : Finset V) (e : E) : Prop := ¬ (H.fst e ∈ S ↔ H.snd e ∈ S)

instance (S : Finset V) : DecidablePred (H.Crosses S) := fun _ => instDecidableNot

lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

omit [Fintype V] [Fintype E] in
/-- Flipping `S` changes the factor `1 + u` of a crossing edge into `1 − u = 2 − (1 + u)`, and
leaves the other factors unchanged. -/
lemma edgeFactor_flipOn (S : Finset V) (σ : V → Bool) (e : E) :
    H.edgeFactor (flipOn S σ) e =
      if H.Crosses S e then 2 - H.edgeFactor σ e else H.edgeFactor σ e := by
  unfold edgeFactor Crosses flipOn
  by_cases h1 : H.fst e ∈ S <;> by_cases h2 : H.snd e ∈ S <;> simp [h1, h2, spin_not] <;> ring

omit [Fintype V] [Fintype E] in
lemma crosses_union {A B : Finset V} {e : E} (h : H.Crosses (A ∪ B) e) :
    H.Crosses A e ∨ H.Crosses B e := by
  unfold Crosses at *
  simp only [mem_union] at h
  tauto

omit [Fintype V] [Fintype E] in
/-- **One flip.** If every edge of `T` crossing `S` has `|t_e| ≤ τ < 1`, at most `m` edges of `T`
cross `S`, and `|t_e| ≤ 1` on `T`, then flipping `S` multiplies the weight of `T` by at least
`((1 − τ)/(1 + τ))^m`. -/
lemma prod_flipOn_ge {S : Finset V} {T : Finset E} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (h1 : ∀ e ∈ T, |H.t e| ≤ 1) (hc : ∀ e ∈ T, H.Crosses S e → |H.t e| ≤ τ) {m : ℕ}
    (hm : #(T.filter (H.Crosses S)) ≤ m) (σ : V → Bool) :
    ((1 - τ) / (1 + τ)) ^ m * ∏ e ∈ T, H.edgeFactor σ e ≤
      ∏ e ∈ T, H.edgeFactor (flipOn S σ) e := by
  set β := (1 - τ) / (1 + τ)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hβ1 : β ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  rw [← prod_filter_mul_prod_filter_not T (H.Crosses S),
    ← prod_filter_mul_prod_filter_not T (H.Crosses S) (f := fun e => H.edgeFactor (flipOn S σ) e)]
  have hn : ∏ e ∈ T.filter (fun e => ¬ H.Crosses S e), H.edgeFactor (flipOn S σ) e =
      ∏ e ∈ T.filter (fun e => ¬ H.Crosses S e), H.edgeFactor σ e :=
    prod_congr rfl fun e he => by rw [edgeFactor_flipOn, if_neg (mem_filter.1 he).2]
  have hc' : β ^ #(T.filter (H.Crosses S)) * ∏ e ∈ T.filter (H.Crosses S), H.edgeFactor σ e ≤
      ∏ e ∈ T.filter (H.Crosses S), H.edgeFactor (flipOn S σ) e := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun e he => mul_nonneg hβ0
      (H.edgeFactor_nonneg (h1 e (mem_filter.1 he).1))) fun e he => ?_
    rw [edgeFactor_flipOn, if_pos (mem_filter.1 he).2]
    have hu := abs_le.1 ((H.abs_edgeFactor_sub_one σ e).le.trans
      (hc e (mem_filter.1 he).1 (mem_filter.1 he).2))
    simp only [β]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hpos : 0 ≤ ∏ e ∈ T.filter (fun e => ¬ H.Crosses S e), H.edgeFactor σ e :=
    prod_nonneg fun e he => H.edgeFactor_nonneg (h1 e (mem_filter.1 he).1)
  have hposc : 0 ≤ ∏ e ∈ T.filter (H.Crosses S), H.edgeFactor σ e :=
    prod_nonneg fun e he => H.edgeFactor_nonneg (h1 e (mem_filter.1 he).1)
  rw [hn, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hpos
  calc β ^ m * ∏ e ∈ T.filter (H.Crosses S), H.edgeFactor σ e
      ≤ β ^ #(T.filter (H.Crosses S)) * ∏ e ∈ T.filter (H.Crosses S), H.edgeFactor σ e :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ0 hβ1 hm) hposc
    _ ≤ _ := hc'

omit [Fintype V] in
/-- The number of edges crossing `S` is at most the total degree of `S`. -/
lemma card_filter_crosses_le (T : Finset E) (S : Finset V) :
    #(T.filter (H.Crosses S)) ≤ ∑ y ∈ S, H.degree y := by
  classical
  calc #(T.filter (H.Crosses S))
      ≤ #(S.biUnion fun y => (univ.filter fun e => H.fst e = y) ∪
          univ.filter fun e => H.snd e = y) := by
        refine card_le_card fun e he => ?_
        have hc := (mem_filter.1 he).2
        simp only [mem_biUnion, mem_union, mem_filter, mem_univ, true_and]
        unfold Crosses at hc
        by_cases h1 : H.fst e ∈ S
        · exact ⟨_, h1, Or.inl rfl⟩
        · have h2 : H.snd e ∈ S := by tauto
          exact ⟨_, h2, Or.inr rfl⟩
    _ ≤ ∑ y ∈ S, #((univ.filter fun e => H.fst e = y) ∪ univ.filter fun e => H.snd e = y) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ S, H.degree y := sum_le_sum fun y _ => card_union_le _ _

/-- Two-valued sums: if `s` has at most one element,
`∑_{a} ∏_{e ∈ s} (a ? 2 − f e : f e) = 2`. -/
lemma sum_bool_prod_flip {ι : Type*} {s : Finset ι} (hs : #s ≤ 1) (f : ι → ℝ) :
    ∑ a : Bool, ∏ e ∈ s, (if a then 2 - f e else f e) = 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp [one_add_one_eq_two]
  · have : s = {e} := eq_singleton_iff_unique_mem.2 ⟨he, fun b hb => card_le_one.1 hs b hb e he⟩
    subst this
    simp

/-! ### The four flips `∅, S₁, S₂, S₁ ∪ S₂` -/

/-- The flipped set for the choice `(a, b)`: `S₁` if `a`, together with `S₂` if `b`. -/
def flipSet (S₁ S₂ : Finset V) (a b : Bool) : Finset V :=
  (if a then S₁ else ∅) ∪ (if b then S₂ else ∅)

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma crosses_ite {S : Finset V} {a : Bool} {e : E} (h : H.Crosses (if a then S else ∅) e) :
    H.Crosses S e := by
  cases a
  · simp [Crosses] at h
  · simpa using h

omit [Fintype V] [Fintype E] in
lemma crosses_flipSet_imp {S₁ S₂ : Finset V} {a b : Bool} {e : E}
    (h : H.Crosses (flipSet S₁ S₂ a b) e) : H.Crosses S₁ e ∨ H.Crosses S₂ e := by
  rcases H.crosses_union h with h | h
  · exact Or.inl (H.crosses_ite h)
  · exact Or.inr (H.crosses_ite h)

omit [Fintype V] [Fintype E] in
/-- For an edge at `x ∉ S₁ ∪ S₂`, crossing the flipped set means crossing a flipped `S_j`. -/
lemma crosses_flipSet {S₁ S₂ : Finset V} {x : V} (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) {e : E}
    (he : H.fst e = x ∨ H.snd e = x) (a b : Bool) :
    H.Crosses (flipSet S₁ S₂ a b) e ↔ (a ∧ H.Crosses S₁ e) ∨ (b ∧ H.Crosses S₂ e) := by
  unfold Crosses flipSet
  rcases he with h | h <;> rw [h] <;> cases a <;> cases b <;> simp [hx1, hx2] <;> tauto

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- An edge at `x ∉ S₁ ∪ S₂` cannot cross both of two disjoint sets. -/
lemma not_crosses_both {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂) {x : V} (hx1 : x ∉ S₁)
    (hx2 : x ∉ S₂) {e : E} (he : H.fst e = x ∨ H.snd e = x) (h1 : H.Crosses S₁ e)
    (h2 : H.Crosses S₂ e) : False := by
  unfold Crosses at h1 h2
  rcases he with h | h <;> rw [h] at h1 h2 <;> simp only [hx1, hx2, false_iff, not_not,
    iff_false] at h1 h2
  · exact disjoint_left.1 hdisj h1 h2
  · exact disjoint_left.1 hdisj h1 h2

omit [Fintype V] [Fintype E] in
/-- The weight at `x`, summed over the four flips, is at least `4(1 − τ)^3`. -/
lemma sum_flips_atVertex_ge {U : Finset V} {x : V} {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) [Fintype E]
    (hD₁ : #((H.atVertex U x).filter (H.Crosses S₁)) ≤ 1)
    (hD₂ : #((H.atVertex U x).filter (H.Crosses S₂)) ≤ 1)
    (hD₀ : ∀ e ∈ H.atVertex U x, ¬ H.Crosses S₁ e → ¬ H.Crosses S₂ e → |H.t e| ≤ τ)
    (hdeg : H.degree x ≤ 3) (σ : V → Bool) :
    4 * (1 - τ) ^ 3 ≤ ∑ a : Bool, ∑ b : Bool,
      ∏ e ∈ H.atVertex U x, H.edgeFactor (flipOn (flipSet S₁ S₂ a b) σ) e := by
  set D := H.atVertex U x
  have hinc : ∀ e ∈ D, H.fst e = x ∨ H.snd e = x := fun e he => (mem_filter.1 he).2
  set D₁ := D.filter (H.Crosses S₁)
  set D₂ := (D.filter fun e => ¬ H.Crosses S₁ e).filter (H.Crosses S₂)
  set D₀ := (D.filter fun e => ¬ H.Crosses S₁ e).filter fun e => ¬ H.Crosses S₂ e
  have hsplit : ∀ a b : Bool,
      ∏ e ∈ D, H.edgeFactor (flipOn (flipSet S₁ S₂ a b) σ) e =
        (∏ e ∈ D₁, (if a then 2 - H.edgeFactor σ e else H.edgeFactor σ e)) *
          ((∏ e ∈ D₂, (if b then 2 - H.edgeFactor σ e else H.edgeFactor σ e)) *
            ∏ e ∈ D₀, H.edgeFactor σ e) := by
    intro a b
    rw [← prod_filter_mul_prod_filter_not D (H.Crosses S₁),
      ← prod_filter_mul_prod_filter_not (D.filter fun e => ¬ H.Crosses S₁ e) (H.Crosses S₂)]
    congr 1
    · refine prod_congr rfl fun e he => ?_
      obtain ⟨heD, hc1⟩ := mem_filter.1 he
      have hc2 : ¬ H.Crosses S₂ e := fun hc2 =>
        H.not_crosses_both hdisj hx1 hx2 (hinc e heD) hc1 hc2
      rw [edgeFactor_flipOn]
      simp [H.crosses_flipSet hx1 hx2 (hinc e heD), hc1, hc2]
    · congr 1
      · refine prod_congr rfl fun e he => ?_
        obtain ⟨he', hc2⟩ := mem_filter.1 he
        obtain ⟨heD, hc1⟩ := mem_filter.1 he'
        rw [edgeFactor_flipOn]
        simp [H.crosses_flipSet hx1 hx2 (hinc e heD), hc1, hc2]
      · refine prod_congr rfl fun e he => ?_
        obtain ⟨he', hc2⟩ := mem_filter.1 he
        obtain ⟨heD, hc1⟩ := mem_filter.1 he'
        rw [edgeFactor_flipOn]
        simp [H.crosses_flipSet hx1 hx2 (hinc e heD), hc1, hc2]
  simp_rw [hsplit, ← mul_sum, ← sum_mul]
  have hD₂' : #D₂ ≤ 1 := (card_le_card fun e he => by
    simp only [D₂, mem_filter] at he
    exact mem_filter.2 ⟨he.1.1, he.2⟩).trans hD₂
  rw [sum_bool_prod_flip hD₁, sum_bool_prod_flip hD₂']
  have hD₀card : #D₀ ≤ 3 :=
    ((card_le_card fun e he => (mem_filter.1 (mem_filter.1 he).1).1).trans
      (H.card_atVertex_le U x)).trans hdeg
  have hC : (1 - τ) ^ 3 ≤ ∏ e ∈ D₀, H.edgeFactor σ e := by
    calc (1 - τ) ^ 3 ≤ (1 - τ) ^ #D₀ := pow_le_pow_of_le_one (by linarith) (by linarith) hD₀card
      _ = ∏ _e ∈ D₀, (1 - τ) := (prod_const _).symm
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by linarith) fun e he => by
          obtain ⟨he', hc2⟩ := mem_filter.1 he
          obtain ⟨heD, hc1⟩ := mem_filter.1 he'
          have := abs_le.1 ((H.abs_edgeFactor_sub_one σ e).le.trans (hD₀ e heD hc1 hc2))
          linarith
  linarith

/-- **Abstract lower bound by flips.** Let `x ∉ S₁ ∪ S₂` with `S₁, S₂` disjoint, `|t_e| ≤ 1`
everywhere, `0 ≤ τ < 1`.  Assume that in `H[U] − x` every edge crossing `S_j` has `|t_e| ≤ τ`
and at most `m_j` edges cross `S_j`; that at most one edge of `H[U]` at `x` crosses each `S_j`
and every other edge at `x` has `|t_e| ≤ τ`; and that `deg x ≤ 3`.  Then
`β^{m₁+m₂} (1 − τ)^3 Z_{H[U] − x} ≤ Z_{H[U]}` with `β = (1 − τ)/(1 + τ)`. -/
theorem ZPoly_one_ge_of_flips {U : Finset V} {x : V} {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (h1 : ∀ e, |H.t e| ≤ 1)
    {m₁ m₂ : ℕ}
    (hc₁ : ∀ e ∈ H.inside (U.erase x), H.Crosses S₁ e → |H.t e| ≤ τ)
    (hc₂ : ∀ e ∈ H.inside (U.erase x), H.Crosses S₂ e → |H.t e| ≤ τ)
    (hm₁ : #((H.inside (U.erase x)).filter (H.Crosses S₁)) ≤ m₁)
    (hm₂ : #((H.inside (U.erase x)).filter (H.Crosses S₂)) ≤ m₂)
    (hD₁ : #((H.atVertex U x).filter (H.Crosses S₁)) ≤ 1)
    (hD₂ : #((H.atVertex U x).filter (H.Crosses S₂)) ≤ 1)
    (hD₀ : ∀ e ∈ H.atVertex U x, ¬ H.Crosses S₁ e → ¬ H.Crosses S₂ e → |H.t e| ≤ τ)
    (hdeg : H.degree x ≤ 3) :
    ((1 - τ) / (1 + τ)) ^ (m₁ + m₂) * (1 - τ) ^ 3 * H.ZPoly 1 (U.erase x) ≤ H.ZPoly 1 U := by
  classical
  set β := (1 - τ) / (1 + τ)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  set T := H.inside (U.erase x)
  set D := H.atVertex U x
  have hW : ∀ (a b : Bool) (σ : V → Bool), β ^ (m₁ + m₂) * ∏ e ∈ T, H.edgeFactor σ e ≤
      ∏ e ∈ T, H.edgeFactor (flipOn (flipSet S₁ S₂ a b) σ) e := by
    intro a b σ
    refine H.prod_flipOn_ge hτ0 hτ1 (fun e _ => h1 e) (fun e he hc => ?_) ?_ σ
    · rcases H.crosses_flipSet_imp hc with hc | hc
      exacts [hc₁ e he hc, hc₂ e he hc]
    · calc #(T.filter (H.Crosses (flipSet S₁ S₂ a b)))
          ≤ #(T.filter (H.Crosses S₁) ∪ T.filter (H.Crosses S₂)) := card_le_card fun e he => by
            obtain ⟨heT, hc⟩ := mem_filter.1 he
            rcases H.crosses_flipSet_imp hc with hc | hc
            · exact mem_union_left _ (mem_filter.2 ⟨heT, hc⟩)
            · exact mem_union_right _ (mem_filter.2 ⟨heT, hc⟩)
        _ ≤ #(T.filter (H.Crosses S₁)) + #(T.filter (H.Crosses S₂)) := card_union_le _ _
        _ ≤ m₁ + m₂ := Nat.add_le_add hm₁ hm₂
  set Ψ : (V → Bool) → ℝ := fun σ => (∏ e ∈ D, H.edgeFactor σ e) * ∏ e ∈ T, H.edgeFactor σ e
  have hpt : ∀ σ : V → Bool, β ^ (m₁ + m₂) * (1 - τ) ^ 3 * (4 * ∏ e ∈ T, H.edgeFactor σ e) ≤
      ∑ a : Bool, ∑ b : Bool, Ψ (flipOn (flipSet S₁ S₂ a b) σ) := by
    intro σ
    have hWσ : 0 ≤ ∏ e ∈ T, H.edgeFactor σ e := prod_nonneg fun e _ => H.edgeFactor_nonneg (h1 e)
    have hg := H.sum_flips_atVertex_ge hdisj hx1 hx2 hτ0 hτ1 hD₁ hD₂ hD₀ hdeg σ
    calc β ^ (m₁ + m₂) * (1 - τ) ^ 3 * (4 * ∏ e ∈ T, H.edgeFactor σ e)
        = (4 * (1 - τ) ^ 3) * (β ^ (m₁ + m₂) * ∏ e ∈ T, H.edgeFactor σ e) := by ring
      _ ≤ (∑ a : Bool, ∑ b : Bool, ∏ e ∈ D, H.edgeFactor (flipOn (flipSet S₁ S₂ a b) σ) e) *
          (β ^ (m₁ + m₂) * ∏ e ∈ T, H.edgeFactor σ e) :=
        mul_le_mul_of_nonneg_right hg (mul_nonneg (pow_nonneg hβ0 _) hWσ)
      _ = ∑ a : Bool, ∑ b : Bool, (∏ e ∈ D, H.edgeFactor (flipOn (flipSet S₁ S₂ a b) σ) e) *
          (β ^ (m₁ + m₂) * ∏ e ∈ T, H.edgeFactor σ e) := by
        rw [sum_mul]
        simp_rw [sum_mul]
      _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hW a b σ) (prod_nonneg fun e _ => H.edgeFactor_nonneg (h1 e))
  have hsum : ∑ σ : V → Bool, ∑ a : Bool, ∑ b : Bool, Ψ (flipOn (flipSet S₁ S₂ a b) σ) =
      4 * ∑ σ : V → Bool, Ψ σ := by
    have hinv : ∀ a b : Bool, ∑ σ : V → Bool, Ψ (flipOn (flipSet S₁ S₂ a b) σ) = ∑ σ, Ψ σ :=
      fun a b => (flipOn_involutive _).bijective.sum_comp Ψ
    calc ∑ σ : V → Bool, ∑ a : Bool, ∑ b : Bool, Ψ (flipOn (flipSet S₁ S₂ a b) σ)
        = ∑ a : Bool, ∑ b : Bool, ∑ σ : V → Bool, Ψ (flipOn (flipSet S₁ S₂ a b) σ) := by
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_comm
      _ = ∑ _a : Bool, ∑ _b : Bool, ∑ σ : V → Bool, Ψ σ := by simp_rw [hinv]
      _ = 4 * ∑ σ, Ψ σ := by
          simp only [Fintype.sum_bool]
          ring
  have hΨ : ∑ σ : V → Bool, Ψ σ = ∑ σ : V → Bool, ∏ e ∈ H.inside U, H.edgeFactor σ e :=
    sum_congr rfl fun σ _ => (H.prod_inside_eq σ U x).symm
  have key : β ^ (m₁ + m₂) * (1 - τ) ^ 3 * (4 * ∑ σ : V → Bool, ∏ e ∈ T, H.edgeFactor σ e) ≤
      4 * ∑ σ : V → Bool, ∏ e ∈ H.inside U, H.edgeFactor σ e := by
    rw [← hΨ, ← hsum, mul_sum, mul_sum]
    exact sum_le_sum fun σ _ => hpt σ
  rw [ZPoly_one_eq_avg, ZPoly_one_eq_avg]
  have hc : (0 : ℝ) < ((2 : ℝ) ^ Fintype.card V)⁻¹ := by positivity
  nlinarith

lemma ZPoly_one_nonneg (h1 : ∀ e, |H.t e| ≤ 1) (U : Finset V) : 0 ≤ H.ZPoly 1 U := by
  rw [ZPoly_one_eq_avg]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun σ _ => prod_nonneg fun e _ => H.edgeFactor_nonneg (h1 e))

end WeightedMultigraph

/-! ### The port expansion -/

section PortExpansion

open WeightedMultigraph

variable {V : Type*} {G : SimpleGraph V}

section Endpoints

variable (t : Sym2 V → ℝ) {Δ : ℕ} (P : PortAssignment G Δ)

@[simp] lemma portExpansion_fst_inl (p : V × Fin (Δ - 1)) :
    (portExpansion t P).fst (Sum.inl p) = portLo p := rfl

@[simp] lemma portExpansion_snd_inl (p : V × Fin (Δ - 1)) :
    (portExpansion t P).snd (Sum.inl p) = portHi p := rfl

@[simp] lemma portExpansion_fst_inr (e : G.edgeSet) :
    (portExpansion t P).fst (Sum.inr e) = (e.1.out.1, portFst P e) := rfl

@[simp] lemma portExpansion_snd_inr (e : G.edgeSet) :
    (portExpansion t P).snd (Sum.inr e) = (e.1.out.2, portSnd P e) := rfl

@[simp] lemma portExpansion_t_inl (p : V × Fin (Δ - 1)) : (portExpansion t P).t (Sum.inl p) = 1 :=
  rfl

@[simp] lemma portExpansion_t_inr (e : G.edgeSet) : (portExpansion t P).t (Sum.inr e) = t e.1 :=
  rfl

end Endpoints

variable [Fintype V] [DecidableEq V]

/-- The ports of `v` strictly before `i`. -/
def leftPorts {Δ : ℕ} (v : V) (i : Fin Δ) : Finset (V × Fin Δ) :=
  univ.filter fun y => y.1 = v ∧ y.2 < i

/-- The ports of `v` strictly after `i`. -/
def rightPorts {Δ : ℕ} (v : V) (i : Fin Δ) : Finset (V × Fin Δ) :=
  univ.filter fun y => y.1 = v ∧ i < y.2

variable {t : Sym2 V → ℝ} {Δ : ℕ} {P : PortAssignment G Δ} {v : V} {i : Fin Δ}

lemma mem_leftPorts {y : V × Fin Δ} : y ∈ leftPorts v i ↔ y.1 = v ∧ y.2 < i := by
  simp [leftPorts]

lemma mem_rightPorts {y : V × Fin Δ} : y ∈ rightPorts v i ↔ y.1 = v ∧ i < y.2 := by
  simp [rightPorts]

omit [Fintype V] in
lemma card_le_of_fst_eq {S : Finset (V × Fin Δ)} (hS : ∀ y ∈ S, y.1 = v) : #S ≤ Δ := by
  calc #S ≤ #((univ : Finset (Fin Δ)).image fun j => (v, j)) :=
        card_le_card fun y hy => mem_image.2 ⟨y.2, mem_univ _, Prod.ext (hS y hy).symm rfl⟩
    _ ≤ #(univ : Finset (Fin Δ)) := card_image_le
    _ = Δ := by simp

/-- An internal edge crossing the left ports of `x = (v, i)` ends at `x`. -/
lemma crosses_left_inl {p : V × Fin (Δ - 1)}
    (h : (portExpansion t P).Crosses (leftPorts v i) (Sum.inl p)) : portHi p = (v, i) := by
  obtain ⟨w, j⟩ := p
  simp only [Crosses, portExpansion_fst_inl, portExpansion_snd_inl, mem_leftPorts, portLo, portHi,
    Fin.lt_def] at h
  by_cases hw : w = v
  · subst hw
    simp only [true_and] at h
    simp only [portHi, Prod.mk.injEq, true_and]
    ext
    simp only
    omega
  · simp [hw] at h

/-- An internal edge crossing the right ports of `x = (v, i)` starts at `x`. -/
lemma crosses_right_inl {p : V × Fin (Δ - 1)}
    (h : (portExpansion t P).Crosses (rightPorts v i) (Sum.inl p)) : portLo p = (v, i) := by
  obtain ⟨w, j⟩ := p
  simp only [Crosses, portExpansion_fst_inl, portExpansion_snd_inl, mem_rightPorts, portLo,
    portHi, Fin.lt_def] at h
  by_cases hw : w = v
  · subst hw
    simp only [true_and] at h
    simp only [portLo, Prod.mk.injEq, true_and]
    ext
    simp only
    omega
  · simp [hw] at h

/-- The internal edge starting at `x = (v, i)` crosses the right ports. -/
lemma crosses_right_of_portLo {p : V × Fin (Δ - 1)} (h : portLo p = (v, i)) :
    (portExpansion t P).Crosses (rightPorts v i) (Sum.inl p) := by
  obtain ⟨w, j⟩ := p
  simp only [portLo, Prod.mk.injEq, Fin.ext_iff] at h
  obtain ⟨rfl, hj⟩ := h
  simp only [Crosses, portExpansion_fst_inl, portExpansion_snd_inl, mem_rightPorts, portLo,
    portHi, Fin.lt_def, true_and]
  omega

/-- The internal edge ending at `x = (v, i)` crosses the left ports. -/
lemma crosses_left_of_portHi {p : V × Fin (Δ - 1)} (h : portHi p = (v, i)) :
    (portExpansion t P).Crosses (leftPorts v i) (Sum.inl p) := by
  obtain ⟨w, j⟩ := p
  simp only [portHi, Prod.mk.injEq, Fin.ext_iff] at h
  obtain ⟨rfl, hj⟩ := h
  simp only [Crosses, portExpansion_fst_inl, portExpansion_snd_inl, mem_leftPorts, portLo,
    portHi, Fin.lt_def, true_and]
  omega

omit [Fintype V] [DecidableEq V] in
/-- An external edge at a port `x` of `v` does not cross a set of ports of `v` avoiding `x`
(its other end is a port of a different vertex). -/
lemma inr_not_crosses_of_incident {e : G.edgeSet} {S : Finset (V × Fin Δ)}
    (hS : ∀ y ∈ S, y.1 = v) {x : V × Fin Δ} (hx : x.1 = v) (hxS : x ∉ S)
    (he : (portExpansion t P).fst (Sum.inr e) = x ∨ (portExpansion t P).snd (Sum.inr e) = x) :
    ¬ (portExpansion t P).Crosses S (Sum.inr e) := by
  have hne := edge_out_fst_ne_out_snd G e
  simp only [Crosses, portExpansion_fst_inr, portExpansion_snd_inr] at he ⊢
  rcases he with h | h
  · rw [h]
    have : (e.1.out.2, portSnd P e) ∉ S := fun hm =>
      hne (((congrArg Prod.fst h).trans hx).trans (hS _ hm).symm)
    simp [hxS, this]
  · rw [h]
    have : (e.1.out.1, portFst P e) ∉ S := fun hm =>
      hne ((hS _ hm).trans ((congrArg Prod.fst h).trans hx).symm)
    simp [hxS, this]

/-- The lower bound on the ratios in the port expansion:
`((1 − 1/d)/(1 + 1/d))^{6Δ} (1 − 1/d)^3` with `d = Δ − 1`. -/
def ratioConst (Δ : ℕ) : ℝ :=
  ((1 - 1 / ((Δ : ℝ) - 1)) / (1 + 1 / ((Δ : ℝ) - 1))) ^ (6 * Δ) * (1 - 1 / ((Δ : ℝ) - 1)) ^ 3

omit [Fintype V] [DecidableEq V] in
lemma ratioConst_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) : 0 < ratioConst Δ := by
  have hd : (2 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have h1 : 1 / ((Δ : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
  have h0 : 0 < 1 / ((Δ : ℝ) - 1) := by positivity
  unfold ratioConst
  have : 0 < 1 - 1 / ((Δ : ℝ) - 1) := by linarith
  positivity

variable [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- With `|t_e| ≤ 1/d`, `d = Δ − 1 ≥ 2`, all parameters of the port expansion satisfy
`−1 < t ≤ 1`, and `|t| ≤ 1`. -/
lemma portExpansion_t_bounds (hΔ : 3 ≤ Δ) (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (e : (V × Fin (Δ - 1)) ⊕ G.edgeSet) :
    -1 < (portExpansion t P).t e ∧ (portExpansion t P).t e ≤ 1 ∧ |(portExpansion t P).t e| ≤ 1 := by
  have hd : (2 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have h1 : 1 / ((Δ : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
  rcases e with p | e
  · simp
  · have := abs_le.1 ((ht e.1 e.2).trans h1)
    simp only [portExpansion_t_inr]
    refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **Upper bound on the ratio (Section 1.4).** In the port expansion with `|t_e| ≤ 1`, the true
ratio is at most `8`: `Z_{G̃[U]} ≤ 8 Z_{G̃[U] − x}`. -/
theorem portExpansion_ratio_le (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1) (U : Finset (V × Fin Δ))
    (x : V × Fin Δ) :
    (portExpansion t P).ZPoly 1 U ≤ 8 * (portExpansion t P).ZPoly 1 (U.erase x) := by
  have h1 : ∀ e, |(portExpansion t P).t e| ≤ 1 := by
    rintro (p | e)
    · simp
    · exact ht e.1 e.2
  refine ((portExpansion t P).ZPoly_one_le h1 U x).trans
    (mul_le_mul_of_nonneg_right ?_ ((portExpansion t P).ZPoly_one_nonneg h1 _))
  calc (2 : ℝ) ^ (portExpansion t P).degree x ≤ 2 ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (degree_portExpansion_le t P x)
    _ = 8 := by norm_num

/-- **Lower bound on the ratio (Section 1.4).** In the port expansion of a graph with parameters
`|t_e| ≤ 1/d`, `d = Δ − 1 ≥ 2`, for every residual `U` and port `x = (v, i)`,
`ratioConst Δ · Z_{G̃[U] − x} ≤ Z_{G̃[U]}`. -/
theorem portExpansion_ratio_ge (hΔ : 3 ≤ Δ) (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (U : Finset (V × Fin Δ)) (v : V) (i : Fin Δ) :
    ratioConst Δ * (portExpansion t P).ZPoly 1 (U.erase (v, i)) ≤
      (portExpansion t P).ZPoly 1 U := by
  set H := portExpansion t P
  set τ : ℝ := 1 / ((Δ : ℝ) - 1)
  have hd : (2 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ < 1 := by
    have : τ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hL : ∀ y ∈ leftPorts v i, y.1 = v := fun y hy => (mem_leftPorts.1 hy).1
  have hR : ∀ y ∈ rightPorts v i, y.1 = v := fun y hy => (mem_rightPorts.1 hy).1
  have hxL : (v, i) ∉ leftPorts v i := by simp [mem_leftPorts]
  have hxR : (v, i) ∉ rightPorts v i := by simp [mem_rightPorts]
  have hdisj : Disjoint (leftPorts v i) (rightPorts v i) :=
    disjoint_left.2 fun y h1 h2 => lt_asymm (mem_leftPorts.1 h1).2 (mem_rightPorts.1 h2).2
  have h1 : ∀ e, |H.t e| ≤ 1 := fun e => (portExpansion_t_bounds hΔ ht e).2.2
  have hm : ∀ S : Finset (V × Fin Δ), (∀ y ∈ S, y.1 = v) →
      #((H.inside (U.erase (v, i))).filter (H.Crosses S)) ≤ 3 * Δ := by
    intro S hS
    calc #((H.inside (U.erase (v, i))).filter (H.Crosses S)) ≤ ∑ y ∈ S, H.degree y :=
          H.card_filter_crosses_le _ S
      _ ≤ ∑ _y ∈ S, 3 := sum_le_sum fun y _ => degree_portExpansion_le t P y
      _ = 3 * #S := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * Δ := Nat.mul_le_mul_left 3 (card_le_of_fst_eq hS)
  have hinc : ∀ e ∈ H.atVertex U (v, i), H.fst e = (v, i) ∨ H.snd e = (v, i) :=
    fun e he => (mem_filter.1 he).2
  have h := H.ZPoly_one_ge_of_flips (U := U) (x := (v, i)) hdisj hxL hxR hτ0 hτ1 h1
    (m₁ := 3 * Δ) (m₂ := 3 * Δ)
    (fun e he hc => by
      rcases e with p | e
      · exfalso
        have h2 := (mem_inside.1 he).2
        rw [portExpansion_snd_inl, crosses_left_inl hc] at h2
        exact notMem_erase _ _ h2
      · exact ht e.1 e.2)
    (fun e he hc => by
      rcases e with p | e
      · exfalso
        have h2 := (mem_inside.1 he).1
        rw [portExpansion_fst_inl, crosses_right_inl hc] at h2
        exact notMem_erase _ _ h2
      · exact ht e.1 e.2)
    (hm _ hL) (hm _ hR)
    (card_le_one.2 fun a ha b hb => by
      have key : ∀ e ∈ (H.atVertex U (v, i)).filter (H.Crosses (leftPorts v i)),
          ∃ p, e = Sum.inl p ∧ portHi p = (v, i) := by
        intro e he
        obtain ⟨heD, hc⟩ := mem_filter.1 he
        rcases e with p | e
        · exact ⟨p, rfl, crosses_left_inl hc⟩
        · exact absurd hc (inr_not_crosses_of_incident hL rfl hxL (hinc _ heD))
      obtain ⟨p, rfl, hp⟩ := key a ha
      obtain ⟨q, rfl, hq⟩ := key b hb
      rw [portHi_injective (hp.trans hq.symm)])
    (card_le_one.2 fun a ha b hb => by
      have key : ∀ e ∈ (H.atVertex U (v, i)).filter (H.Crosses (rightPorts v i)),
          ∃ p, e = Sum.inl p ∧ portLo p = (v, i) := by
        intro e he
        obtain ⟨heD, hc⟩ := mem_filter.1 he
        rcases e with p | e
        · exact ⟨p, rfl, crosses_right_inl hc⟩
        · exact absurd hc (inr_not_crosses_of_incident hR rfl hxR (hinc _ heD))
      obtain ⟨p, rfl, hp⟩ := key a ha
      obtain ⟨q, rfl, hq⟩ := key b hb
      rw [portLo_injective (hp.trans hq.symm)])
    (fun e he hc1 hc2 => by
      rcases e with p | e
      · exfalso
        rcases hinc _ he with h | h
        · exact hc2 (crosses_right_of_portLo h)
        · exact hc1 (crosses_left_of_portHi h)
      · exact ht e.1 e.2)
    (degree_portExpansion_le t P _)
  have h6 : 6 * Δ = 3 * Δ + 3 * Δ := by ring
  unfold ratioConst
  rw [h6]
  exact h

/-- The ratio lower bound `RatioLB` holds at every query of the port expansion, with
`ρ = ratioConst Δ`. -/
theorem portExpansion_ratioLB (hΔ : 3 ≤ Δ) (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (U : Finset (V × Fin Δ)) (x : V × Fin Δ) : RatioLB (portExpansion t P) (ratioConst Δ) U x := by
  obtain ⟨v, i⟩ := x
  unfold RatioLB
  have hpos := (portExpansion t P).ZPoly_one_pos
    (fun e => ⟨(portExpansion_t_bounds hΔ ht e).1, (portExpansion_t_bounds hΔ ht e).2.1⟩)
    (U.erase (v, i))
  rw [le_div_iff₀ hpos]
  exact portExpansion_ratio_ge hΔ ht U v i

variable (t P) in
/-- **The paper's instance, with the ratio bound proved.** Let `G` be a simple graph with a port
assignment `P` into `Δ ≥ 3` ports (so all degrees are at most `Δ`), with parameters
`|t_e| ≤ 1/d`, `d = Δ − 1`.  Run the algorithm on the port expansion `G̃` (any duplicate-free
ordering of all `N = nΔ` ports) with the truncation order `K = truncOrder d N ε ρ` and oracle
tolerance `η = oracleTol K N ε ρ`, where `ρ = ratioConst Δ`.  Assuming only the coefficient bound
(2) (`CoeffTail G̃ (3d) (1 − 1/d)`) and oracle accuracy `η` at the queried pairs, the output is
positive and `|log(output) − log Z_I(G)| ≤ ε` for `0 < ε ≤ 1`. -/
theorem portExpansion_algorithm_eps_of_coeffTail [Nonempty V] (hΔ : 3 ≤ Δ)
    (ht : ∀ e ∈ G.edgeSet, |t e| ≤ 1 / ((Δ : ℝ) - 1))
    (hT : (portExpansion t P).CoeffTail (3 * ((Δ : ℝ) - 1)) (1 - 1 / ((Δ : ℝ) - 1)))
    (orc : Finset (V × Fin Δ) → V × Fin Δ → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (order : List (V × Fin Δ)) (hnd : order.Nodup) (hall : ∀ p, p ∈ order)
    (hacc : ∀ p ∈ queries univ order,
      OracleAccurate (portExpansion t P) orc
        (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
        (oracleTol (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
          (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)) p.1 p.2) :
    0 < algorithm orc (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ))
        order ∧
      |Real.log (algorithm orc
          (truncOrder ((Δ : ℝ) - 1) (Fintype.card V * Δ : ℕ) ε (ratioConst Δ)) order) -
        Real.log (ZSimple G t)| ≤ ε :=
  portExpansion_algorithm_eps t (by omega) P hT orc hε hε1 (ratioConst_pos hΔ) order hnd hall
    fun p hp => ⟨hacc p hp, portExpansion_ratioLB hΔ ht p.1 p.2⟩

end PortExpansion

end CriticalCounting.Ising
