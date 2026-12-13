import CriticalCounting.HardCore.Walk.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Restricted visits: Kraft's inequality for non-backtracking simple paths (Appendix C.1)

Paper, Appendix C.1 (proof of "restricted visits"):

> [...] The masses `a₁ = bR`, `a_{j+1} = a_j D C₀ R` satisfy `Σ_{j≤l} a_j = (b + Σ_{j<l} a_j D C₀)R ≤ 1ᵀ`.
> Thus each return port gets mass at most one [...]

The path-level form of every "mass at most one" statement used below is Kraft's inequality in
the tree of simple non-backtracking extensions of a simple path `q` with at least two vertices:
each node has at most `d` children (maximum degree `≤ d + 1`), so the `d^{−r}`-weights of any
antichain (no element is a proper extension of another) add up to at most one.

Lists are stored head first as in `Walk/Basic.lean`: an extension of `q` is a list having `q` as
a suffix.

## Main results

* `kraft`: for a nodup adjacency chain `q` of length `≥ 2` and a finite antichain `P` of simple
  extensions of `q`, `Σ_{π ∈ P} d^{−(|π| − |q|)} ≤ 1`.
* `kraft_cover`: if every element of an antichain `P` of simple extensions of `q` extends some
  element of a finite set `M` of extensions of `q`, then the `P`-mass is at most the `M`-mass.
* `sum_le_sum_cover`: the covering inequality behind it.

## Deviations

None in substance: the paper works with port matrices; here the bookkeeping is done on the
paths themselves (see `Visits/Trial.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- `π` is a simple extension of `q`: `q` is a suffix of the duplicate-free adjacency chain `π`. -/
def SExt (G : SimpleGraph V) (q π : List V) : Prop := q <:+ π ∧ π.Nodup ∧ π.IsChain G.Adj

instance (q : List V) : DecidablePred (SExt G q) := fun π => by unfold SExt; infer_instance

/-- The relative weight `d^{−(|π| − |q|)}` of an extension `π` of `q`. -/
def wt (d : ℕ) (q π : List V) : ℝ := ((d : ℝ) ^ (π.length - q.length))⁻¹

/-- An antichain for the extension order. -/
def IsAnti (P : Finset (List V)) : Prop := ∀ π ∈ P, ∀ π' ∈ P, π <:+ π' → π = π'

lemma wt_nonneg (q π : List V) : 0 ≤ wt d q π := by unfold wt; positivity

lemma wt_self (q : List V) : wt d q q = 1 := by simp [wt]

lemma wt_mul {q c π : List V} (h1 : q.length ≤ c.length) (h2 : c.length ≤ π.length) :
    wt d q π = wt d q c * wt d c π := by
  unfold wt
  rw [← mul_inv, ← pow_add]
  congr 2
  omega

lemma IsAnti.subset {P P' : Finset (List V)} (h : IsAnti P) (hs : P' ⊆ P) : IsAnti P' :=
  fun π hπ π' hπ' hle => h π (hs hπ) π' (hs hπ') hle

lemma SExt.nodup_of_suffix {q π : List V} (h : SExt G q π) : q.Nodup :=
  h.2.1.sublist h.1.sublist

lemma SExt.chain_of_suffix {q π : List V} (h : SExt G q π) : q.IsChain G.Adj :=
  h.2.2.suffix h.1

lemma SExt.trans {q c π : List V} (hc : q <:+ c) (h : SExt G c π) : SExt G q π :=
  ⟨hc.trans h.1, h.2.1, h.2.2⟩

lemma SExt.of_suffix {q c π : List V} (hqc : q <:+ c) (hcπ : c <:+ π) (h : SExt G q π) :
    SExt G q c :=
  ⟨hqc, h.2.1.sublist hcπ.sublist, h.2.2.suffix hcπ⟩

/-- `step G q` is the one-step extension set `ext G 1 q`. -/
lemma ext_one (q : List V) : ext G 1 q = step G q := by
  rw [ext_succ, ext_zero, singleton_biUnion]

/-- A proper simple extension of a nonempty `q` extends one of the children `step G q`. -/
lemma exists_child {q π : List V} (hq : q ≠ []) (h : SExt G q π) (hne : π ≠ q) :
    ∃ c ∈ step G q, c <:+ π := by
  have hqn := h.nodup_of_suffix
  have hqc := h.chain_of_suffix
  have hlen : q.length < π.length := by
    rcases Nat.lt_or_ge q.length π.length with h' | h'
    · exact h'
    · exact absurd (h.1.eq_of_length (le_antisymm h.1.length_le h')).symm hne
  set r := π.length - q.length - 1 with hr
  have hmem : π ∈ ext G (1 + r) q :=
    (mem_ext hq hqn hqc).2 ⟨by omega, h.1, h.2.1, h.2.2⟩
  rw [ext_add, mem_biUnion] at hmem
  obtain ⟨c, hc, hπ⟩ := hmem
  refine ⟨c, by rwa [ext_one] at hc, ?_⟩
  have := drop_of_mem_ext hπ
  rw [← this]
  exact List.drop_suffix _ _

/-- Any `P ⊆ {q}` has weight at most one. -/
lemma sum_le_one_of_subset_singleton {q : List V} {P : Finset (List V)} (hP : P ⊆ {q}) :
    ∑ π ∈ P, wt d q π ≤ 1 := by
  calc ∑ π ∈ P, wt d q π ≤ ∑ π ∈ ({q} : Finset (List V)), wt d q π :=
        sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => wt_nonneg _ _
    _ = 1 := by rw [sum_singleton, wt_self]

/-- **Covering.** If every `i ∈ P` is related to some `c ∈ C`, then
`Σ_{i ∈ P} f i ≤ Σ_{c ∈ C} Σ_{i ∈ P, R c i} f i` for `f ≥ 0`. -/
lemma sum_le_sum_cover {ι κ : Type*} (P : Finset ι) (C : Finset κ) (R : κ → ι → Prop)
    [∀ c, DecidablePred (R c)] (f : ι → ℝ) (hf : ∀ i ∈ P, 0 ≤ f i)
    (hcov : ∀ i ∈ P, ∃ c ∈ C, R c i) :
    ∑ i ∈ P, f i ≤ ∑ c ∈ C, ∑ i ∈ P.filter (R c), f i := by
  have : ∑ c ∈ C, ∑ i ∈ P.filter (R c), f i =
      ∑ i ∈ P, ((C.filter (fun c => R c i)).card : ℝ) * f i := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [this]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨c, hc, hR⟩ := hcov i hi
  have h1 : (1 : ℝ) ≤ (C.filter (fun c => R c i)).card := by
    exact_mod_cast card_pos.2 ⟨c, mem_filter.2 ⟨hc, hR⟩⟩
  nlinarith [hf i hi]

/-- **Kraft's inequality** (bounded-length form). -/
theorem kraft_aux (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (N : ℕ) :
    ∀ (q : List V), q.Nodup → q.IsChain G.Adj → 2 ≤ q.length →
      ∀ P : Finset (List V), (∀ π ∈ P, SExt G q π ∧ π.length ≤ q.length + N) → IsAnti P →
        ∑ π ∈ P, wt d q π ≤ 1 := by
  induction N with
  | zero =>
    intro q _ _ _ P hP _
    refine sum_le_one_of_subset_singleton fun π hπ => ?_
    obtain ⟨hs, hl⟩ := hP π hπ
    rw [mem_singleton]
    exact (hs.1.eq_of_length (le_antisymm hs.1.length_le (by omega))).symm
  | succ N ih =>
    intro q hqn hqc hq2 P hP hA
    by_cases hqP : q ∈ P
    · refine sum_le_one_of_subset_singleton fun π hπ => ?_
      rw [mem_singleton]
      exact (hA q hqP π hπ (hP π hπ).1.1).symm
    have hq0 : q ≠ [] := by intro h; simp [h] at hq2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hcov : ∀ π ∈ P, ∃ c ∈ step G q, c <:+ π := fun π hπ =>
      exists_child hq0 (hP π hπ).1 (fun h => hqP (h ▸ hπ))
    calc ∑ π ∈ P, wt d q π
        ≤ ∑ c ∈ step G q, ∑ π ∈ P.filter (fun π => c <:+ π), wt d q π :=
          sum_le_sum_cover P (step G q) (fun c π => c <:+ π) _ (fun _ _ => wt_nonneg _ _) hcov
      _ ≤ ∑ _c ∈ step G q, (d : ℝ)⁻¹ := by
          refine sum_le_sum fun c hc => ?_
          obtain ⟨v, p', w, rfl, hvw, hw, rfl⟩ := mem_step.1 hc
          have hclen : (w :: v :: p').length = (v :: p').length + 1 := rfl
          have hcn : (w :: v :: p').Nodup := List.nodup_cons.2 ⟨hw, hqn⟩
          have hcc : (w :: v :: p').IsChain G.Adj := List.isChain_cons_cons.2 ⟨hvw.symm, hqc⟩
          have hsub : ∀ π ∈ P.filter (fun π => (w :: v :: p') <:+ π),
              SExt G (w :: v :: p') π ∧ π.length ≤ (w :: v :: p').length + N := by
            intro π hπ
            rw [mem_filter] at hπ
            obtain ⟨⟨_, hn, hc'⟩, hl⟩ := hP π hπ.1
            exact ⟨⟨hπ.2, hn, hc'⟩, by omega⟩
          have key := ih (w :: v :: p') hcn hcc (by simp only [List.length_cons] at hq2 ⊢; omega) _ hsub
            (hA.subset (filter_subset _ _))
          calc ∑ π ∈ P.filter (fun π => (w :: v :: p') <:+ π), wt d (v :: p') π
              = ∑ π ∈ P.filter (fun π => (w :: v :: p') <:+ π),
                  (d : ℝ)⁻¹ * wt d (w :: v :: p') π := by
                refine sum_congr rfl fun π hπ => ?_
                rw [mem_filter] at hπ
                rw [wt_mul (c := w :: v :: p') (by simp) hπ.2.length_le]
                simp [wt]
            _ = (d : ℝ)⁻¹ * ∑ π ∈ P.filter (fun π => (w :: v :: p') <:+ π),
                  wt d (w :: v :: p') π := by rw [mul_sum]
            _ ≤ (d : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left key (by positivity)
            _ = (d : ℝ)⁻¹ := mul_one _
      _ = (step G q).card * (d : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (d : ℝ)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_step_le_of_two_le hdeg hq2 hqc
      _ = 1 := by field_simp

/-- **Kraft's inequality.** For an antichain `P` of simple extensions of a list `q` with at least
two vertices, `Σ_{π ∈ P} d^{−(|π| − |q|)} ≤ 1` (maximum degree `≤ d + 1`, `d ≥ 1`). -/
theorem kraft (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V} (hq2 : 2 ≤ q.length)
    (P : Finset (List V)) (hP : ∀ π ∈ P, SExt G q π) (hA : IsAnti P) :
    ∑ π ∈ P, wt d q π ≤ 1 := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨π₀, hπ₀⟩
  · simp
  have h0 := hP π₀ hπ₀
  refine kraft_aux hd hdeg (Fintype.card V) q h0.nodup_of_suffix h0.chain_of_suffix hq2 P
    (fun π hπ => ⟨hP π hπ, ?_⟩) hA
  have := (hP π hπ).2.1.length_le_card
  omega

/-- **Kraft over a cover.** If every element of an antichain `P` of simple extensions of `q`
(`|q| ≥ 2`) extends some element of `M`, each element of `M` extending `q`, then
`Σ_{π ∈ P} d^{−(|π| − |q|)} ≤ Σ_{μ ∈ M} d^{−(|μ| − |q|)}`. -/
theorem kraft_cover (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq2 : 2 ≤ q.length) (P M : Finset (List V)) (hP : ∀ π ∈ P, SExt G q π) (hA : IsAnti P)
    (hM : ∀ μ ∈ M, q <:+ μ) (hcov : ∀ π ∈ P, ∃ μ ∈ M, μ <:+ π) :
    ∑ π ∈ P, wt d q π ≤ ∑ μ ∈ M, wt d q μ := by
  calc ∑ π ∈ P, wt d q π
      ≤ ∑ μ ∈ M, ∑ π ∈ P.filter (fun π => μ <:+ π), wt d q π :=
        sum_le_sum_cover P M (fun μ π => μ <:+ π) _ (fun _ _ => wt_nonneg _ _) hcov
    _ ≤ ∑ μ ∈ M, wt d q μ := by
        refine sum_le_sum fun μ hμ => ?_
        have hqμ := hM μ hμ
        calc ∑ π ∈ P.filter (fun π => μ <:+ π), wt d q π
            = ∑ π ∈ P.filter (fun π => μ <:+ π), wt d q μ * wt d μ π := by
              refine sum_congr rfl fun π hπ => ?_
              rw [mem_filter] at hπ
              exact wt_mul hqμ.length_le hπ.2.length_le
          _ = wt d q μ * ∑ π ∈ P.filter (fun π => μ <:+ π), wt d μ π := by rw [mul_sum]
          _ ≤ wt d q μ * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _)
              refine kraft hd hdeg (hq2.trans hqμ.length_le) _ (fun π hπ => ?_)
                (hA.subset (filter_subset _ _))
              rw [mem_filter] at hπ
              exact ⟨hπ.2, (hP π hπ.1).2.1, (hP π hπ.1).2.2⟩
          _ = wt d q μ := mul_one _

/-- **Kraft over an indexed cover.** If every element of an antichain `P` of simple extensions
of `q` (`|q| ≥ 2`) extends some `g k`, `k ∈ C`, each `g k` extending `q`, then
`Σ_{π ∈ P} d^{−(|π| − |q|)} ≤ Σ_{k ∈ C} d^{−(|g k| − |q|)}`. -/
theorem kraft_cover_idx {κ : Type*} (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {q : List V}
    (hq2 : 2 ≤ q.length) (P : Finset (List V)) (C : Finset κ) (g : κ → List V)
    (hP : ∀ π ∈ P, SExt G q π) (hA : IsAnti P)
    (hg : ∀ k ∈ C, q <:+ g k) (hcov : ∀ π ∈ P, ∃ k ∈ C, g k <:+ π) :
    ∑ π ∈ P, wt d q π ≤ ∑ k ∈ C, wt d q (g k) := by
  calc ∑ π ∈ P, wt d q π
      ≤ ∑ k ∈ C, ∑ π ∈ P.filter (fun π => g k <:+ π), wt d q π :=
        sum_le_sum_cover P C (fun k π => g k <:+ π) _ (fun _ _ => wt_nonneg _ _) hcov
    _ ≤ ∑ k ∈ C, wt d q (g k) := by
        refine sum_le_sum fun k hk => ?_
        have hqμ := hg k hk
        calc ∑ π ∈ P.filter (fun π => g k <:+ π), wt d q π
            = ∑ π ∈ P.filter (fun π => g k <:+ π), wt d q (g k) * wt d (g k) π := by
              refine sum_congr rfl fun π hπ => ?_
              rw [mem_filter] at hπ
              exact wt_mul hqμ.length_le hπ.2.length_le
          _ = wt d q (g k) * ∑ π ∈ P.filter (fun π => g k <:+ π), wt d (g k) π := by
              rw [mul_sum]
          _ ≤ wt d q (g k) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _)
              refine kraft hd hdeg (hq2.trans hqμ.length_le) _ (fun π hπ => ?_)
                (hA.subset (filter_subset _ _))
              rw [mem_filter] at hπ
              exact ⟨hπ.2, (hP π hπ.1).2.1, (hP π hπ.1).2.2⟩
          _ = wt d q (g k) := mul_one _

end CriticalCounting.HardCore.Walk.Visits
