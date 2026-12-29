import CriticalCounting.Walks.Ising.FinalParams
import CriticalCounting.Walks.Ising.TableError
import CriticalCounting.Walks.Ising.PropagateAccuracy

/-!
# Walks/Ising/Final: correctness of the Ising algorithm (Theorem 1.1(1), accuracy)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026).

Theorem 1.1: "For `0 < ε < 1`, the following deterministic algorithms return `Ẑ` with
`|Ẑ/Z − 1| ≤ ε`. 1. For rational `|t_e| ≤ 1/d` of either sign, the time for `Z_I` is polynomial in
the input length and `1/ε`."

§2, first paragraph (TeX lines ~88–90): "Insert one edge `e = uv` at a time, starting with the
empty edge set. The ratio for the new edge is `1 + t_e E_before[σ_u σ_v] ∈ [1 − 1/d, 1 + 1/d]`."

§2.2, last two paragraphs (TeX lines ~174–185):

> ... Hölder's inequality and Lemma 2.2, summed over `N` depths and `A` possible turns, bound the
> insertion error by `2 d² N A η^{2/(d+1)}` (2.8). Put `m = |E(G)|`. For each insertion take
>   `ξ = (ε / (16 d² N A (m+1)))^{d+1},   M ≥ 4 d² D / ξ,   (1 − 1/d)^{2J} ≤ ξ/4`.
> Then `η ≤ √ξ` and the insertion error is at most `ε/(8(m+1))`. ... Clip each ratio to the
> original interval and multiply. Its lower endpoint is at least `1/2`, so the absolute log error
> is at most `ε/4`, sufficient for relative error `ε`.

This file proves the accuracy part of Theorem 1.1(1) for the algorithm `isingAlg` of
`FinalDefs.lean` (the running time is the subject of the cost layer).

## Main results

* `tail_insDep`, `head_insArr`, `head_insDep_ne`: `tail b₀ = x`, `head c₀ = x`, `head b₀ ≠ x` in
  the network of every insertion.
* `cast_insHat`: the rational estimate `insHat` is `1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}` with `F̂` the
  real answers `Table.Fh` of the table (through `Table.fetch_tblStored`).
* **`insHat_err`** (one insertion): `|R̂_k − R_k| ≤ ε / (8 (m+1))`, from `Table.table_hyps`
  (with `η = (1 − 1/d)^J + d √(D/M)`), `TurnNet.Valid.ratio_accuracy` ((2.8)) and
  `insertion_budget`.
* **`isingAlg_correct`**: for `3 ≤ Δ`, `G.Fits Δ`, `|t_e| ≤ 1/(Δ−1)` and `0 < ε < 1`:
  `0 < Z_I(G)` and `|isingAlg G Δ ε / Z_I(G) − 1| ≤ ε`; `isingAlg_correct_of_degree` with the
  hypothesis "every vertex has degree at most `Δ`" instead of `G.Fits Δ`.
* `isingArray_correct`: the same for the raw-array entry point.

## Deviations

* The final error is `≤ (4/3) · m · ε/(4(m+1)) ≤ ε/3` (Bernoulli instead of logarithms; see
  `FinalParams.lean`), which implies the claimed `≤ ε`.
* The paper's input is a simple graph; `isingAlg` accepts multigraphs (parallel edges and loops,
  a loop counting twice in the degree), as the insertion chain of `RatioPorts.lean` does.  The
  simple-graph statement is in `FinalSimple.lean`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Ising

open CriticalCounting.Ising CriticalCounting.Ising.Proposal WeightedMultigraph

namespace Final

open Lists Table

variable {n m Δ : ℕ}

/-! ### The points `x`, `c₀`, `b₀` of an insertion -/

section Points

variable (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 2 ≤ Δ) (k : Fin m)

/-- `tail b₀ = x`. -/
@[simp] theorem tail_insDep : (rawNet G ok k).tail (insDep G hΔ k) = insPort G hΔ k := rfl

/-- `head c₀ = x` (the new edge sits at port `0` of its first endpoint). -/
@[simp] theorem head_insArr : (rawNet G ok k).head (insArr k) = insPort G hΔ k := by
  change (G.fst k, frontPf G.fst (G.slotPf ok) k k) = (G.fst k, _)
  rw [frontPf_self]

/-- `head b₀ ≠ x` (`b₀` leaves port `0` towards port `1`). -/
theorem head_insDep_ne : (rawNet G ok k).head (insDep G hΔ k) ≠ insPort G hΔ k := by
  intro h
  have h' := congrArg (fun p : Fin n × Fin Δ => (p.2 : ℕ)) h
  change (((portHi (Δ := Δ) (G.fst k, (⟨0, by omega⟩ : Fin (Δ - 1)))).2 : ℕ)) = 0 at h'
  simp [portHi] at h'

end Points

/-! ### One insertion -/

section Insertion

variable (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ)

/-- The rational estimate is `1 + Q_{c₀b₀} [F̂_{b₀}({x})]_{c₀}` with the real answers of the table. -/
theorem cast_insHat (h2 : 2 ≤ Δ) (M J : ℕ) (k : Fin m) :
    ((insHat G ok h2 M J k : ℚ) : ℝ) =
      1 + ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Q (insArr k) (insDep G h2 k) *
        Fh (rawNet G ok k) (insPort G h2 k) (insDep G h2 k) M J (dartList n m Δ)
          {insPort G h2 k} (insDep G h2 k) (insArr k) := by
  unfold insHat
  rw [fetch_tblStored _ _ _ _ _ (fun b => mem_dartList b)]
  push_cast
  rw [cast_mansQ]
  simp only [Fh, card_singleton, TurnNet.map_Q]

variable (hΔ : 3 ≤ Δ) (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include hΔ ht in
/-- **One insertion**: `|R̂_k − R_k| ≤ ε / (8 (m+1))` with the parameters `Mpar`, `Jpar`. -/
theorem insHat_err {ε : ℚ} (hε : 0 < ε) (h2 : 2 ≤ Δ) (k : Fin m) :
    |((insHat G ok h2 (Mpar n m Δ ε) (Jpar n m Δ ε) k : ℚ) : ℝ) -
        ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio (insPort G h2 k) (insArr k)
          (insDep G h2 k)| ≤ (ε : ℝ) / (8 * (m + 1)) := by
  have hn : 1 ≤ n := (G.fst k).pos
  have hv : ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).Valid (Δ - 1) :=
    (Z_eq_prod_rawNet G ok hΔ ht).2.2 k
  have hM := Mpar_pos (m := m) hn hΔ hε
  obtain ⟨hA, hFh, hη, hδ2, hL2⟩ := table_hyps hv (insPort G h2 k) (insDep G h2 k) hM
    (Jpar n m Δ ε) (ds := dartList n m Δ) (fun b => mem_dartList b)
  have key := hv.ratio_accuracy hA hFh (x := insPort G h2 k) (c₀ := insArr k)
    (b₀ := insDep G h2 k) rfl hη hδ2 hL2
  rw [card_dart] at key
  rw [cast_insHat, abs_sub_comm]
  refine key.trans ?_
  refine insertion_budget hn hΔ hε (le_of_eq (card_port n Δ)) ?_
  refine (turnCount_le _).trans (le_of_eq ?_)
  rw [card_dart, turnBound]

end Insertion

/-! ### The product -/

section Main

variable (G : QMultigraph (Fin n) (Fin m)) (ok : G.Fits Δ) (hΔ : 3 ≤ Δ)
  (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ))

include ok hΔ ht

/-- The algorithm is the product of the clipped estimates. -/
theorem isingAlg_eq (ε : ℚ) :
    isingAlg G Δ ε =
      ∏ k : Fin m, clip (Δ - 1) (insHat G ok (by omega) (Mpar n m Δ ε) (Jpar n m Δ ε) k) := by
  unfold isingAlg
  rw [dif_pos ⟨hΔ, ok⟩, Fin.prod_univ_def]

/-- **Theorem 1.1(1), accuracy.** For `3 ≤ Δ`, maximum degree at most `Δ` (`G.Fits Δ`),
`|t_e| ≤ 1/(Δ−1)` and `0 < ε < 1`, the algorithm returns `Ẑ` with `|Ẑ / Z_I(G) − 1| ≤ ε`
(and `Z_I(G) > 0`). -/
theorem isingAlg_correct {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < G.toReal.Z ∧ |((isingAlg G Δ ε : ℚ) : ℝ) / G.toReal.Z - 1| ≤ ε := by
  have h2 : 2 ≤ Δ := by omega
  obtain ⟨hZ, hmem, -⟩ := Z_eq_prod_rawNet G ok hΔ ht
  set R : Fin m → ℝ := fun k => ((rawNet G ok k).map (fun q : ℚ => (q : ℝ))).ratio
    (insPort G h2 k) (insArr k) (insDep G h2 k) with hRdef
  set dr : ℝ := ((Δ - 1 : ℕ) : ℝ) with hdr
  have hd2 : (2 : ℝ) ≤ dr := by rw [hdr]; exact_mod_cast (show 2 ≤ Δ - 1 by omega)
  have hlo : (1 : ℝ) / 2 ≤ 1 - 1 / dr := by
    have : 1 / dr ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hRmem : ∀ k, 1 - 1 / dr ≤ R k ∧ R k ≤ 1 + 1 / dr := fun k => hmem k
  have hRpos : ∀ k, 0 < R k := fun k => by linarith [(hRmem k).1]
  have hZR : G.toReal.Z = ∏ k, R k := hZ
  have hZpos : 0 < G.toReal.Z := by rw [hZR]; exact prod_pos fun k _ => hRpos k
  refine ⟨hZpos, ?_⟩
  -- the clipped estimates
  set C : Fin m → ℝ := fun k =>
    ((clip (Δ - 1) (insHat G ok h2 (Mpar n m Δ ε) (Jpar n m Δ ε) k) : ℚ) : ℝ) with hCdef
  have hcast : ((isingAlg G Δ ε : ℚ) : ℝ) = ∏ k, C k := by
    rw [isingAlg_eq G ok hΔ ht, Rat.cast_prod]
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set u : ℝ := (ε : ℝ) / (4 * (m + 1)) with hudef
  have hu0 : 0 ≤ u := by positivity
  -- each factor `C_k / R_k` is within `u` of `1`
  have hfac : ∀ k ∈ (univ : Finset (Fin m)), |C k / R k - 1| ≤ u := by
    intro k _
    have hk := insHat_err G ok hΔ ht hε0 h2 k
    have hclip : |C k - R k| ≤
        |((insHat G ok h2 (Mpar n m Δ ε) (Jpar n m Δ ε) k : ℚ) : ℝ) - R k| := by
      simp only [hCdef, cast_clip]
      exact abs_clip_sub_le (hRmem k).1 (hRmem k).2
    have hR := hRpos k
    have e1 : C k / R k - 1 = (C k - R k) / R k := by field_simp
    rw [e1, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have hRk : (1 : ℝ) / 2 ≤ R k := hlo.trans (hRmem k).1
    calc |C k - R k| ≤ (ε : ℝ) / (8 * (m + 1)) := hclip.trans hk
      _ = u * (1 / 2) := by rw [hudef]; field_simp; ring
      _ ≤ u * R k := mul_le_mul_of_nonneg_left hRk hu0
  have hmu : ((univ : Finset (Fin m)).card : ℝ) * u ≤ (ε : ℝ) / 4 := by
    rw [card_univ, Fintype.card_fin, hudef]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hprod := prod_rel_err univ (fun k => C k / R k) hu0 hfac (hmu.trans (by linarith))
  rw [hcast, hZR, ← prod_div_distrib]
  refine hprod.trans ?_
  nlinarith

end Main

/-- Theorem 1.1(1), accuracy, with the hypothesis "maximum degree at most `Δ`" stated through the
degrees of the real multigraph (a loop counts twice). -/
theorem isingAlg_correct_of_degree (G : QMultigraph (Fin n) (Fin m)) (hΔ : 3 ≤ Δ)
    (ht : ∀ e, |G.t e| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) (hdeg : ∀ v, G.toReal.degree v ≤ Δ) {ε : ℚ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < G.toReal.Z ∧ |((isingAlg G Δ ε : ℚ) : ℝ) / G.toReal.Z - 1| ≤ ε :=
  isingAlg_correct G ((QMultigraph.fits_iff_degree_le G).2 hdeg) hΔ ht hε0 hε1

/-- **The raw-array entry point**: for rows `(u, v, t_uv)` (parallel edges and loops allowed),
`3 ≤ Δ`, every vertex of degree at most `Δ`, `|t_uv| ≤ 1/(Δ−1)` and `0 < ε < 1`. -/
theorem isingArray_correct (rows : Array (Fin n × Fin n × ℚ)) (hΔ : 3 ≤ Δ)
    (hdeg : ∀ v, (arrayGraph rows).toReal.degree v ≤ Δ)
    (ht : ∀ i : Fin rows.size, |rows[i].2.2| ≤ 1 / ((Δ - 1 : ℕ) : ℚ)) {ε : ℚ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    0 < (arrayGraph rows).toReal.Z ∧
      |((isingArray rows Δ ε : ℚ) : ℝ) / (arrayGraph rows).toReal.Z - 1| ≤ ε :=
  isingAlg_correct_of_degree (arrayGraph rows) hΔ ht hdeg hε0 hε1

end Final

end CriticalCounting.Walks.Ising
