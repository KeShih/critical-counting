import CritFPTAS.klakitDefsLA
import CritFPTAS.LinOracleTBasic

/-!
# klakit node `valQ_grid` (v1; K-EVAL; consumed by `valRepQM_time_le`)

Frozen statement: `KLANodes.lean:254` (`CritFPTAS.KLA.valQ_grid`, v1, `section Eval`); design
report `formalization/reports/KLA-design.md` §12.5–§12.6 (node 23).  `may_assume`: `aggQ_grid`,
taken as the explicit hypothesis `H_aggQ_grid` whose type is the frozen statement of `aggQ_grid`
verbatim, specialised to the node's own `d`.

Source: K-EVAL row "`valQ`: exact rational `valT`/`agg`", COMPUTABLE-SIMPLIFIED §2.

## Statement (verbatim from the skeleton)

`valQ o t A u v` lies on a grid `1/D` with `D` and the magnitude at most `2^{X^C}`,
`X = o.size + t + w + s + 2`, when the entries of `A`, `u`, `v` have `sizeQ ≤ s`.

## Proof

`H_aggQ_grid` (constant `C₀`, `E = X^{C₀}`) at `j = t` puts every aggregate `X_t[p][k]` on one grid
`D ≤ 2^E` with magnitude `2^E`.  With `D_e = ∏_p den(e_p) ≤ 2^{o.size·o.r}` and
`D_v = ∏_k den(v_k) ≤ 2^{s·w}` (every entry of size `≤ σ` lies on the grid of its denominator with
magnitude `2^σ`, `onGrid_of_den_dvd`, `natAbs_num_lt_two_pow`; `Finset.dvd_prod_of_mem`):

* `e_p · X_t[p][k]` is on `D_e·D` with magnitude `2^{o.size}·2^E` (`OnGrid.mul`);
* the inner sum over `p` on `D_e·D` with magnitude `o.r·2^{o.size}·2^E` (`OnGrid.list_sum` through
  `Fin.sum_univ_def`);
* `v_k · (inner sum)` on `D_v·(D_e·D)`, and the outer sum over `k` on the same grid with magnitude
  `w·2^s·o.r·2^{o.size}·2^E ≤ 2^{w+s+o.r+o.size+E}`.

Both exponents are `≤ E + K` with `K = s·w + o.size² + w + s + 2·o.size` (`o.r ≤ o.size`), and
`E + K ≤ E·X² = X^{C₀+2}` because `E ≥ 1` and `K + 1 ≤ X²`.  So `C = C₀ + 2`.

Reused (exact names): `CriticalCounting.Walks.Cost.OnGrid`, `OnGrid.mul`, `OnGrid.mono`,
`OnGrid.list_sum` (`Walks/Cost/HCBase.lean`); `onGrid_of_den_dvd`, `natAbs_num_lt_two_pow`,
`size_den_le` (`Walks/Cost/HCLevelBase.lean`); `CritFPTAS.LOT.sizeQ_e_le` (`LinOracleTBasic.lean`);
the `Fin.sum_univ_def` + `OnGrid.list_sum` pattern of `Walks/Cost/HCHerd.lean`; Mathlib
`Finset.dvd_prod_of_mem`, `Finset.prod_le_pow_card`, `Finset.prod_pos`, `Nat.size_le`,
`Nat.lt_two_pow_self`, `Nat.pow_le_pow_right`, `pow_add`, `pow_mul`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Cost (OnGrid onGrid_of_den_dvd natAbs_num_lt_two_pow size_den_le)

/-! ## Helpers (prefixed `valQ_grid_`) -/

/-- A sum over `Fin n` of points of one grid `(D, B)` is on the grid `(D, n·B)`. -/
theorem valQ_grid_fsum {n D B : ℕ} {g : Fin n → ℚ} (h : ∀ i, OnGrid D B (g i)) :
    OnGrid D (n * B) (∑ i, g i) := by
  rw [Fin.sum_univ_def]
  have := OnGrid.list_sum (l := (List.finRange n).map g)
    (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact h i)
  simpa using this

/-- Every entry of a vector of size `≤ σ` lies on the grid of the product of all denominators,
with magnitude `2^σ`. -/
theorem valQ_grid_entry {n σ : ℕ} (x : Fin n → ℚ) (hx : ∀ k, sizeQ (x k) ≤ σ) (k : Fin n) :
    OnGrid (∏ l, (x l).den) (2 ^ σ) (x k) :=
  (onGrid_of_den_dvd (Finset.dvd_prod_of_mem (fun l => (x l).den) (Finset.mem_univ k))).mono
    (natAbs_num_lt_two_pow (hx k)).le

/-- The product of the denominators of a vector of size `≤ σ` is at most `2^{σ·n}`. -/
theorem valQ_grid_prod_le {n σ : ℕ} (x : Fin n → ℚ) (hx : ∀ k, sizeQ (x k) ≤ σ) :
    ∏ l, (x l).den ≤ 2 ^ (σ * n) := by
  calc ∏ l, (x l).den ≤ (2 ^ σ) ^ (Finset.univ : Finset (Fin n)).card :=
        Finset.prod_le_pow_card _ _ _ (fun l _ => (Nat.size_le.1 (size_den_le (hx l))).le)
    _ = 2 ^ (σ * n) := by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- The product of the denominators is positive. -/
theorem valQ_grid_prod_pos {n : ℕ} (x : Fin n → ℚ) : 0 < ∏ l, (x l).den :=
  Finset.prod_pos fun l _ => (x l).den_pos

/-- `E + K ≤ E·Y` when `E ≥ 1` and `K + 1 ≤ Y`. -/
theorem valQ_grid_absorb {E Y K : ℕ} (hE : 1 ≤ E) (hK : K + 1 ≤ Y) : E + K ≤ E * Y :=
  calc E + K ≤ E + E * K := Nat.add_le_add_left (Nat.le_mul_of_pos_left K hE) E
    _ = E * (K + 1) := by ring
    _ ≤ E * Y := Nat.mul_le_mul_left _ hK

/-- The polynomial slack: `s·w + a² + w + s + 2a + 1 ≤ (a + t + w + s + 2)²`. -/
theorem valQ_grid_slack (a t w s : ℕ) :
    s * w + a * a + w + s + 2 * a + 1 ≤ (a + t + w + s + 2) * (a + t + w + s + 2) := by
  nlinarith [Nat.zero_le (t * t), Nat.zero_le (a * t), Nat.zero_le (t * w), Nat.zero_le (t * s),
    Nat.zero_le (a * w), Nat.zero_le (a * s), Nat.zero_le (w * w), Nat.zero_le (s * s)]

section Eval

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **[PROVED from `aggQ_grid`] (v1; consumed by `valRepQM_time_le`) The value on one grid**
(source: K-EVAL row "`valQ`: exact rational `valT`/`agg`", COMPUTABLE-SIMPLIFIED §2): `valQ` lies
on a grid `1/D` with `D` and the magnitude at most `2^{X^C}` (from `aggQ_grid`: the grid of `v`,
`e` and the aggregates).  Witness `C = C₀ + 2`, `C₀` from `aggQ_grid`; grid `D_v·(D_e·D)`. -/
theorem valQ_grid
    (H_aggQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((o.size + t + w + s + 2) ^ C))
          (valQ o t A u v) := by
  obtain ⟨C₀, hC₀⟩ := H_aggQ_grid
  refine ⟨C₀ + 2, ?_⟩
  intro V _ o t w s A u v hA hu hv
  obtain ⟨D, hD0, hDle, hgrid⟩ := hC₀ V o t w s A u hA hu
  -- the exponents
  have hr : o.r ≤ o.size := by unfold ObjRepT.size; omega
  have hE1 : 1 ≤ (o.size + t + w + s + 2) ^ C₀ := Nat.one_le_pow _ _ (by omega)
  have hpow : (o.size + t + w + s + 2) ^ (C₀ + 2) =
      (o.size + t + w + s + 2) ^ C₀ *
        ((o.size + t + w + s + 2) * (o.size + t + w + s + 2)) := by
    rw [pow_add, sq]
  have habs := valQ_grid_absorb hE1 (valQ_grid_slack o.size t w s)
  have hrr : o.size * o.r ≤ o.size * o.size := Nat.mul_le_mul_left _ hr
  -- the grids of `e`, `v`, the inner sums and the value
  have he : ∀ p, OnGrid (∏ l, (o.e l).den) (2 ^ o.size) (o.e p) :=
    valQ_grid_entry o.e (fun p => CritFPTAS.LOT.sizeQ_e_le o p)
  have hvg : ∀ k, OnGrid (∏ l, (v l).den) (2 ^ s) (v k) := valQ_grid_entry v hv
  have hinner : ∀ k, OnGrid ((∏ l, (o.e l).den) * D)
      (o.r * (2 ^ o.size * 2 ^ ((o.size + t + w + s + 2) ^ C₀)))
      (∑ p, o.e p * aggQ o A u t p k) :=
    fun k => valQ_grid_fsum fun p => (he p).mul (hgrid t le_rfl p k)
  have hval : OnGrid ((∏ l, (v l).den) * ((∏ l, (o.e l).den) * D))
      (w * (2 ^ s * (o.r * (2 ^ o.size * 2 ^ ((o.size + t + w + s + 2) ^ C₀)))))
      (valQ o t A u v) := by
    unfold valQ
    exact valQ_grid_fsum fun k => (hvg k).mul (hinner k)
  refine ⟨(∏ l, (v l).den) * ((∏ l, (o.e l).den) * D),
    Nat.mul_pos (valQ_grid_prod_pos v) (Nat.mul_pos (valQ_grid_prod_pos o.e) hD0), ?_,
    hval.mono ?_⟩
  · -- the grid
    have h1 := valQ_grid_prod_le v hv
    have h2 := valQ_grid_prod_le o.e (fun p => CritFPTAS.LOT.sizeQ_e_le o p)
    calc (∏ l, (v l).den) * ((∏ l, (o.e l).den) * D)
        ≤ 2 ^ (s * w) * (2 ^ (o.size * o.r) * 2 ^ ((o.size + t + w + s + 2) ^ C₀)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hDle)
      _ = 2 ^ (s * w + (o.size * o.r + (o.size + t + w + s + 2) ^ C₀)) := by
          rw [pow_add, pow_add]
      _ ≤ 2 ^ ((o.size + t + w + s + 2) ^ (C₀ + 2)) := by
          refine Nat.pow_le_pow_right two_pos ?_
          rw [hpow]
          omega
  · -- the magnitude
    have hw : w ≤ 2 ^ w := (Nat.lt_two_pow_self).le
    have hr2 : o.r ≤ 2 ^ o.r := (Nat.lt_two_pow_self).le
    calc w * (2 ^ s * (o.r * (2 ^ o.size * 2 ^ ((o.size + t + w + s + 2) ^ C₀))))
        ≤ 2 ^ w * (2 ^ s * (2 ^ o.r * (2 ^ o.size * 2 ^ ((o.size + t + w + s + 2) ^ C₀)))) :=
          Nat.mul_le_mul hw (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr2 le_rfl))
      _ = 2 ^ (w + (s + (o.r + (o.size + (o.size + t + w + s + 2) ^ C₀)))) := by
          rw [pow_add, pow_add, pow_add, pow_add]
      _ ≤ 2 ^ ((o.size + t + w + s + 2) ^ (C₀ + 2)) := by
          refine Nat.pow_le_pow_right two_pos ?_
          rw [hpow]
          omega

/-- Alias of `N.valQ_grid` under the name requested by the round-1 task text (same type,
verbatim frozen statement, same hypothesis `H_aggQ_grid`). -/
theorem valQ_grid_proof
    (H_aggQ_grid : ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        ∀ j ≤ t, ∀ p k, CriticalCounting.Walks.Cost.OnGrid D
          (2 ^ ((o.size + t + w + s + 2) ^ C)) (aggQ o A u j p k)) :
    ∃ C : ℕ, ∀ (V : Type) [DecidableEq V] (o : ObjRepT V d) (t w s : ℕ)
      (A : Fin o.ent.length → Matrix (Fin w) (Fin w) ℚ) (u v : Fin w → ℚ),
      (∀ i p q, sizeQ (A i p q) ≤ s) → (∀ k, sizeQ (u k) ≤ s) → (∀ k, sizeQ (v k) ≤ s) →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((o.size + t + w + s + 2) ^ C) ∧
        CriticalCounting.Walks.Cost.OnGrid D (2 ^ ((o.size + t + w + s + 2) ^ C))
          (valQ o t A u v) :=
  valQ_grid H_aggQ_grid

end Eval

end CritFPTAS.KLA.N
