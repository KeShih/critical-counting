import CriticalCounting.Walks.Prop31.Wire9.ThirdB

/-!
# Walks Prop 3.1, lane L17 (Wire9): pivot masses from the word data (W1), (W2)

Paper (§9.3, tex 836–839): "For the fresh term, at fixed `χ` the visit mass summed over launches
is at most `G(y, A_χ) ≤ S`. Integrate `K(y, A_χ)` over `χ` and use `(G K s̄)(x) ≤ P`."

Blueprint O4 (iii), (iv): `b(A_χ) ≤ S` surely, `b(s̄) ≤ S`. Lane L14 consumes them as `hpivA`
(`Σ_t G(a_t, y) ≤ S` for every word) and `hpivS` (`Σ_j E_{ρ_j} Σ_t G(a_t, y) ≤ S`); here they are
derived from Prop 6.1's hypotheses (W1) (`AccLe G d S_* (nbW (nomPath …)) S` on the support) and
(W2) (`AccLe` of the averaged list) and the internal liveness (W3) of supported words, through
L13's `list_le_nbW` and the symmetry of `G`.

## Main statements
* `wDart_isSome_of_live`: the darts of a supported word exist up to its length.
* `piv_le_list`: `Σ_{t ∈ Tt} G(a_t, y) ≤ Σ_z G(y, z) nbW(nomPath χ)(z)` for supported `χ`.
* **`hpivA_of_W1`**, **`hpivS_of_W2`**: L14's `hpivA`, `hpivS` from (W1), (W2).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j))) (D : Finset V)

/-- (W3) liveness of the supported words, as in `Prop61`. -/
def W3live : Prop :=
  ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
    (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome

lemma wDart_isSome_of_live {j : Fin m} {χ : Word d (ℓ j)}
    (h : (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) χ).isSome) (t : ℕ) :
    (wDart P (σ j) χ t).isSome := by
  have hL := (runF_isSome_iff P _ (σ j).1 (σ j).2 χ).1 h
  exact Live.drt_isSome P hL t

/-- The pivot visits of a supported word are counted by its list. -/
lemma piv_le_list (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) {j : Fin m} {χ : Word d (ℓ j)}
    (h : (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) χ).isSome) (y : V) :
    ∑ t ∈ Tt P Sst σ ρ D j χ, green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y ≤
      ∑ z, gr G d Sst y z * Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) χ) z := by
  have hterm : ∀ t, green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y ≤
      ∑ z, gr G d Sst y z * nbO G (wPiv P (σ j) χ t) z := by
    intro t
    obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 (wDart_isSome_of_live P Sst σ q h t)
    have hx : (cstF P Sst σ D j χ t).x = β.1 := by simp [cstF, cst, hβ]
    have hp : wPiv P (σ j) χ t = some β.1 := by simp [wPiv, hβ]
    rw [hx, hp, HardCore.Geometry.green_symm]
    exact site_le_nb (G := G) (d := d) Sst y β.1 β.1 (by simp [HardCore.Geometry.nbhd])
  calc _ ≤ ∑ t ∈ range (ℓ j), ∑ z, gr G d Sst y z * nbO G (wPiv P (σ j) χ t) z :=
        (sum_le_sum fun t _ => hterm t).trans (sum_le_sum_of_subset_of_nonneg
          (Tt_subset P Sst σ ρ D j χ) fun t _ _ => sum_nonneg fun z _ =>
            mul_nonneg (gr_nonneg G d Sst y z) (nbO_nonneg (G := G) _ _))
    _ = ∑ z, gr G d Sst y z * ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z := by
        rw [sum_comm]; exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (list_le_nbW P (hq j) h z) (gr_nonneg G d Sst y z)

/-- Pivot visits vanish at targets outside `S_*`. -/
lemma piv_out {j : Fin m} {χ : Word d (ℓ j)} {y : V} (hy : y ∉ Sst) :
    ∑ t ∈ Tt P Sst σ ρ D j χ, green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have hr := (rootOK_of_mem_Tt P Sst σ ρ D ht).1
  have hxS : (cstF P Sst σ D j χ t).x ∈ Sst := cst_S_subset P Sst D (σ j) χ t hr.1
  exact Geom.green_onSet_out hy fun h => hy (h ▸ hxS)

/-- **L14's `hpivA` from (W1).** -/
theorem hpivA_of_W1 (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hW3 : W3live P Sst σ q ρ)
    {S : ℝ} (hS : 0 ≤ S)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S) :
    ∀ j χ y, ∑ t ∈ Tt P Sst σ ρ D j χ, green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y ≤ S := by
  classical
  intro j χ y
  by_cases hχ : ρ.p j χ = 0
  · simp [Tt, hχ, hS]
  by_cases hy : y ∈ Sst
  · exact (piv_le_list P Sst σ q ρ D hq (hW3 j χ hχ).2.2 y).trans (hW1 j χ hχ y hy)
  · rw [piv_out P Sst σ ρ D hy]; exact hS

/-- **L14's `hpivS` from (W2).** -/
theorem hpivS_of_W2 (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hW3 : W3live P Sst σ q ρ)
    {S : ℝ} (hS : 0 ≤ S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S) :
    ∀ y, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ Tt P Sst σ ρ D j χ,
      green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y ≤ S := by
  classical
  intro y
  by_cases hy : y ∈ Sst
  · calc _ ≤ ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ z, gr G d Sst y z *
            Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) χ) z := by
          refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
          by_cases hχ : ρ.p j χ = 0
          · simp [hχ]
          · exact mul_le_mul_of_nonneg_left
              (piv_le_list P Sst σ q ρ D hq (hW3 j χ hχ).2.2 y) (ρ.nonneg j χ)
      _ = ∑ z, gr G d Sst y z * ∑ j, ∑ v, ρ.p j v *
            Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun χ _ => sum_congr rfl fun z _ => by ring
      _ ≤ S := hW2 y hy
  · have : ∀ j (χ : Word d (ℓ j)), ρ.p j χ * ∑ t ∈ Tt P Sst σ ρ D j χ,
        green (Geom.onSet G Sst) d (cstF P Sst σ D j χ t).x y = 0 := fun j χ => by
      rw [piv_out P Sst σ ρ D hy, mul_zero]
    simp only [this, sum_const_zero]
    exact hS

end CriticalCounting.Walks.Prop31.Wire9
