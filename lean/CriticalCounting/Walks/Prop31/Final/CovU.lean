import CriticalCounting.Walks.Prop31.Final.NuJ
import CriticalCounting.Walks.Prop31.WordA.Cost

/-!
# Walks Prop 3.1, lane L18 (Final): a uniform bound on the mask coverage

Paper (§6, (eq:J)) with B4 I12 (O4 (iv), `b(s̄) ≤ S`). The erasures `D_j(ω)` of a live word lie in
the closed neighbourhoods of its pivots, and the pivots lie in `S_*`. Hence the coverage of ANY
vertex `z` (also `z ∉ S_*`) is at most the sum of the pivot visits over `N[z] ∩ S_*`, each of
which is at most `s̄(y) ≤ S`:  `Σ_j ℙ[z ∈ D_j] ≤ (d+2) S` for every `z ∈ V`.
(Lane L17's `hAO_of` asks for a coverage bound `P_m` uniform in `z ∈ V`.)

## Main statements
* `piv_mem`: pivots of a live word are in `S_*`.
* **`covZ_le_uniform`**: `covZ z ≤ (d+2) S` for every `z`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- Pivots of a live word lie in `S_*`. -/
lemma piv_mem {j : Fin m} {χ : Word d (ℓ j)} (hx : (σ j).1 ∈ Sst)
    (hl : (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) χ).isSome) {t : ℕ} (ht : t < ℓ j) :
    ∃ a, Word.wPiv P (σ j) χ t = some a ∧ a ∈ Sst := by
  have hL := (runF_isSome_iff P _ (σ j).1 (σ j).2 χ).1 hl
  rcases t with _ | i
  · exact ⟨(σ j).1, by simp [Word.wPiv, Word.wDart], hx⟩
  · obtain ⟨y, hy, hyS, -⟩ := hL i (by omega)
    exact ⟨y.1, by simp [Word.wPiv, Word.wDart, hy], mem_of_mem_erase hyS⟩

lemma mem_nbhd_comm {a z : V} :
    z ∈ HardCore.Geometry.nbhd G a ↔ a ∈ HardCore.Geometry.nbhd G z := by
  simp only [HardCore.Geometry.nbhd, mem_insert, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- `1[z ∈ N[a]] ≤ Σ_{y ∈ N[z]} 1[y ∈ N[a]]` restricted to `y ∈ S_*`, for `a ∈ S_*`. -/
lemma nbO_le_sum (a z : V) (ha : a ∈ Sst) :
    nbO G (some a) z ≤ ∑ y ∈ (HardCore.Geometry.nbhd G z).filter (· ∈ Sst), nbO G (some a) y := by
  by_cases hz : z ∈ HardCore.Geometry.nbhd G a
  · have hmem : a ∈ (HardCore.Geometry.nbhd G z).filter (· ∈ Sst) :=
      mem_filter.2 ⟨mem_nbhd_comm.1 hz, ha⟩
    have h1 : nbO G (some a) a = 1 := by
      simp [nbO, indS, HardCore.Geometry.nbhd]
    have h2 : nbO G (some a) z ≤ 1 := by simp only [nbO, indS]; split_ifs; all_goals norm_num
    calc nbO G (some a) z ≤ nbO G (some a) a := by rw [h1]; exact h2
      _ ≤ _ := single_le_sum (f := fun y => nbO G (some a) y)
          (fun y _ => nbO_nonneg (G := G) _ _) hmem
  · have : nbO G (some a) z = 0 := by simp [nbO, indS, hz]
    rw [this]
    exact sum_nonneg fun y _ => nbO_nonneg (G := G) _ _

/-- **Uniform coverage**: `Σ_j ℙ[z ∈ D_j] ≤ (d+2) S` for every `z ∈ V`. -/
theorem covZ_le_uniform (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hW3 : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) {S : ℝ} (hS : 0 ≤ S)
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S) (z : V) :
    covZ P Sst σ q ρ z ≤ ((d : ℝ) + 2) * S := by
  set Nz := (HardCore.Geometry.nbhd G z).filter (· ∈ Sst)
  -- pivot lists
  have hpiv : ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ w : V,
      indS (wErase P (some (σ j)) χ) w ≤ ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) w :=
    fun j χ _ w => WordA.indS_erUp_le P (some (σ j)) χ (ℓ j) w
  have hstep : ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 →
      ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) z ≤
        ∑ y ∈ Nz, ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) y := by
    intro j χ hχ
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨a, ha, haS⟩ := piv_mem P Sst σ q (hW3 j χ hχ).1 (hW3 j χ hχ).2.2 (mem_range.1 ht)
    rw [ha]
    exact nbO_le_sum Sst a z haS
  -- the coverage of `y ∈ S_*`
  have hy : ∀ y ∈ Nz, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
      ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) y ≤ S := by
    intro y hyN
    have hyS : y ∈ Sst := (mem_filter.1 hyN).2
    refine (Word.hsbar_of_live P σ ρ Sst q hq (fun j v hv => (hW3 j v hv).2.2) y).trans ?_
    exact (le_of_eq rfl).trans (sbarW_le P σ q ρ hW2 hyS)
  calc covZ P Sst σ q ρ z
      ≤ ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) z := by
        unfold covZ
        refine sum_le_sum fun j _ => ?_
        have e : ∑ ω : Supp ρ j, rhoS ρ j ω *
            (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) =
            ∑ ω : Supp ρ j, ρ.p j ω.1 * indS (wErase P (some (σ j)) ω.1) z := by
          refine sum_congr rfl fun ω _ => ?_
          simp only [rhoS, sysOf, WS, indS]
          congr 1
        rw [e, Word.sum_supp_eq (ρ.p j) (fun v => indS (wErase P (some (σ j)) v) z)]
        refine sum_le_sum fun χ _ => ?_
        by_cases hχ : ρ.p j χ = 0
        · simp [hχ]
        · exact mul_le_mul_of_nonneg_left (hpiv j χ hχ z) (ρ.nonneg j χ)
    _ ≤ ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
          ∑ y ∈ Nz, ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) y := by
        refine sum_le_sum fun j _ => sum_le_sum fun χ _ => ?_
        by_cases hχ : ρ.p j χ = 0
        · simp [hχ]
        · exact mul_le_mul_of_nonneg_left (hstep j χ hχ) (ρ.nonneg j χ)
    _ = ∑ y ∈ Nz, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
          ∑ t ∈ range (ℓ j), nbO G (Word.wPiv P (σ j) χ t) y := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
    _ ≤ ∑ _y ∈ Nz, S := sum_le_sum hy
    _ = Nz.card * S := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((d : ℝ) + 2) * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        have h1 : Nz.card ≤ (HardCore.Geometry.nbhd G z).card := card_filter_le _ _
        have h2 := card_nbhd_le P z
        exact_mod_cast h1.trans h2

end CriticalCounting.Walks.Prop31.Final
