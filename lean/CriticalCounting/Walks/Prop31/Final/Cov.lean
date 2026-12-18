import CriticalCounting.Walks.Prop31.Word.All
import CriticalCounting.Walks.Prop31.Final.Loc

/-!
# Walks Prop 3.1, lane L18 (Final): the mask coverage `s̄` from the word data

Paper (§6, (eq:J): `‖J̃_z − J_z‖ ≲ α√s̄(z)`, `s̄ = Σ_j 𝔼 A_j`) and B4 I2, I12 (O4 (iv):
`b(s̄) ≤ S`). The coverage of a vertex by the erasures of the word types is dominated by the
expected neighbourhood list `s̄` of Proposition 6.1's (W2); `b(s̄) ≤ S` gives `s̄(z) ≤ S` on
`S_*` (the diagonal of the Green function is `≥ 1`).

## Main statements
* `sbarW` (the (W2) list), `cov_le_sbarW` (coverage `≤ s̄`), `sbarW_le` (`s̄(z) ≤ S` on `S_*`),
  `green_sbarW_le` (`Σ_z G_{S_*}(x,z) s̄(z) ≤ S` on `S_*`), `one_le_gr_self`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- The expected neighbourhood list of the word types (Proposition 6.1's (W2) list). -/
def sbarW (z : V) : ℝ :=
  ∑ j, ∑ v, ρ.p j v * Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z

lemma sbarW_nonneg (z : V) : 0 ≤ sbarW P σ q ρ z :=
  sum_nonneg fun j _ => sum_nonneg fun v _ => mul_nonneg (ρ.nonneg j v) (by
    unfold Geom.nbW; positivity)

/-- **Coverage `≤ s̄`.** -/
lemma cov_le_sbarW (Sst : Finset V) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j))
    (hlive : ∀ j v, ρ.p j v ≠ 0 →
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) (z : V) :
    ∑ j, ∑ ω, rhoS ρ j ω * (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) ≤
      sbarW P σ q ρ z := by
  unfold sbarW
  refine sum_le_sum fun j _ => ?_
  have e : ∑ ω : Supp ρ j, rhoS ρ j ω * (if z ∈ (sysOf P Sst ℓ σ q ρ).Dw j ω then 1 else 0) =
      ∑ ω : Supp ρ j, ρ.p j ω.1 * indS (wErase P (some (σ j)) ω.1) z := by
    refine sum_congr rfl fun ω _ => ?_
    simp only [rhoS, sysOf, WS, indS]
    congr 1
  rw [e]
  have e2 := Word.sum_supp_eq (ρ.p j) (fun v => indS (wErase P (some (σ j)) v) z)
  rw [e2]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : ρ.p j v = 0
  · simp [hv]
  refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg j v)
  have hL := (runF_isSome_iff P _ (σ j).1 (σ j).2 v).1 (hlive j v hv)
  rw [nbW_nomPath_eq P (hq j) (Live.drt_isSome P hL _)]
  exact indS_wErase_le P (σ j) v z

lemma one_le_gr_self (Sst : Finset V) (z : V) : 1 ≤ gr G d Sst z z := by
  unfold gr green
  have h0 : 0 ∈ range (Fintype.card V) := mem_range.2 (Fintype.card_pos_iff.2 ⟨z⟩)
  calc (1 : ℝ) = greenJ (Geom.onSet G Sst) d 0 z z := (Word.greenJ_zero_self _ _).symm
    _ ≤ _ := single_le_sum (f := fun j => greenJ (Geom.onSet G Sst) d j z z)
        (fun j _ => greenJ_nonneg _ _ _) h0

/-- **`s̄(z) ≤ S` on `S_*`** (from (W2)). -/
lemma sbarW_le {Sst : Finset V} {S : ℝ}
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S) {z : V} (hz : z ∈ Sst) :
    sbarW P σ q ρ z ≤ S := by
  refine le_trans ?_ (hW2 z hz)
  calc sbarW P σ q ρ z ≤ gr G d Sst z z * sbarW P σ q ρ z :=
        le_mul_of_one_le_left (sbarW_nonneg P σ q ρ z) (one_le_gr_self Sst z)
    _ ≤ ∑ y, gr G d Sst z y * sbarW P σ q ρ y :=
        single_le_sum (f := fun y => gr G d Sst z y * sbarW P σ q ρ y)
          (fun y _ => mul_nonneg (gr_nonneg G d Sst z y) (sbarW_nonneg P σ q ρ y)) (mem_univ z)
    _ = _ := rfl

/-- `Σ_z G_{S_*}(x,z) s̄(z) ≤ S` on `S_*` (this is (W2)). -/
lemma green_sbarW_le {Sst : Finset V} {S : ℝ}
    (hW2 : AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
      Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) S) :
    ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbarW P σ q ρ z ≤ S :=
  fun x hx => hW2 x hx

end CriticalCounting.Walks.Prop31.Final
