import CritFPTAS.SCArmsDefsPlan
import CritFPTAS.SCGreenFore
import CritFPTAS.sngreenN_barePath_wpre
import CritFPTAS.ScaleLemma1
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# SC-ARMS node [A4-E] `a4_erep` (obligation `scarms`, round 1)

Frozen statement: `A4EStmt` (`SCArmsDefsNodes.lean:169`, sha256 `273df4f6…bba8`); template
`SCArmsNodes.lean:67`. Plan signature (`scratch/scarms/plan/PlanSigs.lean:93`, sha256 `ad2b6cc6…d0af`):
`theorem a4_erep {d : ℕ} (hd : 2 ≤ d) (H_a4e_route : A4ERouteStmt d) : A4EStmt d`.
The `may_assume` binder `H_a4e_route` is the frozen sub-node statement [A4E-ROUTE] `A4ERouteStmt`
(`SCArmsDefsPlan.lean:268`, sha256 `805de1f5…49f8`), copied verbatim as `A4ERouteStmt d`.

Source (arms.md:64 with `CORRECTIONS.md` R-A4, W-J §3.2 P-J1): "Hence
`Σ_v w_v e(v) ≤ C Σ_I θ^I Σ_j P(the first repeat after j has relative index I | F_j)`, which is a
charge."

## Proof (constants: `θ, C_R` from [A4E-ROUTE]; `M = 1/(1−θ)`; `c = 1/(2M)`,
`C₁ = 1 + 1/(2M log 2)`, `C = C_R M`)

* **Per-departure charge.** `Y_s = Σ_{I ≤ |S|} θ^I 1{I = s + I'}` (`a4_erep_Y`, the discounted
  first-repeat indicators) and `a = fcast (|S|+1) Y` (`a4_erep_a`). By linearity of `condE`
  (`s1_condE_sum`, `s1_condE_smul`), `a_s = Σ_{I ≤ |S|} θ^I fcast (|S|+1) (lagIInd P I) s`
  (`a4_erep_a_eq`), the inner sum of [A4E-ROUTE].
* **Cost norm.** On each word at most one departure has a given repeat lag (`lagI_count`), so the
  rewards of one word add up to `≤ Σ_I θ^I ≤ M` (`a4_erep_Y_count`, `a4_erep_geom`), and
  `fcast_unifRem` gives `UnifRem P.bareLiveP a M`.
* **Charge.** `Z = 1 + cumSum P.bareLiveP a N` is a charge at rate `1/(2M)` (`isCharge_of_unifRem`).
* **Bound.** At a bare-live prefix `u = wpre w t`, [A4E-ROUTE] gives
  `eRepSum ≤ C_R Σ_{j ≤ t} a_j(wpre u j)`; `wpre u j = wpre w j` (`a4_erep_wpre_wpre`), the terms
  `j < t` are `≤ cumSum P.bareLiveP a N w` (`a4_erep_cumSum_ge`, all prefixes of a bare-live prefix are
  bare-live), and the term `j = t` is `≤ M` (`a4_erep_le_of_unifRem`: the one-step remaining sum at
  a live row is the row's own charge). Hence `eRepSum ≤ C_R (cumSum + M) ≤ C_R M Z`.

Reuse (exact names): `SCForest.isCharge_of_unifRem`, `SCForest.IsCharge`, `SCGreen.fcast`,
`SCGreen.fcast_unifRem`, `SCGreen.fcast_nonneg`, `SCGreen.lagIInd`, `SCGreen.lagI_count`,
`SCGreen.avgL_zero`, `SCGreen.wpre`, `SCGreen.preVal`, `SCGreen.barePath_wpre_self`,
`SCGreen.barePath_wpre_tail`, `DirectedProblem.bareLiveP`, `DirectedProblem.bareLive_closed`,
`s1_condE_sum`, `s1_condE_smul`, `s1_ext_self`, `remSum`, `cumSum`, `UnifRem`; Mathlib
`geom_sum_Ico_le_of_lt_one`, `Finset.range_eq_Ico`, `Fin.sum_univ_eq_sum_range`, `Finset.sum_comm`,
`Finset.sum_range_succ`. Adapted, not imported (node files are not importable, §11.2):
`SCForest.N.same_charged_wpre_wpre`, `same_charged_cumSum_ge` (`SCForestN_same_charged.lean`),
`SCForest.N.lagIInd_nonneg` (`SCForestCoreBase.lean`, not in this file's import closure), renamed with
the prefix `a4_erep_`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCArms
namespace N

open Finset SCGreen SCForest

section aux

variable {d : ℕ}

/-- Prefixes of prefixes (adapted from `SCForest.N.same_charged_wpre_wpre`). -/
lemma a4_erep_wpre_wpre {N t j : ℕ} (w : Word d N) (ht : t ≤ N) (hj : j ≤ t) :
    wpre (wpre w t ht) j hj = wpre w j (hj.trans ht) := by
  funext i
  simp only [wpre]
  congr 1
  apply Fin.ext
  simp only
  omega

open Classical in
/-- `Σ_{j < t} a(P_j) ≤ Σ_{s < N, P_s live} a(P_s)` at a live prefix `P_t`, `t ≤ N` (`a ≥ 0`)
(adapted from `SCForest.N.same_charged_cumSum_ge`). -/
lemma a4_erep_cumSum_ge (live : LiveP d)
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w) (a : Fn d)
    (ha : ∀ t w, 0 ≤ a t w) : ∀ (N : ℕ) (w : Word d N) (t : ℕ) (ht : t ≤ N),
      live t (wpre w t ht) → ∑ j ∈ range t, preVal a w j ≤ cumSum live a N w
  | 0, w, t, ht, _ => by
    obtain rfl : t = 0 := by omega
    simp [cumSum]
  | N + 1, w, t, ht, hlive => by
    have hpre : ∀ j, j ≤ N → preVal a w j = preVal a (Fin.tail w) j := fun j hj => by
      unfold preVal
      rw [dif_pos (by omega : j ≤ N + 1), dif_pos hj, barePath_wpre_tail w j (by omega) hj]
    have hcs : cumSum live a (N + 1) w = cumSum live a N (Fin.tail w) +
        if live N (Fin.tail w) then a N (Fin.tail w) else 0 := rfl
    have hnn : 0 ≤ (if live N (Fin.tail w) then a N (Fin.tail w) else 0) := by
      split_ifs
      · exact ha _ _
      · exact le_rfl
    rcases Nat.lt_or_ge t (N + 1) with hlt | hge
    · have ht' : t ≤ N := by omega
      rw [Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := a4_erep_cumSum_ge live hclosed a ha N (Fin.tail w) t ht'
        (by rwa [← barePath_wpre_tail w t ht ht'])
      rw [hcs]; linarith
    · obtain rfl : t = N + 1 := by omega
      rw [barePath_wpre_self w ht] at hlive
      have hlive' : live N (Fin.tail w) := hclosed N (Fin.tail w) (w 0) (by rwa [s1_ext_self])
      rw [Finset.sum_range_succ,
        Finset.sum_congr rfl fun j hj => hpre j (by have := Finset.mem_range.1 hj; omega)]
      have ih := a4_erep_cumSum_ge live hclosed a ha N (Fin.tail w) N le_rfl
        (by rwa [barePath_wpre_self])
      have hN : preVal a w N = a N (Fin.tail w) := by
        unfold preVal
        rw [dif_pos (by omega), barePath_wpre_tail w N (by omega) le_rfl, barePath_wpre_self]
      rw [hcs, if_pos hlive', hN]; linarith

/-- A uniform bound on the remaining sums bounds the charge of every live row: the one-step
remaining sum at a live row is the row's own charge. -/
lemma a4_erep_le_of_unifRem (live : LiveP d) (e : Fn d) (B : ℝ) (h : UnifRem live e B)
    (t : ℕ) (w : Word d t) (hw : live t w) : e t w ≤ B := by
  have h1 := h 1 t w
  simp only [remSum, if_pos hw] at h1
  rwa [avgL_zero, add_zero] at h1

/-- `Σ_{I < m} θ^I ≤ 1/(1−θ)` for `0 ≤ θ < 1`. -/
lemma a4_erep_geom {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m : ℕ) :
    ∑ I ∈ range m, θ ^ I ≤ 1 / (1 - θ) := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hθ0 hθ1
  rwa [← Finset.range_eq_Ico, pow_zero] at h

end aux

section bare

variable {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- The discounted first-repeat rewards `Y_s = Σ_{I ≤ |S|} θ^I 1{the first repeat after `s` has
relative index `I`}` (W-J §3.2 P-J1: "`C Σ_I θ^I Σ_j P(the first repeat after j has relative index
I | F_j)`"). -/
def a4_erep_Y (θ : ℝ) : ℕ → Fn d :=
  fun s t w => ∑ I ∈ range (P.S.card + 1), θ ^ I * lagIInd P I s t w

/-- The per-departure charge `a_s = E[Y_s(P_{|S|+1}) | P_s]` (the forecast of `Y_s` at the final
horizon `|S|+1`, at which the bare walk has stopped). -/
def a4_erep_a (θ : ℝ) : Fn d :=
  fcast (P.S.card + 1) (a4_erep_Y P θ)

/-- The first-repeat indicators are nonnegative (adapted from `SCForest.N.lagIInd_nonneg`). -/
lemma a4_erep_lagIInd_nonneg (a j t : ℕ) (w : Word d t) : 0 ≤ lagIInd P a j t w := by
  unfold lagIInd
  split
  · split_ifs <;> norm_num
  · exact le_rfl

lemma a4_erep_Y_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (s t : ℕ) (w : Word d t) :
    0 ≤ a4_erep_Y P θ s t w :=
  Finset.sum_nonneg fun I _ => mul_nonneg (pow_nonneg hθ0 I) (a4_erep_lagIInd_nonneg P I s t w)

lemma a4_erep_a_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (t : ℕ) (w : Word d t) : 0 ≤ a4_erep_a P θ t w :=
  fcast_nonneg _ _ (a4_erep_Y_nonneg P hθ0) t w

/-- **Linearity**: `a_s = Σ_{I ≤ |S|} θ^I fcast (|S|+1) (lagIInd P I) s`, the inner sum of
[A4E-ROUTE]. -/
lemma a4_erep_a_eq (θ : ℝ) (s : ℕ) (w : Word d s) :
    a4_erep_a P θ s w =
      ∑ I ∈ range (P.S.card + 1), θ ^ I * fcast (P.S.card + 1) (lagIInd P I) s w := by
  unfold a4_erep_a fcast
  split_ifs with h
  · refine (s1_condE_sum (range (P.S.card + 1)) (fun I t w => θ ^ I * lagIInd P I s t w)
      (P.S.card + 1 - s) s w).trans (Finset.sum_congr rfl fun I _ => ?_)
    exact s1_condE_smul (θ ^ I) (lagIInd P I s) _ s w
  · simp

/-- On each word the rewards of all departures add up to `≤ Σ_I θ^I` (`lagI_count`: "on each
realized path each event can occur for at most one `j`"). -/
lemma a4_erep_Y_count {θ : ℝ} (hθ0 : 0 ≤ θ) (n : ℕ) (w : Word d n) :
    ∑ s ∈ range n, a4_erep_Y P θ s n w ≤ ∑ I ∈ range (P.S.card + 1), θ ^ I := by
  unfold a4_erep_Y
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.mul_sum]
  calc θ ^ I * ∑ s ∈ range n, lagIInd P I s n w ≤ θ ^ I * 1 :=
        mul_le_mul_of_nonneg_left (lagI_count P I n w) (pow_nonneg hθ0 I)
    _ = θ ^ I := mul_one _

/-- **Cost norm** `≤ 1/(1−θ)` (`fcast_unifRem`). -/
lemma a4_erep_unifRem (hd : 2 ≤ d) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    UnifRem P.bareLiveP (a4_erep_a P θ) (1 / (1 - θ)) := by
  have hK0 : (0 : ℝ) ≤ ∑ I ∈ range (P.S.card + 1), θ ^ I :=
    Finset.sum_nonneg fun I _ => pow_nonneg hθ0 I
  have hU := fcast_unifRem hd P.bareLiveP (P.S.card + 1) (a4_erep_Y P θ) (a4_erep_Y_nonneg P hθ0)
    hK0 (a4_erep_Y_count P hθ0 (P.S.card + 1))
  exact fun k t w => (hU k t w).trans (a4_erep_geom hθ0 hθ1 _)

end bare

/-- **[A4-E] `a4_erep`** (arms.md:64 with `CORRECTIONS.md` R-A4), from the frozen sub-node
[A4E-ROUTE] (`A4ERouteStmt`, `SCArmsDefsPlan.lean:268`, sha256 `805de1f5…49f8`). Source: "Hence
`Σ_v w_v e(v) ≤ C Σ_I θ^I Σ_j P(the first repeat after j has relative index I | F_j)`, which is a
charge." Constants: `M = 1/(1−θ)`, `c = 1/(2M)`, `C₁ = 1 + 1/(2M log 2)`, `C = C_R M`, all fixed by
the constants `C_R, θ` of [A4E-ROUTE] before the problem; charge `Z = 1 + cumSum P.bareLiveP a N`
with `a = a4_erep_a P θ`. -/
theorem a4_erep_proof {d : ℕ} (hd : 2 ≤ d) (H_a4e_route : A4ERouteStmt d) : A4EStmt d := by
  obtain ⟨Cr, θ, hCr, hθ0, hθ1, hR⟩ := H_a4e_route
  have h1θ : 0 < 1 - θ := by linarith
  have hM0 : 0 < 1 / (1 - θ) := by positivity
  have hM1 : 1 ≤ 1 / (1 - θ) := by
    rw [le_div_iff₀ h1θ]; linarith
  refine ⟨1 / (2 * (1 / (1 - θ))), 1 + 1 / (2 * (1 / (1 - θ)) * Real.log 2), Cr * (1 / (1 - θ)),
    by positivity, mul_nonneg hCr hM0.le, ?_⟩
  intro V _ _ P n _ N
  have ha0 := a4_erep_a_nonneg P hθ0
  have hU := a4_erep_unifRem P hd hθ0 hθ1
  have hZ := isCharge_of_unifRem P (a4_erep_a P θ) ha0 hM0 hU N n
  refine ⟨fun w => 1 + cumSum P.bareLiveP (a4_erep_a P θ) N w, hZ, ?_⟩
  intro w t ht hlive
  have hr := hR V P (wpre w t ht) hlive
  dsimp only at hr ⊢
  -- the right side of [A4E-ROUTE] is `Σ_{j ≤ t} a_j(P_j)`
  have hsum : (∑ j : Fin (t + 1), ∑ I ∈ range (P.S.card + 1),
      θ ^ I * fcast (P.S.card + 1) (lagIInd P I) j
        (wpre (wpre w t ht) j (Nat.lt_succ_iff.mp j.2))) =
      ∑ j ∈ range (t + 1), preVal (a4_erep_a P θ) w j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => preVal (a4_erep_a P θ) w j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ t := Nat.lt_succ_iff.mp j.2
    rw [← a4_erep_a_eq, a4_erep_wpre_wpre w ht hj]
    unfold preVal
    rw [dif_pos (hj.trans ht)]
  rw [hsum, Finset.sum_range_succ] at hr
  have h2 := a4_erep_cumSum_ge P.bareLiveP P.bareLive_closed (a4_erep_a P θ) ha0 N w t ht hlive
  have h3 : preVal (a4_erep_a P θ) w t ≤ 1 / (1 - θ) := by
    unfold preVal
    rw [dif_pos ht]
    exact a4_erep_le_of_unifRem _ _ _ hU t _ hlive
  have hcs : 0 ≤ cumSum P.bareLiveP (a4_erep_a P θ) N w := by linarith [hZ.1 w]
  have hfin : cumSum P.bareLiveP (a4_erep_a P θ) N w + 1 / (1 - θ) ≤
      1 / (1 - θ) * (1 + cumSum P.bareLiveP (a4_erep_a P θ) N w) := by nlinarith
  calc _ ≤ _ := hr
    _ ≤ Cr * (cumSum P.bareLiveP (a4_erep_a P θ) N w + 1 / (1 - θ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCr
    _ ≤ Cr * (1 / (1 - θ) * (1 + cumSum P.bareLiveP (a4_erep_a P θ) N w)) :=
        mul_le_mul_of_nonneg_left hfin hCr
    _ = Cr * (1 / (1 - θ)) * (1 + cumSum P.bareLiveP (a4_erep_a P θ) N w) := by ring

set_option linter.unusedVariables false in
/-- The plan signature (`scratch/scarms/plan/PlanSigs.lean:93`), same type as `a4_erep_proof`. -/
theorem a4_erep {d : ℕ} (hd : 2 ≤ d)
    (H_a4e_route : A4ERouteStmt d) :
    A4EStmt d :=
  a4_erep_proof hd H_a4e_route

end N
end SCArms
end CritFPTAS
