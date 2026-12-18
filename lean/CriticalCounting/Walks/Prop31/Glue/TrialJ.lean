import CriticalCounting.Walks.Prop31.Glue.TrialSub
import CriticalCounting.Walks.Prop31.Lift.MaskTree

/-!
# Glue/TrialJ: L8's `TrialSub` for the mask family `J` from L6's prefix-sum bound (I-J)

Lane L12 (glue). Paper (§6, tex 495):

> The squared perturbations summed over prefixes with weights `P(p)` cost at most `C α² b(s̄)`.

B3 I-J and S8.7: the chord rows use the mask `J_p = 1[v_p ∈ U]` as an input; L8's `lemma81` takes
`hJ : TrialSub Λ J γ_J` ("I-J + expected visits ≤ Green"). L6 proves the prefix sum for one
directed start (`Lift.mask_prefix_sum`: `Σ_p P(p) ‖(J̃_{v_p} − J_{v_p}) u‖² ≤ 4α² (Σ_z G(x,z) s̄(z)) ‖u‖²`).
With the subtree embedding (`Glue/Subtree`) this gives the subtree form at every node.

## Main statements
* `maskS Dw D z s` (the real symbol `1[z ∈ D ∪ U(a)]` on `𝒜_s`), `mask_eq_maskS`.
* `Jfam P Dw st₀ D keep s`: the mask family on the list tree of `st₀` (`0` on dead or cut words).
* `runF_subStart_x`: a word live from the end state of a prefix ends at the same vertex from `subStart`.
* **`trialSub_mask`**: under L6's hypotheses (injective ports, coverage `Σ_j ℙ[z ∈ D_j] ≤ s̄(z)` and
  `α √s̄ ≤ 1` on `S_*`) and `Σ_z G_{S_*}(x,z) s̄(z) ≤ B` for `x ∈ S_*`, `4α²B ≤ γ_J²`:
  `TrialSub (liftSysL6 …) (Jfam …) γ_J`.

## Deviations
The mask includes the fixed prior (`1[z ∈ D ∪ U]`, L6's `mask`); `D = ∅` gives `1[z ∈ U]`.
`keep` needs no heredity here.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC Lift Asg
open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale
open CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

section Fam

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)]

/-- The real mask symbol `1[z ∈ D ∪ U(a)]` on `𝒜_s`. -/
def maskS (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) (s : ℕ) : AsgS Ω s → ℝ :=
  fun a => if z ∈ D ∪ U Dw a.1 then 1 else 0

lemma mask_eq_maskS (Dw : ∀ j, Ω j → Finset V) (D : Finset V) (z : V) (s : ℕ) (a : AsgS Ω s) :
    mask Dw D z a.1 = (maskS Dw D z s a : ℂ) := by
  unfold mask priorFn ind1 maskS; split_ifs <;> simp

/-- The mask family `p ↦ J_p` on the list tree of `st₀` (`0` on dead or cut words). -/
def Jfam (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D : Finset V)
    (keep : List (Fin d) → Bool) (s : ℕ) : List (Fin d) → AsgS Ω s → ℝ :=
  fun p => if keep p then
    (match runL P st₀ p with
     | none => 0
     | some s' => maskS Dw D s'.x s) else 0

end Fam

lemma runF_subStart_x {Sst : Finset V} {sq : HState V d} (hgood : P.Good sq) (hsub : sq.S ⊆ Sst)
    {u : V} (hu : P.nbr sq.x sq.inc = some u) {t : ℕ} {r : Fin t → Fin d}
    (hlive : (P.runF sq t r).isSome) :
    (P.runF (subStart Sst sq u) t r).map HState.x = (P.runF sq t r).map HState.x := by
  have hun : u ∉ sq.S := hgood.2 u hu
  have hS : sq.S ⊆ Sst.erase u := fun y hy =>
    mem_erase.mpr ⟨fun h => hun (h ▸ hy), hsub hy⟩
  have hsq : sq = ⟨sq.S, sq.x, sq.inc⟩ := rfl
  have hL : Live P sq.S (some (sq.x, sq.inc)) r := by
    rw [hsq] at hlive; exact (runF_isSome_iff P _ _ _ r).1 hlive
  have hL' : Live P (Sst.erase u) (some (sq.x, sq.inc)) r := hL.mono P hS
  have e1 := runF_of_live P hL
  have e2 := runF_of_live P hL'
  rw [← hsq] at e1
  have e2' : P.runF (subStart Sst sq u) t r = _ := e2
  rw [e1, e2', Option.map_map, Option.map_map]
  rfl

/-- **L8's `TrialSub` for the mask family** (I-J + subtree embedding). -/
theorem trialSub_mask (hinj : PortInj P) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
    {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
    {α : ℝ} (hα : 0 < α) (s : ℕ) {st₀ : HState V d} {u₀ : V} (h₀ : DirStart P Sst st₀ u₀)
    (D : Finset V) (keep : List (Fin d) → Bool) (sbar : V → ℝ) (hs0 : ∀ z, 0 ≤ sbar z)
    (hcov : ∀ z ∈ Sst, ∑ j, ∑ ω, rhoS ρ j ω *
      (if z ∈ (sysOf P Sst ℓ σw qw ρ).Dw j ω then 1 else 0) ≤ sbar z)
    (hsmall : ∀ z ∈ Sst, α * √(sbar z) ≤ 1) {B : ℝ}
    (hB : ∀ x ∈ Sst, ∑ z, green (Geom.onSet G Sst) d x z * sbar z ≤ B) {γJ : ℝ}
    (hγJ : 4 * α ^ 2 * B ≤ γJ ^ 2) :
    TrialSub (liftSysL6 (rhoS_pos ρ) s hα) (Jfam P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D keep s) γJ := by
  have hw0 : ∀ a, 0 ≤ piW (rhoS ρ) s a := fun a => (piW_pos (rhoS_pos ρ) s a).le
  refine trialSub_of_dom _ _ γJ fun σ q x n => ?_
  have hRHS : 0 ≤ γJ ^ 2 * nsq (piW (rhoS ρ) s) x := mul_nonneg (sq_nonneg _) (nsq_nonneg hw0 x)
  have hz : ∀ (Yp : AsgS (Supp ρ) s → ℝ), Yp = 0 →
      nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ Yp x) = 0 := by
    intro Yp h; rw [h, err_zero_apply]; exact nsq_zero
  rcases hq : runL P st₀ q with _ | sq
  · refine le_of_eq_of_le (sum_eq_zero fun t _ => sum_eq_zero fun r _ => ?_) hRHS
    rw [hz, mul_zero]
    have : runL P st₀ (q ++ List.ofFn r) = none := by rw [runL_append, hq]; rfl
    simp only [Jfam, this]; split_ifs <;> rfl
  have hgood₀ := h₀.1
  have hgq := runL_good P hgood₀ hq
  have hS₀ : st₀.S ⊆ Sst := by rw [h₀.2.2]; exact erase_subset _ _
  have hsub : sq.S ⊆ Sst := (runL_subset P hq).trans hS₀
  obtain ⟨u, hu⟩ : ∃ u, P.nbr sq.x sq.inc = some u := by
    rcases runL_pred P hgood₀ hq with h | ⟨u, _, hn⟩
    · subst h; exact ⟨u₀, h₀.2.1⟩
    · exact ⟨u, hn⟩
  have hdir := dirStart_subStart P hgq hsub hu
  set A := sysOf P Sst ℓ σw qw ρ with hA
  have hmask := mask_prefix_sum P hinj hdir hα s D sbar hs0 hcov hsmall (sgnOf σ) (extZ s x)
  have hxS : (subStart Sst sq u).x ∈ Sst := hsub hgq.1
  have hfin : 4 * α ^ 2 * (∑ z, green (Geom.onSet G Sst) d (subStart Sst sq u).x z * sbar z) *
      nrm2 (rhoS ρ) s (extZ s x) ≤ γJ ^ 2 * nsq (piW (rhoS ρ) s) x := by
    rw [nrm2_eq (rhoS_pos ρ), res_extZ]
    refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg hw0 x)
    exact (mul_le_mul_of_nonneg_left (hB _ hxS) (by positivity)).trans hγJ
  set F : Pref d → ℝ := fun p => Hist.mu P (subStart Sst sq u) p.1 p.2 *
    nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ
      (maskS A.Dw D (vEnd P (subStart Sst sq u) p) s) x) with hF
  have hEq : ∑ p ∈ prefTree P (subStart Sst sq u), F p =
      ∑ p ∈ prefTree P (subStart Sst sq u), Hist.mu P (subStart Sst sq u) p.1 p.2 *
        nrm2 (rhoS ρ) s (fun a =>
          lift (rhoS ρ) α s (sgnOf σ) (mask A.Dw D (vEnd P (subStart Sst sq u) p)) (extZ s x) a -
            mulF (mask A.Dw D (vEnd P (subStart Sst sq u) p)) (extZ s x) a) := by
    refine sum_congr rfl fun p _ => ?_
    rw [hF]
    rw [← nsq_err_eq (rhoS_pos ρ) s hα (sgnOf σ)
      (mask A.Dw D (vEnd P (subStart Sst sq u) p)) _ (mask_eq_maskS _ _ _ _), sgnB_sgnOf,
      res_extZ]
  have hstep : ∑ t ∈ range n, ∑ r : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t *
      nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ
        (Jfam P A.Dw st₀ D keep s (q ++ List.ofFn r)) x) ≤
      ∑ p ∈ prefTree P (subStart Sst sq u), F p := by
    refine sum_words_le P hdir.1 F
      (fun p => mul_nonneg (Hist.mu_nonneg P _ p.1 p.2) (nsq_nonneg hw0 _)) n _ fun t r => ?_
    rcases hr : P.runF sq t r with _ | s'
    · have : runL P st₀ (q ++ List.ofFn r) = none := by
        rw [runL_append, hq, Option.bind_some, runL_ofFn, hr]
      rw [hz, mul_zero]
      · split_ifs
        · exact mul_nonneg (Hist.mu_nonneg P _ _ _) (nsq_nonneg hw0 _)
        · exact le_rfl
      simp only [Jfam, this]; split_ifs <;> rfl
    have hlive : (P.runF sq t r).isSome := by rw [hr]; rfl
    have hlive' := (angAt_subStart P hgq hsub hu hlive ∅ ∅).1
    rw [if_pos hlive']
    have hrun : runL P st₀ (q ++ List.ofFn r) = some s' := by
      rw [runL_append, hq, Option.bind_some, runL_ofFn, hr]
    have hx := runF_subStart_x P hgq hsub hu hlive
    obtain ⟨s'', hs''⟩ := Option.isSome_iff_exists.mp hlive'
    rw [hs'', hr, Option.map_some, Option.map_some] at hx
    have hv : vEnd P (subStart Sst sq u) ⟨t, r⟩ = s'.x := by
      simp only [vEnd, hs'', Option.map_some, Option.getD_some]
      exact Option.some_injective _ hx
    by_cases hkr : keep (q ++ List.ofFn r) = true
    · have hJ : Jfam P A.Dw st₀ D keep s (q ++ List.ofFn r) =
          maskS A.Dw D (vEnd P (subStart Sst sq u) ⟨t, r⟩) s := by
        simp only [Jfam, hkr, if_true, hrun, hv]
      rw [hJ, hF]
      apply le_of_eq
      congr 1
      show _ = Hist.mu P (subStart Sst sq u) t r
      rw [Hist.mu, if_pos hlive']
    · rw [hz, mul_zero]
      · exact mul_nonneg (Hist.mu_nonneg P _ _ _) (nsq_nonneg hw0 _)
      simp only [Jfam]; rw [if_neg hkr]
  exact hstep.trans (hEq.le.trans (hmask.trans hfin))

end CriticalCounting.Walks.Prop31.Glue
