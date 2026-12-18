import CriticalCounting.Walks.Prop31.Glue.LiftL6
import CriticalCounting.Walks.Prop31.Glue.Subtree
import CriticalCounting.Walks.Prop31.Sec8.Iface

/-!
# Glue/TrialSub: L8's subtree form of (eq:trial) from L6's `Trial` (B3 S8.0 + I-Trial)

Lane L12 (glue). Paper (§6, (eq:trial)):

> `Σ_p P(p) ‖(Ỹ^D_p − Y^D_p) u‖² ≤ β² ‖u‖²` for all directed starts and priors of cost `≤ V + 100P`

and B3 (S8.6, proof): "By S8.0, `Y^{D'}_{qr} = Y^{D' ∪ E_q}_r` as diagonal multipliers (tree rooted at
`v_q`; its prior contains the predecessor of `v_q`), hence equal lifts. I-Trial at the start `v_q`
with prior `D' ∪ E_q` …".

L8 consumes `Sec8.TrialSub Λ Y β`: for every sign, node `q` of the `d`-ary list tree, depth `n` and
`u`, `tS ⊥ (p ↦ ‖(Ỹ_p − Y_p)u‖²) q n ≤ β²‖u‖²` (relative weights `d^{-(|p|−|q|)}`). L6 supplies
`Sys.Trial` for its concrete instance `sysOf` (prefix trees of directed starts, weights
`Hist.mu = d^{-t}` on live words).

## Main statements
* `tS_false_eq` — the unstopped row sum is `Σ_{t<n} Σ_{r ∈ [d]^t} d^{-t} f(q ++ r)`.
* `Yfam P Dw st₀ D keep s` — the angle family `p ↦ Y^D_p` of a fixed prior `D` on the list tree
  of the start `st₀`, as real symbols on `𝒜_s`, set to `0` where `keep p = false` (the comparison
  cutoff; it must be hereditary).
* **`trialSub_sysOf`** — for L6's instance: if `Trial(s, V_b, β)` holds, `D` is admissible at the
  directed start `st₀`, `keep` is prefix-closed, and every kept live prefix `q` (reaching the state
  `sq`) has `b(D ∪ (S_* ∖ S(sq))) ≤ V_b + 100 S`, then `TrialSub (liftSysL6 …) (Yfam …) β`.

## What remains for the consumer (stated as hypotheses, not assumed globally)
* `hcost`: the cost of the prior enlarged by the emissions of a kept prefix (in the paper: the
  auxiliary cutoff keeps the list cost `≤ 3S`, and `b(D') + 3S ≤ V + 100S`; B3 §1.4 (H-range)).
* the identification of L8's comparison families (`CmpData.Y1/Y2`) with `Yfam` (and `keep` with
  the comparison stopping rule) is part of the §8 assembly.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Glue

open Transport Sec8 FC Lift Asg
open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale

/-! ### The unstopped row sum -/

lemma sum_fun_succ {d t : ℕ} (g : (Fin (t + 1) → Fin d) → ℝ) :
    ∑ r, g r = ∑ i, ∑ r' : Fin t → Fin d, g (Fin.cons i r') := by
  rw [← (Fin.consEquiv fun _ => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

lemma ofFn_cons {d t : ℕ} (i : Fin d) (r : Fin t → Fin d) :
    List.ofFn (Fin.cons i r : Fin (t + 1) → Fin d) = i :: List.ofFn r := by
  rw [List.ofFn_succ]; simp

/-- **Row sums of the unstopped tree** as weighted sums over words. -/
lemma tS_false_eq {d : ℕ} (f : List (Fin d) → ℝ) : ∀ (n : ℕ) (q : List (Fin d)),
    tS (fun _ => false) f q n =
      ∑ t ∈ range n, ∑ r : Fin t → Fin d, ((d : ℝ)⁻¹) ^ t * f (q ++ List.ofFn r)
  | 0, q => by simp [tS]
  | n + 1, q => by
    rw [tS_succ_of_not (fun _ => false) f rfl n, sum_range_succ']
    simp_rw [tS_false_eq f n]
    have h0 : ∑ r : Fin 0 → Fin d, ((d : ℝ)⁻¹) ^ 0 * f (q ++ List.ofFn r) = f q := by simp
    rw [h0, add_comm (f q)]
    congr 1
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_fun_succ]
    refine sum_congr rfl fun i _ => sum_congr rfl fun r' _ => ?_
    rw [ofFn_cons, pow_succ]
    simp only [List.append_assoc, List.singleton_append]
    ring

/-- `TrialSub` from a bound on every subtree sum. -/
theorem trialSub_of_dom {ι : Type*} [Fintype ι] {w : ι → ℝ} {d : ℕ} (Λ : LiftSys ι w)
    (Y : List (Fin d) → ι → ℝ) (β : ℝ)
    (h : ∀ σ q u n, ∑ t ∈ range n, ∑ r : Fin t → Fin d,
      ((d : ℝ)⁻¹) ^ t * nsq w (Λ.err σ (Y (q ++ List.ofFn r)) u) ≤ β ^ 2 * nsq w u) :
    TrialSub Λ Y β := by
  intro σ q n u
  rw [tS_false_eq]
  exact h σ q u n

lemma err_zero_apply {ι : Type*} [Fintype ι] {w : ι → ℝ} (Λ : LiftSys ι w) (σ : Bool)
    (u : ι → ℂ) : Λ.err σ (0 : ι → ℝ) u = 0 := by
  have h : cx (0 : ι → ℝ) = 0 := funext fun _ => by simp [cx]
  simp only [LiftSys.err, LiftSys.Lr, h, Λ.map_zero, LinearMap.sub_apply, LinearMap.zero_apply,
    dgL_apply]
  funext a; simp [dg]

/-! ### The angle family of L6's instance and its subtree form -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The angle family `p ↦ Y^D_p` of the prefix tree of `st₀` (list words), real symbols on
`𝒜_s`, cut off (set to `0`) where `keep p = false`. -/
def Yfam {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
    [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D : Finset V)
    (keep : List (Fin d) → Bool) (s : ℕ) : List (Fin d) → AsgS Ω s → ℝ :=
  fun p a => if keep p then angL P st₀ p (D ∪ U Dw a.1) else 0

section Fam

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : κ → Type*} [∀ j, DecidableEq (Ω j)]
  [∀ j, Fintype (Ω j)] (Dw : ∀ j, Ω j → Finset V) (st₀ : HState V d) (D : Finset V)
  (keep : List (Fin d) → Bool) (s : ℕ)

lemma Yfam_of_not_keep {p : List (Fin d)} (h : keep p = false) : Yfam P Dw st₀ D keep s p = 0 := by
  funext a; simp only [Yfam, h, Bool.false_eq_true, if_false, Pi.zero_apply]

lemma Yfam_append_of_none {q : List (Fin d)} (hq : runL P st₀ q = none) (r : List (Fin d)) :
    Yfam P Dw st₀ D keep s (q ++ r) = 0 := by
  funext a; simp only [Yfam, angL_of_none P hq, ite_self, Pi.zero_apply]

lemma Yfam_append_of_dead {q : List (Fin d)} {sq : HState V d} (hq : runL P st₀ q = some sq)
    {t : ℕ} {r : Fin t → Fin d} (hr : P.runF sq t r = none) :
    Yfam P Dw st₀ D keep s (q ++ List.ofFn r) = 0 := by
  funext a
  simp only [Yfam, angL_append_ofFn P hq, angAt_of_none P hr, ite_self, Pi.zero_apply]

/-- On a kept word live from the end `sq` of the prefix `q`, the family is the angle symbol of the
directed start `subStart` with prior `D ∪ E_q` (S8.0). -/
lemma Yfam_append_of_live (Sst : Finset V) {q : List (Fin d)} {sq : HState V d}
    (hq : runL P st₀ q = some sq) (hgq : P.Good sq) (hsub : sq.S ⊆ Sst) {u : V}
    (hu : P.nbr sq.x sq.inc = some u) {t : ℕ} {r : Fin t → Fin d}
    (hlive : (P.runF sq t r).isSome) (hk : keep (q ++ List.ofFn r) = true) :
    Yfam P Dw st₀ D keep s (q ++ List.ofFn r) =
      fun a => angAt P (subStart Sst sq u) ⟨t, r⟩ ((D ∪ (Sst \ sq.S)) ∪ U Dw a.1) := by
  funext a
  simp only [Yfam, hk, if_true, angL_append_ofFn P hq]
  exact (angAt_subStart P hgq hsub hu hlive D _).2

end Fam

/-- Sums over the words of a subtree are dominated by the sum over the prefix tree of a good
start, when every term is dominated by a nonnegative tree term on live words and by `0` on dead
words. -/
lemma sum_words_le {stq : HState V d} (hgood : P.Good stq) (F : Lift.Pref d → ℝ)
    (hF0 : ∀ p, 0 ≤ F p) (n : ℕ) (g : (t : ℕ) → (Fin t → Fin d) → ℝ)
    (hg : ∀ t r, g t r ≤ if (P.runF stq t r).isSome then F ⟨t, r⟩ else 0) :
    ∑ t ∈ range n, ∑ r : Fin t → Fin d, g t r ≤ ∑ p ∈ prefTree P stq, F p := by
  calc ∑ t ∈ range n, ∑ r : Fin t → Fin d, g t r
      ≤ ∑ t ∈ range n, ∑ r : Fin t → Fin d,
          (if (P.runF stq t r).isSome then F ⟨t, r⟩ else 0) :=
        sum_le_sum fun t _ => sum_le_sum fun r _ => hg t r
    _ = ∑ p ∈ (range n).sigma (fun t => (univ : Finset (Fin t → Fin d))),
          (if (P.runF stq p.1 p.2).isSome then F p else 0) := by rw [Finset.sum_sigma]
    _ = ∑ p ∈ ((range n).sigma (fun t => (univ : Finset (Fin t → Fin d)))).filter
          (fun p : Lift.Pref d => (P.runF stq p.1 p.2).isSome), F p := (sum_filter _ _).symm
    _ ≤ ∑ p ∈ prefTree P stq, F p := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => hF0 p)
        obtain ⟨-, hpl⟩ := mem_filter.mp hp
        obtain ⟨t, r⟩ := p
        obtain ⟨s'', hs''⟩ := Option.isSome_iff_exists.mp hpl
        have hlt := P.runF_lt_card hgood hs''
        simp only [prefTree, mem_sigma, mem_range, mem_filter, mem_univ, true_and]
        refine ⟨?_, hpl⟩
        simp only at hlt ⊢
        omega

variable (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ} {σw : Fin m → Dart V d} {qw : Fin m → V}
  {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **L8's `TrialSub` for L6's instance** (B3 S8.0 + I-Trial). -/
theorem trialSub_sysOf {α S Vb β : ℝ} (hα : 0 < α) (s : ℕ)
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β) {st₀ : HState V d} {D : Finset V}
    (hD : (sysOf P Sst ℓ σw qw ρ).Adm st₀ D) (keep : List (Fin d) → Bool)
    (hkeep : ∀ q r, keep (q ++ r) = true → keep q = true)
    (hcost : ∀ q sq, keep q = true → runL P st₀ q = some sq →
      (sysOf P Sst ℓ σw qw ρ).Cst (D ∪ (Sst \ sq.S)) (Vb + 100 * S)) :
    TrialSub (liftSysL6 (rhoS_pos ρ) s hα)
      (Yfam P (sysOf P Sst ℓ σw qw ρ).Dw st₀ D keep s) β := by
  have hw0 : ∀ a, 0 ≤ piW (rhoS ρ) s a := fun a => (piW_pos (rhoS_pos ρ) s a).le
  refine trialSub_of_dom _ _ β fun σ q x n => ?_
  have hRHS : 0 ≤ β ^ 2 * nsq (piW (rhoS ρ) s) x := mul_nonneg (sq_nonneg β) (nsq_nonneg hw0 x)
  have hz : ∀ (Yp : AsgS (Supp ρ) s → ℝ), Yp = 0 →
      nsq (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err σ Yp x) = 0 := by
    intro Yp h; rw [h, err_zero_apply]; exact nsq_zero
  by_cases hk : keep q = true
  swap
  · refine le_of_eq_of_le (sum_eq_zero fun t _ => sum_eq_zero fun r _ => ?_) hRHS
    have hkr : keep (q ++ List.ofFn r) = false := by
      by_contra h; exact hk (hkeep q _ (by simpa using h))
    rw [hz _ (Yfam_of_not_keep P _ _ _ _ _ hkr), mul_zero]
  obtain ⟨⟨u₀, hdir₀, hu₀D⟩, hDq⟩ := hD
  rcases hq : runL P st₀ q with _ | sq
  · refine le_of_eq_of_le (sum_eq_zero fun t _ => sum_eq_zero fun r _ => ?_) hRHS
    rw [hz _ (Yfam_append_of_none P _ _ _ _ _ hq _), mul_zero]
  have hgood₀ := hdir₀.1
  have hgq := runL_good P hgood₀ hq
  have hS₀ : st₀.S ⊆ Sst := by rw [hdir₀.2.2]; exact erase_subset _ _
  have hsub : sq.S ⊆ Sst := (runL_subset P hq).trans hS₀
  obtain ⟨u, hu, huD⟩ : ∃ u, P.nbr sq.x sq.inc = some u ∧ u ∈ D ∪ (Sst \ sq.S) := by
    rcases runL_pred P hgood₀ hq with h | ⟨u, hu, hn⟩
    · subst h; exact ⟨u₀, hdir₀.2.1, mem_union_left _ hu₀D⟩
    · exact ⟨u, hn, mem_union_right _ (mem_sdiff.mpr ⟨hS₀ hu, hgq.2 u hn⟩)⟩
  have hdir := dirStart_subStart P hgq hsub hu
  have hAdm : (sysOf P Sst ℓ σw qw ρ).Adm (subStart Sst sq u) (D ∪ (Sst \ sq.S)) :=
    ⟨⟨u, hdir, huD⟩, fun j => mem_union_left _ (hDq j)⟩
  have htrial := trial_w s hα (sysOf P Sst ℓ σw qw ρ) (rhoS_pos ρ) hT (sgnOf σ)
    (subStart Sst sq u) (D ∪ (Sst \ sq.S)) hAdm (hcost q sq hk hq) x
  rw [sgnB_sgnOf] at htrial
  refine le_trans (sum_words_le P hdir.1 _ (fun p => mul_nonneg
    (Hist.mu_nonneg P _ p.1 p.2) (nsq_nonneg hw0 _)) n _ fun t r => ?_) htrial
  rcases hr : P.runF sq t r with _ | s'
  · rw [hz _ (Yfam_append_of_dead P _ _ _ _ _ hq hr), mul_zero]
    split_ifs
    · exact mul_nonneg (Hist.mu_nonneg P _ _ _) (nsq_nonneg hw0 _)
    · exact le_rfl
  have hlive : (P.runF sq t r).isSome := by rw [hr]; rfl
  have hlive' := (angAt_subStart P hgq hsub hu hlive ∅ ∅).1
  rw [if_pos hlive']
  by_cases hkr : keep (q ++ List.ofFn r) = true
  · rw [Yfam_append_of_live P _ _ _ _ _ Sst hq hgq hsub hu hlive hkr]
    apply le_of_eq
    congr 1
    show _ = Hist.mu P (subStart Sst sq u) t r
    rw [Hist.mu, if_pos hlive']
  · rw [hz _ (Yfam_of_not_keep P _ _ _ _ _ (by simpa using hkr)), mul_zero]
    exact mul_nonneg (Hist.mu_nonneg P _ _ _) (nsq_nonneg hw0 _)

end CriticalCounting.Walks.Prop31.Glue
