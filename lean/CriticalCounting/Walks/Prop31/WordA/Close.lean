import CriticalCounting.Walks.Prop31.Word.Defs
import CriticalCounting.Walks.Prop31.Lift.Sign
import CriticalCounting.Walks.Prop31.Geom.Words

/-!
# Walks Prop 3.1, lane L16: operator-norm closeness of lifted node angles (B4.0.1)

Paper (*Critical Ising and hard-core counting by compressing walks*, §6 (eq:trial) and §7
"Where the bounds apply"):

> `Σ_p P(p) ‖(Ỹ^D_p − Y^D_p) u‖² ≤ β² ‖u‖²` for all directed starts and priors of cost `≤ V + 100P`.

Blueprint B4.0.1 (Rep-1): "Apply (eq:trial) with directed start `y` and prior `D' = A`; keep only
the root prefix `p = ∅` (`P(∅) = 1`, `Y_∅^A = Y(y; A)`): `‖(Ỹ(y;A) − Y(y;A))u‖² ≤ β²‖u‖²` for every
`u`." With R-B4b MINOR 2 (the prior contains the initial predecessors `q_j`) and MINOR 1 (every
walk dies outside the current set `S_*`).

## Main statements
* `trial_root`: the root term of L6's `Trial` (concrete instance `sysOf`).
* `opClose_of_nrm2`: a weighted bound `‖(f̃ − f)u‖² ≤ β²‖u‖²` for all `u` is the operator-norm bound
  `‖liftCLM (simE σ) f − diag f‖ ≤ β` on `EuclideanSpace ℂ 𝒜_s` (L7's model).
* **`node_close`** (B4.0.1 at a residual node): for an `ω`-independent residual `R ⊆ S_*`, a site
  `z ∈ R` entered through a port whose neighbour `u` is not in `R`, all `q_j ∉ R`, and the prior
  `V ∖ R` of cost `≤ V_b + 100S`, the lifted angle `a ↦ Y(z; R ∖ U(a))` is within `β` of its
  diagonal in operator norm (both signs). `node_close'` covers every optional site (the angle is
  `0` at a missing or deleted site).
* `accLe_compl`: the cost of `V ∖ R` equals the cost of `S_* ∖ R` (`G_{S_*}` vanishes outside `S_*`).

## Deviations
The prior used for the node is the full complement `V ∖ R` of the residual (it contains the
predecessor of the site, every `q_j`, and everything outside `S_*`); its cost is the cost of
`S_* ∖ R`. This is the paper's prior `D ∪ E_p ∪ D_{<t} ∪ …` up to vertices outside `S_*`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.FC

/-! ### From weighted bounds to operator-norm closeness -/

section Op

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

/-- A weighted closeness bound for all inputs is an operator-norm bound in L7's model. -/
theorem opClose_of_nrm2 {ρ : ∀ j, Ω j → ℝ} (hρ : ∀ j ω, 0 < ρ j ω) (s : ℕ) {α : ℝ} (hα : 0 < α)
    (sg : Sgn) (f : Asg Ω → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ u, nrm2 ρ s (fun a => lift ρ α s sg f u a - mulF f u a) ≤ β ^ 2 * nrm2 ρ s u) :
    ‖liftCLM (simE hρ s hα sg) (fun a : AsgS Ω s => f a.1) - diagCLM (fun a : AsgS Ω s => f a.1)‖
      ≤ β := by
  refine opNorm_le_of_nrm2 hρ (F := fun u => fun a => lift ρ α s sg f u a - mulF f u a)
    (fun u => ?_) hβ hf
  set_option linter.deprecated false in
  rw [ContinuousLinearMap.sub_apply, liftCLM_simE, diagCLM_toE, ← toE_sub]
  rfl

/-- Constants are lifted exactly. -/
lemma close_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Ψ : EuclideanSpace ℂ κ ≃L[ℂ] EuclideanSpace ℂ κ) (c : ℂ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖liftCLM Ψ (fun _ : κ => c) - diagCLM (fun _ : κ => c)‖ ≤ β := by
  rw [liftCLM_const, diagCLM_const, sub_self, norm_zero]
  exact hβ

end Op

/-! ### The root term of (eq:trial) -/

section Root

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σw : Fin m → Dart V d) (qw : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- The angle of a directed start with prior `D`, as a function of the assignment. -/
def rootAng (st : HState V d) (D : Finset V) : Asg (Supp ρ) → ℂ := fun a =>
  (hcAngle G (lamC d) (st.S \ (D ∪ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a)) st.x : ℂ)

lemma root_mem_prefTree (st : HState V d) : (⟨0, Fin.elim0⟩ : Pref d) ∈ prefTree P st := by
  simp only [prefTree, mem_sigma, mem_range, mem_filter, mem_univ, true_and]
  exact ⟨by omega, rfl⟩

lemma Y_root_eq (st : HState V d) (D : Finset V) :
    (sysOf P Sst ℓ σw qw ρ).Y st ⟨0, Fin.elim0⟩ D = rootAng P Sst σw qw ρ st D := by
  funext a
  simp only [Sys.Y, priorFn, rootAng, sysOf, angAt]
  rw [show P.runF st 0 Fin.elim0 = some st from rfl]

/-- **The root term of `Trial`**: `‖(Ỹ(st; D) − Y(st; D)) u‖² ≤ β² ‖u‖²`. -/
theorem trial_root {α S Vb β : ℝ} {s : ℕ} (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β)
    (sg : Sgn) (st : HState V d) (D : Finset V) (hA : (sysOf P Sst ℓ σw qw ρ).Adm st D)
    (hC : (sysOf P Sst ℓ σw qw ρ).Cst D (Vb + 100 * S)) (u : Asg (Supp ρ) → ℂ) :
    nrm2 (rhoS ρ) s (fun a => lift (rhoS ρ) α s sg (rootAng P Sst σw qw ρ st D) u a -
      mulF (rootAng P Sst σw qw ρ st D) u a) ≤ β ^ 2 * nrm2 (rhoS ρ) s u := by
  have h := hT sg st D hA hC u
  have hmem := root_mem_prefTree P st
  have hnn : ∀ p ∈ prefTree P st, 0 ≤ (sysOf P Sst ℓ σw qw ρ).P st p *
      nrm2 (sysOf P Sst ℓ σw qw ρ).ρ s (fun a =>
        lift (sysOf P Sst ℓ σw qw ρ).ρ α s sg ((sysOf P Sst ℓ σw qw ρ).Y st p D) u a -
          mulF ((sysOf P Sst ℓ σw qw ρ).Y st p D) u a) := fun p _ =>
    mul_nonneg (Hist.mu_nonneg P st p.1 p.2) (nrm2_nonneg (rhoS_pos ρ) s _)
  have h1 := (single_le_sum hnn hmem).trans h
  simp only [sysOf] at h1
  rw [Hist.mu_zero, one_mul] at h1
  have hY := Y_root_eq P Sst σw qw ρ st D
  simp only [sysOf] at hY
  rw [hY] at h1
  exact h1

/-- The cost of `V ∖ R` is the cost of `S_* ∖ R`. -/
lemma accLe_compl {R : Finset V} {c : ℝ} (h : AccLe G d Sst (indS (Sst \ R)) c) :
    AccLe G d Sst (indS (univ \ R)) c := by
  intro x hx
  refine le_of_eq_of_le (sum_congr rfl fun z _ => ?_) (h x hx)
  by_cases hz : z ∈ Sst
  · congr 1
    simp [indS, hz]
  · have hxz : x ≠ z := fun e => hz (e ▸ hx)
    have h0 : gr G d Sst x z = 0 := by
      unfold gr
      convert Geom.green_onSet_out (G := G) (d := d) hz hxz
    rw [h0, zero_mul, zero_mul]

lemma node_sets {R U : Finset V} {u : V} (hRS : R ⊆ Sst) (huR : u ∉ R) :
    (Sst.erase u) \ ((univ \ R) ∪ U) = R \ U := by
  ext x
  simp only [mem_sdiff, mem_erase, mem_union, mem_univ, true_and, not_or, not_not]
  constructor
  · rintro ⟨⟨-, -⟩, hxR, hxU⟩; exact ⟨hxR, hxU⟩
  · rintro ⟨hxR, hxU⟩
    exact ⟨⟨fun e => huR (e ▸ hxR), hRS hxR⟩, hxR, hxU⟩

/-- **B4.0.1 at a residual node.** -/
theorem node_close {α S Vb β : ℝ} {s : ℕ} (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β)
    (hα : 0 < α) (hβ : 0 ≤ β) (sg : Sgn) {R : Finset V} {z u : V} {ι : Fin (d + 1)}
    (hRS : R ⊆ Sst) (hz : z ∈ R) (hnb : P.nbr z ι = some u) (huR : u ∉ R)
    (hq : ∀ j, qw j ∉ R) (hcost : AccLe G d Sst (indS (Sst \ R)) (Vb + 100 * S)) :
    ‖liftCLM (simE (rhoS_pos ρ) s hα sg)
        (fun a : AsgS (Supp ρ) s => (hcAngle G (lamC d)
          (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) z : ℂ)) -
      diagCLM (fun a : AsgS (Supp ρ) s => (hcAngle G (lamC d)
          (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) z : ℂ))‖ ≤ β := by
  set st : HState V d := ⟨Sst.erase u, z, ι⟩
  have hzS : z ∈ Sst := hRS hz
  have hzu : z ≠ u := fun e => huR (e ▸ hz)
  have hdir : DirStart P Sst st u := by
    refine ⟨⟨mem_erase.2 ⟨hzu, hzS⟩, fun u' hu' => ?_⟩, hnb, rfl⟩
    have : u' = u := Option.some_injective _ (hu'.symm.trans hnb)
    subst this
    exact notMem_erase u' Sst
  have hA : (sysOf P Sst ℓ σw qw ρ).Adm st (univ \ R) :=
    ⟨⟨u, hdir, mem_sdiff.2 ⟨mem_univ _, huR⟩⟩, fun j => mem_sdiff.2 ⟨mem_univ _, hq j⟩⟩
  have hC : (sysOf P Sst ℓ σw qw ρ).Cst (univ \ R) (Vb + 100 * S) :=
    accLe_compl Sst hcost
  have h := trial_root P Sst σw qw ρ hT sg st (univ \ R) hA hC
  have hf : rootAng P Sst σw qw ρ st (univ \ R) = fun a =>
      (hcAngle G (lamC d) (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) z : ℂ) := by
    funext a
    simp only [rootAng, st]
    rw [node_sets Sst hRS huR]
  rw [hf] at h
  exact opClose_of_nrm2 (rhoS_pos ρ) s hα sg
    (fun a => (hcAngle G (lamC d) (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a) z : ℂ)) hβ h

/-- **B4.0.1 at an optional site** (angle `0` at a missing or deleted site): `angO`. -/
theorem node_close' {α S Vb β : ℝ} {s : ℕ} (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β)
    (hα : 0 < α) (hβ : 0 ≤ β) (sg : Sgn) {R : Finset V} {y : Option V}
    (hRS : R ⊆ Sst) (hq : ∀ j, qw j ∉ R)
    (hpred : ∀ z, y = some z → z ∈ R → ∃ ι u, P.nbr z ι = some u ∧ u ∉ R)
    (hcost : AccLe G d Sst (indS (Sst \ R)) (Vb + 100 * S)) :
    ‖liftCLM (simE (rhoS_pos ρ) s hα sg)
        (fun a : AsgS (Supp ρ) s => (Word.angO G d (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) y : ℂ)) -
      diagCLM (fun a : AsgS (Supp ρ) s =>
        (Word.angO G d (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) y : ℂ))‖ ≤ β := by
  rcases y with _ | z
  · simp only [Word.angO, Complex.ofReal_zero]
    exact close_const _ 0 hβ
  · by_cases hz : z ∈ R
    · obtain ⟨ι, u, hnb, huR⟩ := hpred z rfl hz
      exact node_close P Sst σw qw ρ hT hα hβ sg hRS hz hnb huR hq hcost
    · have h0 : ∀ a : AsgS (Supp ρ) s,
          (Word.angO G d (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) (some z) : ℂ) = 0 := by
        intro a
        simp only [Word.angO]
        rw [hcAngle_of_not_mem (fun h => hz (mem_sdiff.1 h).1), Complex.ofReal_zero]
      simp only [h0]
      exact close_const _ 0 hβ

end Root

end CriticalCounting.Walks.Prop31.WordA
