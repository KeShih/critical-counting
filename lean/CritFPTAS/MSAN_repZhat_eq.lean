import CritFPTAS.MSADefs

/-!
# MS-A node N2 `repZhat_eq` (proof, assuming N1 `eta_inj`)

Frozen statement: `MSANodes.lean` (N2). On the run at `ε`, the selectors `selI`/`selC` see
`η = c.etaLT d n ε` resp. `c.etaCT d n ε` and the run's tables; by N1 the recovered accuracy is
`ε`, so they return the run's own enumerations, and the two runs agree step by step.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.MSA.N

open Finset
open CritFPTAS.MSA

section

variable {d : ℕ}

/-- Transport of an enumeration along an equality of accuracies. -/
theorem cast_enum_eq {V : Type} [DecidableEq V] {F : ℚ → ℕ → TabE V d} (ε ε' : ℚ) (t : ℕ)
    (hE : (fun t => (F ε t).tab) = fun t => (F ε' t).tab) (h : ε' = ε) :
    cast (congrArg (fun f : ℕ → PublicTable V d => KEnum.SuppEnum (f t)) hE.symm) (F ε' t).enum =
      (F ε t).enum := by
  subst h
  rfl

theorem cast_enum_eq' {V : Type} [DecidableEq V] {F : ℚ → TabE V d} (ε ε' : ℚ)
    (hE : (F ε).tab = (F ε').tab) (h : ε' = ε) :
    cast (congrArg KEnum.SuppEnum hE.symm) (F ε').enum = (F ε).enum := by
  subst h
  rfl

variable (H1 : ∀ {d : ℕ} (hd : 2 ≤ d) (c : AlgConsts) (hKop : 1 ≤ c.Kop) (hKb : 1 ≤ c.Kb)
    (n : ℕ) {ε₁ ε₂ : ℚ} (h₁ : 0 < ε₁) (h₁' : ε₁ ≤ 1) (h₂ : 0 < ε₂) (h₂' : ε₂ ≤ 1),
    (c.etaLT d n ε₁ = c.etaLT d n ε₂ → ε₁ = ε₂) ∧
      (c.etaCT d n ε₁ = c.etaCT d n ε₂ → ε₁ = ε₂))
include H1

/-- On the run, the contact selector returns the run's enumerations. -/
theorem selI_run (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop) (hKb : 1 ≤ K.c.Kb)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ε : ℚ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    selI T K V P (fun t => (runTabs T K V P (Fintype.card V) ε t).tab)
        (K.c.etaLT d (Fintype.card V) ε) =
      fun t => (runTabs T K V P (Fintype.card V) ε t).enum := by
  classical
  have hex : ∃ ε' : ℚ, 0 < ε' ∧ ε' ≤ 1 ∧
      K.c.etaLT d (Fintype.card V) ε = K.c.etaLT d (Fintype.card V) ε' ∧
      (fun t => (runTabs T K V P (Fintype.card V) ε t).tab) =
        fun t => (runTabs T K V P (Fintype.card V) ε' t).tab := ⟨ε, hε, hε1, rfl, rfl⟩
  unfold selI
  rw [dif_pos hex]
  funext t
  have hch := hex.choose_spec
  have heq : hex.choose = ε :=
    ((H1 K.hd K.c hKop hKb (Fintype.card V) hch.1 hch.2.1 hε hε1).1 hch.2.2.1.symm)
  exact cast_enum_eq (F := fun e t => runTabs T K V P (Fintype.card V) e t) ε hex.choose t
    hch.2.2.2 heq

/-- On the run, the compression selector returns the run's enumeration. -/
theorem selC_run (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop) (hKb : 1 ≤ K.c.Kb)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (ε : ℚ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (t : ℕ) :
    selC T K V P (runTabs T K V P (Fintype.card V) ε t).tab t (K.c.etaCT d (Fintype.card V) ε) =
      (runTabs T K V P (Fintype.card V) ε t).enum := by
  classical
  have hex : ∃ ε' : ℚ, 0 < ε' ∧ ε' ≤ 1 ∧
      K.c.etaCT d (Fintype.card V) ε = K.c.etaCT d (Fintype.card V) ε' ∧
      (runTabs T K V P (Fintype.card V) ε t).tab =
        (runTabs T K V P (Fintype.card V) ε' t).tab := ⟨ε, hε, hε1, rfl, rfl⟩
  unfold selC
  rw [dif_pos hex]
  have hch := hex.choose_spec
  have heq : hex.choose = ε :=
    ((H1 K.hd K.c hKop hKb (Fintype.card V) hch.1 hch.2.1 hε hε1).2 hch.2.2.1.symm)
  exact cast_enum_eq' (F := fun e => runTabs T K V P (Fintype.card V) e t) ε hex.choose
    hch.2.2.2 heq

theorem repZhat_eq (T : TabFamE d) (K : MSAConsts d) (hKop : 1 ≤ K.c.Kop)
    (hKb : 1 ≤ K.c.Kb) (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
    (ε : ℚ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    repZhatE T K V P (Fintype.card V) ε =
      repZhatT K.c (tabsH T K.tp) DampQ.dampQ (compressP T K) LOPerc.lmoPerc (contactP T K) V P
        (Fintype.card V) ε := by
  set n := Fintype.card V with hn
  have htabs : (tabsH T K.tp P (DampQ.dampQ V P n) n (K.c.s d n ε : ℝ)) =
      fun t => (runTabs T K V P n ε t).tab := by
    funext t
    exact tabsH_cast T K.tp P _ n _ t
  have hI := selI_run H1 T K hKop hKb V P ε hε hε1
  have hC := fun t => selC_run H1 T K hKop hKb V P ε hε hε1 t
  rw [← hn] at hI hC
  have key : ∀ j, repIterE (CompC.compressQS K.p) LOPerc.lmoPerc
      (ContactAsm.contactQE K.hd K.tab K.p) V P (fun t => (runTabs T K V P n ε t).tab)
      (fun t => (runTabs T K V P n ε t).enum) n (K.c.R d n ε) (K.c.gamma d n ε)
      (K.c.etaLT d n ε) (K.c.etaCT d n ε) j =
    repIterT (compressP T K) LOPerc.lmoPerc (contactP T K) V P
      (fun t => (runTabs T K V P n ε t).tab) n (K.c.R d n ε) (K.c.gamma d n ε)
      (K.c.etaLT d n ε) (K.c.etaCT d n ε) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [repIterE, repIterT]
      rw [ih]
      unfold repStepE repStepT compressPairE compressPairT linPairE linPairT
      simp only [contactP, compressP, hI, hC]
  unfold repZhatE repZhatT
  beta_reduce
  rw [htabs, key]

end

end CritFPTAS.MSA.N
