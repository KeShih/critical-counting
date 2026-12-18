import CriticalCounting.Walks.Prop31.Word.All
import CriticalCounting.Walks.Prop31.Away.All

/-!
# Walks Prop 3.1, lane L17 (Wire9): the `p`-independent continuation root (Rep-5)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.3, tex 830–836):

> For fixed `χ, t, γ` through `y`, apply (eq:join) to sum the squared responses over `p`. All
> earlier fresh and continuation erasures are fixed [...]

Blueprint B4.3.4 with Rep-5 (R-B4b): the sum over outer prefixes must be taken for a continuation
prefix fixed independently of `p`; the `p`-dependent stops are dropped as upper bounds. Lane L14
sums the continuation over the live words of the directed state
`cst = ⟨(S_* ∖ D) ∖ D_{<t}, a_t, inc_t⟩`; this file defines it on L13's objects and proves that
every continuation prefix before L13's stopping time `σ` (`Ctx.cSig`) of every context `ctxOf p j`
is live from it.

## Main statements
* `cst`, `qf` (the predecessor of `a_t`), `RootOK`, `Tt` (departures with a well-formed root; empty
  off the support of `ρ_j`, so that L14's pivot hypotheses only concern supported words).
* `nstep_pred`, `wDart_pred`: the incoming port of a nominal dart points back to the previous pivot,
  which is erased by the previous departure.
* `rootOK_of_oC`, `mem_Tt_of_oC`: an ordinary departure of any context `ctxOf p j` has a
  well-formed root.
* `live_of_lt_cSig`: continuation prefixes before `σ` are live from `cst` (input `hlive` of L14's
  `E_le_nodes`).

## Deviations
None (`cst` is L14's Rep-5 root verbatim; defaults are used only off `Tt`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Top

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### Predecessors of nominal darts -/

lemma nstep_pred {β β' : Dart V d} {k : Fin d} (h : nstep P (some β) k = some β') :
    P.nbr β'.1 β'.2 = some β.1 := by
  simp only [nstep, Sample.nom] at h
  rcases hn : P.nbr β.1 (β.2.succAbove k) with _ | u
  · rw [hn] at h; cases h
  · rw [hn] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    apply P.nbr_backPort
    have hadj : G.Adj β.1 u := (P.adj_iff _ _).2 ⟨_, hn⟩
    exact (P.adj_iff _ _).1 hadj.symm

/-- The dart after departure `t` points back to the pivot `a_t`, which is erased by departure `t`. -/
lemma wDart_pred (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) {t : ℕ} (ht : t < ℓ) {β : Dart V d}
    (h : wDart P σ₀ χ (t + 1) = some β) :
    ∃ β₀ : Dart V d, wDart P σ₀ χ t = some β₀ ∧ P.nbr β.1 β.2 = some β₀.1 ∧
      β₀.1 ∈ emit P σ₀ χ (t + 1) := by
  rw [wDart, drt_succ P _ χ ht] at h
  rcases h0 : drt P (some σ₀) χ t with _ | β₀
  · rw [h0] at h; cases h
  · rw [h0] at h
    refine ⟨β₀, h0, nstep_pred P h, ?_⟩
    rw [emit, mem_erUp]
    refine ⟨t, Nat.lt_succ_self t, ?_⟩
    rw [stepEr_of_lt P _ χ ht, h0]
    exact mem_er_self P β₀ _

/-! ### The root -/

section Root

variable {ℓ : ℕ}

/-- **Rep-5 root** of the continuation from departure `t`: `⟨(S_* ∖ D) ∖ D_{<t}, a_t, inc_t⟩`. -/
def cst (Sst D : Finset V) (σ₀ : Dart V d) (χ : Word d ℓ) (t : ℕ) : HState V d :=
  ⟨(Sst \ D) \ emit P σ₀ χ t, ((wDart P σ₀ χ t).map Prod.fst).getD σ₀.1,
    ((wDart P σ₀ χ t).map Prod.snd).getD σ₀.2⟩

/-- The predecessor of the root vertex (meaningful on `Tt`). -/
def qf (Sst D : Finset V) (σ₀ : Dart V d) (χ : Word d ℓ) (t : ℕ) : V :=
  (P.nbr (cst P Sst D σ₀ χ t).x (cst P Sst D σ₀ χ t).inc).getD (cst P Sst D σ₀ χ t).x

/-- A well-formed directed root: its vertex is alive and its predecessor is not. -/
def RootOK (st : HState V d) : Prop :=
  st.x ∈ st.S ∧ ∃ u, P.nbr st.x st.inc = some u ∧ u ∉ st.S

lemma cst_of_wDart {Sst D : Finset V} {σ₀ : Dart V d} {χ : Word d ℓ} {t : ℕ} {β : Dart V d}
    (h : wDart P σ₀ χ t = some β) : cst P Sst D σ₀ χ t = ⟨(Sst \ D) \ emit P σ₀ χ t, β.1, β.2⟩ := by
  simp only [cst, h, Option.map_some, Option.getD_some]

lemma cst_S_subset (Sst D : Finset V) (σ₀ : Dart V d) (χ : Word d ℓ) (t : ℕ) :
    (cst P Sst D σ₀ χ t).S ⊆ Sst := fun z hz => (mem_sdiff.1 (mem_sdiff.1 hz).1).1

/-- The root of an ordinary departure is well formed. -/
lemma rootOK_of_wDart {Sst D : Finset V} {σ₀ : Dart V d} {q₀ : V}
    (hq : P.nbr σ₀.1 σ₀.2 = some q₀) (hqD : q₀ ∈ D) {χ : Word d ℓ} {t : ℕ} (ht : t < ℓ)
    {β : Dart V d} (hβ : wDart P σ₀ χ t = some β) (hmem : β.1 ∈ (Sst \ D) \ emit P σ₀ χ t) :
    RootOK P (cst P Sst D σ₀ χ t) := by
  rw [cst_of_wDart P hβ]
  refine ⟨hmem, ?_⟩
  rcases t with _ | t
  · have hσ : β = σ₀ := by simpa [wDart] using hβ.symm
    subst hσ
    exact ⟨q₀, hq, fun h => (mem_sdiff.1 (mem_sdiff.1 h).1).2 hqD⟩
  · obtain ⟨β₀, -, hn, hmem₀⟩ := wDart_pred P σ₀ χ (by omega) hβ
    exact ⟨β₀.1, hn, fun h => (mem_sdiff.1 h).2 hmem₀⟩

lemma qf_spec {Sst D : Finset V} {σ₀ : Dart V d} {χ : Word d ℓ} {t : ℕ}
    (h : RootOK P (cst P Sst D σ₀ χ t)) :
    P.nbr (cst P Sst D σ₀ χ t).x (cst P Sst D σ₀ χ t).inc = some (qf P Sst D σ₀ χ t) ∧
      qf P Sst D σ₀ χ t ∉ (cst P Sst D σ₀ χ t).S := by
  obtain ⟨-, u, hu, huS⟩ := h
  have : qf P Sst D σ₀ χ t = u := by simp only [qf, hu, Option.getD_some]
  rw [this]
  exact ⟨hu, huS⟩

end Root

/-! ### Families over word types -/

section Fam

variable (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ} (σ : Fin m → Dart V d)
  (ρ : Anova.PW (fun j => Word d (ℓ j))) (D : Finset V)

/-- The root family `j χ t ↦ cst`. -/
abbrev cstF (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) : HState V d := cst P Sst D (σ j) χ t

/-- The predecessor family. -/
abbrev qfF (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) : V := qf P Sst D (σ j) χ t

open Classical in
/-- **The departures with a well-formed root** (empty off the support of `ρ_j`). -/
def Tt (j : Fin m) (χ : Word d (ℓ j)) : Finset ℕ :=
  if ρ.p j χ = 0 then ∅ else (range (ℓ j)).filter fun t => RootOK P (cstF P Sst σ D j χ t)

lemma Tt_subset (j : Fin m) (χ : Word d (ℓ j)) : Tt P Sst σ ρ D j χ ⊆ range (ℓ j) := by
  classical
  unfold Tt
  split_ifs
  · exact empty_subset _
  · exact filter_subset _ _

lemma rootOK_of_mem_Tt {j : Fin m} {χ : Word d (ℓ j)} {t : ℕ} (h : t ∈ Tt P Sst σ ρ D j χ) :
    RootOK P (cstF P Sst σ D j χ t) ∧ ρ.p j χ ≠ 0 := by
  classical
  unfold Tt at h
  split_ifs at h with h0
  · simp at h
  · exact ⟨(mem_filter.1 h).2, h0⟩

/-- L14's `hroot` on `Tt`. -/
lemma hroot_Tt (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) (h : t ∈ Tt P Sst σ ρ D j χ) :
    (cstF P Sst σ D j χ t).S ⊆ Sst ∧ (cstF P Sst σ D j χ t).x ∈ (cstF P Sst σ D j χ t).S ∧
      P.nbr (cstF P Sst σ D j χ t).x (cstF P Sst σ D j χ t).inc = some (qfF P Sst σ D j χ t) ∧
      qfF P Sst σ D j χ t ∉ (cstF P Sst σ D j χ t).S := by
  have hr := (rootOK_of_mem_Tt P Sst σ ρ D h).1
  exact ⟨cst_S_subset P Sst D (σ j) χ t, hr.1, qf_spec P hr⟩

end Fam

/-! ### Ordinary departures of the contexts `ctxOf p j` -/

section Ctx

variable (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ} (σ : Fin m → Dart V d)
  (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

/-- The ordinary residual of any outer prefix is inside the root's alive set. -/
lemma Rt_subset_cst (hst : c0.st.S ⊆ Sst) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) :
    (ctxOf σ ρ c0 p j).Rt P χ t ⊆ (cstF P Sst σ c0.D j χ t).S := by
  intro z hz
  simp only [Ctx.Rt, wRes, ctxOf, mem_sdiff, mem_union, not_or] at hz
  simp only [cstF, cst, mem_sdiff]
  exact ⟨⟨hst (pSet_subset P c0.st p hz.1.1), hz.1.2.1⟩, hz.2⟩

lemma site_of_not_stopA {R : Finset V} {y : Option V} (h : ¬ stopA R y) : ∃ z, y = some z ∧ z ∈ R := by
  simp only [stopA, not_forall, not_not] at h
  obtain ⟨z, hz, hzR⟩ := h
  exact ⟨z, hz, hzR⟩

/-- **An ordinary departure has a well-formed root.** -/
lemma mem_Tt_of_oC (hst : c0.st.S ⊆ Sst) (q : Fin m → V)
    (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) (hqD : ∀ j, q j ∈ c0.D)
    (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (hχ : ρ.p j χ ≠ 0) (t : ℕ)
    (ho : (ctxOf σ ρ c0 p j).oC P χ t) :
    t ∈ Tt P Sst σ ρ c0.D j χ ∧ ∃ β, wDart P (σ j) χ t = some β ∧
      β.1 ∈ (ctxOf σ ρ c0 p j).Rt P χ t := by
  classical
  obtain ⟨htl, hne, -⟩ := ho
  simp only [Exc, not_or] at hne
  obtain ⟨z, hz, hzR⟩ := site_of_not_stopA hne.1
  rcases hβ : wDart P (σ j) χ t with _ | β
  · simp [ctxOf, wPiv, hβ] at hz
  · have hzβ : β.1 = z := by simpa [ctxOf, wPiv, hβ] using hz
    have hR : β.1 ∈ (ctxOf σ ρ c0 p j).Rt P χ t := hzβ ▸ hzR
    refine ⟨?_, β, rfl, hR⟩
    unfold Tt
    rw [if_neg hχ, mem_filter]
    refine ⟨mem_range.2 htl, rootOK_of_wDart P (hq j) (hqD j) htl hβ ?_⟩
    exact Rt_subset_cst P Sst σ ρ c0 hst p j χ t hR

/-- **Continuation prefixes before the stop are live from the root** (input of `E_le_nodes`). -/
lemma live_of_lt_cSig (hst : c0.st.S ⊆ Sst) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)
    {β : Dart V d} (hβ : wDart P (σ j) χ t = some β) {H : ℕ} (γ : Word d H) {s : ℕ}
    (hs : s < (ctxOf σ ρ c0 p j).cSig P χ t γ) (hsH : s ≤ H) :
    (P.runF (cstF P Sst σ c0.D j χ t) s (pre γ s hsH)).isSome := by
  classical
  set c := ctxOf σ ρ c0 p j
  simp only [cstF]
  rw [cst_of_wDart P hβ, runF_isSome_iff]
  intro i hi
  have hno : ¬ c.cStop P χ t γ (i + 1) := by
    unfold Ctx.cSig at hs
    have h' : i + 1 < hitTime H (c.cStop P χ t γ) := by omega
    exact not_of_lt_hitTime h'
  simp only [Ctx.cStop, Exc, not_or] at hno
  obtain ⟨z, hz, hzR⟩ := site_of_not_stopA hno.1.1
  have hcd : c.cDart P χ t γ (i + 1) = drt P (some β) (pre γ s hsH) (i + 1) := by
    simp only [Ctx.cDart, c, ctxOf, hβ]
    exact drt_congr P _ (i + 1) (by omega) (by omega) fun k hk hk' _ => rfl
  have hce : erUp P (some β) γ (i + 1) = erUp P (some β) (pre γ s hsH) (i + 1) :=
    erUp_congr P _ (by omega) (by omega) fun k hk hk' _ => rfl
  rcases hd : c.cDart P χ t γ (i + 1) with _ | β'
  · simp [Ctx.cSite, hd] at hz
  · have hzb : β'.1 = z := by simpa [Ctx.cSite, hd] using hz
    refine ⟨β', hcd ▸ hd, ?_, ?_⟩
    · have := Rt_subset_cst P Sst σ ρ c0 hst p j χ t
      have hzR' : z ∈ c.Rt P χ t := (mem_sdiff.1 hzR).1
      rw [hzb]
      simpa [cst_of_wDart P hβ] using this hzR'
    · rw [← hce, hzb]
      have h2 := (mem_sdiff.1 hzR).2
      simpa [Ctx.cR, cRes, c, ctxOf, hβ] using h2

end Ctx

end CriticalCounting.Walks.Prop31.Wire9
