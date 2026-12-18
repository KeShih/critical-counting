import CriticalCounting.Walks.Prop31.Word.Cont

/-!
# Walks Prop 3.1, lane L13: the continuation stops before `|V|` steps (B4.2.12 preliminaries)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 813–815):

> Use the same stops but remove the time limit of the word. This only increases `Q_t` and forces
> termination within `n + 1` steps.

Blueprint B4.2.12 ("it ends within `n + 1` steps since it is vertex-simple before stopping").

## Main statements
* `site_mem_erUp`: an earlier continuation site is erased (`y_k ∈ C_{<k'}` for `k < k'`).
* `sites_injective`: before the stop, the continuation sites are distinct vertices of the residual.
* **`cSig_lt`**: `σ < H` as soon as `H > |V|` (this is `ExtHyps.sig`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

namespace Ctx

variable (c : Ctx V d Ω) (P : PortNumbering G d) {L H : ℕ}

/-- An earlier continuation site is among the continuation's own erasures. -/
lemma site_mem_erUp (β₀ : Option (Dart V d)) (γ : Word d H) {k k' : ℕ} (hkk : k < k')
    (hk : k < H) {β : Dart V d} (hβ : drt P β₀ γ k = some β) : β.1 ∈ erUp P β₀ γ k' := by
  refine (mem_erUp P).2 ⟨k, hkk, ?_⟩
  rw [stepEr_of_lt P β₀ γ hk, hβ]
  exact mem_er_self P β _

/-- **The continuation stops before `|V|` steps**: if `H > |V|` then `σ < H`. -/
theorem cSig_lt (χ : Word d L) (t : ℕ) (γ : Word d H) (hH : Fintype.card V < H) :
    c.cSig P χ t γ < H := by
  classical
  by_contra hge
  have hσ : c.cSig P χ t γ = H := le_antisymm (by unfold cSig; exact hitTime_le _ _) (not_lt.1 hge)
  have hno : ∀ k, k < H → ¬ c.cStop P χ t γ k := by
    intro k hk
    have : k < c.cSig P χ t γ := by rw [hσ]; exact hk
    unfold cSig at this
    exact not_of_lt_hitTime this
  have hsite : ∀ k : Fin H, ∃ β : Dart V d, c.cDart P χ t γ k = some β ∧
      β.1 ∈ c.cR P χ t γ k := by
    intro k
    have h := hno k k.isLt
    simp only [cStop, Exc, not_or] at h
    have hA := h.1.1
    simp only [stopA, not_forall, not_not] at hA
    obtain ⟨z, hz, hzR⟩ := hA
    rcases hd : c.cDart P χ t γ k with _ | β
    · simp [cSite, hd] at hz
    · refine ⟨β, rfl, ?_⟩
      simp only [cSite, hd, Option.map_some, Option.some.injEq] at hz
      rw [hz]; exact hzR
  choose f hf using hsite
  have hinj : Function.Injective (fun k => (f k).1) := by
    intro k k' hkk
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 := site_mem_erUp P (wDart P c.σ₀ χ t) γ hlt k.isLt (hf k).1
      have h2 := (hf k').2
      simp only [cR, cRes, mem_sdiff] at h2
      exact h2.2 (by simp only at hkk; rw [← hkk]; exact h1)
    · have h1 := site_mem_erUp P (wDart P c.σ₀ χ t) γ hlt k'.isLt (hf k').1
      have h2 := (hf k).2
      simp only [cR, cRes, mem_sdiff] at h2
      exact h2.2 (by simp only at hkk; rw [hkk]; exact h1)
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

end Ctx

end CriticalCounting.Walks.Prop31.Word
