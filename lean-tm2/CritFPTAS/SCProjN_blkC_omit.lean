import CritFPTAS.SCProjDefs

/-!
# SC-PROJECTION node proof: interior coefficient omission

Proves `blkC_omit` from `SCProjNodes.lean`; source `proof/projection.md:28`.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
variable {n : ℕ}

private theorem fullV_eq_of_shell_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
    (hxy : ∀ s, s.length = h → x s = y s) : fullV h x = fullV h y := by
  induction h generalizing x y with
  | zero => simpa only [fullV] using hxy ([] : Pos n) rfl
  | succ h ih =>
    unfold fullV
    apply congrArg (fun q : Fin (n + 1) → 𝕜 => psiK (n := n) (𝕜 := 𝕜) q)
    funext i
    apply ih
    intro s hs
    exact hxy (i :: s) (by simp [hs])

private theorem hK_eq_of_shell_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (u u' : Pos n → Bool) (hu : ∀ γ, γ.length = h + 1 → u γ = u' γ) (k : Fin (n + 1)) :
    hK h t u k = hK h t u' k := by
  unfold hK
  have heq : fullV h (fun δ => bK (𝕜 := 𝕜) (u (k :: δ))) =
      fullV h (fun δ => bK (𝕜 := 𝕜) (u' (k :: δ))) := by
    apply fullV_eq_of_shell_eq
    intro γ hγ
    rw [hu (k :: γ) (by simp [hγ])]
  rw [heq]

private theorem blkA_eq_of_shell_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (τ τ' : Pos n → Bool) (hτ : ∀ s, s.length = h → τ s = τ' s) (s : Pos n) :
    blkA h t τ s = blkA h t τ' s := by
  induction h generalizing t τ τ' s with
  | zero => simp [blkA]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s =>
      have hbranch : ∀ γ, γ.length = h → τ (j :: γ) = τ' (j :: γ) := by
        intro γ hγ
        exact hτ (j :: γ) (by simp [hγ])
      have hu : ∀ γ, γ.length = h + 1 →
          Function.update τ (j :: s) true γ = Function.update τ' (j :: s) true γ := by
        intro γ hγ
        by_cases hks : γ = j :: s
        · simp [hks]
        · rw [Function.update_of_ne hks, Function.update_of_ne hks, hτ γ hγ]
      simp only [blkA, k2F, hK_eq_of_shell_eq h t _ _ hτ,
        hK_eq_of_shell_eq h t _ _ hu, ih _ _ _ hbranch]

/-- `projection.md:28`: the Poisson finite difference omits its tested interior spin. -/
theorem blkC_omit_proof {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜) (σ : Pos n → Bool) (z : Pos n)
    (hz : z ∉ leaves (full h : PTree n)) (b : Bool) :
    blkC h t (Function.update σ z b) z = blkC h t σ z := by
  classical
  have hleaf : ∀ γ ∈ leaves (full h : PTree n), Function.update σ z b γ = σ γ := by
    intro γ hγ
    apply Function.update_of_ne
    intro hγz
    subst γ
    exact hz hγ
  have hfree : blkFree h (Function.update σ z b) = blkFree h σ := by
    ext γ
    simp only [blkFree, Finset.mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    by_cases hl : γ ++ [i] ∈ leaves (full h : PTree n)
    · rw [hleaf _ hl]
    · simp [hl]
  have hspin (I : Finset (Pos n)) :
      blkSpin h (Function.update σ z b) I = blkSpin h σ I := by
    funext γ
    unfold blkSpin
    by_cases hl : γ ∈ leaves (full h : PTree n)
    · rw [if_pos hl, if_pos hl, hleaf γ hl]
    · simp [hl]
  have herase : (blkOcc h (Function.update σ z b)).erase z = (blkOcc h σ).erase z := by
    ext γ
    by_cases hγ : γ = z
    · simp [hγ]
    · simp [blkOcc, hγ]
  unfold blkC
  rw [hfree]
  have hW : (fun I : hcΩ (tG n) (blkFree h σ) => blkW h t (Function.update σ z b) I.1) =
      (fun I => blkW h t σ I.1) := by
    funext I
    unfold blkW
    rw [hspin]
    apply congrArg (fun x : 𝕜 => fullV h t - bK (blkSpin h σ I.1 []) - x)
    apply Finset.sum_congr rfl
    intro s hs
    rw [blkA_eq_of_shell_eq h t _ _ (fun γ hγ => hleaf γ ((mem_leaves_full h γ).2 hγ)) s,
      hleaf s hs]
  rw [hW]
  unfold poisC
  rw [herase]

end CritFPTAS.SC.Proj.N
