import CritFPTAS.CITNMDefs

/-!
# `citNPM` time from bounds at its own cut list (assembly)

`citNPM` (`CITNMDefs.lean:630`) reads the cut list `cu = (citCutsM P q h).val` and the width
`r = (widthOfM P cu h).val`, then, per layer, the key list and one `coreM` per key. The bound
below asks for `coreM` only at that `cu`, `r` and key count, and only for keys of the list (a
uniform bound over all `cu`, as in `CITNM_citNPM_time_le.lean:140`, is false: `M_{A3}` grows with
`wNorm` of the cut data). Reused: `flatMapL_time_le`, `mapL_time_le_mem`, `tabF_time_le`
(`HCBase.lean:322,334,187`), `time_bind`, `lengthL`. Negative search (`grep` in `CritFPTAS`):
no `citNPM` time bound at the actual cut list.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- `e0M` costs at most `(r + 2)²` (one `eqN` per slot). -/
theorem e0M_time_le' (r : ℕ) : (e0M r).time ≤ (r + 2) ^ 2 := by
  have hc : ∀ j : Fin r, (do
      let z ← eqN j.val 0
      pure (if z then (1 : ℚ) else 0) : TimeM ℚ).time ≤ r + 1 := by
    intro j
    simp only [time_bind, eqN, time_charge, time_pure]
    have h0 : sizeN 0 = 0 := by decide
    have h1 : sizeN j.val ≤ j.val := size_le_self _
    have := j.isLt
    omega
  have ht := tabF_time_le (s := r) (fun p => do
    let z ← eqN p.val 0
    pure (if z then (1 : ℚ) else 0)) hc
  unfold e0M
  nlinarith

/-- **`citNPM` time at its own cut list**: bounds `T` on the cuts, the width, the key lists
(price `ceK`) and the cores at the actual cut list give `(ceK + 1) (h + 1) (T + 3)³`. -/
theorem citNPM_time_of (n ceK : ℕ) (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (lawM : Fin 𝔗.k → ℕ → Option V → V → Letter d → List V → TimeM ℚ)
    (q : Par) (h T : ℕ) (hcu : (citCutsM P q h).time ≤ T)
    (hw : (widthOfM P (citCutsM P q h).val h).time ≤ T)
    (hr : (widthOfM P (citCutsM P q h).val h).val ≤ T)
    (hks : ∀ t : Fin h, (citKsM n ceK P sE t.val).time ≤ (ceK + 1) * T ∧
      (citKsM n ceK P sE t.val).val.length ≤ T)
    (hco : ∀ t : Fin h, ∀ κ ∈ (citKsM n ceK P sE t.val).val,
      (coreM P lawM q h (citCutsM P q h).val (widthOfM P (citCutsM P q h).val h).val t.val
        (citKsM n ceK P sE t.val).val.length κ).time ≤ T) :
    (citNPM n ceK P 𝔗 sE lawM q h).time ≤ (ceK + 1) * ((h + 1) * (T + 3) ^ 3) := by
  unfold citNPM
  rw [time_bind, time_bind, time_bind, time_bind, time_bind, time_pure]
  set cu := (citCutsM P q h).val with hcu_def
  set r := (widthOfM P cu h).val with hr_def
  have hLayer : ∀ t : Fin h, (do
      let ks ← citKsM n ceK P sE t.val
      let nK ← lengthL ks
      mapL (fun κ => do
        let C ← coreM P lawM q h cu r t.val nK κ
        pure (κ, C)) ks : TimeM (List (TKey V d × (Fin r → Fin r → ℚ)))).time ≤
      (ceK + 1) * T + (T + 1) + (T * (T + 1) + 1) := by
    intro t
    obtain ⟨h1, h2⟩ := hks t
    rw [time_bind, time_bind]
    have hm := mapL_time_le_mem (fun κ : TKey V d => do
        let C ← coreM P lawM q h cu r t.val (citKsM n ceK P sE t.val).val.length κ
        pure (κ, C)) (c := T) (citKsM n ceK P sE t.val).val (fun κ hκ => by
      rw [time_bind, time_pure, Nat.add_zero]; exact hco t κ hκ)
    have hm2 : (citKsM n ceK P sE t.val).val.length * (T + 1) ≤ T * (T + 1) :=
      Nat.mul_le_mul_right _ h2
    simp only [lengthL, time_charge, val_charge]
    omega
  have hF := flatMapL_time_le _ hLayer (List.finRange h)
  rw [List.length_finRange] at hF
  have hE := e0M_time_le' r
  have hE' : (r + 2) ^ 2 ≤ (T + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hK : 1 ≤ ceK + 1 := by omega
  have hY : T + (T * (T + 1) + T + 3) ≤ (T + 3) ^ 3 := by
    have : (T + 3) ^ 3 = T ^ 3 + 9 * T ^ 2 + 27 * T + 27 := by ring
    rw [this]; nlinarith
  have hA : (ceK + 1) * T + (T + 1) + (T * (T + 1) + 1) + 1 ≤ (ceK + 1) * (T + 3) ^ 3 := by
    have e1 := Nat.mul_le_mul_left (ceK + 1) hY
    have e2 : T * (T + 1) + T + 3 ≤ (ceK + 1) * (T * (T + 1) + T + 3) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [Nat.mul_add] at e1
    omega
  have hB : T + T + 1 + 2 * (T + 2) ^ 2 ≤ (ceK + 1) * (T + 3) ^ 3 := by
    have h1 : T + T + 1 + 2 * (T + 2) ^ 2 ≤ (T + 3) ^ 3 := by
      have : (T + 3) ^ 3 = T ^ 3 + 9 * T ^ 2 + 27 * T + 27 := by ring
      rw [this]; nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hH : h * ((ceK + 1) * T + (T + 1) + (T * (T + 1) + 1) + 1) ≤
      h * ((ceK + 1) * (T + 3) ^ 3) := Nat.mul_le_mul_left h hA
  have hgoal : (ceK + 1) * ((h + 1) * (T + 3) ^ 3) =
      h * ((ceK + 1) * (T + 3) ^ 3) + (ceK + 1) * (T + 3) ^ 3 := by ring
  rw [hgoal]
  omega

end CritFPTAS.CITNM
