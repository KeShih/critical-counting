import CriticalCounting.Walks.Prop31.Word.Tel
import CriticalCounting.Walks.Prop31.Predict.All

/-!
# Walks Prop 3.1, lane L13: graph facts about the word nodes (B4.2.1, B4.2.5, B4.2.8)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> These corrections telescope since `d_{t j_t} = d_{t+1}` when the word continues. [...]
> Stop on a fixed failure common to both queries, when `v` has already been erased [...]
> If `v` is permanently erased the remaining changes vanish. [...] At fixed failure the response
> vanishes.

Blueprint B4.2.5 ("the child `ν_{t,j_t}` *is* `ν_{t+1}`: same site, same prior"), B4.2.8 (terminal
vectors vanish at stops (a), (b); after a (b)-time all later `d`'s vanish), Rep-3 (all word
quantities at departure `t` are functions of the slots before `t`).

## Main statements

* `chRes_wRes_succ`, `slotNbO_wDart_succ`: the chosen child of the word node `t` is the word node
  `t + 1` (same residual, same site), for every residual base and every word (no legality used).
* `wDart_congr`, `emit_congr`, `wRes_congr`, `wPiv_congr`: departure-`t` data depend only on the
  slots before `t` (hence are `ℱ_t`-measurable on L11's `wordFilt`).
* `nodeW_eq_zero_of_stopA`, `nodeD_eq_zero_of_stopA`, `nodeW_eq_zero_of_stopB`,
  `nodeD_eq_zero_of_stopB`, `depF_eq_zero_of_stopB`: responses vanish at stops (a), (b) (for
  residuals inside the `ω`-independent residual, i.e. for every assignment).
* `stopB_mono`: once `v` is erased it stays erased along the word.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-! ### The chosen child is the next word node -/

/-- The residual of the chosen child of word node `t` is the residual of word node `t + 1`. -/
lemma chRes_wRes_succ (st : HState V d) (p : Pref d) (D Ua : Finset V) (σ₀ : Dart V d) {ℓ : ℕ}
    (χ : Word d ℓ) (t : Fin ℓ) :
    chRes P (wRes P st p D Ua σ₀ χ t) (wDart P σ₀ χ t) (χ t) = wRes P st p D Ua σ₀ χ (t + 1) := by
  simp only [chRes, wRes, emit, erUp_succ, sdiff_union', stepEr_of_lt P _ χ t.isLt, erD, Fin.eta]

/-- The site of the chosen child of word node `t` is the pivot `a_{t+1}`. -/
lemma slotNbO_wDart_succ (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : Fin ℓ) :
    slotNbO P (wDart P σ₀ χ t) (χ t) = wPiv P σ₀ χ (t + 1) := by
  simp only [wPiv, wDart, drt_succ P _ χ t.isLt, Fin.eta]
  rcases drt P (some σ₀) χ t with _ | β
  · rfl
  · simp only [slotNbO, nstep, Sample.nom, slotNb, Option.map_map]
    rcases P.nbr β.1 (β.2.succAbove (χ t)) with _ | u <;> rfl

/-! ### Dependence on the slots before `t` -/

section Congr

variable (σ₀ : Dart V d) {ℓ : ℕ} {χ χ' : Word d ℓ} {t : ℕ}

lemma wDart_congr (ht : t ≤ ℓ) (h : ∀ i : Fin ℓ, (i : ℕ) < t → χ i = χ' i) :
    wDart P σ₀ χ t = wDart P σ₀ χ' t :=
  drt_congr P _ t ht ht fun i hi _ hit => h ⟨i, hi⟩ hit

lemma emit_congr (ht : t ≤ ℓ) (h : ∀ i : Fin ℓ, (i : ℕ) < t → χ i = χ' i) :
    emit P σ₀ χ t = emit P σ₀ χ' t :=
  erUp_congr P _ ht ht fun i hi _ hit => h ⟨i, hi⟩ hit

lemma wPiv_congr (ht : t ≤ ℓ) (h : ∀ i : Fin ℓ, (i : ℕ) < t → χ i = χ' i) :
    wPiv P σ₀ χ t = wPiv P σ₀ χ' t := by
  simp only [wPiv]; rw [wDart_congr P σ₀ ht h]

lemma wRes_congr (st : HState V d) (p : Pref d) (D Ua : Finset V) (ht : t ≤ ℓ)
    (h : ∀ i : Fin ℓ, (i : ℕ) < t → χ i = χ' i) :
    wRes P st p D Ua σ₀ χ t = wRes P st p D Ua σ₀ χ' t := by
  simp only [wRes]; rw [emit_congr P σ₀ ht h]

end Congr

/-! ### Responses vanish at stops (a) and (b) -/

section Zero

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}

lemma angO_eq_zero_of_stopA {R W : Finset V} {y : Option V} (hW : W ⊆ R) (h : stopA R y) :
    angO G d W y = 0 := by
  cases y with
  | none => rfl
  | some z =>
    simp only [angO]
    exact hcAngle_of_not_mem (fun hz => h z rfl (hW hz))

lemma nodeW_eq_zero_of_stopA {κ₀ b : ℝ} {v : V} {R : Finset V} {Wf : Lift.Asg Ω → Finset V}
    {y : Option V} (hW : ∀ a, Wf a ⊆ R) (h : stopA R y) : nodeW G d κ₀ b v Wf y = 0 := by
  funext a
  simp [nodeW, calW, angO_eq_zero_of_stopA (hW a) h,
    angO_eq_zero_of_stopA ((erase_subset v _).trans (hW a)) h]

lemma nodeD_eq_zero_of_stopA {v : V} {R : Finset V} {Wf : Lift.Asg Ω → Finset V}
    {y : Option V} (hW : ∀ a, Wf a ⊆ R) (h : stopA R y) : nodeD G d v Wf y = 0 := by
  funext a
  simp [nodeD, dLog, angO_eq_zero_of_stopA (hW a) h,
    angO_eq_zero_of_stopA ((erase_subset v _).trans (hW a)) h]

lemma nodeW_eq_zero_of_stopB {κ₀ b : ℝ} {v : V} {R : Finset V} {Wf : Lift.Asg Ω → Finset V}
    {y : Option V} (hW : ∀ a, Wf a ⊆ R) (h : stopB R v) : nodeW G d κ₀ b v Wf y = 0 := by
  funext a
  have : (Wf a).erase v = Wf a := erase_eq_of_notMem (fun hv => h (hW a hv))
  simp [nodeW, calW, this]

lemma nodeD_eq_zero_of_stopB {v : V} {R : Finset V} {Wf : Lift.Asg Ω → Finset V}
    {y : Option V} (hW : ∀ a, Wf a ⊆ R) (h : stopB R v) : nodeD G d v Wf y = 0 := by
  funext a
  have : (Wf a).erase v = Wf a := erase_eq_of_notMem (fun hv => h (hW a hv))
  simp [nodeD, dLog, this]

lemma wRes_subset (st : HState V d) (p : Pref d) (D Ua : Finset V) (σ₀ : Dart V d) {ℓ : ℕ}
    (χ : Word d ℓ) (t : ℕ) : wRes P st p D Ua σ₀ χ t ⊆ wRes P st p D ∅ σ₀ χ t := by
  intro z hz
  simp only [wRes, mem_sdiff, mem_union, not_or, notMem_empty, or_false] at hz ⊢
  exact ⟨⟨hz.1.1, hz.1.2.1⟩, hz.2⟩

/-- **After a (b)-time the departure term vanishes**: if `v` is not in the `ω`-independent
residual of word node `t`, then `d_t + Σ_{i<k} d_{t,i} = 0` (as a function of the assignment). -/
lemma depF_eq_zero_of_stopB (st : HState V d) (p : Pref d) (D : Finset V)
    (Dw : ∀ j, Ω j → Finset V) (σ₀ : Dart V d) {ℓ : ℕ} (χ : Word d ℓ) (t : ℕ) (k : Fin d)
    (h : stopB (wRes P st p D ∅ σ₀ χ t) (pEnd P st p)) :
    depF P st p D Dw σ₀ χ t k = 0 := by
  have hW : ∀ a, wResF P st p D Dw σ₀ χ t a ⊆ wRes P st p D ∅ σ₀ χ t := fun a =>
    wRes_subset P st p D _ σ₀ χ t
  unfold depF
  rw [nodeD_eq_zero_of_stopB hW h, zero_add]
  refine sum_eq_zero fun i _ => nodeD_eq_zero_of_stopB (fun a => ?_) h
  exact (sdiff_subset).trans (hW a)

/-- Once `v` is erased it stays erased along the word (`emit` is monotone). -/
lemma stopB_mono (st : HState V d) (p : Pref d) (D : Finset V) (σ₀ : Dart V d) {ℓ : ℕ}
    (χ : Word d ℓ) {t t' : ℕ} (htt : t ≤ t') (v : V)
    (h : stopB (wRes P st p D ∅ σ₀ χ t) v) : stopB (wRes P st p D ∅ σ₀ χ t') v := by
  intro hv
  apply h
  simp only [wRes, mem_sdiff] at hv ⊢
  exact ⟨hv.1, fun h' => hv.2 (erUp_mono P _ χ htt h')⟩

end Zero

end CriticalCounting.Walks.Prop31.Word
