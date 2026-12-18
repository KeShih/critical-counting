import CriticalCounting.Walks.Prop31.Final.JWord
import CriticalCounting.Walks.Prop31.Wire9.CalLive

/-!
# Walks Prop 3.1, lane L18-J: (J2), (J3) the joins `hJ`, `hJz` at in-range continuation nodes

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.3, tex 830–836):

> For fixed `χ, t, γ` through `y`, apply (eq:join) to sum the squared responses over `p`. All
> earlier fresh and continuation erasures are fixed [...]

and §7 ("cut every auxiliary raw descent at `b > 2S`"). The continuation node `s` of the
departure `t` has residual `S_p ∖ (D ∪ D_{<t} ∪ C_{<s}) ∖ U(a)` and site `y_s`, whose predecessor is
in `{q_j} ∪ D_{<t} ∪ C_{<s}` (L16 `drt_pred` twice). If the node passes the cutoff (`cutOK`: every
list `cList(s')`, `s' < s`, costs `≤ S_cut = 2S`), the `p`-independent prior `D ∪ D_{<t} ∪ C_{<s}`
costs `≤ V_b + 2S` (L16 `indS_cont_le`), so the core applies; liveness from the root `cst`
identifies the site with L14's `endV`.

## Main statements (constants of `exists_core`)
* **`hJ_of_core`**: lead's `hJ` (for `Final.zNc`) with `M = (64e⁵b²)² C L^K`,
  `ε₀ = 2(n+2)e^{-L²}`, `nu = ‖u‖²`.
* **`hJz_of_core`**: lead's `hJz` (for `Final.zJc`) for every `z` (any `T`), same `M, ε₀`,
  `nuJ z = ‖(1_z ∘ D)~ u‖²` (input `lift (mask c0.Dw ∅ z) u`).

## Deviations
None (the cutoff indicator is the lead's repair `zNc`, `zJc`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  {c0 : Ctx V d (Supp ρ)}

lemma cwf_ctxOf_eq (P : PortNumbering G d) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j))
    (t : ℕ) {H : ℕ} (γ : Word d H) (s : ℕ) :
    (ctxOf σ ρ c0 p j).cWf P χ t γ s =
      fun a => (pSet P c0.st p \ (c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s)) \
        Asg.U c0.Dw a := by
  funext a
  simp only [Ctx.cWf, cRes]
  rw [wf_ctxOf_eq P]
  ext x
  simp only [ctxOf, mem_sdiff, mem_union]
  tauto

/-- The continuation prior `D ∪ D_{<t} ∪ C_{<s}` is in range at nodes passing the cutoff. -/
lemma cont_cost {S Vb β L B : ℝ} {sbar : V → ℝ} (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    {j : Fin m} {χ : Word d (ℓ j)} (hχ : ρ.p j χ ≠ 0) {t : ℕ} (ht : t < ℓ j) {s : ℕ}
    (γ : Word d s) (hcut : cutOK P σ ρ c0 j χ t s γ) :
    AccLe G d Sst (indS (c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s))
      (Vb + 2 * S) := by
  have hS := h.S0
  rcases s with _ | s'
  · have hE := emit_cost h hχ (t := t) (by omega)
    rw [erUp_zero, union_empty]
    exact (h.Dcost.add hE).mono (fun z => indS_union_le _ _ z) (by linarith)
  · have hc := hcut s' (Nat.lt_succ_self s')
    rw [h.hSst, h.hScut] at hc
    have hc' : AccLe G d Sst (indS (emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ (s' + 1)))
        (2 * S) := hc.mono (fun z => WordA.indS_cont_le P (ctxOf σ ρ c0 c0.p j) χ t γ s' z) le_rfl
    refine (h.Dcost.add hc').mono (fun z => ?_) le_rfl
    rw [union_assoc]
    exact indS_union_le _ _ z

/-- The predecessor of a continuation site is in the continuation prior. -/
lemma cont_pred {S Vb β L B : ℝ} {sbar : V → ℝ} (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) {s : ℕ} (γ : Word d s) :
    ∀ y, (drt P (wDart P (σ j) χ t) γ s).map Prod.fst = some y → ∃ ι u, P.nbr y ι = some u ∧
      u ∈ c0.D ∪ emit P (σ j) χ t ∪ erUp P (wDart P (σ j) χ t) γ s := by
  intro y hy
  rcases hβ : wDart P (σ j) χ t with _ | β
  · rw [hβ, drt_none] at hy; cases hy
  · rw [hβ] at hy
    rcases hb : drt P (some β) γ s with _ | b
    · rw [hb] at hy; cases hy
    · rw [hb] at hy
      have hby : b.1 = y := by simpa using hy
      obtain ⟨u', hu', hu'D⟩ := WordA.drt_pred P (σ j) (h.hq j) χ t β hβ
      obtain ⟨u, hu, huD⟩ := WordA.drt_pred P β hu' γ s b hb
      refine ⟨b.2, u, hby ▸ hu, ?_⟩
      rcases huD with rfl | huD
      · rcases hu'D with rfl | hu'D
        · exact mem_union_left _ (mem_union_left _ (h.qD j))
        · exact mem_union_left _ (mem_union_right _ hu'D)
      · exact mem_union_right _ huD

/-- On a live continuation word the site is L14's `endV`; `G(x, site) ≤ G(x, endV)`. -/
lemma gO_cont_le (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s)
    (hlive : (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome) :
    gO (G := G) (d := d) Sst c0.st.x ((drt P (wDart P (σ j) χ t) γ s).map Prod.fst) ≤
      green (Geom.onSet G Sst) d c0.st.x (endV P (cstF P Sst σ c0.D j χ t) s γ) := by
  rcases hβ : wDart P (σ j) χ t with _ | β
  · rw [drt_none]; exact green_nonneg _ _
  · have hc : cstF P Sst σ c0.D j χ t = ⟨(Sst \ c0.D) \ emit P (σ j) χ t, β.1, β.2⟩ :=
      cst_of_wDart P hβ
    rw [hc] at hlive ⊢
    have hL := (runF_isSome_iff P _ β.1 β.2 γ).1 hlive
    have he := Wire9.Ctx'.endV_of_live P hL
    rw [show (some β : Option (Dart V d)) = some (β.1, β.2) from rfl, he]
    exact le_rfl

open Classical in
/-- **The continuation join** for any input `u0` (common form of `hJ`, `hJz`). -/
theorem cont_join {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 0 ≤ L₈) (hC : 1 ≤ C)
    (hcore : JCoreProp d L₈ C Cβ K) {S Vb β L B : ℝ} {sbar : V → ℝ}
    (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹)
    (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) (ht : t ∈ Tt P Sst σ ρ c0.D j χ) (s : ℕ)
    (γ : Word d s) (u0 : Asg (Supp ρ) → ℂ) :
    ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
      (if cutOK P σ ρ c0 j χ t s γ then liveI P Sst σ ρ c0 j χ t s γ *
        nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          ((ctxOf σ ρ c0 p j).cWf P χ t γ s) ((ctxOf σ ρ c0 p j).cSite P χ t γ s)) u0)
        else 0) ≤
      calK c0.b * C * L ^ K * (green (Geom.onSet G Sst) d c0.st.x
        (endV P (cstF P Sst σ c0.D j χ t) s γ) +
        2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s u0 := by
  classical
  have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [h.hρw]; exact rhoS_pos ρ
  have hnu := nrm2_nonneg hρ c0.s u0
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (Fintype.card V : ℝ) + 2 by
    have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; linarith)
  have hL0 : 0 ≤ L := by linarith
  have hRHS : 0 ≤ calK c0.b * C * L ^ K * (green (Geom.onSet G Sst) d c0.st.x
      (endV P (cstF P Sst σ c0.D j χ t) s γ) +
      2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s u0 := by
    have := calK_nonneg c0.b
    have := green_nonneg (G := Geom.onSet G Sst) (d := d) c0.st.x
      (endV P (cstF P Sst σ c0.D j χ t) s γ)
    have : 0 ≤ L ^ K := pow_nonneg hL0 K
    have : (0 : ℝ) ≤ C := by linarith
    positivity
  obtain ⟨hroot, hχ⟩ := rootOK_of_mem_Tt P Sst σ ρ c0.D ht
  have htl : t < ℓ j := mem_range.1 (Tt_subset P Sst σ ρ c0.D j χ ht)
  by_cases hcut : cutOK P σ ρ c0 j χ t s γ
  swap
  · simp only [if_neg hcut, mul_zero, sum_const_zero]; exact hRHS
  by_cases hlive : (P.runF (cstF P Sst σ c0.D j χ t) s γ).isSome
  swap
  · have : liveI P Sst σ ρ c0 j χ t s γ = 0 := by simp [liveI, hlive]
    simp only [if_pos hcut, this, zero_mul, mul_zero, sum_const_zero]; exact hRHS
  have h1 : liveI P Sst σ ρ c0 j χ t s γ = 1 := by simp [liveI, hlive]
  simp only [if_pos hcut, h1, one_mul]
  have hc := core_ctx hL₈ hC hcore h hL hβL (subset_union_left.trans subset_union_left)
    (cont_cost h hχ htl γ hcut) _ (cont_pred h j χ t γ) u0
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => by rw [cwf_ctxOf_eq P]; rfl)) (hc.trans ?_)
  have hg := gO_cont_le (c0 := c0) j χ t s γ hlive
  have hK : 0 ≤ calK c0.b * C * L ^ K := by
    have := calK_nonneg c0.b
    have : 0 ≤ L ^ K := pow_nonneg hL0 K
    have : (0 : ℝ) ≤ C := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hnu

/-- **(J2) `hJ`** for the cut-off functional `zNc` (lead's `third_wiredC`, `oneWord_wiredC`). -/
theorem hJ_of_core {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 0 ≤ L₈) (hC : 1 ≤ C)
    (hcore : JCoreProp d L₈ C Cβ K) {S Vb β L B : ℝ} {sbar : V → ℝ}
    (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹) :
    ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zNc P Sst σ ρ c0 p j χ t s γ ≤
        calK c0.b * C * L ^ K * (green (Geom.onSet G Sst) d c0.st.x
          (endV P (cstF P Sst σ c0.D j χ t) s γ) +
          2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) * nrm2 c0.ρw c0.s c0.u := by
  intro j χ t ht s γ
  have hρ : ∀ j ω, 0 < c0.ρw j ω := by rw [h.hρw]; exact rhoS_pos ρ
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_))
    (cont_join hL₈ hC hcore h hL hβL j χ t ht s γ c0.u)
  congr 1
  unfold zNc zN
  split_ifs
  · rw [Ctx.cZ]
    exact congrArg (liveI P Sst σ ρ c0 j χ t s γ * ·) (nrm_sq hρ _ _)
  · rfl

/-- **(J3) `hJz`** for the cut-off functional `zJc`, every vertex `z` (any `T`),
`nuJ z = ‖(mask_z)~ u‖²`. -/
theorem hJz_of_core {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 0 ≤ L₈) (hC : 1 ≤ C)
    (hcore : JCoreProp d L₈ C Cβ K) {S Vb β L B : ℝ} {sbar : V → ℝ}
    (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹) :
    ∀ z, ∀ j χ t, t ∈ Tt P Sst σ ρ c0.D j χ → ∀ s (γ : Word d s),
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * zJc P Sst σ ρ c0 p j χ t s γ z ≤
        calK c0.b * C * L ^ K * (green (Geom.onSet G Sst) d c0.st.x
          (endV P (cstF P Sst σ c0.D j χ t) s γ) +
          2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) *
          nrm2 c0.ρw c0.s (lift c0.ρw c0.α c0.s c0.sg (mask c0.Dw ∅ z) c0.u) := by
  intro z j χ t ht s γ
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_))
    (cont_join hL₈ hC hcore h hL hβL j χ t ht s γ _)
  congr 1

end CriticalCounting.Walks.Prop31.Final
