import CriticalCounting.Walks.Prop31.Final.JStd

/-!
# Walks Prop 3.1, lane L18-J: (J1) the join `hJoin` of (eq:M) at the word nodes

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 756–759):

> For an indexed quantity write `𝒮 g = Σ_p P(p) ∫ Σ_t g_{p,χ,t} dχ`. Fixing `χ, t` and a candidate
> site `y` first, (eq:join) bounds the sum over `p` by `P(G(x,y) + nδ)`, since the earlier word
> erasures are fixed. The extra exponential multiplier has bounded lifted norm.

**`hJoin_of_core`** is exactly the hypothesis `hJoin` of L17's `oneWord_wired` / L13's `eqM` /
`Final.oneWord_wiredC` (with `Gs := Sst`, `x := c0.st.x`), with
`P_J = (64e⁵b²)² C L^K ‖u‖²` and `δ_J = 2(n+2)e^{-L²}` (constants of `exists_core`).

The word node `t` has residual `S_p ∖ (D ∪ D_{<t}) ∖ U(a)` and site `a_t`, whose predecessor is `q_j`
or in `D_{<t}` (L16 `drt_pred`); its candidate child `i` has residual `∖ er(β_t, i)` and site `n_{t,i}`,
whose predecessor `a_t ∈ er(β_t, i)`. Costs: `b(D) ≤ V_b`, `b(D_{<t}) ≤ S` (W1), `b(er) ≤ b(N[a_t]) ≤ S`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}
  {c0 : Ctx V d (Supp ρ)}

lemma wf_ctxOf_eq (P : PortNumbering G d) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ) :
    (ctxOf σ ρ c0 p j).Wf P χ t =
      fun a => (pSet P c0.st p \ (c0.D ∪ emit P (σ j) χ t)) \ Asg.U c0.Dw a := by
  funext a
  ext x
  simp only [Ctx.Wf, wResF, wRes, ctxOf, mem_sdiff, mem_union]
  tauto

/-- The erasure of a departure is in the closed neighbourhood of its pivot: cost `≤ S`. -/
lemma erD_cost {S : ℝ} (hloc : ∀ z, AccLe G d Sst (Geom.nbW G [z]) S) (hS : 0 ≤ S)
    (β : Option (Dart V d)) (i : Fin d) : AccLe G d Sst (indS (erD P β i)) S := by
  rcases β with _ | b
  · intro x _
    simp only [erD, erO, indS, notMem_empty, if_false, mul_zero, sum_const_zero]
    exact hS
  · refine (hloc b.1).mono (fun z => ?_) le_rfl
    refine indS_le_of_subset (fun z => by unfold Geom.nbW; positivity) (fun z hz => ?_) z
    have : z ∈ HardCore.Geometry.nbhd G b.1 := er_subset_nbhd P b i hz
    simp [Geom.nbW, this]

/-- **(J1) `hJoin`** (B4 I7(a) at the word nodes and their candidate children). -/
theorem hJoin_of_core {L₈ C : ℝ} {Cβ K : ℕ} (hL₈ : 0 ≤ L₈) (hC : 1 ≤ C)
    (hcore : JCoreProp d L₈ C Cβ K) {S Vb β L B : ℝ} {sbar : V → ℝ}
    (h : JStd P Sst σ q ρ c0 S Vb β L sbar B)
    (hL : L₈ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L) (hβL : β ≤ (L ^ Cβ)⁻¹) :
    ∀ j (χ : Word d (ℓ j)), ρ.p j χ ≠ 0 → ∀ t, t < ℓ j →
      (∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          ((ctxOf σ ρ c0 p j).Wf P χ t) (wPiv P (σ j) χ t)) c0.u) ≤
        calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
          (gO (G := G) (d := d) Sst c0.st.x (wPiv P (σ j) χ t) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2)))) ∧
      ∀ i : Fin d, ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 *
        nrm2 c0.ρw c0.s (liftC c0.ρw c0.α c0.s c0.sg (nodeW G d c0.κ₀ c0.b (pEnd P c0.st p)
          (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a) (wDart P (σ j) χ t) i)
          (slotNbO P (wDart P (σ j) χ t) i)) c0.u) ≤
        calK c0.b * C * L ^ K * nrm2 c0.ρw c0.s c0.u *
          (gO (G := G) (d := d) Sst c0.st.x (slotNbO P (wDart P (σ j) χ t) i) +
            2 * ((Fintype.card V : ℝ) + 2) * Real.exp (-(L ^ 2))) := by
  intro j χ hχ t ht
  have hE := emit_cost h hχ (t := t) (by omega)
  -- the predecessor of the pivot
  have hpiv : ∀ y, wPiv P (σ j) χ t = some y → ∃ ι u, P.nbr y ι = some u ∧
      u ∈ c0.D ∪ emit P (σ j) χ t := by
    intro y hy
    rcases hβ : wDart P (σ j) χ t with _ | b
    · simp [wPiv, hβ] at hy
    · have hby : b.1 = y := by simpa [wPiv, hβ] using hy
      obtain ⟨u, hu, hu'⟩ := WordA.drt_pred P (σ j) (h.hq j) χ t b hβ
      refine ⟨b.2, u, hby ▸ hu, ?_⟩
      rcases hu' with rfl | hu'
      · exact mem_union_left _ (h.qD j)
      · exact mem_union_right _ hu'
  refine ⟨?_, fun i => ?_⟩
  · -- the parent
    have hcost : AccLe G d Sst (indS (c0.D ∪ emit P (σ j) χ t)) (Vb + 2 * S) :=
      (h.Dcost.add hE).mono (fun z => indS_union_le _ _ z) (by linarith [h.S0])
    have hc := core_ctx hL₈ hC hcore h hL hβL subset_union_left hcost
      (wPiv P (σ j) χ t) hpiv c0.u
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => by rw [wf_ctxOf_eq P])) (hc.trans
      (le_of_eq ?_))
    ring
  · -- the candidate child `i`
    set D₀ := c0.D ∪ emit P (σ j) χ t ∪ erD P (wDart P (σ j) χ t) i with hD₀
    have hcost : AccLe G d Sst (indS D₀) (Vb + 2 * S) := by
      refine ((h.Dcost.add hE).add (erD_cost (P := P) h.loc h.S0 (wDart P (σ j) χ t) i)).mono
        (fun z => ?_) (by linarith)
      exact (indS_union_le _ _ z).trans (add_le_add (indS_union_le _ _ z) le_rfl)
    have hpred : ∀ y, slotNbO P (wDart P (σ j) χ t) i = some y → ∃ ι u, P.nbr y ι = some u ∧
        u ∈ D₀ := by
      intro y hy
      rcases hβ : wDart P (σ j) χ t with _ | b
      · simp [hβ, slotNbO] at hy
      · rw [hβ] at hy
        simp only [slotNbO, slotNb] at hy
        have hadj : G.Adj y b.1 := ((P.adj_iff b.1 y).2 ⟨_, hy⟩).symm
        refine ⟨P.backPort y b.1, b.1, P.nbr_backPort ((P.adj_iff y b.1).1 hadj), ?_⟩
        rw [hD₀, hβ]
        exact mem_union_right _ (mem_er_self P b i)
    have hc := core_ctx hL₈ hC hcore h hL hβL (subset_union_left.trans subset_union_left) hcost
      (slotNbO P (wDart P (σ j) χ t) i) hpred c0.u
    have hres : ∀ p : Pref d,
        (fun a => chRes P ((ctxOf σ ρ c0 p j).Wf P χ t a) (wDart P (σ j) χ t) i) =
        fun a => (pSet P c0.st p \ D₀) \ Asg.U c0.Dw a := by
      intro p
      funext a
      rw [wf_ctxOf_eq P]
      ext x
      simp only [chRes, hD₀, mem_sdiff, mem_union]
      tauto
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => by rw [hres p])) (hc.trans
      (le_of_eq ?_))
    ring

end CriticalCounting.Walks.Prop31.Final
