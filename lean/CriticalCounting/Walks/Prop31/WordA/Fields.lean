import CriticalCounting.Walks.Prop31.WordA.Cost

/-!
# Walks Prop 3.1, lane L16: the node fields of L13's `TypeHyps` and `ExtHyps.Z`

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2):

> denote the maximum of `‖W̃u‖` at the parent and its candidate children by `M_t`. [...] At fixed
> failure the response vanishes, and at a source or the path cutoff it is bounded.

Blueprint B4.2.1 (`M_t ≤ C_M` on retained data), B4.2.5 (`‖s̃_t(j)u‖ ≤ CM_t`, every departure),
B4.2.8/B4.2.13 (`‖Z_σ‖ ≤ C_M` at the stop node of a continuation), all from B4.0.1 (Trial at the
root of the subtree query) and the cost bookkeeping of `Cost.lean`.

## Main statements
* `Std`: the standing hypotheses of one context (lift data of `sysOf`, `Trial`, outer admissibility,
  costs `c_P` of the outer prefix and `c_D` of the prior, calibration `0 ≤ κ₀ ≤ 1 ≤ b`,
  `β ≤ 1/(8b)`, `β ≤ γ_m`).
* **`word_node_bounds`**: at a word node whose list through `t` costs `c_W` with
  `c_P + c_D + c_W + 2 c_loc ≤ V_b + 100S`: `M_t ≤ C_M‖u‖`, `‖d̃_t u‖ ≤ C_D M_t`,
  `‖d̃_{t,i} u‖ ≤ C_D M_t` (`C_M = 320e⁵b²`, `C_D = (2 + 2C_mβ)·64e⁵b²`).
* **`cont_Z_le`**: at the stop node `σ` of the continuation of an ordinary departure,
  `‖Z_σ‖ ≤ C_M‖u‖` — L13's **`ExtHyps.Z`**.
* **`typeHyps_Ds`, `typeHyps_es`, `typeHyps_Do`, `typeHyps_eo`, `typeHyps_M`**: the fields of
  L13's `TypeHyps` verbatim (support words via the list bound (W1), raw ordinary words via the
  cutoff in `oC`).

## Deviations
`C_M`, `C_D` are polynomial in `b ≍ L²` (R-B4a MINOR 2, R-B4b MINOR 3); `C_m` is L9's fixed
(existential) constant of `mlift_close`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.FC

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σw : Fin m → Dart V d) (qw : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- `C_M = 320 e⁵ b²`. -/
def cM (b : ℝ) : ℝ := 320 * Real.exp 5 * b ^ 2

/-- `C_D = (2 + 2C_mβ)·64e⁵b²`. -/
def cD (Cm β b : ℝ) : ℝ := (2 + 2 * Cm * β) * (64 * Real.exp 5 * b ^ 2)

/-- The standing hypotheses of one context. -/
structure Std (c : Ctx V d (Supp ρ)) (S Vb β cP cDp Cm γm : ℝ) : Prop where
  ρw : c.ρw = rhoS ρ
  Dw : c.Dw = (sysOf P Sst ℓ σw qw ρ).Dw
  sstEq : c.Sst = Sst
  trial : (sysOf P Sst ℓ σw qw ρ).Trial c.α S c.s Vb β
  α : 0 < c.α
  β0 : 0 ≤ β
  base : Base P c Sst qw
  costP : AccLe G d Sst (indS (Sst \ pSet P c.st c.p)) cP
  costD : AccLe G d Sst (indS c.D) cDp
  κ0 : 0 ≤ c.κ₀
  κ1 : c.κ₀ ≤ 1
  b1 : 1 ≤ c.b
  βb : β ≤ 1 / (8 * c.b)
  βm : β ≤ γm
  Cm0 : 0 ≤ Cm
  mdiv : ∀ (Ψ : EuclideanSpace ℂ (AsgS (Supp ρ) c.s) ≃L[ℂ] EuclideanSpace ℂ (AsgS (Supp ρ) c.s))
    (Y0 Y1 : AsgS (Supp ρ) c.s → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
    ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β

/-- From L9 (`mdiv_lift`): the `mdiv` field holds for `β ≤ γ_m` with fixed `C_m, γ_m`. -/
theorem exists_mdiv : ∃ Cm > 0, ∃ γm > 0, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (Ψ : EuclideanSpace ℂ ι ≃L[ℂ] EuclideanSpace ℂ ι) (β : ℝ), 0 ≤ β → β ≤ γm →
    ∀ (Y0 Y1 : ι → ℝ), InpOK Ψ β Y0 → InpOK Ψ β Y1 →
      ‖liftCLM Ψ (fun a => ((Join.mDiv (Y0 a) (Y1 a) : ℝ) : ℂ))‖ ≤ 2 + 2 * Cm * β := by
  obtain ⟨Cm, hCm, γm, hγm, h⟩ := mdiv_lift.{0}
  exact ⟨Cm, hCm, γm, hγm, fun Ψ β h0 hβ Y0 Y1 hY0 hY1 => h Ψ Y0 Y1 β h0 hβ hY0 hY1⟩

variable {P Sst σw qw ρ}

section Ctx

variable {L : ℕ}

/-- **B4.2.1 + B4.2.5 at a word node**: `M_t ≤ C_M‖u‖`, `‖d̃_t u‖ ≤ C_D M_t`,
`‖d̃_{t,i} u‖ ≤ C_D M_t`. -/
theorem word_node_bounds (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (χ : Word d L) (t : ℕ) {cW : ℝ}
    (hW : AccLe G d Sst (c.preL P χ t) cW)
    (hrange : cP + cDp + cW + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤ Vb + 100 * S) :
    c.μC P χ t ≤ cM c.b * nrm c.ρw c.s c.u ∧
      ‖c.DvC P χ t‖ ≤ cD Cm β c.b * c.μC P χ t ∧
      ∀ i, ‖c.evC P χ t i‖ ≤ cD Cm β c.b * c.μC P χ t := by
  obtain ⟨hρw, hDw, -, hT, hα, hβ0, hB, hcP, hcD, hκ, hκ1, hb, hβb, -, hCm0, hmd⟩ := hS
  have hN := nodeIn_word P c Sst qw hB hcP hcD χ t hW
  obtain ⟨hpar, hch⟩ := hN.nclose_all σw ρ hd hT hα hβ0 c.sg (c.vT P)
    (accLe_singleton P hd Sst _) (cloc_nonneg _ _)
    (fun b _ i => accLe_er P hd Sst b i) (cloc_nonneg _ _) hrange
  have hWf := Wf_eq P c χ t
  clear hN hT hB hcP hcD hW
  obtain ⟨ρw, α, s, sg, Dw, u, st, p, D, σ₀, κ₀, b, R₀, τ₀, Sst', Scut, bp⟩ := c
  simp only at hρw hDw hα hκ hκ1 hb hβb hmd hpar hch hWf ⊢
  subst hρw hDw
  have hm0 : 0 ≤ 2 + 2 * Cm * β := by positivity
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [Ctx.μC, hWf]
    exact mnode_le P (rhoS_pos ρ) s hα sg hd hκ hκ1 hb hβb _ _ _ hpar hch u
  · simp only [Ctx.DvC, Ctx.μC, hWf]
    exact nodeD_le_M P (rhoS_pos ρ) s hα sg hd hκ hκ1 hb hβb _ _ _ hpar hm0
      (hmd _ _ _ hpar.1 hpar.2) u
  · have key := childD_le_M P (rhoS_pos ρ) s hα sg hd hκ hκ1 hb hβb _ _ _ i (hch i) hm0
      (hmd _ _ _ (hch i).1 (hch i).2) u
    simp only [Ctx.evC, Ctx.μC]
    rw [hWf]
    simp only [cD]
    exact key

/-- **`‖Z‖ ≤ C_M‖u‖` at an in-range continuation node** (`NodeIn` of cost `c_n`). -/
theorem cont_node_Z (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (χ : Word d L) (t : ℕ) {H : ℕ}
    (γ : Word d H) (s : ℕ) {cn : ℝ}
    (hN : NodeIn P Sst qw (c.cR P χ t γ s) (c.cDart P χ t γ s) cn)
    (hrange : cn + cloc (Fintype.card V) d ≤ Vb + 100 * S) :
    c.cZ P χ t γ s ≤ cM c.b * nrm c.ρw c.s c.u := by
  obtain ⟨hρw, hDw, -, hT, hα, hβ0, -, -, -, hκ, hκ1, hb, hβb, -, -, -⟩ := hS
  have hpar := hN.nclose σw ρ hd hT hα hβ0 c.sg (c.vT P)
    (accLe_singleton P hd Sst _) (cloc_nonneg _ _) hrange
  have hWf := cWf_eq P c χ t γ s
  clear hN hT
  obtain ⟨ρw, α, s', sg, Dw, u, st, p, D, σ₀, κ₀, b, R₀, τ₀, Sst', Scut, bp⟩ := c
  simp only at hρw hDw hα hκ hκ1 hb hβb hpar hWf ⊢
  subst hρw hDw
  simp only [Ctx.cZ, hWf]
  exact nrm_nodeW_le (rhoS_pos ρ) s' hα sg hd hκ hκ1 hb hβb _ _ _ hpar.1 hpar.2 u

/-- **L13's `ExtHyps.Z`**: at the stop node `σ` of the continuation of an ordinary departure,
`‖Z_σ‖ ≤ C_M‖u‖`. Ranges: the word list through `t` (ordinary) and every continuation list before
the stop cost `≤ Scut`, with `c_P + c_D + Scut + c_loc ≤ V_b + 100S`. -/
theorem cont_Z_le (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (χ : Word d L) (t : ℕ)
    (ho : c.oC P χ t) (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d ≤ Vb + 100 * S)
    {H : ℕ} (γ : Word d H) :
    c.cZ P χ t γ (c.cSig P χ t γ) ≤ cM c.b * nrm c.ρw c.s c.u := by
  classical
  have hSst := hS.sstEq
  rcases hσ : c.cSig P χ t γ with _ | s
  · have hW : AccLe G d Sst (c.preL P χ t) c.Scut := hSst ▸ ho.2.2
    have hN := nodeIn_word P c Sst qw hS.base hS.costP hS.costD χ t hW
    rw [← cR_zero P c χ t γ, ← cDart_zero P c χ t γ] at hN
    exact cont_node_Z hd hS χ t γ 0 hN hrange
  · have hlt : s < c.cSig P χ t γ := by omega
    have hns : ¬ c.cStop P χ t γ s := by
      have := not_of_lt_hitTime (T := H) (Q := c.cStop P χ t γ) (s := s)
      unfold Ctx.cSig at hlt
      exact this (by convert hlt)
    have hC : AccLe G d Sst (c.cList P χ t γ s) c.Scut := by
      have : AccLe G d c.Sst (c.cList P χ t γ s) c.Scut := by
        by_contra h; exact hns (Or.inr h)
      exact hSst ▸ this
    exact cont_node_Z hd hS χ t γ (s + 1)
      (nodeIn_cont P c Sst qw hS.base hS.costP hS.costD χ t γ s hC) hrange

/-! ### The fields of L13's `TypeHyps` -/

/-- The list of the word through `t < L` is dominated by the whole word's list. -/
lemma preL_le_nbhdList (c : Ctx V d (Supp ρ)) (χ : Word d L) {t : ℕ} (ht : t < L) (z : V) :
    c.preL P χ t z ≤ nbhdList P c.σ₀ χ z := by
  unfold Ctx.preL nbhdList
  refine add_le_add le_rfl ?_
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    (fun _ _ _ => nbO_nonneg (G := G) _ _)

/-- **`TypeHyps.M`** (B4.2.1). -/
theorem typeHyps_M (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t, t < L → c.oC P χ t → c.μC P χ t ≤ cM c.b * nrm c.ρw c.s c.u :=
  fun χ t _ ho => (word_node_bounds hd hS χ t (hS.sstEq ▸ ho.2.2) hrange).1

/-- **`TypeHyps.Do`** (B4.2.5, ordinary raw departures). -/
theorem typeHyps_Do (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t, t < L → c.oC P χ t → ‖c.DvC P χ t‖ ≤ cD Cm β c.b * c.μC P χ t :=
  fun χ t _ ho => (word_node_bounds hd hS χ t (hS.sstEq ▸ ho.2.2) hrange).2.1

/-- **`TypeHyps.eo`** (B4.2.5, ordinary raw departures). -/
theorem typeHyps_eo (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t i, t < L → c.oC P χ t → ‖c.evC P χ t i‖ ≤ cD Cm β c.b * c.μC P χ t :=
  fun χ t i _ ho => (word_node_bounds hd hS χ t (hS.sstEq ▸ ho.2.2) hrange).2.2 i

/-- **`TypeHyps.Ds`** (B4.2.5, every departure of a supported word, via (W1)). -/
theorem typeHyps_Ds (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (ρj : Word d L → ℝ) {cW : ℝ}
    (hW1 : ∀ χ, ρj χ ≠ 0 → AccLe G d Sst (nbhdList P c.σ₀ χ) cW)
    (hrange : cP + cDp + cW + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ χ, ρj χ ≠ 0 → ∀ t, t < L → ‖c.DvC P χ t‖ ≤ cD Cm β c.b * c.μC P χ t :=
  fun χ hχ t ht => (word_node_bounds hd hS χ t
    ((hW1 χ hχ).mono (preL_le_nbhdList c χ ht) le_rfl) hrange).2.1

/-- **`TypeHyps.es`** (B4.2.5, every departure of a supported word, via (W1)). -/
theorem typeHyps_es (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (ρj : Word d L → ℝ) {cW : ℝ}
    (hW1 : ∀ χ, ρj χ ≠ 0 → AccLe G d Sst (nbhdList P c.σ₀ χ) cW)
    (hrange : cP + cDp + cW + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ χ, ρj χ ≠ 0 → ∀ t i, t < L → ‖c.evC P χ t i‖ ≤ cD Cm β c.b * c.μC P χ t :=
  fun χ hχ t i ht => (word_node_bounds hd hS χ t
    ((hW1 χ hχ).mono (preL_le_nbhdList c χ ht) le_rfl) hrange).2.2 i

end Ctx

end CriticalCounting.Walks.Prop31.WordA
