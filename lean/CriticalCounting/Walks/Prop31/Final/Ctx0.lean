import CriticalCounting.Walks.Prop31.Final.Ana

/-!
# Walks Prop 3.1, lane L18 (Final): the context of one call of `Prop61At`

Blueprint B4 §0 (parameters) and §1 (objects O3–O8): for one call of Proposition 6.1 (lift data
`α, s`, sign, input `u`, directed start `st`, prior `D`) and the calibration/stopping parameters
`κ₀, b, R₀, τ₀`, the context `ctx0` of lane L13 (`Word.Ctx`) has `ρ_w = π`, `D_w = D_j`,
`S_cut = 2S`, and the row functional `b' = bpN` of lane L16. The outer prefix and the start dart of
the word are placeholders (overwritten by `ctxOf p j`).

## Main statements
* `ctx0`, `inst0_ctx0` (`Inst0` for `ctx0`), `oneWord_ctx0` (the left side of (eq:one) is read
  off `ctx0`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.WordA

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **The context of one call of `Prop61At`.** -/
def ctx0 (α : ℝ) (s : ℕ) (sg : Sgn) (u : Asg (Supp ρ) → ℂ) (st : HState V d) (D : Finset V)
    (S κ₀ b : ℝ) (R₀ : ℕ) (τ₀ : ℝ) : Ctx V d (Supp ρ) where
  ρw := rhoS ρ
  α := α
  s := s
  sg := sg
  Dw := (sysOf P Sst ℓ σ q ρ).Dw
  u := u
  st := st
  p := ⟨0, Fin.elim0⟩
  D := D
  σ₀ := (st.x, st.inc)
  κ₀ := κ₀
  b := b
  R₀ := R₀
  τ₀ := τ₀
  Sst := Sst
  Scut := 2 * S
  bp := fun v Wf β => bpN P (rhoS ρ) α s sg κ₀ b u v Wf β

variable {P Sst σ q ρ}

/-- `Inst0` for `ctx0`. -/
theorem inst0_ctx0 {α : ℝ} {s : ℕ} {sg : Sgn} {u : Asg (Supp ρ) → ℂ} {st : HState V d}
    {D : Finset V} {S Vb β κ₀ b : ℝ} {R₀ : ℕ} {τ₀ : ℝ}
    (hT : (sysOf P Sst ℓ σ q ρ).Trial α S s Vb β) (hα : 0 < α)
    (hA : (sysOf P Sst ℓ σ q ρ).Adm st D) (hD : AccLe G d Sst (indS D) Vb)
    (hκ0 : 0 ≤ κ₀) (hκ5 : κ₀ ≤ 1 / 5) (hb : 1 ≤ b) (hβ0 : 0 ≤ β) (hβb : β ≤ 1 / (8 * b))
    (hβ1 : β ≤ 1) (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) :
    Inst0 P Sst σ q ρ (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀) S Vb β where
  ρw := rfl
  Dw := rfl
  sst := rfl
  scut := rfl
  trial := hT
  α := hα
  adm := hA
  costD := hD
  κ0 := hκ0
  κ5 := hκ5
  b1 := hb
  β0 := hβ0
  βb := hβb
  β1 := hβ1
  hq := hq
  bp := rfl

/-- The left side of (eq:one) is read off `ctx0`. -/
theorem oneWord_ctx0 (α : ℝ) (s : ℕ) (sg : Sgn) (u : Asg (Supp ρ) → ℂ) (st : HState V d)
    (D : Finset V) (S κ₀ b : ℝ) (R₀ : ℕ) (τ₀ : ℝ) :
    (sysOf P Sst ℓ σ q ρ).oneWord α s sg st D u =
      (sysOf P Sst ℓ σ q ρ).oneWord (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).α
        (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).s
        (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).sg
        (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).st
        (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).D
        (ctx0 P Sst σ q ρ α s sg u st D S κ₀ b R₀ τ₀).u := rfl

end CriticalCounting.Walks.Prop31.Final
