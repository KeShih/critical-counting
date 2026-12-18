import CriticalCounting.Walks.Prop31.WordA.CancelCtx
import CriticalCounting.Walks.Prop31.Word.Global

/-!
# Walks Prop 3.1, lane L16: the `b'` fields of L13's `TypeHyps` (B4.2.4)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, (eq:cancel)):

> `‖(d̃_t + d̃_{ti}) u‖ ⪯ b'_t`, `b'_t ⪯ M_t`.

L13's `TypeHyps` carries, at every ordinary raw departure, `β0 : 0 ≤ b'_t`, `βμ : b'_t ≤ C_β M_t`
and `cancel : ‖d̃_t u + d̃_{t,i} u‖ ≤ P_c b'_t`, for the context functional `c.bp` (which takes the
target `v` first; L13 evaluates it at `v = c.vT P = v_p`). Here `c.bp` is L16's `bpN` (hypothesis
`BpIs P c`: `c.bp = fun v Wf β => bpN … v Wf β`), one functional for every outer prefix.

## Main statements
* **`typeHyps_β0`**, **`typeHyps_βμ`** (`C_β = √(22 + 18d)`), **`typeHyps_cancel`**
  (`P_c = Pcan d b (2 + 2C_mβ)`), under `Std`, `κ₀ ≤ 1/5`, `β ≤ 1`, the range condition of
  `Fields.lean` and `hbp`.

* **`bpIs_ctxOf`**: `BpIs P c0 → ∀ p j, BpIs P (ctxOf σ ρ c0 p j)` (`ctxOf` keeps all fields used
  by `bpN`), so one `c0.bp := fun v Wf β => bpN … v Wf β` serves every outer prefix and word type.

## Deviations / interface
None (uses L13's interface `Ctx.bp : V → (Asg → Finset V) → Option Dart → ℝ`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.FC

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))} {L : ℕ}

/-- The context functional is L16's `b'` (`bpN`), as a function of the target `v`. -/
def BpIs (P : PortNumbering G d) (c : Ctx V d (Supp ρ)) : Prop :=
  c.bp = fun v Wf β => bpN P c.ρw c.α c.s c.sg c.κ₀ c.b c.u v Wf β

/-- **One `bp` for all outer prefixes**: `ctxOf` keeps every field used by `bpN`. -/
theorem bpIs_ctxOf (σ : Fin m → Dart V d) {c0 : Ctx V d (Supp ρ)} (h : BpIs P c0) (p : Pref d)
    (j : Fin m) : BpIs P (Word.ctxOf σ ρ c0 p j) := h

/-- The concrete context functional: `c0.bp := fun v Wf β => bpN … v Wf β` satisfies `BpIs` for
every `ctxOf σ ρ c0 p j`. -/
theorem bpIs_ctxOf_of_eq (σ : Fin m → Dart V d) {c0 : Ctx V d (Supp ρ)}
    (hbp : c0.bp = fun v Wf β => bpN P c0.ρw c0.α c0.s c0.sg c0.κ₀ c0.b c0.u v Wf β) :
    ∀ p j, BpIs P (Word.ctxOf σ ρ c0 p j) := fun p j => bpIs_ctxOf σ hbp p j

/-- **The node facts behind `β0, βμ, cancel`** at a word node of list cost `c_W`. -/
theorem word_node_bp (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (hκ5 : c.κ₀ ≤ 1 / 5) (hβ1 : β ≤ 1)
    (hbp : BpIs P c) (χ : Word d L) (t : ℕ) {cW : ℝ} (hW : AccLe G d Sst (c.preL P χ t) cW)
    (hrange : cP + cDp + cW + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤ Vb + 100 * S) :
    0 ≤ c.βC P χ t ∧ c.βC P χ t ≤ √(22 + 18 * d) * c.μC P χ t ∧
      ∀ i, ‖c.DvC P χ t + c.evC P χ t i‖ ≤ Pcan d c.b (2 + 2 * Cm * β) * c.βC P χ t := by
  obtain ⟨hρw, hDw, -, hT, hα, hβ0, hB, hcP, hcD, hκ, hκ1, hb, hβb, -, hCm0, hmd⟩ := hS
  have hN := nodeIn_word P c Sst qw hB hcP hcD χ t hW
  obtain ⟨hpar, hch⟩ := hN.nclose_all σw ρ hd hT hα hβ0 c.sg (c.vT P)
    (accLe_singleton P hd Sst _) (cloc_nonneg _ _)
    (fun b _ i => accLe_er P hd Sst b i) (cloc_nonneg _ _) hrange
  have hWf := Wf_eq P c χ t
  clear hN hT hB hcP hcD hW
  obtain ⟨ρw, α, s, sg, Dw, u, st, p, D, σ₀, κ₀, b, R₀, τ₀, Sst', Scut, bp⟩ := c
  simp only [BpIs] at hρw hDw hα hκ hκ1 hκ5 hb hβb hmd hpar hch hWf hbp ⊢
  subst hρw hDw
  have hm0 : 0 ≤ 2 + 2 * Cm * β := by positivity
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [Ctx.βC, hbp]; exact bpN_nonneg _ _ _ _ _ _ _ _ _ _ _
  · simp only [Ctx.βC, Ctx.μC, hbp, hWf]
    exact bpN_le_M P hd (rhoS_pos ρ) s hα sg hβ0 hβ1 u _ _ _ hpar hch
  · have key := cancel_node P hd (rhoS_pos ρ) s hα sg hκ hκ5 hb hβb u _ _ _ hpar hch hm0
      (fun i => hmd _ _ _ (hch i).1 (hch i).2) i
    simp only [Ctx.DvC, Ctx.evC, Ctx.βC, hbp]
    rw [hWf]
    exact key

/-- **`TypeHyps.β0`**. -/
theorem typeHyps_β0 (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (hκ5 : c.κ₀ ≤ 1 / 5) (hβ1 : β ≤ 1)
    (hbp : BpIs P c)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t, t < L → c.oC P χ t → 0 ≤ c.βC P χ t :=
  fun χ t _ ho => (word_node_bp hd hS hκ5 hβ1 hbp χ t (hS.sstEq ▸ ho.2.2) hrange).1

/-- **`TypeHyps.βμ`** with `C_β = √(22 + 18d)`. -/
theorem typeHyps_βμ (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (hκ5 : c.κ₀ ≤ 1 / 5) (hβ1 : β ≤ 1)
    (hbp : BpIs P c)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t, t < L → c.oC P χ t → c.βC P χ t ≤ √(22 + 18 * d) * c.μC P χ t :=
  fun χ t _ ho => (word_node_bp hd hS hκ5 hβ1 hbp χ t (hS.sstEq ▸ ho.2.2) hrange).2.1

/-- **`TypeHyps.cancel`** ((eq:cancel)) with `P_c = Pcan d b (2 + 2C_mβ)`. -/
theorem typeHyps_cancel (hd : 2 ≤ d) {c : Ctx V d (Supp ρ)} {S Vb β cP cDp Cm γm : ℝ}
    (hS : Std P Sst σw qw ρ c S Vb β cP cDp Cm γm) (hκ5 : c.κ₀ ≤ 1 / 5) (hβ1 : β ≤ 1)
    (hbp : BpIs P c)
    (hrange : cP + cDp + c.Scut + cloc (Fintype.card V) d + cloc (Fintype.card V) d ≤
      Vb + 100 * S) :
    ∀ (χ : Word d L) t i, t < L → c.oC P χ t →
      ‖c.DvC P χ t + c.evC P χ t i‖ ≤ Pcan d c.b (2 + 2 * Cm * β) * c.βC P χ t :=
  fun χ t i _ ho => (word_node_bp hd hS hκ5 hβ1 hbp χ t (hS.sstEq ▸ ho.2.2) hrange).2.2 i

end CriticalCounting.Walks.Prop31.WordA
