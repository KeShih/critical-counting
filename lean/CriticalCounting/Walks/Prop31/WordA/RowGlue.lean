import CriticalCounting.Walks.Prop31.WordA.CalPert
import CriticalCounting.Walks.Prop31.WordA.Nodes
import CriticalCounting.Walks.Prop31.Glue.LiftL6

/-!
# Walks Prop 3.1, lane L16: B4.0.1 in Lemma 7.1's weighted model (input closeness `OpLe`)

Blueprint B4.0.1 ("all lifted angles entering §9 are within `β` in operator norm of the true ones.
This is the hypothesis 'inputs differing by at most `γ` in norm' of the analytic observation").

`pertHyp_cal` / `rowHyp_cal` (and L8's chord rows) consume input closeness in L8's weighted form
`OpLe w (Λ.err s Y) γ` on `w = piW ρ s`, `Λ = liftSysL6` (L12). Here: every in-range node
(`NodeIn`) of the concrete system gives it, for both signs (`sgnB σ`).

## Main statement
* **`NodeIn.opLe`**: `OpLe (piW (rhoS ρ) s) ((liftSysL6 …).err (sgnB σ) (a ↦ Y(z; R ∖ U(a)))) β`.

## Deviations
None.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.WordA

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Glue CriticalCounting.Walks.Prop31.Sec8

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {P : PortNumbering G d} {Sst : Finset V} {m : ℕ} {ℓ : Fin m → ℕ}
  {σw : Fin m → Dart V d} {qw : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

/-- **B4.0.1, weighted form**: an in-range node's angle is an input within `β` (L8's `OpLe`). -/
theorem NodeIn.opLe (hd : 2 ≤ d) {α S Vb β' : ℝ} {s : ℕ}
    (hT : (sysOf P Sst ℓ σw qw ρ).Trial α S s Vb β') (hα : 0 < α) (hβ : 0 ≤ β') (sg : Sgn)
    {R : Finset V} {β : Option (Dart V d)} {c : ℝ} (h : NodeIn P Sst qw R β c)
    (hc : c ≤ Vb + 100 * S) :
    OpLe (piW (rhoS ρ) s) ((liftSysL6 (rhoS_pos ρ) s hα).err (sgnB sg)
      (fun a : AsgS (Supp ρ) s =>
        angO G d (R \ Asg.U (sysOf P Sst ℓ σw qw ρ).Dw a.1) (β.map Prod.fst))) β' :=
  (opLe_err_iff (piW_pos (rhoS_pos ρ) s) (isSimLift_sgn (rhoS_pos ρ) s hα sg) hβ _).2
    (h.inpOK σw ρ hd hT hα hβ sg hc).close

end CriticalCounting.Walks.Prop31.WordA
