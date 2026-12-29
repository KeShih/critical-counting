import CriticalCounting.Walks.SolveCost
import CriticalCounting.Walks.Cost.HCBase

/-!
# K-LA / K-ENUM: one-line time lemmas of the old priced primitives (v1, statement review P3)

Obligation `klakit`; design log `formalization/reports/KLA-design.md` §12.1 (P3).  The main-line
guard configuration lists a routine of a routine module only together with its time lemma
(`tools/guards/README.md` §3, `[routines]`; spec C6).  The previous project's `Walks/SolveCost`
(`readM`, `readV`, `isZeroQ`) and `Walks/Cost/HCBase` (`floorQ`, `castZ`) declare bare `charge`
primitives without a named time lemma; these are their time lemmas (`time_charge`), so that each
used primitive can be listed in `[routines]` instead of declaring the two files as kernel
(`eqC_time` exists already in `HCBase`).  Nothing here is a mirror; no `charge` is introduced.
-/

namespace CritFPTAS.KLA

open CriticalCounting.Ising.Cost
open CriticalCounting.Ising.Cost.TimeM

@[simp] theorem readM_time {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℚ) (i : Fin n) (j : Fin m) :
    (CriticalCounting.Walks.Solve.readM A i j).time = i.val + j.val + 2 := rfl

@[simp] theorem readV_time {α : Type} {n : ℕ} (v : Fin n → α) (i : Fin n) :
    (CriticalCounting.Walks.Solve.readV v i).time = i.val + 1 := rfl

@[simp] theorem isZeroQ_time (p : ℚ) :
    (CriticalCounting.Walks.Solve.isZeroQ p).time = (sizeQ p + sizeQ 0 + 1) ^ 2 := rfl

@[simp] theorem floorQ_time (x : ℚ) :
    (CriticalCounting.Walks.Cost.floorQ x).time = (sizeQ x + 1) ^ 2 := rfl

@[simp] theorem castZ_time (z : ℤ) :
    (CriticalCounting.Walks.Cost.castZ z).time = Nat.size z.natAbs + 1 := rfl

end CritFPTAS.KLA
