import CriticalCounting.Ising.SpineBinaryGram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/-!
# Enumerating a positive joint row without deciding real positivity

A positive transition is recognized by the sign of the scaled integer
kernel. Only these letters are paired with the base-M digits at the
actual children. The only order required as input is a code for the
one-site alphabet, not a numbering of blocks or assignments. The
resulting row function takes the current archive as an argument; no
enumeration of all possible archives is required.

Integration notes (review). This module supplies the enumeration that SpineBinaryGram.grid took as an input. `active` selects letters by the sign of the scaled integer kernel, and `active_iff` proves that this is exact membership of the block in the positive support (given a > 0). `labels` is a compiled bijection Fin(width−1+1) ≃ Choice with width = |active|·m^{#children}. `rows` assembles the Positive.Archive fun i W v => grid … (labels …), evaluated on demand. This closes BinaryGram's open items 'the Archive itself' and 'a computable e'. `rows_minimize` is SpineBuilder.integer_minimizes applied to this archive. It holds for every Archive, because Grid carries its exactness certificates, so its only content is that `rows` is well-typed. `line_keys` bounds the total number of pair keys by N(h+1)(hm)^2 under the hypothesis that every node has at most one child. That hypothesis must still be supplied for the actual micro chain (e.g. via Micro.physical_children), which is not done here. Still open, as in SpineBinaryGram: ψ is psi/p by fiat (no Oracle E ψ ζ, no computation of psi from graph tests or emit); I, J, D, E and T are abstract and not instantiated for an Ising row; tables_step is not composed (one line given an Oracle); the sweep goes through the noncomputable Compact.mkReps; and Pool.Hybrid is not constructed. Key counts are not operation or bit counts. This project has no cost model.

Contributed through the Dot helper handoff resumed-forecast-20261213/ising-spine-active-labels (sha256 06417f91...); rechecked here.
-/

open Finset
open CriticalCounting.Integration
open CriticalCounting.Integration.Tapes
open CriticalCounting.Integration.Tapes.MarkovForest
open CriticalCounting.Integration.Tapes.Compact
open CriticalCounting.Integration.Tapes.Compact.DP

set_option linter.unusedSectionVars false
namespace CriticalCounting.Ising.Spine.Positive.BinaryGram

variable {N M K L h a b c : ℕ} [NeZero M] {σ Z A : Type}
  [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Z] [DecidableEq A]
  {T : MarkovForest N σ} {f : Fin K → PairFactor N σ} {g : Fin L → PairFactor N σ}
  (code : σ ≃ Fin h) (I : Input T f a b) (t : Fin N) (y : Option σ)

def active : Finset (Fin h) :=
  univ.filter fun i => 0 < I.kern t y (code.symm i)

theorem active_iff (ha : 0 < a) (z : Block T t M) :
    code z.1 ∈ active code I t y ↔ z ∈ support T t y M := by
  simp only [active, support, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  have hz : 0 < (I.kern t y z.1 : ℝ) ↔ 0 < I.kern t y z.1 := Int.cast_pos
  have hu : 0 < uw (T.children t).card M :=
    inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) _)
  rw [← hz, I.hk, weight, mul_pos_iff_of_pos_right (Nat.cast_pos.mpr ha : (0:ℝ) < a),
    mul_pos_iff_of_pos_right hu]

theorem active_pos (ha : 0 < a) : 0 < (active code I t y).card := by
  obtain ⟨w⟩ := choice_nonempty T t y (M := 1)
  exact card_pos.mpr ⟨_, (active_iff code I t y ha w.val).mpr w.property⟩

def activeBlocks (m : ℕ) [NeZero m] (ha : 0 < a) :
    (↥(active code I t y) × Slots (T.children t) m) ≃ Choice T t y m where
  toFun z := ⟨(code.symm z.1.val, z.2),
    (active_iff code I t y ha (code.symm z.1.val, z.2)).mp (by
      simpa only [Equiv.apply_symm_apply] using z.1.property)⟩
  invFun z := (⟨code z.val.1,(active_iff code I t y ha z.val).mpr z.property⟩, z.val.2)
  left_inv z := Prod.ext (Subtype.ext (code.apply_symm_apply z.1.val)) rfl
  right_inv z := Subtype.ext (Prod.ext (code.symm_apply_apply z.val.1) rfl)

def width (m : ℕ) : ℕ := (active code I t y).card * m ^ (T.children t).card

theorem width_pos (m : ℕ) [NeZero m] (ha : 0 < a) : 0 < width code I t y m :=
  Nat.mul_pos (active_pos code I t y ha) (pow_pos (NeZero.pos m) _)

def labels (m : ℕ) [NeZero m] (ha : 0 < a) :
    Fin (width code I t y m - 1 + 1) ≃ Choice T t y m :=
  let F := active code I t y
  let C := T.children t
  let digit : Slots C m ≃ Fin (m^C.card) :=
    (Equiv.arrowCongr (C.orderIsoOfFin rfl).toEquiv.symm (Equiv.refl (Fin m))).trans
      finFunctionFinEquiv
  let hlen : width code I t y m - 1 + 1 = F.card * m^C.card :=
    Nat.sub_add_cancel (width_pos code I t y m ha)
  (finCongr hlen).trans (finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (F.orderIsoOfFin rfl).toEquiv digit.symm).trans
      (activeBlocks code I t y m ha)))

theorem width_eq (m : ℕ) [NeZero m] (ha : 0 < a) :
    width code I t y m = Fintype.card (Choice T t y m) := by
  simpa only [Fintype.card_fin, Nat.sub_add_cancel (width_pos code I t y m ha)] using
    Fintype.card_congr (labels code I t y m ha)

def parents : List (Option σ) :=
  none :: (List.finRange h).map (fun i => some (code.symm i))

theorem parents_mem (u : Option σ) : u ∈ parents code := by
  cases u with
  | none => exact List.mem_cons_self
  | some i =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨code i,List.mem_finRange _,congrArg some (code.symm_apply_apply i)⟩)

theorem parents_length : (parents code).length = h + 1 := by simp [parents]

/-- This counts one channel of the key lists, not DP operation or bit cost. -/
theorem line_keys (m : ℕ) [NeZero m] (ha : 0 < a)
    (hl : ∀ i, (T.children i).card ≤ 1) :
    ∑ i, ∑ v : Option σ, (pairKeys (width code I i v m - 1 + 1)).length ≤
      N * (h + 1) * (h * m)^2 := by
  have hσ : Fintype.card σ = h := by simpa using Fintype.card_congr code
  calc
    _ ≤ ∑ _i : Fin N, ∑ _v : Option σ, (h * m)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
      simpa only [hσ, pow_one] using keyed T i v (labels code I i v m ha) (hl i)
    _ = _ := by simp [Fintype.card_option, hσ, mul_assoc]

variable (D : Tests N K L σ A) (E : Exterior Z A) (J : Input T g a c)

/-- The archive interface is an on-demand function. Its proof of
minimization needs no choice of real-valued minimizers or labellings. -/
def rows (m : ℕ) [NeZero m]
    (hf : D.accept = fun i => (f i).toFactor) (hg : D.signed = fun i => (g i).toFactor)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : σ) (ψ : Finset A → ℝ)
    (psi : Finset A → ℤ) {p : ℕ} (hp : 0 < p) (hψ : ∀ s, ψ s * p = (psi s : ℝ)) :
    Positive.Archive T D E ψ m :=
  fun i W v => grid T i v D E W I J hf hg ha hb hc d ψ psi hp hψ
    (parents code) (parents_mem code) (labels code I i v m ha)

theorem rows_minimize (m : ℕ) [NeZero m]
    (hf : D.accept = fun i => (f i).toFactor) (hg : D.signed = fun i => (g i).toFactor)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : σ) (ψ : Finset A → ℝ)
    (psi : Finset A → ℤ) {p : ℕ} (hp : 0 < p) (hψ : ∀ s, ψ s * p = (psi s : ℝ)) :
    Minimizes T D E ψ (integerPick T D E ψ
      (rows code I D E J m hf hg ha hb hc d ψ psi hp hψ)) :=
  integer_minimizes T D E ψ _

end CriticalCounting.Ising.Spine.Positive.BinaryGram
