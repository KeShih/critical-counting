import CriticalCounting.Walks.Prop31.Wire9.OneWord

/-!
# Walks Prop 3.1, lane L18 (Final): definitions of the final assembly of Proposition 6.1

Paper (*Critical Ising and hard-core counting by compressing walks*, §7 "Where the bounds apply",
tex ~600): "Cut every auxiliary raw descent at `b > 2S` [...] any prior assembled from a bounded
number of pieces [...] costs `< b(D) + 100S`."  Blueprint B4 §6 (assembly), I11, R-B4b MINOR 2.

## Contents
* `RetS P Sst st c p`: the outer prefix `p` is *retained* at level `c`: `b_{S_*}(S_* ∖ S_p) ≤ c`
  (the erasures of the outer prefix are cheap). For `c = S` its complement has raw mass
  `≤ |V| e^{-L⁴}` (L3 path bound).
* `cutOK`: the *cutoff indicator* of a continuation node `(s, γ)` (`γ : Word d s`): every list
  `cList(γ, s')`, `s' < s`, costs at most `S_cut`. It does not depend on the outer prefix `p`.
* `zNc`, `zJc`, `JnC`: lane L17's row functional `Jn` with the two join terms `zN`, `zJ`
  multiplied by `cutOK`.

## Deviation (repair of the wiring of L14/L17; no change of the paper's claims)
Lane L17's `third_wired` carries the joins `hJ`, `hJz` for **every** live continuation node,
including nodes whose prior is out of range (list cost `> S_cut`), where neither (eq:trial)
nor (eq:join) is available. Such nodes are never used before the stopping time `σ` (stop (d)
of `cStop`), so here the join terms are multiplied by `cutOK`; `third_wiredC` (`ThirdC.lean`)
then needs the joins only at in-range nodes (paper I11: "cut every auxiliary raw descent").
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Final

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Away CriticalCounting.Walks.Prop31.Wire9
  CriticalCounting.HardCore.Walk

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V)

/-- **Retained outer prefixes** at level `c`: `b_{S_*}(S_* ∖ S_p) ≤ c`. -/
def RetS (st : HState V d) (c : ℝ) (p : Pref d) : Prop :=
  AccLe G d Sst (indS (Sst \ pSet P st p)) c

noncomputable instance (st : HState V d) (c : ℝ) : DecidablePred (RetS P Sst st c) :=
  Classical.decPred _

variable {m : ℕ} {ℓ : Fin m → ℕ} (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j)))
  (c0 : Ctx V d (Supp ρ))

/-- **The cutoff indicator** of the continuation node `(s, γ)` of departure `t` of the word `χ`
of type `j`: all lists `cList(γ, s')`, `s' < s`, cost at most `S_cut` (`p`-independent). -/
def cutOK (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : Prop :=
  ∀ s' < s, AccLe G d c0.Sst ((ctxOf σ ρ c0 c0.p j).cList P χ t γ s') c0.Scut

open Classical in
/-- `zN` multiplied by the cutoff indicator. -/
def zNc (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) : ℝ :=
  if cutOK P σ ρ c0 j χ t s γ then zN P Sst σ ρ c0 p j χ t s γ else 0

open Classical in
/-- `zJ` multiplied by the cutoff indicator. -/
def zJc (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) (z : V) : ℝ :=
  if cutOK P σ ρ c0 j χ t s γ then zJ P Sst σ ρ c0 p j χ t s γ z else 0

/-- **The row functional with cut-off join terms** (`Jn` of `Wire9.Third` with `zNc`, `zJc`). -/
def JnC (c : ℝ) (R₀ W : ℕ) (T : Finset V) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ)
    (γ : Word d s) : ℝ :=
  i0N P σ ρ c0 p j χ t s γ + c *
    ((∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z) *
        zNc P Sst σ ρ c0 p j χ t s γ +
      (∑ z, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z * Aχ P σ j χ z) *
        zNc P Sst σ ρ c0 p j χ t s γ +
      retN P Sst σ ρ c0 W p j χ t s γ +
      2 * ∑ z ∈ T, Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z *
        zJc P Sst σ ρ c0 p j χ t s γ z)

/-! ### Basic facts -/

lemma zNc_nonneg (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ zNc P Sst σ ρ c0 p j χ t s γ := by
  unfold zNc; split_ifs
  · exact zN_nonneg P Sst σ ρ c0 p j χ t s γ
  · exact le_rfl

lemma zJc_nonneg (hρ : ∀ j ω, 0 < c0.ρw j ω) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j))
    (t s : ℕ) (γ : Word d s) (z : V) : 0 ≤ zJc P Sst σ ρ c0 p j χ t s γ z := by
  unfold zJc; split_ifs
  · exact zJ_nonneg P Sst σ ρ c0 hρ p j χ t s γ z
  · exact le_rfl

lemma JnC_nonneg (hρ : ∀ j ω, 0 < c0.ρw j ω) {c : ℝ} (hc : 0 ≤ c) (R₀ W : ℕ) (T : Finset V)
    (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t s : ℕ) (γ : Word d s) :
    0 ≤ JnC P Sst σ ρ c0 c R₀ W T p j χ t s γ := by
  unfold JnC
  have h0 : 0 ≤ i0N P σ ρ c0 p j χ t s γ := by unfold i0N; split_ifs <;> positivity
  have hK : ∀ z, 0 ≤ Kle (Geom.onSet G Sst) d R₀ (endV P (cstF P Sst σ c0.D j χ t) s γ) z :=
    fun z => Kle_nonneg _ _ _ _
  have h1 := sum_nonneg fun z (_ : z ∈ c0.D) => hK z
  have h2 := sum_nonneg fun z (_ : z ∈ univ) => mul_nonneg (hK z) (Aχ_nonneg P σ j χ z)
  have h3 := sum_nonneg fun z (_ : z ∈ T) =>
    mul_nonneg (hK z) (zJc_nonneg P Sst σ ρ c0 hρ p j χ t s γ z)
  have h4 := zNc_nonneg P Sst σ ρ c0 p j χ t s γ
  have h5 := retN_nonneg P Sst σ ρ c0 W p j χ t s γ
  positivity

/-- `JnC = Jn` at nodes passing the cutoff. -/
lemma JnC_eq_Jn {c : ℝ} (R₀ W : ℕ) (T : Finset V) (p : Pref d) (j : Fin m) (χ : Word d (ℓ j))
    (t s : ℕ) (γ : Word d s) (h : cutOK P σ ρ c0 j χ t s γ) :
    JnC P Sst σ ρ c0 c R₀ W T p j χ t s γ = Jn P Sst σ ρ c0 c R₀ W T p j χ t s γ := by
  unfold JnC Jn zNc zJc
  simp only [if_pos h]

end CriticalCounting.Walks.Prop31.Final
