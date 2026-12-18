import CriticalCounting.Walks.Prop31.Lift.Transport
import CriticalCounting.Walks.Prop31.Lift.Expect
import CriticalCounting.Walks.Prop31.Scale.Path

/-!
# Walks Prop 3.1, lane L6: the concrete instance of §6 and the statement of Proposition 6.1

Paper (*Critical Ising and hard-core counting by compressing walks*, §6, tex 497–503):

> Use the tree of internally legal prefixes of a directed start. Restrictions from this tree itself
> stop a branch. The prior `D` and the vacancies `U` of the assignment enter every row without
> pruning the tree. Deleted sites have angle zero. Write `Y^D_p` for the angle at the last vertex
> after these deletions and the emissions of the strict prefix. Here `D` includes the initial
> predecessor of each word as well as that of the directed start.
>
> **Proposition 6.1 (One added word).** If (eq:trial) holds on `ℋ_s` for all directed starts and
> priors of cost `≤ V + 100P`, then for every directed start and prior of cost `≤ V`
> `𝔼 Σ_{j<σ} ∫ ‖(Ỹ^{D ∪ D_χ}_{π_j} − Ỹ^D_{π_j}) u‖² dχ ≤ P ‖u‖²`.            (eq:one)

Blueprint B2 O1–O4, O10, O11, (Std), §5 ("Proposition 6.1 (paper), exact statement used as the
interface"), with review R-B2 (MINOR 2: explicit `L ≥ C_P + log(n+2)`; MINOR 4: the polynomial
`S` dominates every local deletion cost; Trial alignment: one definition of admissible priors).

## The instance (`sysOf`)

* Graph `G` on `V`, injective port numbering `P`, current vertex set `S_* = Sst`.
* Word types `j : Fin m`: start dart `σ j`, initial predecessor `q j` (`P.nbr (σ j) = some (q j)`),
  length `ℓ j`, law `ρ` (L2's `Anova.PW`, a product of probability vectors); the value set of
  type `j` is the **support** `Supp ρ j = {v // ρ_j(v) ≠ 0}` (B2 C8); erasures
  `D_j(v) = wErase P (some (σ j)) v` (L5's nominal erasures, independent of any alive set).
* Directed starts (`DirStart`, O2): `P.Good st`, predecessor `u` on the incoming port, and
  `st.S = S_* ∖ {u}`. The prefix tree `prefTree P st` = live words `(t, w)` (`t ≤ |st.S|`), weight
  `Hist.mu P st t w = d^{-t}`; root = the empty word.
* Angle (O10): `angAt P st (t,w) E = hcAngle G λ (S_p ∖ E) v_p` with `(S_p, v_p)` the state after `w`
  (`0` on a dead word, never used: dead words are not in the tree).
* Admissible prior (B2 O3, R-B2 "Trial" alignment): contains the predecessor of the start and the
  initial predecessor `q j` of every word type; nothing else (no legality). Cost:
  `Cst D c ↔ AccLe G d S_* (indS D) c` (L5's `b_{S_*}(D) ≤ c`).

## `Prop61 d` (exact interface)

`∃ c₀ K₀` (thresholds for the polynomial `S = c_S L^{K_S}`, i.e. (Std)(P): `S` dominates all
input bounds, `max_v b(N[v])`, every bounded local deletion cost and the path allowance — chosen
by the prover of Prop 6.1), `∀ c_S ≥ c₀, K_S ≥ K₀, ∃ C_P C₁ C_β C_α` such that for every instance
with `L ≥ C_P + log(n+2)`, `R = L`, `m ≤ 2(n+2)` word types satisfying (W1)–(W3) at level `S`
(internal liveness, density `≤ e^{2L²}` against the nominal walk, `b(A_j) ≤ S` surely,
`b(Σ_j 𝔼 A_j) ≤ S`; lists in L3's `nbW ∘ nomPath` form, as in L5's `I41`):
`(sysOf …).Prop61At S L L C₁ C_β C_α` — i.e. for all `s ≤ R`, `S ≤ V ≤ 2000(R+2)S`,
`0 < β ≤ L^{-C_β}`, `0 < α ≤ (β/L)^{C_α}`: `Trial(s, V, β)` ⇒ (eq:one) with constant `L^{C₁}`, both
signs, every `u`, every directed start, every admissible prior with `b(D) ≤ V`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Scale

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- A directed start with predecessor `u` and current vertex set `S_*` (B2 O2). -/
def DirStart (P : PortNumbering G d) (Sst : Finset V) (st : HState V d) (u : V) : Prop :=
  P.Good st ∧ P.nbr st.x st.inc = some u ∧ st.S = Sst.erase u

/-- Prefixes: words of any length. -/
abbrev Pref (d : ℕ) := Σ t : ℕ, Word d t

/-- The tree of internally legal prefixes of a start (B2 O2). -/
def prefTree (P : PortNumbering G d) (st : HState V d) : Finset (Pref d) :=
  (range (st.S.card + 1)).sigma fun t => univ.filter fun w : Word d t => (P.runF st t w).isSome

/-- The angle at the last vertex of a prefix, given the vacancy set `E` (B2 O10). -/
def angAt (P : PortNumbering G d) (st : HState V d) (p : Pref d) (E : Finset V) : ℝ :=
  match P.runF st p.1 p.2 with
  | none => 0
  | some s' => hcAngle G (lamC d) (s'.S \ E) s'.x

/-- **The concrete §6 data** of an instance (B2 O1–O4, O10). -/
def sysOf (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} (ℓ : Fin m → ℕ)
    (σ : Fin m → Dart V d) (q : Fin m → V) (ρ : Anova.PW (fun j => Word d (ℓ j))) :
    Sys (Supp ρ) V (HState V d) (Pref d) where
  ρ := rhoS ρ
  Dw := WS ρ fun j v => wErase P (some (σ j)) v
  tree := prefTree P
  P st p := Hist.mu P st p.1 p.2
  root _ := ⟨0, Fin.elim0⟩
  Ang := angAt P
  Adm st D := (∃ u, DirStart P Sst st u ∧ u ∈ D) ∧ ∀ j, q j ∈ D
  Cst D c := AccLe G d Sst (indS D) c

end Defs

/-- **Proposition 6.1 (One added word)**, exact interface (B2 §5 with R-B2 MINOR 2, 4). See the
module docstring. -/
def Prop61 (d : ℕ) : Prop :=
  ∃ (c₀ : ℝ) (K₀ : ℕ), ∀ (cS : ℝ) (KS : ℕ), c₀ ≤ cS → K₀ ≤ KS →
  ∃ (CP : ℝ) (C₁ Cβ Cα : ℕ),
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d), PortInj P →
    ∀ (Sst : Finset V) (L : ℕ), CP + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
    ∀ (m : ℕ), m ≤ 2 * (Fintype.card V + 2) →
    ∀ (ℓ : Fin m → ℕ) (σ : Fin m → Dart V d) (q : Fin m → V)
      (ρ : Anova.PW (fun j => Word d (ℓ j))),
      (∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) → (∀ j, 1 ≤ ℓ j) →
      (∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
          (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) →
      (∀ j v, ρ.p j v ≤ Real.exp (2 * (L : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (ℓ j)) →
      (∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
        (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) (cS * (L : ℝ) ^ KS)) →
      AccLe G d Sst (fun z => ∑ j, ∑ v, ρ.p j v *
        Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) (cS * (L : ℝ) ^ KS) →
      (sysOf P Sst ℓ σ q ρ).Prop61At (cS * (L : ℝ) ^ KS) L L C₁ Cβ Cα

/-! ### The standing hypotheses of the concrete instance -/

section Good

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  {σ : Fin m → Dart V d} {q : Fin m → V} {ρ : Anova.PW (fun j => Word d (ℓ j))}

lemma accLe_indS_union {D D' : Finset V} {c c' : ℝ} (h : AccLe G d Sst (indS D) c)
    (h' : AccLe G d Sst (indS D') c') : AccLe G d Sst (indS (D ∪ D')) (c + c') :=
  (h.add h').mono (fun z => indS_union_le D D' z) le_rfl

lemma accLe_indS_empty : AccLe G d Sst (indS (∅ : Finset V)) 0 := fun x _ => by
  simp [indS]

/-- The erasures of a live word cost at most its list (B2 O3: `1_{D_j} ≤ A_j`). -/
lemma accLe_wErase_of_nbW {x : V} {ι : Fin (d + 1)} {qq : V} (hq : P.nbr x ι = some qq)
    {t : ℕ} {w : Word d t} (hlive : (P.runF ⟨Sst.erase qq, x, ι⟩ t w).isSome) {c : ℝ}
    (h : AccLe G d Sst (Geom.nbW G (Geom.nomPath P x ι qq t w)) c) :
    AccLe G d Sst (indS (wErase P (some (x, ι)) w)) c := by
  have hL := (runF_isSome_iff P _ x ι w).1 hlive
  refine h.mono (fun z => ?_) le_rfl
  rw [nbW_nomPath_eq P hq (Live.drt_isSome P hL t)]
  exact indS_wErase_le P (x, ι) w z

/-- The concrete data satisfy the standing hypotheses of `Sys` (for `S ≥ 0`, under (W1) and
internal liveness). -/
theorem sysOf_good (hq : ∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) {S : ℝ} (hS : 0 ≤ S)
    (hlive : ∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ Sst ∧ (σ j).1 ≠ q j ∧
      (P.runF ⟨Sst.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome)
    (hW1 : ∀ j v, ρ.p j v ≠ 0 → AccLe G d Sst
      (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) S) :
    (sysOf P Sst ℓ σ q ρ).Good S where
  ρ_pos := rhoS_pos ρ
  P_nonneg st p _ := Hist.mu_nonneg P st p.1 p.2
  root_mem st := by
    simp only [sysOf, prefTree, mem_sigma, mem_range, mem_filter, mem_univ, true_and]
    exact ⟨by omega, rfl⟩
  P_root st := Hist.mu_zero P st Fin.elim0
  adm_mono st D D' h hDD' :=
    ⟨let ⟨u, hu, huD⟩ := h.1; ⟨u, hu, hDD' huD⟩, fun j => hDD' (h.2 j)⟩
  cst_mono D c c' h hc := h.mono (fun _ => le_rfl) hc
  cst_union D D' c c' h h' := accLe_indS_union Sst h h'
  cst_empty := accLe_indS_empty Sst
  cst_word j ω := by
    have hl := hlive j ω.1 ω.2
    exact accLe_wErase_of_nbW P Sst (hq j) hl.2.2 (hW1 j ω.1 ω.2)
  S_nonneg := hS

end Good

end CriticalCounting.Walks.Prop31.Lift
