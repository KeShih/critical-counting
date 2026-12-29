import CriticalCounting.Walks.Ising.Paper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import Mathlib.Computability.TuringMachine.Computable

/-!
# Ising inputs and a fixed-degree machine specification

The machine reads a unary vertex count, a list of triples (binary endpoints and
a binary rational equal-spin weight), and a unary precision parameter. It runs
on every such input. For the approximation guarantee use the lexicographic
listing of every edge of a simple graph, with no values for nonedges.
-/

open Turing Turing.MultiTapeTM
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising

abbrev Row := ℕ × ℕ × ℚ
abbrev Input := ℕ × List Row × ℕ
abbrev encRow : Row ↪ List Bool := encProd encNat (encProd encNat encRat)
abbrev encInput : Input ↪ List Bool :=
  encProd encUnary (encProd (encList encRow) encUnary)

def row {n : ℕ} (β : Sym2 (Fin n) → ℚ) (p : Fin n × Fin n) : Row :=
  (p.1.val, p.2.val, β s(p.1, p.2))

def ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (β : Sym2 (Fin n) → ℚ) (m : ℕ) : Input :=
  (n, (simpleEdges G).map (row β), m)

theorem mem_ofGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (β : Sym2 (Fin n) → ℚ) (m : ℕ) (r : Row) :
    r ∈ (ofGraph G β m).2.1 ↔
      ∃ i j : Fin n, i < j ∧ G.Adj i j ∧ (i.val, j.val, β s(i,j)) = r := by
  change r ∈ (simpleEdges G).map (row β) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩, hp, h⟩
    obtain ⟨hij, ha⟩ := (mem_simpleEdges G _).mp hp
    exact ⟨i, j, hij, ha, h⟩
  · rintro ⟨i, j, hij, ha, h⟩
    exact ⟨(i,j), (mem_simpleEdges G _).mpr ⟨hij, ha⟩, h⟩

/-- One finite-alphabet machine and one time polynomial at each fixed degree
bound. Its output encoding is injective by construction. -/
def FPTAS (Δ : ℕ) : Prop :=
  ∃ f : Input → ℚ,
    (∃ h : TM2ComputableInPolyTime encInput encRat f, ∀ k, Finite (h.tm.Γ k)) ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (β : Sym2 (Fin n) → ℚ) (m : ℕ), G.maxDegree ≤ Δ →
      (∀ e ∈ G.edgeSet, ((Δ : ℚ) - 2) / Δ ≤ β e ∧ β e ≤ (Δ : ℚ) / (Δ - 2)) →
      1 ≤ m → 0 < Paper.partition G β ∧
        |(f (ofGraph G β m) : ℝ) / Paper.partition G β - 1| ≤ 1 / (m : ℝ)

def UltimateTarget : Prop := ∀ Δ : ℕ, 3 ≤ Δ → FPTAS Δ

/-- Each runtime row is tested against the inclusive critical interval. -/
def validRow (Δ n : ℕ) (r : Row) : Bool :=
  decide (r.1 < n) && decide (r.2.1 < n) &&
    decide (((Δ : ℚ) - 2) / Δ ≤ r.2.2) && decide (r.2.2 ≤ (Δ : ℚ) / (Δ - 2))

def ends (i : ℕ) (r : Row) : ℕ :=
  (if r.1 = i then 1 else 0) + (if r.2.1 = i then 1 else 0)

def degreeAt (l : List Row) (i : ℕ) : ℕ := (l.map (ends i)).sum

def accepts (Δ : ℕ) (x : Input) : Bool :=
  x.2.1.all (validRow Δ x.1) &&
    (List.range x.1).all (fun i => decide (degreeAt x.2.1 i ≤ Δ))

theorem accepts_iff (Δ : ℕ) (x : Input) : accepts Δ x = true ↔
    (∀ r ∈ x.2.1, r.1 < x.1 ∧ r.2.1 < x.1 ∧
      ((Δ : ℚ) - 2) / Δ ≤ r.2.2 ∧ r.2.2 ≤ (Δ : ℚ) / (Δ - 2)) ∧
    (∀ i < x.1, degreeAt x.2.1 i ≤ Δ) := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, validRow, decide_eq_true_eq,
    List.mem_range, and_assoc]

/-- Checked inputs have the same bit strings as the raw data. -/
abbrev Checked (Δ : ℕ) := {x : Input // accepts Δ x = true}
def encChecked (Δ : ℕ) : Checked Δ ↪ List Bool :=
  ⟨fun x => encInput x.val, fun _ _ h => Subtype.ext (encInput.injective h)⟩

def sanitize (Δ : ℕ) (x : Input) : Checked Δ :=
  if h : accepts Δ x = true then ⟨x,h⟩ else ⟨(0,[],0), by simp [accepts]⟩

variable {Δ : ℕ}

theorem row_ok (x : Checked Δ) (k : Fin x.val.2.1.length) :
    x.val.2.1[k.val].1 < x.val.1 ∧ x.val.2.1[k.val].2.1 < x.val.1 ∧
    ((Δ : ℚ) - 2) / Δ ≤ x.val.2.1[k.val].2.2 ∧
    x.val.2.1[k.val].2.2 ≤ (Δ : ℚ) / (Δ - 2) :=
  ((accepts_iff _ _).mp x.property).1 _ (List.getElem_mem k.isLt)

def graph (x : Checked Δ) : QMultigraph (Fin x.val.1) (Fin x.val.2.1.length) where
  fst k := ⟨x.val.2.1[k.val].1, (row_ok x k).1⟩
  snd k := ⟨x.val.2.1[k.val].2.1, (row_ok x k).2.1⟩
  t k := Paper.coupling x.val.2.1[k.val].2.2

theorem coupling_bound (hΔ : 3 ≤ Δ) (x : Checked Δ) (k : Fin x.val.2.1.length) :
    |(graph x).t k| ≤ 1 / ((Δ - 1 : ℕ) : ℚ) :=
  (Paper.coupling_bound hΔ (row_ok x k).2.2).2

theorem degree_graph (x : Checked Δ) (v : Fin x.val.1) :
    (graph x).toReal.degree v = degreeAt x.val.2.1 v.val := by
  rw [CriticalCounting.Ising.WeightedMultigraph.degree_eq_sum, degreeAt,
    ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [QMultigraph.toReal_fst, QMultigraph.toReal_snd, graph, ends,
    Fin.ext_iff]

theorem fits (x : Checked Δ) : (graph x).Fits Δ := by
  apply (graph x).fits_iff_degree_le.mpr
  intro v
  rw [degree_graph]
  exact ((accepts_iff _ _).mp x.property).2 v.val v.isLt

def eps (m : ℕ) : ℚ := 1 / ((m + 1 : ℕ) : ℚ)

theorem eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

theorem eps_lt_one {m : ℕ} (h : 1 ≤ m) : eps m < 1 := by
  have hm : (1 : ℚ) < ((m + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 < m + 1 by omega)
  unfold eps
  exact (div_lt_one (by positivity : (0 : ℚ) < ((m + 1 : ℕ) : ℚ))).mpr hm

theorem eps_le {m : ℕ} (h : 1 ≤ m) : (eps m : ℝ) ≤ 1 / (m : ℝ) := by
  simp only [eps, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < m by omega) : (0 : ℝ) < m)
    (by exact_mod_cast (show m ≤ m + 1 by omega))

def factor (x : Input) : ℚ :=
  2 ^ x.1 * (x.2.1.map fun r => (r.2.2 + 1) / 2).prod

def normalized (Δ : ℕ) (x : Checked Δ) : ℚ :=
  isingAlg (graph x) Δ (eps x.val.2.2)

/-- The normalized algorithm is run on a checked table. Rejected inputs are
sent to the empty table before the calculation, and the reported value is zero. -/
def algorithm (Δ : ℕ) (x : Input) : ℚ :=
  if accepts Δ x then factor x * normalized Δ (sanitize Δ x) else 0

end FPTASBoth.Ising

