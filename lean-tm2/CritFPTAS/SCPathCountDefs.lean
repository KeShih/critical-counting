import CritFPTAS.SCTransportDefs

/-!
# PATHCOUNT-N1 (obligation `sctransport`, second head): definitions

Design report: `formalization/reports/SCTRANSPORT-design.md` §3.2, §4.2. Source: `proof/levels.md` §1
"Two path counts" ((N1)), with the leaf case closed by W-M Lemma N1L (`reports/WM-prescribed.md`
§6.2), moved out of SC-LEVELS into the path-cost layer (SPINCORE-SIMPLIFIED §3.5 item 4, G6-check
§5, G2 S11). This module is **sorry-free** (definitions only).

## Source (verbatim, levels.md §1)

"Decorate the simple backbone by one formal leaf for each side slot, with its physical image in the
graph, omitting dummy slots. A natural route between two labels is the path in this formal tree.
For distinct labels `i,j` let `T_{ij,l}` be the total `d^{-l}` weight of length `l` simple paths
between their images other than the physical realization of their natural route. Include a
zero-length path at coincident images. Use `T_{ij} = Σ_l T_{ij,l}` and write `h(i,j)` for the
distance of the attachments along the backbone. For fixed `η > 0`,
`Σ_{ij} T_{ij,l} ≤ C(1+l)² Z(P)`, `Σ_{ij} e^{-η h(i,j)} T_{ij} ≤ C_η Z(P)`. (N1)
Here and below `Z` may be increased by path costs of (Q1)."

## Objects

* `P = [X_0, …, X_t]` is the chronological backbone (a live display reversed).
* Labels `ℕ × Option V`: the core label `(i, none)` at `X_i`; the leaf `(i, some y)` for the side
  slot of `X_i` leading to `y`, i.e. `y ∼ X_i`, `y ≠ X_{i±1}` (`Walks.IsPathNbr`); dummy (missing)
  slots carry no label. `img` is the physical image.
* `natRoute P a b`: the physical realization `[y_a?] ++ X_i … X_j ++ [y_b?]` of the formal-tree path
  (oriented from `img a`, like the path lists `Walks.pl G x y = [x, …, y]`).
* `Tlen G d P a b l = T_{ab,l}`, `Ttot G d P a b = T_{ab}`; `pairLen`, `pairDisc` (all ordered pairs of
  distinct labels; the zero-length path counts at coincident images); `corePairLen`,
  `corePairDisc` (core labels only); `leafPairLen`, `leafPairDisc` (pairs not both core).
* The (N1) path functionals `pcN1a d P = 1 + max_{l ≤ n} Σ_{a≠b} T_{ab,l}/(1+l)²` and
  `pcN1b d η P = 1 + Σ_{a≠b} e^{-η h(a,b)} T_{ab}`: (N1) is exactly "`pcN1a`, `pcN1b` are path
  costs" (targets `n1a`, `n1b`).
* The costs of the proof: `Lfail G d τ s = L_{j,s}` ("the probability given the live prefix at
  position `j` that the first bare failure occurs exactly `s` steps later", vertex-start law;
  `τ = P_j` newest first), `lCharge = Σ_j Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L_{j,s}`; `Jalt G d P a s =
  J_{a,s}` ("simple alternatives between vertices at `a, a+s`, internally avoiding this whole
  segment"), `Jsum`, `jCharge η = Σ_{1 ≤ s ≤ n} e^{-ηs} Σ_a J_{a,s}`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

/-- Labels of the decorated backbone. -/
abbrev Label (V : Type*) := ℕ × Option V

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- Core labels `(i, none)`, `i ≤ t`. -/
noncomputable def coreLabels (P : List V) : Finset (Label V) :=
  (range P.length).image (fun i => (i, none))

/-- Leaf labels `(i, some y)`: one formal leaf for each (non-dummy) side slot of `X_i`, i.e. each
neighbour `y` of `X_i` other than `X_{i-1}, X_{i+1}`. -/
noncomputable def leafLabels (P : List V) : Finset (Label V) :=
  (((range P.length) ×ˢ (univ : Finset V)).filter (fun iy =>
    (∃ x, P[iy.1]? = some x ∧ G.Adj x iy.2) ∧ ¬ IsPathNbr P iy.1 iy.2)).image
    (fun iy => ((iy.1, some iy.2) : Label V))

/-- All labels. -/
noncomputable def labels (P : List V) : Finset (Label V) := coreLabels P ∪ leafLabels G P

/-- The physical image of a label. -/
def img (P : List V) (a : Label V) : Option V :=
  match a.2 with
  | none => P[a.1]?
  | some y => some y

/-- The backbone segment `X_i, …, X_j` (oriented from `X_i`). -/
def seg (P : List V) (i j : ℕ) : List V :=
  if i ≤ j then (P.drop i).take (j + 1 - i) else ((P.drop j).take (i + 1 - j)).reverse

/-- The physical realization of the natural route from `a` to `b` (oriented from `img a`). -/
def natRoute (P : List V) (a b : Label V) : List V :=
  a.2.toList ++ seg P a.1 b.1 ++ b.2.toList

/-- `T_{ab,l}`: total `d^{-l}` weight of length-`l` simple paths from `img a` to `img b` other than
the natural route (zero-length path included at coincident images). -/
noncomputable def Tlen (P : List V) (a b : Label V) (l : ℕ) : ℝ :=
  match img P a, img P b with
  | some x, some y =>
      ∑ π ∈ (pl G x y).filter (fun π => π.length = l + 1 ∧ π ≠ natRoute P a b), wd d π
  | _, _ => 0

/-- `T_{ab} = Σ_l T_{ab,l}`. -/
noncomputable def Ttot (P : List V) (a b : Label V) : ℝ :=
  match img P a, img P b with
  | some x, some y => ∑ π ∈ (pl G x y).filter (fun π => π ≠ natRoute P a b), wd d π
  | _, _ => 0

/-- `h(a,b)`: distance of the attachments along the backbone. -/
def hDist (a b : Label V) : ℕ := Int.natAbs ((a.1 : ℤ) - b.1)

/-- `Σ_{a ≠ b ∈ L} T_{ab,l}` over a label set `L`. -/
noncomputable def pairLenOn (L : Finset (Label V)) (P : List V) (l : ℕ) : ℝ :=
  ∑ a ∈ L, ∑ b ∈ L.erase a, Tlen G d P a b l

/-- `Σ_{a ≠ b ∈ L} e^{-η h(a,b)} T_{ab}` over a label set `L`. -/
noncomputable def pairDiscOn (η : ℝ) (L : Finset (Label V)) (P : List V) : ℝ :=
  ∑ a ∈ L, ∑ b ∈ L.erase a, Real.exp (-η * hDist a b) * Ttot G d P a b

/-- `Σ_{ij} T_{ij,l}` over all labels (the left side of (N1), first bound). -/
noncomputable def pairLen (P : List V) (l : ℕ) : ℝ := pairLenOn G d (labels G P) P l

/-- `Σ_{ij} e^{-η h(i,j)} T_{ij}` over all labels (the left side of (N1), second bound). -/
noncomputable def pairDisc (η : ℝ) (P : List V) : ℝ := pairDiscOn G d η (labels G P) P

/-- Core–core part of `pairLen`. -/
noncomputable def corePairLen (P : List V) (l : ℕ) : ℝ := pairLenOn G d (coreLabels P) P l

/-- Core–core part of `pairDisc`. -/
noncomputable def corePairDisc (η : ℝ) (P : List V) : ℝ := pairDiscOn G d η (coreLabels P) P

/-- `L_{j,s}` (levels.md §1): for a live prefix `τ = [X_j, …, X_0]` (newest first), the probability,
given `τ`, that the first bare failure occurs exactly `s ≥ 1` steps later: the displays `l ⊒ τ` of
length `|τ| + s − 1` that stop there, with their conditional masses `disp(l)/π(τ)` (vertex-start
law). -/
noncomputable def Lfail (τ : List V) (s : ℕ) : ℝ :=
  match τ.getLast? with
  | some a => ∑ l ∈ (sufCls G a τ).filter (fun l => l.length = τ.length + s - 1),
      disp G d l / liveWt d τ
  | none => 0

/-- The live prefix `P_j = [X_j, …, X_0]` of a chronological path. -/
def prefixAt (P : List V) (j : ℕ) : List V := (P.take (j + 1)).reverse

/-- `Σ_j Σ_{1 ≤ s ≤ n+2} (1+s)^{-2} L_{j,s}` (levels.md §1: "`Σ_{j,s≥1}(1+s)^{-2}L_{j,s}`, including
the start in the `j` sum, is a cost by restart and convexity"; a display has at most `n` vertices,
so `L_{j,s} = 0` for `s > n`). -/
noncomputable def lCharge (P : List V) : ℝ :=
  ∑ j ∈ range P.length, ∑ s ∈ Icc 1 (Fintype.card V + 2),
    (((1 : ℝ) + s) ^ 2)⁻¹ * Lfail G d (prefixAt P j) s

/-- `J_{a,s}` (levels.md §1): "simple alternatives between vertices at `a, a+s`, internally
avoiding this whole segment" (the natural segment itself excluded). -/
noncomputable def Jalt (P : List V) (a s : ℕ) : ℝ :=
  match P[a]?, P[a + s]? with
  | some x, some y =>
      ∑ π ∈ (pl G x y).filter (fun π => π ≠ seg P a (a + s) ∧
        ∀ z ∈ π.tail.dropLast, z ∉ seg P a (a + s)), wd d π
  | _, _ => 0

/-- `Σ_a J_{a,s}`. -/
noncomputable def Jsum (P : List V) (s : ℕ) : ℝ := ∑ a ∈ range P.length, Jalt G d P a s

/-- `Σ_{1 ≤ s ≤ n} e^{-ηs} Σ_a J_{a,s}` (levels.md §1: "`Σ_a J_{a,s}/s` is a cost uniformly in
`s`", summed against the summable weights `s e^{-ηs}`). -/
noncomputable def jCharge (η : ℝ) (P : List V) : ℝ :=
  ∑ s ∈ Icc 1 (Fintype.card V), Real.exp (-η * s) * Jsum G d P s

end defs

/-- **(N1), first bound, as a path functional:** `1 + max_{l ≤ n} Σ_{a≠b} T_{ab,l}/(1+l)²`
(`T_{ab,l} = 0` for `l ≥ n`). (N1a) "`Σ_{ij} T_{ij,l} ≤ C(1+l)² Z(P)`" for a path cost `Z` is
equivalent to `pcN1a d` being a path cost. -/
noncomputable def pcN1a (d : ℕ) : PathFam := fun V _ _ G _ P =>
  1 + (range (Fintype.card V + 1)).sup' nonempty_range_add_one
    (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2)

/-- **(N1), second bound, as a path functional:** `1 + Σ_{a≠b} e^{-η h(a,b)} T_{ab}`. -/
noncomputable def pcN1b (d : ℕ) (η : ℝ) : PathFam := fun _ _ _ G _ P => 1 + pairDisc G d η P

end SCPathCount
end CritFPTAS
