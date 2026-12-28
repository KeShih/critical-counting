import CritFPTAS.WalksT2Defs

/-!
# WALKS-15, part (T2): definitions for the sub-nodes of (25) and (30)

Definitions only (no theorem, no `sorry`). Source: `proof/walks.md` (sha256 `f99aa840…`)
§3 lines 205–257 (the exterior `G − S`, `G^S`, `Π_b`, `K_{b,r}`, (21)–(24)), §4 lines 259–320
(ears `K^{(t)}_{ij,r}`, (25)–(29), restart), §5 lines 322–426 ((30)–(33): the killing rule, the
conductance chain, `h_l`, `𝓔`, the entropy argument). Design report: `reports/WALKS15-design.md`
§8 (the parallel round: node statements in `WalksT2Stmts.lean`, templates in `WalksT2Sub.lean`).

Conventions are those of `WalksT2Defs.lean` and `Walks15Defs.lean`: a display is a live list
`l = [X_t, …, X_0]` (newest first), `liveWt d l = Pr(display begins with l)`, `disp G d l =
Pr(stopped display = l)`, `sufCls G a τ` = live displays from `a` extending `τ`; a simple path
`γ ∈ pl G x y` is a vertex list `[x, …, y]` of weight `wd d γ = d^{-(|γ|-1)}`.

## §3 objects (exterior of a set `S`)

* `exG G S`: the graph `G − S` (edges with both ends outside `S`), on the same vertex type. The
  walk of `exG G S` with the `d+1`-slot model is the walk "in the exterior … using the original
  graph slots" (walks.md line 219): an attempted step into `S` is a missing slot of `exG G S`.
  `G^S = greenFn (exG G S) d`.
* `piB G d S b x = Π_b(x)` (line 207): simple paths of `G` from `x` to `b` all of whose vertices
  except the last lie outside `S`. For `x ∈ S` this is `1_{x=b}` automatically.
* `kB G d S b r x = K_{b,r}(x)`: the part of `Π_b(x)` with length in `[r, 2r)` (vertex count in
  `[r+1, 2r]`); `0` for `x ∈ S` and `r ≥ 1` automatically.
* `kSq G d S N l = Σ_{b∈S} Σ_{j<N} (Σ_{x∈l} K_{b,2^j}(x))²/2^j`: the functional of (22).
* `stepP d l`: probability of one prescribed next slot after the display `l` (`1/(d+1)` at a
  vertex start, `1/d` after).
* `failArr G S l`: the possible failed arrivals of the exterior walk after the display `l` other
  than missing slots: `G`-neighbours `w` of the head, other than its predecessor, with `w ∈ S`
  (arrival in `S`) or `w ∈ l` (repeat). Each carries mass `liveWt d l * stepP d l`.
* `pAllow G d S x q b r = p^{(<2r)}_{j,b}` (lines 219, 227): the part of `Π_b(x)` of length
  `< 2r` whose first step is not to the predecessor `q` (`q = none` at a vertex start).

## §4 objects

* `earW G d P x y r = K_{ij,r}` (line 261): ears (simple paths of length `≥ 2`) from `x` to `y`
  with interior disjoint from `P`, length in `[r, 2r)`. `earFwd G d P i x r` is
  `Σ_{y later in P} earW G d P x y r`.
* `supFrom F τ l = max(0, max_{τ ⊑ σ ⊑ l} F(σ))`: the supremum of `F` over the live prefixes of
  `l` that extend `τ` (the quantity `sup_{t ≤ l < T} Y(P_l)` of (29)).

## §5 objects

* `mChg G d x = m(x) = 1 − deg(x)/(d+1)`, `lamC G d x = λ(x) = m(x) + D(x)` (line 340).
* `hitP G d l x = h_l(x)` (line 342): the probability that the conductance chain (edge conductance
  `1/(d+1)`, conductance `λ(x)` to `∂`, total `w_x = 1 + D(x)`) hits `∂` within `l` steps.
* `edgeE G f = Σ_{{x,y}∈E} (f x − f y)²`, `energy G d f = 𝓔(f)` (line 363).
* `excW G d e`, `excMax G d f L` (lines 370–387): `w_∂ ×` the weight of the excursion of the
  conductance chain from `∂` with interior `e` (a nonempty walk of `G`), and the excursion sum of
  `max_{v∈e} f(v)²` over interiors of at most `L` vertices.
* `nbSet G x k`, `misS G d v`, `Wexp G d r x` (lines 346–351): nonbacktracking `k`-step
  trajectories from `x` ignoring repeats, the number of missing slots, and
  `E min(1, W)` with `W = 1_{τ ≤ r} + Σ_{j < min(r,τ)} D(Y_j)`.
* `pathsT G t`, `rhoT d l`, `IsLawOn`, `relEnt`, `occT` (lines 391–394): the support of `ρ_t`
  (oriented simple paths with `t+1` vertices), `ρ_t(l) = n⁻¹ liveWt d l`, probability laws on a
  finset, relative entropy `H(ν|ρ)`, occupation `f(v)² = Σ_j Pr_ν(X_j = v)`.
* `triCount`, `transW`, `lPort`, `rPort`, `aPort`, `portSum`, `klL`, `klR` (lines 401–416): transition
  counts `W_v(p,q)` (chronological `p → v → q`), `l_v(p)`, `r_v(q)`, `a_v`, the full-port sum
  `Σ_{p≠q over all d+1 ports}(√l_v(p) − √r_v(q))²` (missing ports carry zeros; their
  contribution is `2·#missing·a_v`), and the two Kullback–Leibler sums of line 409.
-/

namespace CritFPTAS
namespace Walks

open Finset

section ext

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exterior graph `G − S`: edges of `G` with both ends outside `S` (walks.md line 207). -/
def exG (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ S ∧ y ∉ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : DecidableRel (exG G S).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ x ∉ S ∧ y ∉ S))

/-- `Π_b(x)` (walks.md line 207): total weight of simple paths of `G` from `x` to `b` with no
visit to `S` before the last vertex. -/
noncomputable def piB (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) (b x : V) :
    ℝ :=
  ∑ γ ∈ (pl G x b).filter (fun γ => ∀ z ∈ γ.dropLast, z ∉ S), wd d γ

/-- `K_{b,r}(x)` (walks.md line 207): the part of `Π_b(x)` of length in `[r, 2r)`. -/
noncomputable def kB (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) (b : V)
    (r : ℕ) (x : V) : ℝ :=
  ∑ γ ∈ (pl G x b).filter (fun γ => (∀ z ∈ γ.dropLast, z ∉ S) ∧ r + 1 ≤ γ.length ∧
      γ.length ≤ 2 * r), wd d γ

/-- The functional of (22): `Σ_{b∈S} Σ_{j<N} (Σ_{x∈l} K_{b,2^j}(x))² / 2^j`. -/
noncomputable def kSq (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) (N : ℕ)
    (l : List V) : ℝ :=
  ∑ b ∈ S, ∑ j ∈ range N, (pathSum (kB G d S b (2 ^ j)) l) ^ 2 / (2 : ℝ) ^ j

/-- Failed arrivals of the exterior walk after the display `l`, other than missing slots:
`G`-neighbours of the head, not its predecessor, lying in `S` (arrival in `S`) or in `l`
(repeat). -/
noncomputable def failArr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    List V → Finset V
  | [] => ∅
  | v :: l => (G.neighborFinset v).filter (fun w => l.head? ≠ some w ∧ (w ∈ S ∨ w ∈ l))

/-- `p^{(<2r)}_{j,b}` (walks.md lines 219 and 227): paths counted by `Π_b(x)` of length `< 2r`
(at most `2r` vertices) whose first step is not to the predecessor `q`. -/
noncomputable def pAllow (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) (x : V)
    (q : Option V) (b : V) (r : ℕ) : ℝ :=
  ∑ γ ∈ (pl G x b).filter (fun γ => (∀ z ∈ γ.dropLast, z ∉ S) ∧ γ.length ≤ 2 * r ∧ γ[1]? ≠ q),
    wd d γ

/-- `K_{ij,r}` (walks.md line 261) for `x = X_i`, `y = X_j`: total weight of ears from `x` to `y`
(simple paths of length at least two with interior disjoint from `P`) of length in `[r, 2r)`. -/
noncomputable def earW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (P : List V) (x y : V)
    (r : ℕ) : ℝ :=
  ∑ γ ∈ (pl G x y).filter (fun γ => 3 ≤ γ.length ∧ r + 1 ≤ γ.length ∧ γ.length ≤ 2 * r ∧
      ∀ z ∈ γ.tail.dropLast, z ∉ P), wd d γ

end ext

section step

variable {W : Type*}

/-- Probability of one prescribed slot after the display `l`: `1/(d+1)` at a vertex start
(`|l| ≤ 1`), `1/d` afterwards. -/
noncomputable def stepP (d : ℕ) (l : List W) : ℝ :=
  if l.length ≤ 1 then ((d : ℝ) + 1)⁻¹ else (d : ℝ)⁻¹

/-- `supFrom F τ l = max(0, max_{τ ⊑ σ ⊑ l} F(σ))` (for `F ≥ 0` and `τ ⊑ l` this is the maximum
of `F` over the live prefixes of `l` extending `τ`; walks.md (29)). -/
noncomputable def supFrom [DecidableEq W] (F : List W → ℝ) (τ : List W) : List W → ℝ :=
  supPref (fun σ => if τ <:+ σ then F σ else 0)

end step

section chain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `m(x) = 1 − deg(x)/(d+1)` (walks.md line 340). -/
noncomputable def mChg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V) : ℝ :=
  1 - (G.degree x : ℝ) / ((d : ℝ) + 1)

/-- `λ(x) = m(x) + D(x)` (walks.md line 340). -/
noncomputable def lamC (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (x : V) : ℝ :=
  mChg G d x + cycD G d x

/-- `h_l(x)` (walks.md line 342): probability that the conductance chain started at `x` hits `∂`
within `l` steps. From `x` it moves to `∂` with probability `λ(x)/w_x` and to each neighbour with
probability `(1/(d+1))/w_x`, `w_x = 1 + D(x)`. -/
noncomputable def hitP (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : ℕ → V → ℝ
  | 0, _ => 0
  | l + 1, x => (lamC G d x + ∑ y ∈ G.neighborFinset x, ((d : ℝ) + 1)⁻¹ * hitP G d l y) /
      (1 + cycD G d x)

/-- `Σ_{{x,y} ∈ E} (f(x) − f(y))²` (each unordered edge once). -/
noncomputable def edgeE (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2

/-- The energy `𝓔(f) = (d+1)⁻¹ Σ_{{x,y}∈E} (f(x)−f(y))² + Σ_x λ(x) f(x)²` (walks.md line 363). -/
noncomputable def energy (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) : ℝ :=
  edgeE G f / ((d : ℝ) + 1) + ∑ x, lamC G d x * f x ^ 2

/-- Lists of length `n`. -/
noncomputable def listsLen (V : Type*) [Fintype V] [DecidableEq V] (n : ℕ) : Finset (List V) :=
  (univ : Finset (Fin n → V)).image List.ofFn

/-- Walks of `G` with `n` vertices (consecutive vertices adjacent; repeats allowed). -/
noncomputable def chainLists (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : Finset (List V) :=
  (listsLen V n).filter (fun e => e.IsChain G.Adj)

/-- `w_∂ ×` the probability of the excursion of the conductance chain from `∂` whose interior is
the walk `e = [e₁, …, e_k]` (walks.md lines 370–376):
`λ(e₁) λ(e_k) Π_i w_{e_i}⁻¹ (d+1)^{-(k-1)}` (detailed balance, `w_∂ P(∂, x) = λ(x)`). -/
noncomputable def excW (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (e : List V) : ℝ :=
  match e.head?, e.getLast? with
  | some x, some y =>
      lamC G d x * lamC G d y * (e.map (fun v => (1 + cycD G d v)⁻¹)).prod *
        (((d : ℝ) + 1)⁻¹) ^ (e.length - 1)
  | _, _ => 0

/-- `max_{v ∈ e} f(v)²` (`0` on the empty list). -/
noncomputable def maxSq (f : V → ℝ) (e : List V) : ℝ :=
  e.foldr (fun v m => max (f v ^ 2) m) 0

/-- `w_∂ E_∂[max_{0<j<ζ} f(Z_j)² ; ζ ≤ L + 1]`: the excursion sum over interiors with at most `L`
vertices (walks.md line 387). -/
noncomputable def excMax (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → ℝ) (L : ℕ) : ℝ :=
  ∑ k ∈ range L, ∑ e ∈ chainLists G (k + 1), excW G d e * maxSq f e

/-- No immediate reversal along a (newest-first) trajectory. -/
def NoBack (ω : List V) : Prop := ∀ i < ω.length - 2, ω[i]? ≠ ω[i + 2]?

instance (ω : List V) : Decidable (NoBack ω) := by unfold NoBack; infer_instance

/-- Nonbacktracking `k`-step trajectories of `G` from `x`, repeats allowed (walks.md line 346:
"an unrestricted nonbacktracking trajectory `Y` of length `r` from `x`, ignoring repeated
vertices"), newest first. -/
noncomputable def nbSet (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (k : ℕ) :
    Finset (List V) :=
  (listsLen V (k + 1)).filter (fun ω => ω.getLast? = some x ∧ ω.IsChain G.Adj ∧ NoBack ω)

/-- Number of missing slots at `v`: `d + 1 − deg(v)`. -/
noncomputable def misS (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : V) : ℝ :=
  (d : ℝ) + 1 - G.degree v

/-- `E min(1, W)` (walks.md lines 346–351), `W = 1_{τ ≤ r} + Σ_{0 ≤ j < min(r,τ)} D(Y_j)` with `τ`
the first step into a missing slot (into an attached tree): the exits at steps `k+1 ≤ r`
(`W ≥ 1`), plus the trajectories that make `r` real steps, with `W = Σ_{j<r} D(Y_j)`. -/
noncomputable def Wexp (G : SimpleGraph V) [DecidableRel G.Adj] (d r : ℕ) (x : V) : ℝ :=
  (∑ k ∈ range r, ∑ ω ∈ nbSet G x k, liveWt d ω * stepP d ω * misS G d (ω.headD x)) +
    ∑ ω ∈ nbSet G x r, liveWt d ω * min 1 (pathSum (cycD G d) ω.tail)

end chain

section entropy

/-- `ν` is a probability law on the finset `s`. -/
def IsLawOn {ι : Type*} (s : Finset ι) (ν : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ ν i) ∧ ∑ i ∈ s, ν i = 1

/-- Relative entropy `H(ν|ρ) = Σ_{i∈s} ν(i) log(ν(i)/ρ(i))` (walks.md line 393). -/
noncomputable def relEnt {ι : Type*} (s : Finset ι) (ν ρ : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ν i * Real.log (ν i / ρ i)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The support of `ρ_t` (walks.md line 391): oriented simple paths with `t + 1` vertices, as
newest-first lists (each is live from its last vertex). -/
noncomputable def pathsT (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Finset (List V) :=
  (shortLists V).filter (fun l => l.length = t + 1 ∧ l.Nodup ∧ l.IsChain G.Adj)

/-- `ρ_t(l) = n⁻¹ liveWt d l`: uniform vertex start, original mass of the paths live through `t`
(the measure of (30)). -/
noncomputable def rhoT (d : ℕ) (l : List V) : ℝ := (Fintype.card V : ℝ)⁻¹ * liveWt d l

/-- `f(v)² = Σ_{j ≤ t} Pr_ν(X_j = v)` (walks.md line 394). -/
noncomputable def occT (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (ν : List V → ℝ) (x : V) :
    ℝ :=
  ∑ l ∈ pathsT G t, ν l * (if x ∈ l then 1 else 0)

/-- Number of positions at which `x, y, z` occur consecutively in `l`. -/
def triCount (l : List V) (x y z : V) : ℕ :=
  ((l.zip (l.drop 1)).zip (l.drop 2)).count ((x, y), z)

/-- `W_v(p,q)` (walks.md line 401): expected number of transitions `p → v → q` (chronological)
under `ν`; in the newest-first list they are the consecutive triples `(q, v, p)`. -/
noncomputable def transW (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (ν : List V → ℝ)
    (v p q : V) : ℝ :=
  ∑ l ∈ pathsT G t, ν l * (triCount l q v p : ℝ)

/-- `l_v(p) = Σ_{q ≠ p} W_v(p,q)`. -/
noncomputable def lPort (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (ν : List V → ℝ)
    (v p : V) : ℝ :=
  ∑ q ∈ (G.neighborFinset v).erase p, transW G t ν v p q

/-- `r_v(q) = Σ_{p ≠ q} W_v(p,q)`. -/
noncomputable def rPort (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (ν : List V → ℝ)
    (v q : V) : ℝ :=
  ∑ p ∈ (G.neighborFinset v).erase q, transW G t ν v p q

/-- `a_v = Σ_p l_v(p)`. -/
noncomputable def aPort (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (ν : List V → ℝ) (v : V) :
    ℝ :=
  ∑ p ∈ G.neighborFinset v, lPort G t ν v p

/-- The full-port sum `Σ_{p ≠ q}(√l_v(p) − √r_v(q))²` over all `d+1` ports of `v` (walks.md
line 414), unused (missing) ports carrying `l = r = 0`: the pairs of real ports, plus
`2 (d + 1 − deg v) a_v` for the pairs with one missing port. -/
noncomputable def portSum (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (ν : List V → ℝ)
    (v : V) : ℝ :=
  (∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p,
      (Real.sqrt (lPort G t ν v p) - Real.sqrt (rPort G t ν v q)) ^ 2) +
    2 * ((d : ℝ) + 1 - G.degree v) * aPort G t ν v

/-- `Σ_{v, p ≠ q} W_v(p,q) log(d W_v(p,q)/l_v(p))` (walks.md line 409). -/
noncomputable def klL (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (ν : List V → ℝ) : ℝ :=
  ∑ v, ∑ p ∈ G.neighborFinset v, ∑ q ∈ (G.neighborFinset v).erase p,
    transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / lPort G t ν v p)

/-- The reversed form: `Σ_{v, p ≠ q} W_v(p,q) log(d W_v(p,q)/r_v(q))` (walks.md line 412). -/
noncomputable def klR (G : SimpleGraph V) [DecidableRel G.Adj] (d t : ℕ) (ν : List V → ℝ) : ℝ :=
  ∑ v, ∑ q ∈ G.neighborFinset v, ∑ p ∈ (G.neighborFinset v).erase q,
    transW G t ν v p q * Real.log ((d : ℝ) * transW G t ν v p q / rPort G t ν v q)

end entropy

end Walks
end CritFPTAS
