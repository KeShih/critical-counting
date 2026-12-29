import CritFPTAS.WalksT2SubDefs

/-!
# WALKS-15, part (T2): the node statements of the parallel round, as propositions

Every open node of the (T2) proof DAG is a proposition `…Stmt` defined here (definitions only, no
`sorry`). A node proof file `w15bN_<node>.lean` proves the template of `WalksT2Sub.lean` for its
node: the node's statement, taking the statements of its `may_assume` nodes as explicit hypotheses.
The assumption graph is acyclic (report `reports/WALKS15-design.md` §8), so every node can be proved
in parallel, and `w15bFinal.lean` composes the proofs.

Source: `proof/walks.md` (sha256 `f99aa840…`). Each statement's docstring quotes its source.
Constants (`∃ c K C J M`) always come before the graph, `S`, the start, the prefix and the
horizon; `d ≥ 2` is the parameter of every per-`d` statement.

The three frozen statements of `WalksT2Nodes.lean` are `N30Stmt`, `N25Stmt`, `Det35Stmt`: their
bodies are the frozen types verbatim (checked by `example`s in `WalksT2Sub.lean`).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

open Finset

/-! ### The three frozen statements of `WalksT2Nodes.lean` (verbatim bodies) -/

/-- The frozen type of `t2_n30` (walks.md (30)). -/
def N30Stmt (d : ℕ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ N t : ℕ, unifE G d t (fun l => Real.exp (c * pathSum (Jdy G d N) l)) ≤ K

/-- The frozen type of `t2_n25` (walks.md (25)). -/
def N25Stmt (d : ℕ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, stopE G d a (fun l => Real.exp (c * supPref (fun σ => earY G d σ.reverse) l)) ≤
        K

/-- The frozen type of `t2_det35` (deterministic part of walks.md (35)). -/
def Det35Stmt (d : ℕ) : Prop :=
  ∃ A : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (N : ℕ) (P : List V), P.Nodup → P.IsChain G.Adj →
        costT2N G d N P ≤ A * (pathSum (Jdy G d N) P + earY G d P + earY G d P.reverse +
          chordSum G d P.reverse)

/-! ### Sub-nodes of (25) (walks.md §§3–4) -/

/-- **RESTART** (walks.md line 17: "When an estimate uses only an increasing sequence of crossing
times, a uniform expected future increase bound and bounded overshoot likewise give an exponential
tail by Markov's inequality and restart"; line 320: "Starting at `Y(P_0)=0`, restart each time the
value first exceeds its value at the previous restart by `2C_d` … At each restart the conditional
probability of another one is at most `1/2` and the overshoot is bounded."). Generic: for a
nonnegative functional `Y` of the live prefixes with bounded start value and bounded upward jumps,
a uniform bound `C` on the expected future increase of the running maximum from every live prefix
gives a bounded exponential moment of the supremum over the stopped display. -/
def RestartStmt : Prop :=
  ∀ C J : ℝ, 0 ≤ C → 0 ≤ J → ∃ c K : ℝ, 0 < c ∧
    ∀ (d : ℕ), 1 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (Y : List V → ℝ),
        (∀ l, 0 ≤ Y l) → Y [a] ≤ J →
        (∀ τ ∈ liveSet G a, ∀ u ∈ freshNbrs G τ, Y (u :: τ) ≤ Y τ + J) →
        (∀ τ ∈ liveSet G a,
          ∑ l ∈ sufCls G a τ, disp G d l * (supFrom Y τ l - Y τ) ≤ C * liveWt d τ) →
        stopE G d a (fun l => Real.exp (c * supPref Y l)) ≤ K

/-- **JUMP** (walks.md line 320: "The upward jump of `Y` at any arrival `X_j` is bounded by a
constant. The old entries can only decrease, each old row sum is bounded, and the added entries
sum to at most one by (26)."; line 266: "By first return to the prefix,
`Σ_r h_{i,r}(P_t) ≤ (d+1)/d`"). -/
def JumpStmt (d : ℕ) : Prop :=
  ∃ J : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∀ τ ∈ liveSet G a, ∀ u ∈ freshNbrs G τ,
      earY G d (u :: τ).reverse ≤ earY G d τ.reverse + J

/-- **BRIDGE** (walks.md line 304: "after an allowed step one may continue the path with all
earlier restrictions dropped. The actual continuation is a prefix of this fresh path"; line 306:
"let `Q` be the resulting suffix starting at `X_{t+1}` with its incoming dart, killed also on
reaching `S`"). After a live prefix `τ` and an allowed step to `u`:
(a) the continuation is exactly the dart walk from `u` (tail `head τ`) in the exterior graph
`G − V(τ)`, with the original slots;
(b) it is a prefix of the fresh dart walk from `u` in `G` (tail not initially visited), so a
nonnegative functional of the continuation is dominated by the supremum over the prefixes of the
fresh walk. -/
def BridgeStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∀ τ ∈ liveSet G a, ∀ u ∈ freshNbrs G τ,
      (∀ Φ : List V → ℝ,
        ∑ l ∈ sufCls G a (u :: τ), disp G d l * Φ l =
          liveWt d (u :: τ) *
            dartStopE (exG G τ.toFinset) d u (τ.headD a) (fun l' => Φ (l' ++ τ))) ∧
      (∀ Φ : List V → ℝ, (∀ l, 0 ≤ Φ l) →
        ∑ l ∈ sufCls G a (u :: τ), disp G d l * Φ (l.take (l.length - τ.length)) ≤
          liveWt d (u :: τ) * dartStopE G d u (τ.headD a) (supPref Φ))

/-- **ORDSQ = (27)** in Green form (walks.md lines 280–284: "For any nonnegative vector `f` fixed
at time `i`, `E[(Σ_{j≥i, j<T} f(X_j))² | F_i] ≤ 2B‖f‖²`. Indeed the expected sum from any current
vertex is at most `√B‖f‖`, and we can order the two indices in the square"; line 249: "Ordering
the two visits in the square … and using successive conditional visitation bounds"). The sum runs
over the vertices visited from the current one on, `l.take (|l| + 1 − |τ|)`. -/
def OrdSqStmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (f : V → ℝ), (∀ v, 0 ≤ f v) → ∀ τ ∈ liveSet G a,
      ∑ l ∈ sufCls G a τ, disp G d l * (pathSum f (l.take (l.length + 1 - τ.length))) ^ 2 ≤
        2 * liveWt d τ * ∑ x, greenFn G d (τ.headD a) x * f x * ∑ y, greenFn G d x y * f y

/-- **(26)** (walks.md lines 274–277: "At `j<T`, read the ears ending at `X_j` backwards. Each is a
possible nonreverse continuation, with its last step the first failure, at the corresponding
earlier vertex. Thus … `K^{(j)}_{ij,r} ≤ Pr{I=i, r ≤ T−j < 2r | F_j}`"). Here `τ = P_j`,
`y = X_i` (`i < j`), `T = |l|`, `T − j = |l| + 1 − |τ|`, and `I = i` is the repeat at `y`
(`y ∈ backs G l`, conditional probability `1/d` from `l`). -/
def Ear26Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∀ τ ∈ liveSet G a, ∀ y ∈ τ.tail, ∀ r : ℕ,
      liveWt d τ * earW G d τ y (τ.headD a) r ≤
        ∑ l ∈ (sufCls G a τ).filter (fun l => r + τ.length ≤ l.length + 1 ∧
            l.length + 1 < 2 * r + τ.length ∧ y ∈ backs G l), liveWt d l / d

/-- **(23)** (walks.md lines 226–231: "`p_{j,b}^{(<2r)} ≤ C_d E[1_{T−j<2r} Π_b(w) | F_j]`. In fact
follow the proposed short path until its first failed step in the actual walk. … The prescribed
first-failure arcs are disjoint, with their walk probabilities equal to their weights up to the
initial degree factor. If the failure was at an earlier vertex outside `S`, the remaining path
contributes at most `Π_b(w)` … If it was in `S`, it must already be at `b`."). The exterior walk
from `z ∉ S` (vertex start, original slots), at its live prefix `τ`; the failed arrival `w` after
the stopped display `l` carries mass `liveWt d l * stepP d l` (missing slots contribute `0`). -/
def Ext23Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) (z b : V), z ∉ S → b ∈ S → ∀ r : ℕ,
      ∀ τ ∈ liveSet (exG G S) z,
        liveWt d τ * pAllow G d S (τ.headD z) τ.tail.head? b r ≤
          C * ∑ l ∈ (sufCls (exG G S) z τ).filter (fun l => l.length + 1 < 2 * r + τ.length),
                liveWt d l * stepP d l * ∑ w ∈ failArr G S l, piB G d S b w

/-- **(24)** (walks.md lines 245–249: "`Σ_{y∉S} G^S(x,y) K_{b,r}(y) ≤ 2rB Π_b(x)`. For each pair
`x → y → b` the retained simple path first hits `S` at `b`. The splice lies among the last `2r`
vertices since the second path has length strictly less than `2r`. With the retained path and
splice fixed, all discarded arms summed over `y` cost at most `B`."). `B` is any bound on the
squared Green rows of `G`. -/
def Splice24Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℝ),
    (∀ x, ∑ y, greenFn G d x y ^ 2 ≤ B) → ∀ (S : Finset V) (b x : V) (r : ℕ), b ∈ S → x ∉ S →
      ∑ y ∈ Sᶜ, greenFn (exG G S) d x y * kB G d S b r y ≤ 2 * r * B * piB G d S b x

/-- **(21)** (walks.md lines 209–211: "Uniformly over the graph, `S`, and `z ∉ S`,
`Σ_{x∉S} G^S(z,x) Σ_{b∈S} Π_b(x)² ≤ C_d`"). -/
def Ext21Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) (z : V), z ∉ S →
      ∑ x ∈ Sᶜ, greenFn (exG G S) d z x * ∑ b ∈ S, piB G d S b x ^ 2 ≤ C

/-- **(22)** (walks.md lines 213–216: "If `Q` is a stopped path started outside `S` and killed also
on hitting `S`, then `E Σ_{b∈S,r} (1/r)(Σ_{x∈Q} K_{b,r}(x))² ≤ C_d`"; line 249: "for a start at
`z` with or without an incoming dart"). Scales `r = 2^j`, `j < N`, uniformly in `N`; vertex start
and incoming-dart start (tail `p`, a `G`-neighbour of `z`, in `S` or not) of the exterior walk. -/
def Ext22Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) (z : V), z ∉ S → ∀ N : ℕ,
      stopE (exG G S) d z (kSq G d S N) ≤ C ∧
      ∀ p : V, G.Adj z p → dartStopE (exG G S) d z p (kSq G d S N) ≤ C

/-- **(28)** (walks.md lines 295–297: "`sup_{starts} E sup_{t<T} Y(P_t) ≤ C_d`"), at every vertex
start (dart starts follow from the proved `dartStopE_le`). -/
def First28Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ a : V,
      stopE G d a (supPref (fun σ => earY G d σ.reverse)) ≤ C

/-- **(29)** (walks.md lines 299–303: "Fix a prefix through time `t<T` … We claim
`E[sup_{t≤l<T}(Y(P_l)−Y(P_t)) | F_t] ≤ C_d`"; line 318: "The bound holds at every stopping time at
which the prefix is still live"). Unnormalized form from every live prefix `τ = P_t`. -/
def Incr29Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ a : V, ∀ τ ∈ liveSet G a,
      ∑ l ∈ sufCls G a τ, disp G d l *
          (supFrom (fun σ => earY G d σ.reverse) τ l - earY G d τ.reverse) ≤ C * liveWt d τ

/-! ### Sub-nodes of (30) (walks.md §5) -/

/-- **DV**: the two finite entropy inequalities of walks.md §5.3 (line 396: "Hölder's inequality
and the entropy variational inequality"; line 426: "The entropy variational formula on the finite
path space implies (30), by taking `c_d` so that `c_d C_d < 1`"), on a finset `s` with a positive
subprobability `ρ`: (i) the Gibbs variational inequality `E_ν g ≤ H(ν|ρ) + log Σ ρ e^g`; (ii) the
converse (Donsker–Varadhan): if `E_ν F ≤ C(1 + H(ν|ρ))` for every probability law `ν` on `s`, and
`cC ≤ 1`, then `Σ ρ e^{cF} ≤ e^{cC}`. -/
def DVStmt : Prop :=
  (∀ {ι : Type} (s : Finset ι) (ρ ν g : ι → ℝ), (∀ i ∈ s, 0 < ρ i) → IsLawOn s ν →
      ∑ i ∈ s, ν i * g i ≤ relEnt s ν ρ + Real.log (∑ i ∈ s, ρ i * Real.exp (g i))) ∧
  (∀ {ι : Type} (s : Finset ι) (ρ F : ι → ℝ) (C c : ℝ), (∀ i ∈ s, 0 < ρ i) →
      ∑ i ∈ s, ρ i ≤ 1 → 0 ≤ C → 0 ≤ c → c * C ≤ 1 →
      (∀ ν : ι → ℝ, IsLawOn s ν → ∑ i ∈ s, ν i * F i ≤ C * (1 + relEnt s ν ρ)) →
      ∑ i ∈ s, ρ i * Real.exp (c * F i) ≤ Real.exp (c * C))

/-- **M** (walks.md line 396: "The same holds for `m`, since at each current vertex the conditional
probability of an immediately missing step is at least `m(x)`. Thus the conditional expected
remaining sum of `m` is at most one, giving an exponential moment by the ordered moment argument
of the opening paragraph"). Stopped display and fixed horizon, every vertex start. -/
def MissStmt (d : ℕ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ a : V,
      stopE G d a (fun l => Real.exp (c * pathSum (mChg G d) l)) ≤ K ∧
      ∀ t : ℕ, vertE G d a t (fun l => Real.exp (c * pathSum (mChg G d) l)) ≤ K

/-- **(31), first half** (walks.md line 351: "We claim `b_r(x) ≤ C_d E min(1,W)`. When `W<1` the
only possible failure by `r` is a repeat. Split according to the index `j` of the earlier
occurrence of the repeated vertex. … The event `W ≥ 1` costs at most `E min(1,W)` as well."). -/
def Kill31AStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (r : ℕ), failProb G d r x ≤ C * Wexp G d r x

/-- **(31), second half** (walks.md lines 353–357: "Now lift simple random walk on the completed
graph to an infinite `(d+1)`-regular tree … For `M ≥ 2/γ`, after `Mr` steps the probability that
this distance is at least `r` is at least `γ/2`. … Since `D` is bounded, the conditional killing
probability is at least `c_d min(1,W)`. Averaging proves (31)."), i.e. `E min(1,W) ≤ C h_{Mr}(x)`.
Together with `Kill31AStmt` this is (31) `b_r(x) ≤ C_d h_{Mr}(x)`. -/
def Kill31BStmt (d : ℕ) : Prop :=
  ∃ (M : ℕ) (C : ℝ), 1 ≤ M ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (x : V) (r : ℕ),
      Wexp G d r x ≤ C * hitP G d (M * r) x

/-- **(32), excursion half** (walks.md lines 370–376: "Reversing the initial portion of an
excursion gives `Σ_x w_x f(x)² h_l(x)² = w_∂ E_∂ Σ_{0<j<ζ} f(Z_j)² 1{j ≤ l, ζ−j ≤ l}`. … For any
one excursion the sum over dyadic `r` of the right-hand integrand at `l = Mr`, with weights `1/r`,
is at most `4M max_{j<ζ} f(Z_j)²`. This follows since `ζ ≤ 2Mr` is necessary."), with `w_x ≥ 1`.
Scales `r = 2^j`, `j < N`; only excursions with at most `2M·2^N` interior vertices contribute. -/
def Exc32Stmt (d : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (f : V → ℝ) (N : ℕ),
      ∑ x, f x ^ 2 * ∑ j ∈ range N, hitP G d (M * 2 ^ j) x ^ 2 / (2 : ℝ) ^ j ≤
        C * excMax G d f (2 * M * 2 ^ N)

/-- **(32), capacity half** (walks.md lines 378–387: "For any set `A` of original vertices and any
`g` equal to one on `A` and zero at `∂`, `w_∂ Pr_∂{visit A before ζ} ≤ 𝓔(g)`. … Take
`A_k = {x : |f(x)| ≥ 2^k}` and `g_k = min(1, 2^{1−k}(|f| − 2^{k−1})_+)` … Hence
`Σ_k 4^k 𝓔(g_k) ≤ 4𝓔(f)`. Bounding the excursion maximum squared by `4Σ_k 4^k 1{visit A_k before ζ}`
…"), for the excursions with at most `L` interior vertices, uniformly in `L`. -/
def Cap32Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (f : V → ℝ) (L : ℕ), excMax G d f L ≤ C * energy G d f

/-- **(33)** (walks.md lines 391–399: "For any probability law `ν` supported on these paths let
`H_ν = Σ_P ν(P) log(ν(P)/ρ_t(P))`, `f(v)² = Σ_{j=0}^t Pr_ν(X_j = v)` … First, (15) gives a bounded
exponential moment for the sum of `D` under `ρ_t`. The same holds for `m` … Hölder's inequality and
the entropy variational inequality now give `Σ_x λ(x) f(x)² ≤ C_d(1+H_ν)`"). -/
def Lam33Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (t : ℕ) (ν : List V → ℝ), IsLawOn (pathsT G t) ν →
      ∑ x, lamC G d x * occT G t ν x ≤ C * (1 + relEnt (pathsT G t) ν (rhoT d))

/-- **EDGE, entropy part 1** (walks.md lines 407–412: "The chain rule for relative entropy and the
log-sum inequality give `H_ν ≥ Σ_{v,p≠q} W_v(p,q) log(dW_v(p,q)/l_v(p))`. … By reversal the same
inequality holds with `r_v(q)` replacing `l_v(p)`."). -/
def EdgeH1Stmt (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (t : ℕ) (ν : List V → ℝ), IsLawOn (pathsT G t) ν →
      klL G d t ν ≤ relEnt (pathsT G t) ν (rhoT d) ∧ klR G d t ν ≤ relEnt (pathsT G t) ν (rhoT d)

/-- **EDGE, entropy part 2** (walks.md lines 412–414: "Relative entropy bounds the sum of squared
differences of square roots for measures of equal total mass. Applying this first to `W` and
`l/d`, then to `W` and `r/d`, gives `Σ_{v,p≠q}(√l_v(p) − √r_v(q))² ≤ 4dH_ν`"), over all `d+1`
ports (`portSum`), from the two Kullback–Leibler sums. -/
def EdgeH2Stmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (t : ℕ) (ν : List V → ℝ), IsLawOn (pathsT G t) ν →
      ∑ v, portSum G d t ν v ≤ C * (klL G d t ν + klR G d t ν)

/-- **EDGE, deterministic part** (walks.md lines 416–420: "At each vertex the bipartite graph on the
two copies of its ports, with edges `p≠q`, is connected since `d+1 ≥ 3`. Its finite-dimensional
Poincaré inequality … One can use their root mean square `√(a_v/(d+1))` instead … For each oriented
edge `u→v`, the counts `r_u(v)` and `l_v(u)` agree except for the possible contributions of the last
and first edges. … Also `Σ_v(f(v)² − a_v) ≤ 2` by the endpoints. Using `(√a−√b)² ≤ |a−b|` … now
gives `Σ_{{u,v}∈E}(f(u)−f(v))² ≤ C_d(1+H_ν)`"), with the port sum in place of `4dH_ν`. -/
def EdgePStmt (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ d + 1) → ∀ (t : ℕ) (ν : List V → ℝ), IsLawOn (pathsT G t) ν →
      edgeE G (fun x => Real.sqrt (occT G t ν x)) ≤ C * (1 + ∑ v, portSum G d t ν v)

end W15b
end Walks
end CritFPTAS
