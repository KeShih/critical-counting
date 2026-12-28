import CritFPTAS.SCHeatDefs
import CritFPTAS.SCHeatDefs2
import CritFPTAS.SCHeatH2uLib
import CritFPTAS.SCRPN_rp_mvt
import CritFPTAS.SCHeatN_cfg_split
import CritFPTAS.SCHeatN_reroot
import CritFPTAS.SCHeatN_c5_alpha
import CritFPTAS.SCHeatN_block_inv
import CritFPTAS.SCHeatN_psh_angTree
import CritFPTAS.SCHeatN_tree_rec
import CritFPTAS.SCHeatN_marg_nbr
import CritFPTAS.SCHeatN_h3
import CritFPTAS.SCHeatN_h5_ident
import CritFPTAS.SCHeatN_c5_msg
import CritFPTAS.SCHeatN_h9
import CritFPTAS.SCHeatN_h13_route
import CritFPTAS.SCHeatN_h4a
import CritFPTAS.SCHeatN_h4b
import CritFPTAS.SCHeatN_h6_rep
import CritFPTAS.SCHeatN_h2r
import CritFPTAS.SCHeatN_weak_pt
import CritFPTAS.SCHeatN_weak
import CritFPTAS.SCHeatN_h1_root
import CritFPTAS.SCHeatN_h1_nbr
import CritFPTAS.SCHeatN_h10
import CritFPTAS.SCHeatN_h11_alpha
import CritFPTAS.SCHeatN_h12_flip
import CritFPTAS.SCHeatN_h4b_sharp
import CritFPTAS.SCHeatN_h6_rep_path
import CritFPTAS.SCHeatN_piF_theta
import CritFPTAS.SCHeatN_path_lb
import CritFPTAS.SCHeatN_h2u_unroll
import CritFPTAS.SCHeatN_h2u

/-!
# SC-HEAT and RP — assembly of the node proofs (round 2)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` (§11.4 assembly convention,
§13 round-1 log, §14.7 round-2 assembly plan, §16 round-2 log). This file restates, **verbatim**
(docstring and statement), every frozen node of `SCRPNodes.lean` (`rp_mvt`), `SCHeatNodes.lean`
(24 nodes, v2) and `SCHeatNodes2.lean` (the 5 sub-nodes of `h2u`, v3), in topological order, and
proves each one by applying its node proof lemma (`SCRPN_rp_mvt.lean`, `SCHeatN_<node>.lean`) to
the already restated statements of the nodes it assumes. Then the 11 targets of `SCHeat.lean`
follow with their statements **and** proofs verbatim: inside this file the node names denote the
restated (proved) theorems, so every target is sorry-free exactly when the nodes it depends on are.

Frozen sources (copies in `frozen/scheat/` and
`formalization/frozen-snapshots/scheat/`): v2 `SCHeatNodes.lean` sha256 `d5698b02…4ecc`,
`SCRPNodes.lean` `dab57436…d754`, `SCHeat.lean` `7c61c553…8518`, `SCHeatDefs.lean` `963c82e8…1d38`,
`SCRP.lean` `531e1755…30d0`; v3 `SCHeatNodes2.lean` `a7947e2c…2c1f`, `SCHeatDefs2.lean`
`e5642296…92ce`.

Imports: the sorry-free definition modules (via `SCHeatDefs`, `SCHeatDefs2`, `SCHeatH2uLib`) and
the 29 sorry-free node files only. Never `SCHeatNodes`, `SCHeatNodes2`, `SCRPNodes` or `SCHeat`
(templates).

**Status (round 2).** All 30 nodes (`rp_mvt`, the 24 v2 nodes, the 5 v3 sub-nodes) are proved in
their node files, and every node and every one of the 11 targets below is proved with no `sorry`
(axioms `propext`, `Classical.choice`, `Quot.sound`; design log §16). The `h2u` chain is
`h6_rep_path → h2u_unroll`, then `h2u` from `h2u_unroll`, `h4b_sharp`, `path_lb`, `piF_theta`,
`c5_alpha`, `tree_rec`. Proof status: checked by Lean; AI work, not human-reviewed.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

/-! ## The RP node `rp_mvt` (frozen in `SCRPNodes.lean`; proved in `SCRPN_rp_mvt.lean`) -/

namespace CritFPTAS.SCRP

open CritFPTAS.SCAng

/-- **RP-MVT** (the analytic core of the route-product lemma; node `rp_mvt`).

Sources. heat.md §4, (H11): "Throughout an interpolation of pin data use the activity as the
square of a linear interpolation of its old and new square roots … apply the chain rule through
depth `k−1`"; (H12): "To bound the change along the interpolation for a single label, the incoming
angular derivative from any one child is at most `β<1` … the logarithm of the product on the first
steps changes by at most a constant"; C-3 Lemma F: "The angle chain rule gives
`∂Y_{v_t}/∂Y_{v_{t+1}} = −√(p_{v_t}p_{v_{t+1}})`"; G3 S4: "`|Δ_zM| ≤ C Σ_{occurrences γ→z}
∏_{t ≤ |γ|−C₀} a_t(γ)`, where `a_t` is the absolute angular derivative".

Statement. Two angle trees `y`, `y'` follow the same angle recursion `y_γ = angA (act γ) (y ∘ child)`
at every node of depth `< R` with no prefix in the prefix-free set `S` (depths `≤ R`), and agree at
the unstopped depth-`R` nodes; their values on `S` are arbitrary. Then there is an **intermediate
angle tree** `ys` (same recursion off `S`, same unstopped leaves, values on `S` between those of `y`
and `y'`: the point of the mean value theorem on the segment of `S`-values) with
`|y[] − y'[]| ≤ Σ_{σ∈S} (∏_{edges of σ} |∂F/∂y|(ys)) · |y_σ − y'_σ|`. No sign condition on the
activities is needed: `∂F/∂y_i = −tanh F · tanh y_i` for every `λ` (since `√λ ≥ 0`); the activity
range `[0, λ_c]` enters only through the consumers' bounds on `angDer ys`. -/
theorem rp_mvt {α : Type*} [Fintype α] [DecidableEq α] (R : ℕ) (act : List α → ℝ)
    (y y' : List α → ℝ) (S : Finset (List α)) (hS : PrefixFree S)
    (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hy : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y γ = angA (act γ) (fun i => y (γ ++ [i])))
    (hy' : ∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y' γ = angA (act γ) (fun i => y' (γ ++ [i])))
    (hleaf : ∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) :
    ∃ ys : List α → ℝ,
      (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        ys γ = angA (act γ) (fun i => ys (γ ++ [i]))) ∧
      (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → ys γ = y γ) ∧
      (∀ σ ∈ S, ys σ ∈ Set.uIcc (y σ) (y' σ)) ∧
      |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| :=
  CritFPTAS.SCRP.rp_mvt_proof R act y y' S hS hSR hy hy' hleaf

end CritFPTAS.SCRP

namespace CritFPTAS.SCHeat

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-! ## The 29 SC-HEAT nodes (24 frozen in `SCHeatNodes.lean`, 5 in `SCHeatNodes2.lean`), in topological
order -/

/-! ### Layer 0: no `may_assume`: `cfg_split`, `reroot`, `c5_alpha`, `block_inv`, `psh_angTree` -/

/-- **Gibbs factorization at a vertex** (node `cfg_split`; v2). heat.md §1, (H3): "This follows by
splitting according to the spin at `v`"; (H5): "This follows by conditioning off the leaf in the
tree truncated at that level"; (H9): "By the Markov property". The only edge between the subtree of
`v` and the rest of the tree is `(par(v), v)`, so a configuration of `S` is a configuration outside
the subtree of `v` together with a configuration of the subtree that avoids `v` when `par(v)` is
occupied, and the hard-core weight is the product. No hypothesis on `S`, `v` or the activities. -/
theorem cfg_split {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) (F : Finset (List α) → Finset (List α) → ℝ) :
    ∑ I : Cfg S, wt S lam I * F (I.1 \ subtree S v) (I.1 ∩ subtree S v) =
      ∑ I : Cfg (S \ subtree S v), wt (S \ subtree S v) lam I *
        (if v ≠ [] ∧ v.dropLast ∈ I.1 then
          ∑ J : Cfg ((subtree S v).erase v), wt ((subtree S v).erase v) lam J * F I.1 J.1
        else ∑ J : Cfg (subtree S v), wt (subtree S v) lam J * F I.1 J.1) :=
  CritFPTAS.SCHeat.cfg_split_proof S lam v F

/-- **Re-rooting** (node `reroot`; v2). heat.md §3: "Continue each last-level innovation on its
descendant tree with the incoming parent vacant"; "Use the weaker block estimate on each innovation
below its own vertex"; "For a neighbor, split off its own descendant innovation with the root
vacant". The subtree of `v`, re-rooted at `v` (`shiftS`, `shiftL`), is again in the heat setting,
and its Gibbs law, messages and heat-bath residuals are those of the subtree of `v` (predecessor
vacant), transported by `γ ↦ γ.drop |v|`. -/
theorem reroot {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (v : List α) :
    (∀ (d : ℕ) (lamLo : ℝ), HeatTree d lamLo S lam →
      HeatTree d lamLo (shiftS S v) (shiftL lam v)) ∧
    (∀ f : Finset (List α) → ℝ,
      hcE (subtree S v) lam (fun J => f (J.image (fun γ => γ.drop v.length))) =
        hcE (shiftS S v) (shiftL lam v) f) ∧
    (∀ γ : List α, occMsg S lam (v ++ γ) = occMsg (shiftS S v) (shiftL lam v) γ) ∧
    (∀ (γ : List α) (J : Finset (List α)), J ⊆ subtree S v →
      hD lam (v ++ γ) J = hD (shiftL lam v) γ (J.image (fun δ => δ.drop v.length))) :=
  CritFPTAS.SCHeat.reroot_proof S lam v

/-- **(C5) on rows over a general alphabet** (node `c5_alpha`; v2, the α-row bridge shared by
`c5_msg` and `h11_alpha`). clocks.md (C5): "There exist `p_*>2` … `E_i(e^{h min(t,1)}
d√(pp_i))^{p_*}≤1`"; heat.md (H4): "By (C5) the sum of `p_vp_i` is at most `1/d` on noninitial rows";
(H11): "All child coefficients in angle still obey (C5)". A row over any finite alphabet with at most
`d` nonzero child occupancies in `[0, p̄]` and parent activity in `[0, λ_c]` satisfies the (C5) row
inequality (the zero slots contribute nothing: `0^b = 0`, factor `1−0 = 1`), for every exponent in
`(0, 2+2s]`; `= SCAng.c5_global_b` at `t = 0` after an embedding of the live slots into `Fin d`. -/
theorem c5_alpha {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (lam : ℝ), 0 ≤ lam → lam ≤ lamc d →
        ∀ p : α → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          (univ.filter (fun i => p i ≠ 0)).card ≤ d →
            (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * Real.sqrt (parOcc lam p * p i)) ^ b ≤ 1 :=
  CritFPTAS.SCHeat.c5_alpha_proof hd hp0 hp1

/-- **Finite block right inverse** (node `block_inv`). heat.md §3: "On fixing that level, every
such function of the strict interior is a sum of single-site heat-bath differences with
coefficients omitting their own spin. Indeed the orthogonal complement of that span consists of
functions constant across every feasible flip, hence constants by connection to the empty set. A
uniformly bounded right inverse suffices on this finite block. … Each elementary signed pair is
represented after dividing by the probability of the occupied configuration times its vacancy
probability on that flip, bounded below in terms of the fixed block size and the activity
interval." For every block height `L` one constant serves every heat tree of depth `≤ L`. -/
theorem block_inv {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → (∀ v ∈ S, v.length ≤ L) →
        ∀ W : Finset (List α) → ℝ, hcE S lam W = 0 →
          ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, W I.1 = ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            ∀ (z : List α) (J : Finset (List α)), |c z J| ≤ C * ∑ I : Cfg S, |W I.1| :=
  CritFPTAS.SCHeat.block_inv_proof hd hlo

/-- **PSH on angle trees** (node `psh_angTree`; synthesis R-9, "(H11) generalized to PSH"). G3 check
M1: "Take any finite tree with branching `≤ d`, activities `≤ λ_c`, any assignment, and a
prefix-free set `S`. Then `Σ_{γ∈S}∏_{t<|γ|}a_t≤C·(Σ_{γ∈S}d^{−|γ|})^{1−1/b}`. Proof: iterate C5⁺ … then
apply Hölder." For an angle tree (critical-or-lower activities, live-range values on `S` and at the
unstopped leaves), with `a = angDer y` the absolute angular derivatives. -/
theorem psh_angTree {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))), PrefixFree S →
        (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
          ∑ σ ∈ S, pathW (angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
  CritFPTAS.SCHeat.N.psh_angTree hd

/-! ### Layer 1: `tree_rec`, `marg_nbr`, `h3`, `h5_ident`, `c5_msg`, `h9`, `h13_route` -/

/-- **TREE-REC** (node `tree_rec`). heat.md §1: "For `h>0`, relative to the independent product of
the child observation laws the density of the data under the parent law is `H_v^{-1}=q_v+p_v∏H_i`.
This follows by splitting according to the spin at `v`"; heat.md, preamble: "We use `p_v` for the
probability of occupancy in the descendant tree with predecessor vacant … by bounded degree and
the vacancy chain rule." The message of a free site satisfies the hard-core recursion
`p_v = λ_v∏ᵢ(1−p_{vi})/(1+λ_v∏ᵢ(1−p_{vi}))` over its children (absent children have `p = 0`), and a
deleted site has message `0`. -/
theorem tree_rec {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α) :
    occMsg S lam v = if v ∈ S then parOcc (lam v) (fun i => occMsg S lam (v ++ [i])) else 0 :=
  CritFPTAS.SCHeat.tree_rec_proof @CritFPTAS.SCHeat.cfg_split S lam hlam v

/-- **Neighbour marginal** (node `marg_nbr`). heat.md (H11): "A linear neighbor observable costs a
constant by splitting the edge into two directed conditional probabilities. Its joint law is the
product of the two directed Bernoulli laws restricted to exclude two ones." The marginal of a
neighbour `[i]` of the root is `(1 − μ(σ_o=1)) · p_{[i]}`. -/
theorem marg_nbr {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (i : α) :
    marg S lam [i] = (1 - marg S lam []) * occMsg S lam [i] :=
  CritFPTAS.SCHeat.marg_nbr_proof @CritFPTAS.SCHeat.cfg_split S lam hlam i

/-- **(H3)** (node `h3`). heat.md §1: "relative to the independent product of the child observation
laws the density of the data under the parent law is `H_v^{-1}=q_v+p_v∏_iH_i`." For a free site
`v` above the observation level `l` and level data `β`,
`H_v = 1/(q_v + p_v ∏ᵢ H_{vi})` with `H_u = (1−p*_u)/q_u` (`Hrat`). -/
theorem h3 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v) (l : ℕ) (β : Finset (List α)) (hβ : β ⊆ level S l)
    (v : List α) (hv : v ∈ S) (hvl : v.length < l) :
    Hrat S lam l β v =
      1 / (1 - occMsg S lam v + occMsg S lam v * ∏ i, Hrat S lam l β (v ++ [i])) :=
  CritFPTAS.SCHeat.h3_proof @CritFPTAS.SCHeat.tree_rec S lam hlam l β hβ v hv hvl

/-- **(H5), the transfer identity** (node `h5_ident`; v2 sub-node of `h2u`). heat.md (H5): "Indeed
for `g` a test of the observed spins, `E[a_sY_sg]=q_sE[σ_sa_sΔ_sg]` where `Δ_sg=g(1)−g(0)`. This
follows by conditioning off the leaf in the tree truncated at that level. The formula also holds if
the child itself is the observed leaf." For a level-`l` site `s`, a coefficient `A` of the level data
omitting `s`, and any test `g` of the level data, under the Gibbs law of `S`. -/
theorem h5_ident {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ) (s : List α) (hs : s ∈ level S l)
    (A g : Finset (List α) → ℝ) :
    hcE S lam (fun J => A ((lev l J).erase s) * Ysh S lam s J * g (lev l J)) =
      (1 - occMsg S lam s) * hcE S lam (fun J => ind s J * A ((lev l J).erase s) *
        (g (insert s ((lev l J).erase s)) - g ((lev l J).erase s))) :=
  CritFPTAS.SCHeat.h5_ident_proof @CritFPTAS.SCHeat.cfg_split S lam hlam l s hs A g

/-- **(C5) on Gibbs messages** (node `c5_msg`). heat.md (H6): "By (C5) the norm with counting
measure on level `h` is consequently at most …"; (H12): "The powered sum for the chosen products
follows from (C5)"; clocks.md (C5): "There exist `p_*>2` … `E_i(e^{h min(t,1)} d√(pp_i))^{p_*}≤1`".
On a heat tree the message weights `√(p_vp_{vi})` satisfy the (C5) row condition at every noninitial
vertex, for every exponent in `(0, ρ]`, and a bounded root factor at the root (degree `≤ d+1`).
The root clause is content-free (statement review v2, nit): every `msgRow` is at most `1`, so
`d⁻¹Σᵢ(d·msgRow)^b ≤ d⁻¹(d+1)d^b ≤ (d+1)d^b` for `card α ≤ d+1`; it is stated so that `heat_H12`
can apply `SCRP.rp_level_trunc` with `K = (d+1)d^b`. -/
theorem c5_msg {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 0 < b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam →
          (∀ v : List α, v ≠ [] → (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam v i) ^ b ≤ 1) ∧
          ((d : ℝ)⁻¹ * ∑ i, ((d : ℝ) * msgRow S lam [] i) ^ b ≤ ((d : ℝ) + 1) * (d : ℝ) ^ b) :=
  CritFPTAS.SCHeat.c5_msg_proof @CritFPTAS.SCHeat.tree_rec @CritFPTAS.SCHeat.c5_alpha hd hlo

/-- **(H9)** (node `h9`). heat.md (H9): "Now set `M_l=E[σ_o|B_l]` … Conditional on `B_{l+1}`, use
(H2) for the truncated tree to level `l` with the lower pins fixed. Its active level-`l` sites have
parameters `p_s=λ_s/(1+λ_s)` at a vacant parent. Level-`l` vacancies forced by the pins give zero
terms. By the Markov property, `M_l−M_{l+1}=Σ_{|s|=l}a_sD_s−Σ_{|s|=l}a_sp_s(σ_{par(s)}−E[σ_{par(s)}|B_l])`.
… The coefficients `a_s` use just `B_l,B_{l+1}`, omitting `σ_s`." Stated for **any** coefficient
family `a β'` satisfying the (H2) identity on the truncated pinned trees `trunc1 S l β'`. -/
theorem h9 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
    (a : Finset (List α) → List α → Finset (List α) → ℝ)
    (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
      condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
        ∑ s ∈ level (trunc1 S l β') l,
          a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
    (I : Cfg S) :
    condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
        occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
          (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)) :=
  CritFPTAS.SCHeat.h9_proof S lam hlam l a ha I

/-- **(H13), the route bound** (node `h13_route`; quantifier-free form of G3 S5). heat.md (H13): "In
the full critical forward tree of depth `s` one also has, for every `ε>0`, the deterministic bound
`sup T_γ≤C_εd^{−(1−ε)s}`. Indeed all but boundedly many final steps have every input uniformly close
to `p=1/d` by (H4)'s scalar comparison with the constant fixed point, so their factors are at most
`d^{−1+ε}`. This last statement holds on a balanced regular branch up to any leaf by the same
argument with the shortest remaining distance." G3 S5: "prove the stronger, quantifier-free form
`T_γ≤Cd^{−s}exp(C√s)`." For every truncation `C₀`. -/
theorem h13_route {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ C₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → IsCritReg d S P lam →
        ∀ (τ : Z → Bool), ∀ γ ∈ P,
          truncRoute (msgW S P lab lam τ) C₀ γ ≤
            C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C * Real.sqrt γ.length) :=
  CritFPTAS.SCHeat.h13_route_proof @CritFPTAS.SCHeat.tree_rec hd hlo

/-! ### Layer 2: `h4a`, `h4b`, `h6_rep` -/

/-- **(H4), first bound** (node `h4a`). heat.md (H4): "`sup|H_v−1|≤C(1+h)^{−1/2}` … The first
follows by comparing the messages in the angle `Y(u)=artanh√u`. At the first level above fixed
spins, the angles are bounded. For any noninitial update integrated on the segment between the two
input tuples, the sum of the absolute derivatives is at most `1−c max_i|ΔY_i|²` by the integrated
deficit in (F4). Iterating the resulting scalar inequality gives `C/√h`, and a single initial row
costs a constant." Here `h = l − |v|` is the remaining distance to the observation level. -/
theorem h4a {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (β : Finset (List α)),
        β ⊆ level S l → ∀ v ∈ S, v.length ≤ l →
          |Hrat S lam l β v - 1| ≤ C / Real.sqrt (1 + ((l - v.length : ℕ) : ℝ)) :=
  CritFPTAS.SCHeat.h4a_proof @CritFPTAS.SCHeat.tree_rec hd hlo

/-- **(H4), second bound** (node `h4b`). heat.md (H4): "`E(H_v−1)²≤Ce^{−ch}` … For the second, by
(H3) the variance equals `p_v²E_⊗[H_v(∏_iH_i−1)²]`. Divide by `p_v` and use the first bound and
independence. As `h→∞` the result is bounded by `(1+o(1))Σ_ip_vp_i max_iE(H_i−1)²/p_i`. By (C5) the
sum of `p_vp_i` is at most `1/d` on noninitial rows." The expectation is under the descendant law
of `v` (predecessor vacant), with `h = l − |v|`. -/
theorem h4b {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (-(c * ((l - v.length : ℕ) : ℝ))) :=
  CritFPTAS.SCHeat.h4b_proof @CritFPTAS.SCHeat.h3 @CritFPTAS.SCHeat.h4a @CritFPTAS.SCHeat.c5_msg @CritFPTAS.SCHeat.cfg_split hd hlo

/-- **(H6) with the exact transfer and C-3 Lemma A(b)** (node `h6_rep`; v2 sub-node of `h2u`: the
§1 representation of heat.md, C-3 (*) and Lemma A(b)).

heat.md §1: "Take any centered test `F(H_v)`. Under the product of child observation laws,
`F(H_v)/H_v` is centered. Split it into tests each centered in one child variable with the other
data fixed. A representation by the `Y_s`'s in that child transfers to the parent by multiplying the
coefficient at `s` by `H_v^{(s)}=H_v|_{σ_s=1}` … The terminal case `h=0` uses a scalar multiple of
`Y_v` with coefficient of modulus at most `C Lip F`"; "A centered product-law test of all the child
inputs with partial Lipschitz constants at most `L` starts with one Doob splitting and satisfies the
same estimate with `CL` in place of `Lip F`". C-3 §3: "`|a_s|≤(Lip F/q_s)∏_tp_{v_t}S_tH^{(s)}_{v_t}≤
C∏_tπ_{v_tv_{t+1}}`. (*)"; C-3 Lemma A(b): "if `h(v)≥1`, then `π_{vc} … ≤d^{−1}e^{Kθ^∞(v)}`".

Two forms, at any free vertex `v` above or on the observation level `l`:
(ii) a test `F(H_v)`, `F` `Λ`-Lipschitz, centred under the descendant law of `v` (predecessor
vacant), is a combination of the level innovations of the subtree of `v` with coefficients omitting
their own spin and bounded by `CΛ d^{−(l−|v|)} exp(K Σ_{|v|≤t<l} θ^∞(s_t))`;
(i) for `|v| < l`, a test `G` of the level data below `v` that is centred under the product of the
child observation laws (`v` deleted) and has partial Lipschitz constants at most `Λ` in the child
variables `H_{vi}` (in particular it does not depend on data below a non-free child, where
`H ≡ 1`) has the same representation under the product law, with the defects of the strict
descendants `|v|<t<l` only. -/
theorem h6_rep {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v ∈ S →
        v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
          hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
              ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
            (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
              |a s (β.erase s)| ≤ C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
                Real.exp (K * ∑ t ∈ Ico v.length l, thetaInf d S lam l (s.take t)))) ∧
        (v.length < l → ∀ G : Finset (List α) → ℝ,
          (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
            β' ⊆ level ((subtree S v).erase v) l →
            (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
            |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
          hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level ((subtree S v).erase v) l, G β =
              ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
                condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
            (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
              |a s (β.erase s)| ≤ C * Λ * ((d : ℝ)⁻¹) ^ (l - v.length) *
                Real.exp (K * ∑ t ∈ Ioo v.length l, thetaInf d S lam l (s.take t)))) :=
  CritFPTAS.SCHeat.h6_rep_proof @CritFPTAS.SCHeat.cfg_split @CritFPTAS.SCHeat.h3 @CritFPTAS.SCHeat.h5_ident hd hlo

/-! ### Layer 2a: the v3 sub-nodes of `h2u` (frozen in `SCHeatNodes2.lean`):
`h4b_sharp`, `h6_rep_path`, `piF_theta`, `path_lb`, `h2u_unroll` -/

/-- **(H4) second bound with the sharp rate** (node `h4b_sharp`; v3 sub-node of `h2u`, finding F1).
C-3 §3, proof of Lemma B: "By (H4), `E|H_u−1|≤√V_u`. The variance recursion
`V_v/p_v≤(1+K sup|H−1|)d^{−1}max V_i/p_i` holds on noninitial rows by (C5). With
`sup|H−1|≤C(1+h)^{−1/2}`, this gives `e_t≤Cε_{l−t}` uniformly over trees", with
"`ε_h:=e^{C√h}d^{−h/2}`". heat.md (H4): "by (H3) the variance equals `p_v²E_⊗[H_v(∏_iH_i−1)²]`.
Divide by `p_v` and use the first bound and independence. As `h→∞` the result is bounded by
`(1+o(1))Σ_ip_vp_i max_iE(H_i−1)²/p_i`. By (C5) the sum of `p_vp_i` is at most `1/d` on noninitial
rows." Under the descendant law of `v` (predecessor vacant), `h = l − |v|`. It implies the frozen
`h4b` with `c = (log d)/2` (`scratch/scheat/plan2/Consistency.lean`). -/
theorem h4b_sharp {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ), ∀ v ∈ S, v.length ≤ l →
        hcE (subtree S v) lam (fun J => (Hrat S lam l (lev l J) v - 1) ^ 2) ≤
          C * Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) * ((d : ℝ)⁻¹) ^ (l - v.length) :=
  CritFPTAS.SCHeat.h4b_sharp_proof @CritFPTAS.SCHeat.cfg_split @CritFPTAS.SCHeat.h3 @CritFPTAS.SCHeat.h4a
    @CritFPTAS.SCHeat.c5_msg hd hlo

/-- **(H6) with C-3's exact path-product bound** (node `h6_rep_path`; v3 sub-node of `h2u`).
C-3 §3, "Exact (H6) transfer (no free constant)": "A Doob difference keeps this partial constant. A
leaf costs `Λ/q_s`, and the transfer multiplies by `H^{(s)}_v`. Hence
`|a_s|≤(Lip F/q_s)∏_tp_{v_t}S_tH^{(s)}_{v_t}≤C∏_tπ_{v_tv_{t+1}}`. (*)"; C-3 Lemma A(b):
"`π_{vc}:=p_v(∏_{k≠c}sup H_k)(sup H_v+diam H_v)sup H_v` … with sup and diam taken over the support
of the data law". heat.md (H6): "a coefficient at an observed descendant `s` can be taken to have
size `C_εd^{εh}Lip F∏_{vi∈[v,s]}w^0_{vi}` … Iterate and telescope the endpoint square roots. A
centered product-law test of all the child inputs with partial Lipschitz constants at most `L`
starts with one Doob splitting and satisfies the same estimate with `CL` in place of `Lip F`".

The two forms of the frozen `h6_rep` (same hypotheses, verbatim), with the coefficient bound
`CΛ∏_{|v|≤t<l} piF(s|_t)` in form (ii) and `CΛ∏_{|v|<t<l} piF(s|_t)` in form (i) (the path factor
`piF` of `SCHeatDefs2`). -/
theorem h6_rep_path {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v ∈ S →
        v.length ≤ l → ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ Λ * |x - y|) →
          hcE (subtree S v) lam (fun J => F (Hrat S lam l (lev l J) v)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level (subtree S v) l, F (Hrat S lam l β v) =
              ∑ s ∈ level (subtree S v) l, a s (β.erase s) *
                condLev (subtree S v) lam l (Ysh (subtree S v) lam s) β) ∧
            (∀ β ⊆ level (subtree S v) l, ∀ s ∈ level (subtree S v) l,
              |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ico v.length l, piF S lam l (s.take t))) ∧
        (v.length < l → ∀ G : Finset (List α) → ℝ,
          (∀ (i : α) (β β' : Finset (List α)), β ⊆ level ((subtree S v).erase v) l →
            β' ⊆ level ((subtree S v).erase v) l →
            (∀ s : List α, ¬ (v ++ [i]) <+: s → (s ∈ β ↔ s ∈ β')) →
            |G β - G β'| ≤ Λ * |Hrat S lam l β (v ++ [i]) - Hrat S lam l β' (v ++ [i])|) →
          hcE ((subtree S v).erase v) lam (fun J => G (lev l J)) = 0 →
          ∃ a : List α → Finset (List α) → ℝ,
            (∀ β ⊆ level ((subtree S v).erase v) l, G β =
              ∑ s ∈ level ((subtree S v).erase v) l, a s (β.erase s) *
                condLev ((subtree S v).erase v) lam l (Ysh ((subtree S v).erase v) lam s) β) ∧
            (∀ β ⊆ level ((subtree S v).erase v) l, ∀ s ∈ level ((subtree S v).erase v) l,
              |a s (β.erase s)| ≤ C * Λ * ∏ t ∈ Ioo v.length l, piF S lam l (s.take t))) :=
  CritFPTAS.SCHeat.h6_rep_path_proof @CritFPTAS.SCHeat.cfg_split @CritFPTAS.SCHeat.h3
    @CritFPTAS.SCHeat.h5_ident hd hlo

/-- **C-3 Lemma A(b) for the path factor** (node `piF_theta`; v3 sub-node of `h2u`). C-3 Lemma A:
"(b) if `h(v)≥1`, then `π_{vc}:=p_v(∏_{k≠c}sup H_k)(sup H_v+diam H_v)sup H_v≤d^{−1}e^{Kθ^∞(v)}`.
This is the (H6) Doob-transfer factor including the (H5) factor"; proof: "(b): `π` is a smooth
function of occupancies on a compact set, and equals `p` at `θ=0`. Both factors are globally
bounded: `w≤β`, and `sup H≤1/(1−β)`. So a single exponential constant `K` covers all
`θ∈[0,1]`." -/
theorem piF_theta {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ (l : ℕ) (u : List α), u.length < l →
        piF S lam l u ≤ (d : ℝ)⁻¹ * Real.exp (K * thetaInf d S lam l u) :=
  CritFPTAS.SCHeat.piF_theta_proof hd hlo

/-- **The `ℓ^b` level norm of the path products** (node `path_lb`; v3 sub-node of `h2u`, with
`h6_rep_path` finding F2). heat.md (H6): "Iterate and telescope the endpoint square roots. … By
(C5) the norm with counting measure on level `h` is consequently at most
`C_εd^{−(1−1/b−ε)h}Lip F` for `b>2` as in (C5)"; (H4): "`sup|H_v−1|≤C(1+h)^{−1/2}`"; clocks.md
(C5) / heat.md (H4): "By (C5) the sum of `p_vp_i` is at most `1/d` on noninitial rows". Stated in
the quantifier-free form `e^{C√h}` (as G3 S5 for (H13): "prove the stronger, quantifier-free form
`T_γ≤Cd^{−s}exp(C√s)`"), which the (H4) rate `C(1+h)^{−1/2}` gives. Sum over the level-`l` sites
below any word `v` (free or not), `h = l − |v|`. -/
theorem path_lb {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ (l : ℕ) (v : List α), v.length ≤ l →
          ∑ s ∈ level (subtree S v) l, (∏ t ∈ Ioo v.length l, piF S lam l (s.take t)) ^ b ≤
            C * (d : ℝ) ^ ((1 - b) * ((l - v.length : ℕ) : ℝ)) *
              Real.exp (C * Real.sqrt ((l - v.length : ℕ) : ℝ)) :=
  CritFPTAS.SCHeat.path_lb_proof @CritFPTAS.SCHeat.h4a @CritFPTAS.SCHeat.c5_msg hd hlo

/-- **(H2) unrolled, before the summation** (node `h2u_unroll`; v3 sub-node of `h2u`: heat §2 and
C-3 §2, and C-3 Lemma B's proof up to its last sentence).

heat.md §2: "For `F(H_v)=F(1)+(H_v−1)U_v(H_v)`, centered in the law of `H_v`, the main test for
child `i` is `(H_i−1)U_i(H_i)` centered by subtracting its expectation in this child, where
`U_i(H_i)=−p_vL_iU_v(H_v)` … For the initial test `p_o^*−p_o`, `U_o=−q_o`. By (H7) the remaining
product-centered test is `F(1)/H_v+Σ_iE_i[(H_i−1)U_i(H_i)]` … Apply (H6) directly to these
remainders"; "Put `B_v=∏_{ai∈[o,v]}w_{ai}` at the assignment … `A_v^{(s)}(‖U_v‖_∞+Lip U_v)≤CB_v`.
(H8)"; "The final main tests at `h_0` …". C-3 §2: "Hence exactly
`a_s=Σ_{t<l−h₀}A^{(s)}_tρ_t(s)+A^{(s)}_{l−h₀}ρ'(s)`, `A^{(s)}_t=∏_{t'<t}H^{(s)}_{v_{t'}}`"; C-3
§3, proof of Lemma B: "Apply (*) to `ρ_t` and `ρ′`. The remainder `R_t` has partial Lipschitz
constants at most `Ce_t(‖U_t‖_∞+Lip U_t)`, where `e_t=E_{v_t}|H_{v_t}−1|+max_kE_k|H_k−1|` … (H8)
gives `A^{(s)}_t(‖U_t‖+Lip U_t)≤C_8B_t`, where `B_t=q_o∏_{t'<t}w_{v_{t'}v_{t'+1}}(B)`."

There are `h₀ ≥ 2` and `C` such that on every heat tree and at every level `l` one coefficient
family `a` (omitting its own spin) satisfies the (H2) identity and, at every level assignment `β`,
`|a_s| ≤ C Σ_{t ≤ l−h₀} B_t(β) · e_t · ∏_{t<t'<l} piF(s|_{t'})`, with `B_t(β)` the route product of
the secant weights `secW … β` down to depth `t`, `e_t = heatE(s|_t)` for the remainders
(`t < l − h₀`) and `e_t = 1` for the final main test (`t = l − h₀`; for `l ≤ h₀` only `t = 0`). -/
theorem h2u_unroll {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ (h₀ : ℕ) (C : ℝ), 2 ≤ h₀ ∧ 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C *
            ∑ t ∈ range (l - h₀ + 1), pathW (secW S lam l β) (s.take t) *
              (if t + h₀ < l then heatE S lam l (s.take t) else 1) *
                ∏ t' ∈ Ioo t l, piF S lam l (s.take t')) :=
  CritFPTAS.SCHeat.h2u_unroll_proof @CritFPTAS.SCHeat.h6_rep_path @CritFPTAS.SCHeat.h5_ident @CritFPTAS.SCHeat.cfg_split
    @CritFPTAS.SCHeat.tree_rec @CritFPTAS.SCHeat.h3 hd hlo

/-! ### Layer 2b: `h2u`, `h2r`, `weak_pt`, `weak` -/

/-- **(H2), unrolled (H2-U)** (node `h2u`; merge M-5 of SPINCORE-SIMPLIFIED §3.2; C-3 Lemma B).
heat.md (H2): "We first represent `E[σ_o−p_o|B_l]=E[Σ_{|s|=l}a_sY_s|B_l]`,
`a_s=a_s(B_l∖{σ_s})`, `Σ_{|s|=l}d^{−l}|d^la_s|^b≤C`", with `Y_s=σ_s−p_s(1−σ_{par(s)})`, "with an
absent predecessor vacant". C-3 §2: "Hence exactly `a_s=Σ_{t<l−h₀}A^{(s)}_tρ_t(s)+A^{(s)}_{l−h₀}ρ'(s)`";
C-3 Lemma B: "In setting (T), at every assignment `B`,
`|a_s(B)|≤Cd^{−l}Σ_{t=0}^{l−h₀}ε_{l−t}exp(KΣ_{t'<t}θ^B(v_{t'})+KΣ_{t'>t}θ^∞(v_{t'}))`", with
"`ε_h:=e^{C√h}d^{−h/2}` for `h>h₀`, and `ε_{h₀}:=1`".

For every exponent `b ∈ [2, ρ]` there are `h₀, C, K` such that, on every heat tree and at every
observation level `l`, one coefficient family `a` (omitting its own spin: `a s (β.erase s)`)
satisfies the (H2) identity, the loss-free `ℓ^b` level bound and the route bound of C-3 Lemma B
at every level assignment `β`. -/
theorem h2u {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) :=
  CritFPTAS.SCHeat.h2u_proof @CritFPTAS.SCHeat.h2u_unroll @CritFPTAS.SCHeat.h4b_sharp @CritFPTAS.SCHeat.path_lb @CritFPTAS.SCHeat.piF_theta
    @CritFPTAS.SCHeat.c5_alpha @CritFPTAS.SCHeat.tree_rec hd hlo

/-- **(H2) with C-3 Corollary R** (node `h2r`; v2, statement review: "export Corollary R … as a
proved corollary of `heat_H2U`, per R-G17"). C-3 §2: "**Corollary R (the 'rough bound').**
`|a_s|≤Cd^{−l}exp(KΣ_{t<l}θ^∞(v_t))`"; C-3 §3: "**Corollary R.** `θ^B≤θ^∞` and `Σ_hε_h<∞`. ∎";
CORRECTIONS R-G17: "State as lemmas the pointwise 'rough bound' and 'main product × tests' bounds
for the (H2)/(H9) coefficients." The family of `h2u` (identity, loss-free `ℓ^b` bound, Lemma B)
also satisfies the rough bound. -/
theorem h2r {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) :=
  CritFPTAS.SCHeat.h2r_proof @CritFPTAS.SCHeat.h2u hd hlo

/-- **The weak descent with its pointwise bound** (node `weak_pt`; v2, statement review "INTERFACE
GAP: SC-OVERLAP's pointwise weak descent"). heat.md §3: "Work in blocks of `L` levels, first
marginalizing all descendants of the last level. After subtracting the linear combination of
innovations in (H2), the residual is centered given the last level … Continue each last-level
innovation on its descendant tree with the incoming parent vacant, multiplying the expansion by
the vacancy indicator of that parent … Choose `L` large enough to absorb this constant in `d^{εL}`";
overlap.md §3.2: "For the weak descent in (H9), choose a fixed small loss `τ₀>0` … It can meet both
the weak level estimate in heat §3 and the pointwise bound `Cd^{−(1−τ₀)b₀}` to a fixed destination.
In each full block of that proof use the level estimate (H2) and the preceding rough bound";
C-3 Lemma E: "The coefficient of `D_z` is a product along the route of the (H2) block coefficients
for the complete blocks above `z`, times the vacancy indicators (each at most 1), times the
right-inverse coefficient `C(L)` of the last block. Each block coefficient is at most …, by
Corollary R in the block tree. Its observation level is the block's last level."

One coefficient family for the root observable satisfies the identity, the weak level estimate
and the `θ`-weighted pointwise bound of the block construction with block height `L`: the complete
blocks above `z` are the levels `[jL, (j+1)L)`, `j < ⌊|z|/L⌋`, and a vertex at depth `t` of block `j`
carries the defect `θ^∞` at its block's observation level `L(⌊t/L⌋+1)`. The constant `K` (from
Corollary R) comes before `ε` and `L`, so a consumer can choose `L` large to absorb defect sums
(C-3 Lemma E: "Its defect sum is `≤2C√L+O(1)` per block, in a regular or spine region"). On a
general heat tree no uniform-rate pointwise bound holds (review: binary regions at `d = 3`). -/
theorem weak_pt {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)) ∧
            (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
              C * (d : ℝ) ^ (-(1 - ε) * z.length) *
                Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
                  thetaInf d S lam (L * (t / L + 1)) (z.take t))) :=
  CritFPTAS.SCHeat.weak_pt_proof @CritFPTAS.SCHeat.h2r @CritFPTAS.SCHeat.block_inv @CritFPTAS.SCHeat.reroot hd hlo

/-- **The weak estimate** (node `weak`). heat.md §3: "First obtain (H1) with right side
`C_εd^{bεk}`. Work in blocks of `L` levels, first marginalizing all descendants of the last level.
… The `ℓ^b` cost through each full block is at most `Cd^{−(1−1/b)L}`, with `C` independent of `L`.
Choose `L` large enough to absorb this constant in `d^{εL}`, and allow a bounded constant on the last
partial block. This proves the weaker estimate." -/
theorem weak {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
              C * (d : ℝ) ^ (b * ε * k)) :=
  CritFPTAS.SCHeat.N.weak @CritFPTAS.SCHeat.weak_pt hd hlo

/-! ### Layer 3: `h1_root`, `h1_nbr`, `h10`, `h11_alpha`, `h12_flip` -/

/-- **(H1) for the root** (node `h1_root`). heat.md (H1): "We will prove, for some fixed `b>2`,
`σ_o−μσ_o=Σ_zc_zD_z`, `c_z` omits `σ_z`, `Σ_{|z|=k}d^{−k}|d^kc_z|^b≤C` at every assignment."
Every exponent of a downward-closed range `[2, ρ]` (one global `b`, G3 S12; `b = 2` is the
loss-free weighted `ℓ²` bound (i) of G3 §3.1). -/
theorem h1_root {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) :=
  CritFPTAS.SCHeat.h1_root_proof @CritFPTAS.SCHeat.h2u @CritFPTAS.SCHeat.h9 @CritFPTAS.SCHeat.weak @CritFPTAS.SCHeat.tree_rec @CritFPTAS.SCHeat.cfg_split
    @CritFPTAS.SCHeat.reroot hd hlo

/-- **(H1) for a neighbour of the root** (node `h1_nbr`). heat.md (H1): "The same estimate holds for
a spin adjacent to `o`, with distances still measured from `o`"; §3: "For a neighbor, split off its
own descendant innovation with the root vacant, multiplied by that vacancy indicator, and a bounded
multiple of the root difference by the same one-step identity." -/
theorem h1_nbr {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ i : α, ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [i] I.1 - marg S lam [i] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) :=
  CritFPTAS.SCHeat.h1_nbr_proof @CritFPTAS.SCHeat.h1_root @CritFPTAS.SCHeat.marg_nbr @CritFPTAS.SCHeat.reroot hd hlo

/-- **(H10)** (node `h10`). heat.md (H10): "Let `M_i` be the conditional expectation of a bounded
linear root and neighbor observable `Y_i` given the exterior of a tree interior of depth at most `s`
about `z_i`. For `ν∝e^gμ`, with `Δg=0` at forced spins, (H1) implies
`|E_ν(Y_i−M_i)|²≤C(1+s)Σ_{u interior}d^{−depth_i(u)}E_ν|Δ_ug|²`." Tree form: the exterior is fixed
(encoded in `S`), so `M_i` is the Gibbs mean; the graph form follows by averaging over the exterior
(Jensen), a consumer step (design log §3.6). -/
theorem h10 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ s : ℕ, (∀ z ∈ S, z.length ≤ s) →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ g : Finset (List α) → ℝ,
          (tiltE S lam g (linObs a0 w) - hcE S lam (linObs a0 w)) ^ 2 ≤
            C * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
              tiltE S lam g (fun J => flipD S g u J ^ 2) :=
  CritFPTAS.SCHeat.h10_proof @CritFPTAS.SCHeat.h1_root @CritFPTAS.SCHeat.h1_nbr hd hlo

/-- **(H11)/PSH on a general alphabet** (node `h11_alpha`; v2, statement review "INTERFACE (minor):
`heat_H11` and `psh_angTree` are stated only over `Fin d` angle trees with root degree d … FIX: add
an α-version (… at most d live slots off the root, a constant C in place of 1). It follows from
`psh_hc` on the α-row frame plus `rp_mvt` at R = 1 for the root step"). heat.md (H11): "Therefore a
simultaneous change of a set of pins of depth `k` changes the root prediction by at most
`C(d^{−k}#{changed occurrences})^{1−1/b}`. Indeed apply the chain rule through depth `k−1` and then
Hölder to the powered derivative mass at each point of interpolation"; angles: "the initial row
(`d+1` children) costs a constant" (CORRECTIONS R-A5 (a)). As `heat_H11`, over any finite alphabet
`α` (e.g. `Fin (d+1)` for balls, `Equiv.Perm (Fin d) × Fin d` for ordered deletion trees): a slot
is live when one of the two trees is nonzero there; at most `d+1` live slots at an unstopped root
and at most `d` at every other unstopped interior node. -/
theorem h11_alpha {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ C : ℝ, 2 < ρ ∧ 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) (act y y' : List α → ℝ)
        (S : Finset (List α)), PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          (univ.filter (fun i => y (γ ++ [i]) ≠ 0 ∨ y' (γ ++ [i]) ≠ 0)).card ≤
            if γ = [] then d + 1 else d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y' γ = angA (act γ) (fun i => y' (γ ++ [i]))) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, (0 ≤ y σ ∧ y σ ≤ am_A0 d) ∧ (0 ≤ y' σ ∧ y' σ ≤ am_A0 d)) →
          |y [] - y' []| ≤ C * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
  CritFPTAS.SCHeat.h11_alpha_proof @CritFPTAS.SCRP.rp_mvt @CritFPTAS.SCHeat.c5_alpha hd

/-- **(H12), flip bound at one common assignment** (node `h12_flip`). heat.md (H12): "For a full
regular ball, or a balanced tree in which every remaining height lies between the shortest and at
most a constant times the shortest remaining leaf distance at that vertex … At one common assignment
the absolute single-site changes of the prediction admit weights `T_γ` on occurrences with
`|Δ_zM|≤Σ_{γ→z}T_γ` … Here `M` is any of the root or neighbor predictions above. The full ball may
have arbitrary permanently removed sites. To see this, on a route to a level-`k` terminal take the
product of absolute angular derivatives at the common assignment down to `k−C₀`, with a bounded
final factor." With `T_γ = C · truncRoute (msgW … τ) C₀ γ`. The root is free (`PinTree.root_mem`,
v2; heat.md: "A zero vertex on that part disconnects the destination", and "use the component of
the root"); the label type `Z` is universe-polymorphic (v2). -/
theorem h12_flip {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ, ∃ (C₀ : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ (τ : Z → Bool) (z : Z),
          |predObs S P lab lam (Function.update τ z true) a0 w -
              predObs S P lab lam (Function.update τ z false) a0 w| ≤
            ∑ γ ∈ P.filter (fun γ => lab γ = z), C * truncRoute (msgW S P lab lam τ) C₀ γ :=
  CritFPTAS.SCHeat.h12_flip_proof @CritFPTAS.SCRP.rp_mvt @CritFPTAS.SCHeat.tree_rec @CritFPTAS.SCHeat.marg_nbr hd hlo

/-! ## The 11 targets (frozen in `SCHeat.lean`), statements and proofs verbatim -/

/-! ### Assembly helpers: `hcE_linObs`, `rpow_wsum_le`, `sum_level_le` (proved) are in
`SCHeatDefs` since v2, so that node files can use them. -/

/-! ### (H1) -/

/-- **(H1)** (target). heat.md (H1): "We will prove, for some fixed `b>2`,
`σ_o−μσ_o=Σ_zc_zD_z`, `c_z` omits `σ_z`, `Σ_{|z|=k}d^{−k}|d^kc_z|^b≤C` at every assignment. The same
estimate holds for a spin adjacent to `o`, with distances still measured from `o`, and for a bounded
linear combination of these observables." For every exponent `b ∈ [2, ρ]` (one global `b`; `b = 2`
is the loss-free weighted `ℓ²` level bound), every heat tree and every bounded linear root and
neighbour observable `a₀σ_o + Σᵢwᵢσ_{[i]}` (`|a₀| + Σ|wᵢ| ≤ 1`). Proved from `h1_root`, `h1_nbr`. -/
theorem heat_H1 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 →
        ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, linObs a0 w I.1 - hcE S lam (linObs a0 w) =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤ C) := by
  obtain ⟨ρ₁, hρ₁, H1⟩ := h1_root hd hlo
  obtain ⟨ρ₂, hρ₂, H2⟩ := h1_nbr hd hlo
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun b hb hbρ => ?_⟩
  obtain ⟨C₁, hC₁, H1b⟩ := H1 b hb (hbρ.trans (min_le_left _ _))
  obtain ⟨C₂, hC₂, H2b⟩ := H2 b hb (hbρ.trans (min_le_right _ _))
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun α _ _ S lam hT a0 w hw => ?_⟩
  obtain ⟨c0, hc0id, hc0b⟩ := H1b α S lam hT
  choose c hcid hcb using H2b α S lam hT
  refine ⟨fun z J => a0 * c0 z J + ∑ i, w i * c i z J, fun I => ?_, fun I k => ?_⟩
  · -- the identity, by linearity
    rw [hcE_linObs]
    unfold linObs
    have e : a0 * ind [] I.1 + ∑ i, w i * ind [i] I.1 - (a0 * marg S lam [] + ∑ i, w i * marg S lam [i])
        = a0 * (ind [] I.1 - marg S lam []) + ∑ i, w i * (ind [i] I.1 - marg S lam [i]) := by
      simp only [mul_sub, sum_sub_distrib]
      ring
    rw [e, hc0id I]
    simp only [fun i => hcid i I]
    rw [mul_sum]
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := S), ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [add_mul, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by ring
  · -- the level bound, by convexity
    have hb1 : (1 : ℝ) ≤ b := by linarith
    set u : Option α → ℝ := fun x => Option.elim x |a0| (fun i => |w i|) with hu
    have hu0 : ∀ x, 0 ≤ u x := fun x => by
      cases x with
      | none => exact abs_nonneg _
      | some i => exact abs_nonneg _
    have hu1 : ∑ x, u x ≤ 1 := by rw [Fintype.sum_option]; simpa [hu] using hw
    set tt : List α → Option α → ℝ := fun z x =>
      Option.elim x (|(d : ℝ) ^ k * c0 z (I.1.erase z)|)
        (fun i => |(d : ℝ) ^ k * c i z (I.1.erase z)|) with htt
    have htt0 : ∀ z x, 0 ≤ tt z x := fun z x => by
      cases x with
      | none => exact abs_nonneg _
      | some i => exact abs_nonneg _
    have hpt : ∀ z, |(d : ℝ) ^ k * (a0 * c0 z (I.1.erase z) + ∑ i, w i * c i z (I.1.erase z))|
        ≤ ∑ x, u x * tt z x := fun z => by
      rw [Fintype.sum_option]
      simp only [hu, htt, Option.elim]
      rw [mul_add, mul_sum]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
        (le_of_eq (sum_congr rfl fun i _ => ?_))))
      · rw [show (d : ℝ) ^ k * (a0 * c0 z (I.1.erase z)) = a0 * ((d : ℝ) ^ k * c0 z (I.1.erase z))
          by ring, abs_mul]
      · rw [show (d : ℝ) ^ k * (w i * c i z (I.1.erase z)) = w i * ((d : ℝ) ^ k * c i z (I.1.erase z))
          by ring, abs_mul]
    have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ k := by positivity
    calc ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k *
          |(d : ℝ) ^ k * (a0 * c0 z (I.1.erase z) + ∑ i, w i * c i z (I.1.erase z))| ^ b
        ≤ ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * ∑ x, u x * tt z x ^ b :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (abs_nonneg _) (hpt z) (by linarith)).trans
              (rpow_wsum_le univ hb1 u (tt z) hu0 (htt0 z) hu1)) hdk
      _ = ∑ x, u x * ∑ z ∈ level S k, ((d : ℝ)⁻¹) ^ k * tt z x ^ b := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
      _ ≤ ∑ x, u x * max C₁ C₂ := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hu0 x)
          cases x with
          | none => exact (hc0b I k).trans (le_max_left _ _)
          | some i => exact (hcb i I k).trans (le_max_right _ _)
      _ = (∑ x, u x) * max C₁ C₂ := by rw [sum_mul]
      _ ≤ 1 * max C₁ C₂ := mul_le_mul_of_nonneg_right hu1 (le_max_of_le_left hC₁)
      _ = max C₁ C₂ := one_mul _

/-! ### (H2), (H9), (H10): the nodes as targets -/

/-- **(H2) as H2-U with C-3 Lemma B** (target; = node `h2u`). See `h2u` for the source quotations. -/
theorem heat_H2U {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) :=
  h2u hd hlo

/-- **(H2) with C-3 Corollary R** (target, v2; = node `h2r`). See `h2r` for the source quotations:
the family of `heat_H2U` also satisfies the rough bound `|a_s| ≤ C d^{-l} exp(K Σ_{t<l} θ^∞(s_t))`. -/
theorem heat_H2R {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ (h₀ : ℕ) (C K : ℝ), 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∀ l : ℕ, ∃ a : List α → Finset (List α) → ℝ,
          (∀ β ⊆ level S l, condLev S lam l (fun J => ind [] J - occMsg S lam []) β =
            ∑ s ∈ level S l, a s (β.erase s) * condLev S lam l (Ysh S lam s) β) ∧
          (∀ β ⊆ level S l, ∑ s ∈ level S l,
            ((d : ℝ)⁻¹) ^ l * |(d : ℝ) ^ l * a s (β.erase s)| ^ b ≤ C) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            ∑ t ∈ range (l - h₀ + 1), epsH d C h₀ (l - t) *
              Real.exp (K * ∑ t' ∈ range t, thetaB d S lam l β (s.take t') +
                K * ∑ t' ∈ Ioo t l, thetaInf d S lam l (s.take t'))) ∧
          (∀ β ⊆ level S l, ∀ s ∈ level S l, |a s (β.erase s)| ≤ C * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K * ∑ t ∈ range l, thetaInf d S lam l (s.take t))) :=
  h2r hd hlo

/-- **(H9)** (target; = node `h9`). See `h9` for the source quotation. -/
theorem heat_H9 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 < lam v) (l : ℕ)
    (a : Finset (List α) → List α → Finset (List α) → ℝ)
    (ha : ∀ β' ⊆ level S (l + 1), ∀ β ⊆ level (trunc1 S l β') l,
      condLev (trunc1 S l β') lam l (fun J => ind [] J - occMsg (trunc1 S l β') lam []) β =
        ∑ s ∈ level (trunc1 S l β') l,
          a β' s (β.erase s) * condLev (trunc1 S l β') lam l (Ysh (trunc1 S l β') lam s) β)
    (I : Cfg S) :
    condLev S lam l (ind []) (lev l I.1) - condLev S lam (l + 1) (ind []) (lev (l + 1) I.1) =
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) * hD lam s I.1 -
      ∑ s ∈ level S l, a (lev (l + 1) I.1) s ((lev l I.1).erase s) *
        occMsg (trunc1 S l (lev (l + 1) I.1)) lam s *
          (parInd s I.1 - condLev S lam l (parInd s) (lev l I.1)) :=
  h9 S lam hlam l a ha I

/-- **The weak descent with its pointwise bound** (target, v2; = node `weak_pt`; the interface of
C-3 Lemma E for SC-OVERLAP). See `weak_pt` for the source quotations. -/
theorem heat_weakPt {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
          HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
            (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
              ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
            (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
              ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                C * (d : ℝ) ^ (b * ε * k)) ∧
            (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
              C * (d : ℝ) ^ (-(1 - ε) * z.length) *
                Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
                  thetaInf d S lam (L * (t / L + 1)) (z.take t))) :=
  weak_pt hd hlo

/-- **(H10)**, tree form (target; = node `h10`). See `h10` for the source quotation. -/
theorem heat_H10 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α))
      (lam : List α → ℝ), HeatTree d lamLo S lam → ∀ s : ℕ, (∀ z ∈ S, z.length ≤ s) →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ g : Finset (List α) → ℝ,
          (tiltE S lam g (linObs a0 w) - hcE S lam (linObs a0 w)) ^ 2 ≤
            C * (1 + (s : ℝ)) * ∑ u ∈ S, ((d : ℝ)⁻¹) ^ u.length *
              tiltE S lam g (fun J => flipD S g u J ^ 2) :=
  h10 hd hlo

/-! ### (H11) generalized to PSH -/

/-- **(H11), generalized to PSH** (target; synthesis R-9). heat.md (H11): "Therefore a simultaneous
change of a set of pins of depth `k` changes the root prediction by at most
`C(d^{−k}#{changed occurrences})^{1−1/b}`. Indeed apply the chain rule through depth `k−1` and then
Hölder to the powered derivative mass at each point of interpolation." G3 check §2 item 1: "Its
content, however, in stopped form (prefix-free discrepancy sets of variable depth), is used by
(J4) … static.md:211 … clocks.md:260 (C19) … The right move is to *generalize* (H11)." Two angle
trees with the same activities in `[0, λ_c]`, equal off a prefix-free set `S` of changed nodes
(where their values are arbitrary in the live range `[0, A₀]`), have root angles within
`A₀ (Σ_{σ∈S} d^{-|σ|})^{1−1/b}`, for every `b ∈ [1, ρ]`. (A pin change at depth `k` is the case
`S` = the parents of the changed pins, `Σ_S d^{-|σ|} ≤ d · d^{-k} #changed`.) Proved from `rp_mvt`
and `psh_angTree`. -/
theorem heat_H11 {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (R : ℕ) (act y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))), PrefixFree S →
        (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y' γ = angA (act γ) (fun i => y' (γ ++ [i]))) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, (0 ≤ y σ ∧ y σ ≤ am_A0 d) ∧ (0 ≤ y' σ ∧ y' σ ≤ am_A0 d)) →
          |y [] - y' []| ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
  obtain ⟨ρ, hρ, hpsh⟩ := psh_angTree hd
  refine ⟨ρ, hρ, fun b hb hbρ R act y y' S hS hSR hact hy hy' hleaf hleafr hSv => ?_⟩
  obtain ⟨ys, hys, hysl, hysS, hmvt⟩ := rp_mvt R act y y' S hS hSR hy hy' hleaf
  have hA0 : 0 ≤ am_A0 d := (am_y0_nonneg d).trans (am_y0_le_A0 hd)
  have hP := hpsh b hb hbρ R act ys S hS hSR hact hys
    (fun γ hγ hu => by rw [hysl γ hγ hu]; exact hleafr γ hγ hu)
    (fun σ hσ => by
      have h := Set.uIcc_subset_Icc (Set.mem_Icc.2 (hSv σ hσ).1) (Set.mem_Icc.2 (hSv σ hσ).2)
        (hysS σ hσ)
      exact Set.mem_Icc.1 h)
  calc |y [] - y' []| ≤ ∑ σ ∈ S, pathW (angDer ys) σ * |y σ - y' σ| := hmvt
    _ ≤ ∑ σ ∈ S, pathW (angDer ys) σ * am_A0 d := by
        refine sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left ?_
          (pathW_nonneg (angDer_nonneg ys) σ)
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hSv σ hσ
        rw [abs_sub_le_iff]; constructor <;> linarith
    _ = am_A0 d * ∑ σ ∈ S, pathW (angDer ys) σ := by rw [← sum_mul, mul_comm]
    _ ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
        mul_le_mul_of_nonneg_left hP hA0

/-- **(H11)/PSH on a general alphabet** (target, v2; = node `h11_alpha`). See `h11_alpha` for the
source quotations: alphabets of any size with at most `d+1` live slots at the root and `d` elsewhere
(balls with root degree `d+1`; ordered deletion trees over `Equiv.Perm (Fin d) × Fin d`). -/
theorem heat_H11a {d : ℕ} (hd : 2 ≤ d) :
    ∃ ρ C : ℝ, 2 < ρ ∧ 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → b ≤ ρ →
      ∀ (α : Type) [Fintype α] [DecidableEq α] (R : ℕ) (act y y' : List α → ℝ)
        (S : Finset (List α)), PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          (univ.filter (fun i => y (γ ++ [i]) ≠ 0 ∨ y' (γ ++ [i]) ≠ 0)).card ≤
            if γ = [] then d + 1 else d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y γ = angA (act γ) (fun i => y (γ ++ [i]))) →
        (∀ γ : List α, γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
          y' γ = angA (act γ) (fun i => y' (γ ++ [i]))) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
        (∀ γ : List α, γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
        (∀ σ ∈ S, (0 ≤ y σ ∧ y σ ≤ am_A0 d) ∧ (0 ≤ y' σ ∧ y' σ ≤ am_A0 d)) →
          |y [] - y' []| ≤ C * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
  h11_alpha hd

/-! ### (H12) and (H13) -/

/-- **(H12)** (target). heat.md (H12): "At one common assignment the absolute single-site changes of
the prediction admit weights `T_γ` on occurrences with `|Δ_zM|≤Σ_{γ→z}T_γ`,
`Σ_{|γ|=k}d^{−k}(d^kT_γ)^b≤C`. Here `M` is any of the root or neighbor predictions above. The full
ball may have arbitrary permanently removed sites." On pinned balanced trees (balance constant
`K_bal`, label multiplicity `Δ`), with the explicit weights `T_γ = C · truncRoute (msgW … τ) C₀ γ`
(the product of absolute angular derivatives at the common assignment `τ` down to `|γ| − C₀`), for
every `b ∈ [2, ρ]`. The root is free (`PinTree.root_mem`, v2). Proved from `h12_flip`, `c5_msg`
and `SCRP.rp_level_trunc`. -/
theorem heat_H12 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ,
      ∃ (C₀ : ℕ) (C C' : ℝ), 0 ≤ C ∧ 0 ≤ C' ∧
        ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
          (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
          PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
          ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ τ : Z → Bool,
            (∀ z : Z, |predObs S P lab lam (Function.update τ z true) a0 w -
                predObs S P lab lam (Function.update τ z false) a0 w| ≤
              ∑ γ ∈ P.filter (fun γ => lab γ = z), C * truncRoute (msgW S P lab lam τ) C₀ γ) ∧
            (∀ k : ℕ, ∑ γ ∈ P.filter (fun γ => γ.length = k), ((d : ℝ)⁻¹) ^ k *
                ((d : ℝ) ^ k * (C * truncRoute (msgW S P lab lam τ) C₀ γ)) ^ b ≤ C') := by
  obtain ⟨ρ, hρ, hc5⟩ := c5_msg hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ Kbal hK Δ => ?_⟩
  obtain ⟨C₀, C, hC, hflip⟩ := h12_flip hd hlo Kbal hK Δ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hb0 : 0 < b := by linarith
  have hdb : 1 ≤ (d : ℝ) ^ b := Real.one_le_rpow hd1 hb0.le
  set K : ℝ := ((d : ℝ) + 1) * (d : ℝ) ^ b with hKdef
  have hK1 : 1 ≤ K := by nlinarith
  refine ⟨C₀, C, C ^ b * (K * (1 + ((d : ℝ) + 1) * (d : ℝ) ^ b) ^ C₀), hC, by positivity,
    fun α _ _ Z _ S P lab lam hPT hbal hmult a0 w hw τ =>
      ⟨fun z => hflip α Z S P lab lam hPT hbal hmult a0 w hw τ z, fun k => ?_⟩⟩
  obtain ⟨hrow, hroot⟩ := hc5 b hb0 hbρ α (pinS S P lab τ) lam (hPT.heat lab τ)
  have hlev := rp_level_trunc (msgW S P lab lam τ) (msgW_nonneg S P lab lam τ) hd1 hK1 hroot hrow
    C₀ k
  have hcard : (Fintype.card α : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hPT.card_le
  set T := truncRoute (msgW S P lab lam τ) C₀
  have hT0 : ∀ γ, 0 ≤ T γ := truncRoute_nonneg (msgW_nonneg S P lab lam τ) C₀
  have hF0 : ∀ γ, 0 ≤ ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * T γ) ^ b := fun γ =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (by positivity) (hT0 γ)) _)
  calc ∑ γ ∈ P.filter (fun γ => γ.length = k), ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * (C * T γ)) ^ b
      = C ^ b * ∑ γ ∈ P.filter (fun γ => γ.length = k),
          ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * T γ) ^ b := by
        rw [mul_sum]
        refine sum_congr rfl fun γ _ => ?_
        rw [show (d : ℝ) ^ k * (C * T γ) = C * ((d : ℝ) ^ k * T γ) by ring,
          Real.mul_rpow hC (mul_nonneg (by positivity) (hT0 γ))]
        ring
    _ ≤ C ^ b * ∑ f : Fin k → α, ((d : ℝ)⁻¹) ^ k * ((d : ℝ) ^ k * T (List.ofFn f)) ^ b :=
        mul_le_mul_of_nonneg_left (sum_level_le _ k (fun γ hγ => (mem_filter.1 hγ).2) _ hF0)
          (Real.rpow_nonneg hC _)
    _ ≤ C ^ b * (K * (1 + (Fintype.card α : ℝ) * (d : ℝ) ^ b) ^ C₀) :=
        mul_le_mul_of_nonneg_left hlev (Real.rpow_nonneg hC _)
    _ ≤ C ^ b * (K * (1 + ((d : ℝ) + 1) * (d : ℝ) ^ b) ^ C₀) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ?_ _) (by linarith)) (Real.rpow_nonneg hC _)
        nlinarith

/-- **(H13)** (target; quantifier-free form of G3 S5). heat.md (H13): "In the full critical forward
tree of depth `s` one also has, for every `ε>0`, the deterministic bound `sup T_γ≤C_εd^{−(1−ε)s}` …
This last statement holds on a balanced regular branch up to any leaf by the same argument with the
shortest remaining distance." The flip bound of the predictions on critical regular balanced pinned
trees: `|Δ_zM| ≤ Σ_{γ→z} C d^{-|γ|} e^{C√|γ|}`. Proved from `h12_flip` and `h13_route`. -/
theorem heat_H13 {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
        IsCritReg d S P lam →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ (τ : Z → Bool) (z : Z),
          |predObs S P lab lam (Function.update τ z true) a0 w -
              predObs S P lab lam (Function.update τ z false) a0 w| ≤
            ∑ γ ∈ P.filter (fun γ => lab γ = z),
              C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C * Real.sqrt γ.length) := by
  intro Kbal hK Δ
  obtain ⟨C₀, C, hC, hflip⟩ := h12_flip hd hlo Kbal hK Δ
  obtain ⟨C₁, hC₁, hroute⟩ := h13_route hd hlo Kbal hK C₀
  refine ⟨max (C * C₁) C₁, le_max_of_le_right hC₁,
    fun α _ _ Z _ S P lab lam hPT hbal hmult hcrit a0 w hw τ z => ?_⟩
  refine (hflip α Z S P lab lam hPT hbal hmult a0 w hw τ z).trans (sum_le_sum fun γ hγ => ?_)
  have hγP : γ ∈ P := (mem_filter.1 hγ).1
  have h1 := hroute α Z S P lab lam hPT hbal hcrit τ γ hγP
  have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ γ.length := by positivity
  have hsq : 0 ≤ Real.sqrt γ.length := Real.sqrt_nonneg _
  calc C * truncRoute (msgW S P lab lam τ) C₀ γ
      ≤ C * (C₁ * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C₁ * Real.sqrt γ.length)) :=
        mul_le_mul_of_nonneg_left h1 hC
    _ = (C * C₁) * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C₁ * Real.sqrt γ.length) := by ring
    _ ≤ max (C * C₁) C₁ * ((d : ℝ)⁻¹) ^ γ.length *
          Real.exp (max (C * C₁) C₁ * Real.sqrt γ.length) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hdk)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hsq))
          (Real.exp_pos _).le (mul_nonneg (le_max_of_le_right hC₁) hdk)

/-- **(H13), the `∀ε` form** (target). heat.md (H13): "for every `ε>0`, the deterministic bound
`sup T_γ≤C_εd^{−(1−ε)s}`"; overlap (D2): "(H13) gives absolute flip bounds
`a_j(z)≤C_ζΣ_{γ:v_j→z}d^{−(1−ζ)|γ|}` for every `ζ>0`"; large (L2): "By (H13) each single `F` at such
a dart has a flip bound `C_εd^{−(1−ε)h}` at its at most `Cd^h` leaves". Proved from `heat_H13` and
`SCRP.rp_eps`. -/
theorem heat_H13_eps {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∀ Kbal : ℝ, 1 ≤ Kbal → ∀ Δ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (Z : Type*) [DecidableEq Z]
        (S P : Finset (List α)) (lab : List α → Z) (lam : List α → ℝ),
        PinTree d lamLo S P lam → IsBalanced Kbal S P → MultBound Δ P lab →
        IsCritReg d S P lam →
        ∀ (a0 : ℝ) (w : α → ℝ), |a0| + ∑ i, |w i| ≤ 1 → ∀ (τ : Z → Bool) (z : Z),
          |predObs S P lab lam (Function.update τ z true) a0 w -
              predObs S P lab lam (Function.update τ z false) a0 w| ≤
            ∑ γ ∈ P.filter (fun γ => lab γ = z), C * (d : ℝ) ^ (-(1 - ε) * γ.length) := by
  intro Kbal hK Δ ε hε
  obtain ⟨C, hC, h13⟩ := heat_H13 hd hlo Kbal hK Δ
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨Cε, hCε, heps⟩ := rp_eps (c := C) hd1 hε
  refine ⟨C * Cε, mul_nonneg hC hCε.le,
    fun α _ _ Z _ S P lab lam hPT hbal hmult hcrit a0 w hw τ z => ?_⟩
  refine (h13 α Z S P lab lam hPT hbal hmult hcrit a0 w hw τ z).trans (sum_le_sum fun γ _ => ?_)
  have e : (d : ℝ) ^ (-(1 - ε) * (γ.length : ℝ)) =
      ((d : ℝ)⁻¹) ^ γ.length * (d : ℝ) ^ (ε * (γ.length : ℝ)) := by
    rw [show -(1 - ε) * (γ.length : ℝ) = -(γ.length : ℝ) + ε * γ.length by ring,
      Real.rpow_add hd0, Real.rpow_neg hd0.le, Real.rpow_natCast, inv_pow]
  rw [e]
  have hdk : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ γ.length := by positivity
  calc C * ((d : ℝ)⁻¹) ^ γ.length * Real.exp (C * Real.sqrt γ.length)
      ≤ C * ((d : ℝ)⁻¹) ^ γ.length * (Cε * (d : ℝ) ^ (ε * (γ.length : ℝ))) :=
        mul_le_mul_of_nonneg_left (heps γ.length) (mul_nonneg hC hdk)
    _ = C * Cε * (((d : ℝ)⁻¹) ^ γ.length * (d : ℝ) ^ (ε * (γ.length : ℝ))) := by ring

end CritFPTAS.SCHeat
