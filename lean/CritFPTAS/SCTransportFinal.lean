import CritFPTAS.SCTransportStmts
import CritFPTAS.SCPathCountStmts
import CritFPTAS.SCTransportBasic
import CritFPTAS.SCPathCountBasic
import CritFPTAS.SCTransportN_res
import CritFPTAS.SCTransportN_resid
import CritFPTAS.SCTransportN_max
import CritFPTAS.SCTransportN_schur
import CritFPTAS.SCTransportN_scale
import CritFPTAS.SCTransportN_q5e
import CritFPTAS.SCTransportN_wk_step5
import CritFPTAS.SCTransportN_q2_density
import CritFPTAS.SCTransportN_q2r_node
import CritFPTAS.SCTransportN_nbMat_walk
import CritFPTAS.SCTransportN_greenLen_le_nbMat
import CritFPTAS.SCTransportN_q3_node
import CritFPTAS.SCTransportN_sop_splice
import CritFPTAS.SCTransportN_sop_green
import CritFPTAS.SCTransportN_sop_l1
import CritFPTAS.SCTransportN_v0_bundle_node
import CritFPTAS.SCTransportN_v_bundle_node
import CritFPTAS.SCTransportN_q4_admissible
import CritFPTAS.SCTransportN_q4_floor
import CritFPTAS.SCTransportN_q4_overlap
import CritFPTAS.SCTransportN_wk_step1
import CritFPTAS.SCTransportN_wk_step5_trunc
import CritFPTAS.SCTransportN_wk_step5_horizon
import CritFPTAS.SCTransportN_wk_lemma1
import CritFPTAS.SCTransportN_q5_lp
import CritFPTAS.SCTransportN_q5_poly
import CritFPTAS.SCTransportN_q5_square
import CritFPTAS.SCTransportN_q5_dom
import CritFPTAS.SCPathCountN_n1_core_len
import CritFPTAS.SCPathCountN_n1_leaf_len
import CritFPTAS.SCPathCountN_n1_det_a
import CritFPTAS.SCPathCountN_n1_core_disc
import CritFPTAS.SCPathCountN_n1_leaf_disc
import CritFPTAS.SCPathCountN_n1_det_b
import CritFPTAS.SCPathCountN_n1_cost_L
import CritFPTAS.SCPathCountN_n1_jcond
import CritFPTAS.SCPathCountN_n1_cost_J
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# SC-TRANSPORT-A and PATHCOUNT-N1 (obligation `sctransport`): the assembly (round 1)

This file closes the obligation `sctransport` on the 30 node proof files of the parallel proving
round 1 (`SCTransportN_*.lean`, `SCPathCountN_*.lean`) and the seven round-0 proof files. It
imports only sorry-free modules: `SCTransportStmts`, `SCPathCountStmts`, `SCTransportBasic`,
`SCPathCountBasic`, the node proof files and Mathlib. It never imports `SCTransportNodes`,
`SCTransport`, `SCPathCountNodes` or `SCPathCount`, which carry the frozen `sorry`s and would
duplicate every name below. Design and proof log: `reports/SCTRANSPORT-design.md` §14, §15, §16.

Contents, in order:

1. The 28 frozen nodes of `SCTransportNodes.lean` (frozen sha256
   `bc8fbc2d190a2b77b67d57b37d93d205df0f5f229be1dd5e2603951f12ecf759`), the body
   (`namespace CritFPTAS` … `end CritFPTAS`) copied verbatim, docstrings included, with each
   `:= by sorry` replaced by its wiring through the node proof lemma `X_proof`. The `may_assume`
   hypotheses are discharged by the restated nodes above them, in topological order:
   * `q2_density → q2r_node`;
   * `nbMat_walk → greenLen_le_nbMat, q3_node`; `q3_node, greenLen_le_nbMat → q4_admissible`;
   * `sop_splice, sop_green → v0_bundle_node`; `v0_bundle_node, sop_splice, sop_l1 → v_bundle_node`;
     `v_bundle_node → q4_floor`; `v_bundle_node, q4_floor → q4_overlap`;
   * `wk_step5_trunc, wk_step5_horizon → wk_step5`; `wk_step1, wk_step5 → wk_lemma1`;
   * `q5_poly → q5_square`; `greenLen_le_nbMat, q5_square → q5_dom`;
   * the round-0 nodes `resolv_basic`, `resolv_identity`, `max_principle`, `schur_energy`,
     `scale_bounds`, `q5_energy` and the round-1 leaves directly from their proofs.
2. The 9 frozen nodes of `SCPathCountNodes.lean` (frozen sha256
   `80ab02015b249d4befd0ed9d2600ed02389cc0960f6bce6606c14cda3ec05fc0`), likewise:
   `n1_core_len, n1_leaf_len → n1_det_a`; `n1_core_disc, n1_leaf_disc → n1_det_b`;
   `n1_jcond → n1_cost_J`; `n1_cost_L` directly.
3. A verbatim copy of the body of `SCTransport.lean` (frozen sha256
   `b779c39c0a801dceb4d9eee3451fddf1e25b8630335ebc3cf20a62f5903c86f8`): the targets `pc_theta`, `pc_V0`, `q2r`, `q2_unit`, `q3`,
   `v0_bundle`, `v_bundle`, `q4_bounded`, `q2_q4`, `q5`.
4. A verbatim copy of the body of `SCPathCount.lean` (frozen sha256
   `ba9dd83e312b4e76dbd053b5149bfac3a4668a37099cab6f5cb339bf47afec61`): the targets `n1a`, `n1b`, `n1a_path`, `n1b_path`.
5. Statement identity: `XStmt d = type_of% (@X d hd)` by `rfl` for every round-1 node (the Prop
   forms of `SCTransportStmts.lean` / `SCPathCountStmts.lean`, frozen sha256
   `3357c281…` / `301f4dcf…`).

No hypotheses remain: every node and target is sorry-free, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` (report §16). The statement texts are checked against the
frozen files by a text comparison and by a `pp.all` comparison of the elaborated types with those
of the frozen skeletons (report §16). The upstream statements this obligation consumes (`Walks.t2_poly`,
`SCGreen.*`, `SCPos0.*`, `SCGen.*`) are root or sorry-free plan modules, imported, not assumed.
All of this is AI work and has not been reviewed by a person.

**Integration note (coordinator).** This module replaces `SCTransportNodes`, `SCTransport`,
`SCPathCountNodes` and `SCPathCount` in the build: never import it together with any of them
(duplicate names `q2r_node`, …, `pc_theta`, …, `n1a`, …).
-/

set_option linter.unusedSectionVars false

/-! # Part 1. The frozen nodes of `SCTransportNodes.lean`, wired to their proofs -/

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-! ## The resolvent (transport.md §1) -/

/-- **[RES] Resolvent basics.** transport.md §1: "`L = I − P₀`, `R_s = (L+sI)^{-1}` for `s > 0`";
W-K §2.1: "`R_s = (I − P₀ + sI)^{-1} = Σ_j (1+s)^{-j-1} P₀^j`", "`R_s 1_A ≤ R_s 1 = 1/s`".
For `s > 0`: the Neumann series, nonnegativity, row sums `1/s`, symmetry, the diagonal lower bound
`R_s(x,x) ≥ 1/(1+s)` (the `j = 0` term), and the inverse identities.
May use: Mathlib (`NormedRing.summable_geometric_of_norm_lt_one`, `Matrix.inv_eq_left_inv`). -/
theorem resolv_basic {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) :
    HasSum (fun t : ℕ => ((1 + s)⁻¹) ^ (t + 1) • (SCGen.holdP0 G d ^ t)) (resolv G d s) ∧
    (∀ x y, 0 ≤ resolv G d s x y) ∧
    (∀ x, ∑ y, resolv G d s x y = 1 / s) ∧
    (∀ x y, resolv G d s x y = resolv G d s y x) ∧
    (∀ x, 1 / (1 + s) ≤ resolv G d s x x) ∧
    ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d) * resolv G d s = 1 ∧
    resolv G d s * ((1 + s) • (1 : Matrix V V ℝ) - SCGen.holdP0 G d) = 1 :=
  resolv_basic_proof hd G hdeg hs

/-- **[RESID] Resolvent identity.** transport.md §1, proof of (Q2): "`sR_s = (s/u)uR_u +
(1−s/u)sR_s uR_u`"; G2-check S5: "`R_u sR_s ≤ 2R_u` for `s ≥ 2u`" follows from
`R_u − R_s = (s − u) R_u R_s` and `R_s ≥ 0`.
May use: [RES]. -/
theorem resolv_identity {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {u s : ℝ}
    (hu : 0 < u) (hs : 0 < s) :
    resolv G d u - resolv G d s = (s - u) • (resolv G d u * resolv G d s) :=
  resolv_identity_proof hd G hdeg hu hs

/-- **[MAX] Maximum principle.** transport.md §1, proof of (Q2): "`R_u 1_{{x∈A: t_x ≤ u}} ≤ K`
everywhere by continuity on the sources and the maximum principle elsewhere"; in dyadic form
(G2 S6) the sources are those outside `H_u`. Here: if `R_s 1_B ≤ K` on `B` then everywhere.
May use: [RES]. -/
theorem max_principle {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) (B : Finset V) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x ∈ B, (resolv G d s *ᵥ ind B) x ≤ K) :
    ∀ x, (resolv G d s *ᵥ ind B) x ≤ K :=
  max_principle_proof hd G hdeg hs B hK hB

/-- **[SCHUR] Schur test against the resolvent.** transport.md §1: "The remaining density `W_u`
satisfies `R_u W_u ≤ CK` … Thus Schur's inequality applied to `W_u^{1/2} R_u W_u^{1/2}` gives
`Σ W_u g² ≤ CK(𝓔(g) + u‖g‖²)`." (`𝓔(g) = gᵀ(I − P₀)g` = `SCGen.energyP0`.)
May use: [RES]; main-line `CritFPTAS.schur_bound` (`IntegT14A2.lean`) as a pattern. -/
theorem schur_energy {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) {u K' : ℝ}
    (hu : 0 < u) (W : V → ℝ) (hW : ∀ x, 0 ≤ W x) (hRW : ∀ x, (resolv G d u *ᵥ W) x ≤ K')
    (g : V → ℝ) :
    ∑ x, W x * g x ^ 2 ≤ K' * (SCGen.energyP0 G d g + u * ∑ x, g x ^ 2) :=
  schur_energy_proof hd G hdeg hu W hW hRW g

/-- **[Q2W] The retained density is resolvent-bounded** (transport.md §1, proof of (Q2): "For the
remaining sources `t_x ≤ s`, at a level `u > 0` delete those with `t_x > u` … The remaining density
`W_u` satisfies `R_u W_u ≤ CK`. In fact `s < 2u` contributes at most `CKs/u` per scale. For
`s ≥ 2u` use `R_u sR_s ≤ 2R_u` entrywise and sum using the common restriction `t_x ≤ u`."). The
scale majorants `C₁ 2^{-k} R_{2^{-k}} 1_{src k}` of [Q2], restricted to the sources outside `H_u`,
have `R_u`-potential at most `C` (one may take `C = C₁K(4 + 2m)`). `K, C₁, m` precede `C`. Sub-node
of [Q2] (statement review, round 1).
May use: [RES], [RESID], [MAX] (proved), `maxPrinciple_ret` (`SCTransportBasic`). -/
theorem q2_density {d : ℕ} (hd : 2 ≤ d) (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V),
        (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
        (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
        ∀ u : ℝ, 0 < u → ∀ z : V,
          (resolv G d u *ᵥ (fun y => ∑ k ∈ S, C₁ * (1 / 2 : ℝ) ^ k *
            (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k \ Hset G d K u A)) y)) z ≤ C :=
  q2_density_proof hd K C₁ m hK hC₁

/-- **[Q2] Restricted (Q2)** (transport.md (Q2) with G2 S5 / SPINCORE-SIMPLIFIED R-7 and the
G2-check: the bounded scale-overlap hypothesis is unnecessary under the restriction; dyadic `Θ`
of G2 S6). Source: "Partition the sources `A` into sets `A_R` at dyadic scales `R ≥ 1`. Bounded
multiplicity and omissions are allowed. Let `w_R ≥ 0` be subject to `w_R ≤ C R^{-1} R_{1/R} 1_{A_R}`
… Then `w = Σ_R w_R` is bounded and `Σ_z w(z) f(z)² ≤ C(Θ + 𝓔(f) + Σ_z f(z)⁴)`." R-7: stated only
for sources outside `H_{1/R}` ("`t_x ≤ 1/R`"), which is every consumer's case. Scales `R = 2^k`,
`k ∈ S`; `src k = A_R`; multiplicity `≤ m`. Round 1: the resolvent bound of the retained density is
the sub-node [Q2W]; what remains is the layer-cake summation ("Apply this with `u = 4^k`,
`g = min(2^k,(|f|-2^k)_+)` …").
May use: [Q2W]; [RES], [RESID], [MAX], [SCHUR] (proved). -/
theorem q2r_node {d : ℕ} (hd : 2 ≤ d) (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V) (w : ℕ → V → ℝ),
        (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
        (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
        (∀ k ∈ S, ∀ z, 0 ≤ w k z ∧
          w k z ≤ C₁ * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) →
        ∀ f : V → ℝ, ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
          C * (thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4) :=
  q2r_node_proof hd (@q2_density d hd) K C₁ m hK hC₁

/-! ## Spheres (transport.md §§2–3) -/

/-- **[NB] `N_j` is the nonreversing average.** transport.md §2: "Let `N_j` denote the uniform
nonreversing averages on the padded graph, starting with all slots, `N_0 = I`"; §3: "`N_j = Q_j(P₀)`
for polynomials with `Q_0 = 1, Q_1 = z, dQ_{j+1} = ΔzQ_j − Q_{j−1}`, by removing the immediate
reversal of a prepended step." `walkP σ j v w` is the bounce-completed nonbacktracking walk from a
fresh vertex start (`WalksPhi.lean`), for any slot labelling `σ`.
May use: `Walks.KK_succ_left`, `Walks.Cop_mulVec_port`, `SlotLabel.Jm_mulVec` (main line). -/
theorem nbMat_walk {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (σ : SlotLabel G d) (j : ℕ) (v w : V) : nbMat G d j v w = walkP σ j v w :=
  nbMat_walk_proof hd hdeg σ j v w

/-- **[GN] `G_j ≤ C N_j`.** transport.md §2: "On nonnegative inputs `G_j ≤ C N_j` entrywise"
(G2 §2.3: "`G_j ≤ ((d+1)/d) N_j` is immediate: simple paths are NB walks").
May use: [NB], `Walks.Ssurv_le_walkP`, `Walks.exists_slotLabel`. -/
theorem greenLen_le_nbMat {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (j : ℕ)
    (x y : V) : greenLen G d j x y ≤ ((d : ℝ) + 1) / d * nbMat G d j x y :=
  greenLen_le_nbMat_proof hd (@nbMat_walk d hd) G hdeg j x y

/-- **[Q3]** transport.md (Q3): "For every fixed `B`, `Σ_{j ≤ BR} N_j ≤ C_B R_{1/R}`." Proof in the
source: tree lift, upward drift `(d−1)/Δ`, `E T_j ≤ Cj`, uniform sphere at `T_j`, Jensen. (Design
report §5, prover hints, gives an algebraic route: `P₀ N_j = (d N_{j+1} + N_{j−1})/(d+1)` and an explicit
subsolution of the depth chain.) `B` is fixed before `C`.
May use: [NB], [RES]. -/
theorem q3_node {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ R : ℕ, 1 ≤ R → ∀ x y : V,
        ∑ j ∈ range (B * R + 1), nbMat G d j x y ≤ C * resolv G d (1 / (R : ℝ)) x y :=
  q3_node_proof hd (@nbMat_walk d hd) B

/-! ## `𝒮`, `V₀`, `V` (transport.md §2) -/

/-- **[SPL] The splice bound for `𝒮`.** transport.md §2: "such that `G_j V₀ ≤ C(1+j)^5 V₀` … The
splice of `G_jG_l` keeps the initial part of the first path and final part of the second after
their first meeting along the first path. The discarded paths with their common endpoints cost at
most the absolute bubble … A retained path of length `k` has at most `j+1` choices of the splice
along it, and `1+k ≤ (1+j)(1+l)`. This proves the asserted comparison for `𝒮h`."
May use: `SCGreen.splice_le` (root), grouping `l` in dyadic blocks (SCGREEN-design §10 C-9). -/
theorem sop_splice {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ (j : ℕ) (x : V),
        ∑ y, greenLen G d j x y * Sop G d h y ≤ C * (1 + (j : ℝ)) ^ 5 * Sop G d h x :=
  sop_splice_proof hd

/-- **[SGR] Green potential of `𝒮h`.** transport.md §2: "The charge property uses
`GG_l ≤ C(1+l)G`." Hence `G𝒮h ≤ C·sup Gh`.
May use: `SCGreen.splice_green_le`, `Walks.green_square_sum` (root). -/
theorem sop_green {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ y, 0 ≤ h y) → ∀ M : ℝ,
        (∀ x, ∑ y, greenFn G d x y * h y ≤ M) →
          ∀ x, ∑ y, greenFn G d x y * Sop G d h y ≤ C * M :=
  sop_green_proof hd

/-- **[SL1]** transport.md §2: "`‖𝒮W‖₁ ≤ C‖W‖₁` by reversal."
May use: `Walks.greenFn_symm`, row sums of `G_l` (`Walks.survLen_le_one`). -/
theorem sop_l1 {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (W : V → ℝ), (∀ y, 0 ≤ W y) →
        ∑ x, Sop G d W x ≤ C * ∑ x, W x :=
  sop_l1_proof hd

/-- **[V0] The bundle of `V₀`.** transport.md §2: "take a fixed function `V₀` with `GV₀ ≤ C`,
`1/n ≤ V₀ ≤ 1`, dominating `e` up to constants, such that `G_jV₀ ≤ C(1+j)^5 V₀`. We can include
any fixed finite list of bounded nonnegative charges `h` with `Gh ≤ C`. … In particular `V₀` is
comparable across neighbors." The extra charge `h` (the consumer's list) has `0 ≤ h ≤ C_h` and
`Gh ≤ C_h`; `C` depends on `d` and `C_h` only.
May use: [SPL], [SGR], `SCPos0.pos0_bundle` (frozen, sorry-free), `Walks.green_square_sum`. -/
theorem v0_bundle_node {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
        (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
        (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
        (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
          C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
        (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y) :=
  v0_bundle_node_proof hd (sop_splice hd) (sop_green hd) Ch

/-- **[V] The bundle of `V`.** transport.md §2: "Allow also a nonnegative `W` chosen for this path
before sampling spins, and put `V = min(1, V₀ + 𝒮W)` … The `G_j` and neighbor comparisons hold
uniformly, and `‖𝒮W‖₁ ≤ C‖W‖₁` by reversal. We do not assert a uniform Green potential for `V`."
May use: [V0], [SPL], [SL1]. -/
theorem v_bundle_node {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        (∀ x, 0 < Vfun G d h W x ∧ Vfun G d h W x ≤ 1 ∧ V0 G d h x ≤ Vfun G d h W x) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * Vfun G d h W y ≤
          C * (1 + (j : ℝ)) ^ 5 * Vfun G d h W x) ∧
        (∀ x y, G.Adj x y → Vfun G d h W x ≤ C * Vfun G d h W y) ∧
        (∑ x, Sop G d W x ≤ C * ∑ x, W x) :=
  v_bundle_node_proof hd (@v0_bundle_node d hd) (sop_splice hd) (sop_l1 hd) Ch

/-- **[SCALE] Scale bounds.** transport.md §2: "Thus for `R > 1`, `d^{-2R/c₀} < V(x) ≤ d^{-R/c₀}`
(`x ∈ A_R`)." The lower bound holds at `R = 1` as well (`c₀ log_d(1/V) < 2`).
May use: Mathlib (`Nat.log`, `Nat.floor`, `Real.logb`, `Real.rpow`). -/
theorem scale_bounds {d : ℕ} (hd : 2 ≤ d) {c₀ v : ℝ} (hc₀ : 0 < c₀) (hv : 0 < v) (hv1 : v ≤ 1) :
    (d : ℝ) ^ (-(2 * (2 : ℝ) ^ scIdx d c₀ v) / c₀) < v ∧
      (1 ≤ scIdx d c₀ v → v ≤ (d : ℝ) ^ (-((2 : ℝ) ^ scIdx d c₀ v) / c₀)) :=
  scale_bounds_proof hd hc₀ hv hv1

/-! ## (Q4) -/

/-- **[Q4A] (Q4) weights are admissible for (Q2).** transport.md §2: "By (Q3), (Q2) applies to
(Q4)." Quantitatively: `R^{-1} Σ_{x∈S} Σ_{j ≤ BR} G_j(x,z) ≤ C_B R^{-1} R_{1/R} 1_S(z)` (the
indicator `1{V ≤ d^{-HR}}` only decreases the majorant). `B` precedes `C`; any `c₀, h, W, S`.
May use: [Q3], [GN], symmetry of `G_j` and `N_j`. -/
theorem q4_admissible {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (c₀ : ℝ) (h W : V → ℝ) (S : Finset V) (k : ℕ) (z : V),
        q4Maj G d c₀ B h W S k z ≤
          C * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind S) z :=
  q4_admissible_proof hd (@q3_node d hd) (@greenLen_le_nbMat d hd) B

/-- **[Q4F] Floor at (Q4) sites.** transport.md §2, after (Q4): "Each such site satisfies
`V(z) ≥ c_B d^{-C_B R}` by neighbor comparison." Constants: `C_h, B, c₀` before `C`.
May use: [V], [SCALE]. -/
theorem q4_floor {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) (B : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        ∀ (A : Finset V) (k : ℕ) (z : V),
          0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z →
            (d : ℝ) ^ (-(C * (2 : ℝ) ^ k)) ≤ Vfun G d h W z :=
  q4_floor_proof hd (@v_bundle_node d hd) Ch B hc₀

/-- **[Q4O] Bounded scale overlap in neighbourhoods.** transport.md §2, after (Q4): "The support
overlap in (Q2) holds even in neighborhoods of radius `5R+C` of these sites, for `H` large relative
to the fixed neighbor comparison exponent. The absolute constant 5 can be increased before fixing
`c₀`. The constants in comparability of scales may depend on `B`." (Consumers: large (L1) "Active
neighborhoods of radius `3R+O(1)` of the heads have bounded overlap in the scale variable", (H12).)
Order (statement review, round 1): `C_h` and the radius factor `ρ`, then `c₀*` (so that
`H = 1/(10c₀)` exceeds `ρ log_d C_V`, `C_V` the neighbour constant of [V]), then `B` and the
additive radius constant `C₀`, then the count `N`. (Round 0 fixed `C₀` before `c₀*`; `c₀*` does
not need `C₀`, which only enters `N`, so the new order is strictly stronger.)
May use: [V], [Q4F], [SCALE]. -/
theorem q4_overlap {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) (ρ : ℕ) : ∃ c₀s : ℝ, 0 < c₀s ∧
    ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₀s → ∀ B C₀ : ℕ, ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        ∀ (A : Finset V) (z : V) (T : Finset ℕ),
          (∀ k ∈ T, ∃ z' : V, nearBy G (ρ * 2 ^ k + C₀) z z' ∧
            0 < q4Maj G d c₀ B h W (srcSet G d c₀ h W A k) k z') →
          T.card ≤ N :=
  q4_overlap_proof hd (@v_bundle_node d hd) (@q4_floor d hd) Ch ρ

/-! ## W-K Lemma 1: `1 + Θ` is a path cost (CORRECTIONS R-G15) -/

/-- **[WK1] W-K Step 1** (`reports/WK-theta.md` §3.1, "(42)"): "Put
`D_s = {v ∈ A : P_v(N_A ≥ m) > 1/2}`. … Hence `E N_{A∖D_s} ≤ 2m` and `R_s 1_{A∖D_s} ≤ 2m`
everywhere. With `K = 4m`: … Hence `|H_s| ≤ 2|D_s|`." Here `P_v(N_A ≥ m)` = `killTail`.
May use: [RES]. -/
theorem wk_step1 {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (m : ℕ)
    (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (A : Finset V) :
    ((Hset G d (4 * m) s A).card : ℝ) ≤
      2 * ((A.filter (fun v => 1 / 2 < killTail G d s A m v)).card : ℝ) :=
  wk_step1_proof hd G hdeg m hm hs A

/-- **[WK5T] W-K Step 5, the lifetime tail** (`reports/WK-theta.md` §3.1, Step 5): "Since
`rs > 1/2` and `log(1+s) ≥ s/2` on `(0,1]`, we get `P(lifetime > 8r) ≤ (1+s)^{-8r} ≤ e^{-2}`." At
`s = 2^{-k}`, `r = 2^k`: the killed tail `P_v(N_S ≥ m)` (`killTail`) is at most `e^{-2}` plus the
probability that the unkilled padded walk makes its `m`-th visit to `S` by time `8r`
(`Σ_{t ≤ 8r} mthVisit S m t v`). Sub-node of [WK5] (statement review, round 1).
May use: [RES] (proved; `holdP0_nonneg`, `holdP0_rowsum` in `SCTransportN_res`). -/
theorem wk_step5_trunc {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    (k m : ℕ) (v : V) :
    killTail G d ((1 / 2 : ℝ) ^ k) S m v ≤
      Real.exp (-2) + ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d S m t v :=
  wk_step5_trunc_proof hd G hdeg S k m v

/-- **[WK5H] W-K Steps 2–4, the bounded horizon** (`reports/WK-theta.md` §3.1): "Let `𝒮` be the
set of tree vertices of depth at most `8r` that project into `A`. Every visit to `A` by time `8r`
is a visit to `𝒮`. … `E_v[#visits to 𝒮₁] ≤ C₁` … `P_v(Z visits 𝒮₂) ≤ (d+1)² W_{i,r}`", so by
Markov's inequality on `𝒮₁` the unkilled padded walk from `v` makes `m` visits to `A` by time `8r`
with probability at most `C₁/m + (d+1)² W_{i,r}`, `W_{i,r} = Σ_h d^{-|h-i|} F_{h,16r}` (tree lift,
the classes `𝒮₁, 𝒮₂` of routes, (K1)). Stated at `r = 2^k` for every owner `i` of `v`
(`v = X_i` or `v ∼ X_i`). Sub-node of [WK5] (statement review, round 1).
May use: [RES] (proved); `Walks.failProb`, `Walks.retW` conventions of `WalksT2Defs`. -/
theorem wk_step5_horizon {d : ℕ} (hd : 2 ≤ d) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ (k m : ℕ), 1 ≤ m →
        ∀ v ∈ setA G P, ∀ i : Fin P.length, (P.get i = v ∨ G.Adj (P.get i) v) →
          ∑ t ∈ range (8 * 2 ^ k + 1), mthVisit G d (setA G P) m t v ≤
            C₁ / m + C₂ * wkW G d P i (2 ^ k) :=
  wk_step5_horizon_proof hd

/-- **[WK5] W-K Steps 2–5** (`reports/WK-theta.md` §3.1): "If `v ∈ D_s`, then
`(d+1)² W_{i(v),r} > 1/2 − e^{-2} − 1/10`", from "`P_v(N_A ≥ m) ≤ e^{-2} + C₁/m + (d+1)² W_{i,r}`"
with `W_{i,r} = Σ_h d^{-|h-i|} F_{h,16r}` (tree lift of the padded walk, the classes `𝒮₁, 𝒮₂` of
routes, (K1)). Stated at `s = 1/r`, `r = 2^k` (dyadic `Θ`), for every owner `i` of `v`
(`v = X_i` or `v ∼ X_i`). Statement unchanged in round 1; it is now the combination of the
sub-nodes [WK5T] and [WK5H].
May use: [WK5T], [WK5H]. -/
theorem wk_step5 {d : ℕ} (hd : 2 ≤ d) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ (k m : ℕ), 1 ≤ m →
        ∀ v ∈ setA G P, ∀ i : Fin P.length, (P.get i = v ∨ G.Adj (P.get i) v) →
          killTail G d ((1 / 2 : ℝ) ^ k) (setA G P) m v ≤
            Real.exp (-2) + C₁ / m + C₂ * wkW G d P i (2 ^ k) :=
  wk_step5_proof hd (@wk_step5_trunc d hd) (wk_step5_horizon hd)

/-- **[WKL] W-K Lemma 1** (dyadic form; `reports/WK-theta.md` §3.1): "For every `K ≥ K₀`, every
graph as above and every simple path `P`, `Θ_K(P) ≤ C_Θ S(P)`", where `S(P) = Σ_i Σ_r F_{i,r}²/r`
is exactly the (T2) cost `Walks.costT2` (WALKS15-design §3.3). G2-check S6: "`Θ_dy ≤ Θ ≤ C S(P)`".
May use: [WK1], [WK5] (Step 6: owners, Cauchy–Schwarz with `Σ_h d^{-|h-i|} ≤ (d+1)/(d-1)`,
`Σ_r F_{h,16r}²/r = 16 Σ_{r' ≥ 16} F_{h,r'}²/r'`), monotonicity of `Hset` in `K`. -/
theorem wk_lemma1 {d : ℕ} (hd : 2 ≤ d) : ∃ K₀ CΘ : ℝ, 1 ≤ K₀ ∧ 0 ≤ CΘ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
        thetaDy G d K (setA G P) ≤ CΘ * costT2 G d P :=
  wk_lemma1_proof hd (@wk_step1 d hd) (wk_step5 hd)

/-! ## (Q5) -/

/-- **[Q5E] Energy of the maximal function.** transport.md §3: "Indeed `P₀Mf ≥ Mf` where
`Mf > f`, so `⟨Mf − f, L Mf⟩ ≤ 0`, yielding the energy bound." (G2 §2.5: "`𝓔(Mf) ≤ 𝓔(f)` by
Cauchy–Schwarz in the `L`-form.")
May use: Mathlib (`ciSup_le`, `le_ciSup`), `Matrix.PosSemidef` of `I − P₀` if convenient. -/
theorem q5_energy {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) : SCGen.energyP0 G d (maxFn G d f) ≤ SCGen.energyP0 G d f :=
  q5_energy_proof hd G hdeg f hf

/-- **[Q5L] `ℓ^s` bound of the maximal function, every real `s > 1`.** transport.md §3: "For a
stationary walk `X`, the conditional means of `f(X_0)` given its future starting at time `j` are
`P₀^j f(X_j)`. Apply the reverse martingale maximal inequality and condition back on `X_0` to handle
`P₀^{2j}`, and repeat for `P₀f` for the odd times." (Q5) uses `s = 4`; POSITIVE (F6) uses `s = 2`
(positive.md §3: "For the second use the same maximal inequality at exponent two with the bounded
weights"). Generalized from round 0's `q5_l4` (`s = 4` only) in the statement review, round 1.
`s` precedes `C`; `x ^ s` is `Real.rpow` (`maxFn G d f ≥ 0` for `f ≥ 0`).
May use: `SCProb.maximal` (root, every real `s > 1`, `A = P₀` symmetric doubly stochastic). -/
theorem q5_lp {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (hs : 1 < s) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
        ∑ x, maxFn G d f x ^ s ≤ C * ∑ x, f x ^ s :=
  q5_lp_proof hd s hs

/-- **[Q5P] The scalar sphere comparison.** transport.md §3: "If `m_j` is the nearest
nonnegative integer to `Δj/(d−1)` of parity `j`, then `Σ_{j≥0} |Q_j(z) − z^{m_j}|² ≤ C(1−z)`
(`−1 ≤ z ≤ 1`)." (Numerics in the design report §10: the ratio tends to `4/3` at `d = 2`.)
May use: Mathlib real analysis only. -/
theorem q5_poly {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, -1 ≤ z → z ≤ 1 →
    Summable (fun j : ℕ => (qPoly d j z - z ^ mIdx d j) ^ 2) ∧
      ∑' j : ℕ, (qPoly d j z - z ^ mIdx d j) ^ 2 ≤ C * (1 - z) :=
  q5_poly_proof hd

/-- **[Q5S] Square function.** transport.md §3: "The spectral theorem applied to the square
function proves (Q5)": `‖E_f‖₂² ≤ C 𝓔(f)`, with the summability of the square function.
May use: [Q5P], the recurrence of `nbMat` (so `N_j = Q_j(P₀)`), `Matrix.IsHermitian.spectral_theorem`. -/
theorem q5_square {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ,
        (∀ x, Summable (fun j : ℕ =>
          (((nbMat G d j - SCGen.holdP0 G d ^ mIdx d j) *ᵥ f) x) ^ 2)) ∧
        ∑ x, errFn G d f x ^ 2 ≤ C * SCGen.energyP0 G d f :=
  q5_square_proof hd (q5_poly hd)

/-- **[Q5D] Domination.** transport.md (Q5), first part: "`sup_j G_j f ≤ C Mf + E_f`" for
nonnegative `f`: `G_j f ≤ C N_j f ≤ C(P₀^{m_j} f + |(N_j − P₀^{m_j}) f|) ≤ C(Mf + E_f)`.
May use: [GN], [Q5S] (summability), `le_ciSup`. -/
theorem q5_dom {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) → ∀ (j : ℕ) (x : V),
        ∑ y, greenLen G d j x y * f y ≤ C * (maxFn G d f x + errFn G d f x) :=
  q5_dom_proof hd (@greenLen_le_nbMat d hd) (q5_square hd)

end SCTransport
end CritFPTAS

/-! # Part 2. The frozen nodes of `SCPathCountNodes.lean`, wired to their proofs -/

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

/-- **[N1CA] Core pairs, fixed length** (levels.md §1): "Direct a simple alternative between core
vertices from the later to the earlier one. Its initial run of `k` reversed backbone steps ends
strictly before reaching the earlier vertex. From this new start its remaining length `l−k` must
reach the known past. This is included in failure within `l−k` steps even when the word continues
after failure. Different final vertices specify disjoint words at the given length. The initial run
contributes `d^{-k}`, and for given `k` the new start determines the original one. Sum `s ≤ l` and
the geometric series in `k`." Deterministic, for every simple backbone.
May use: `Walks.sufCls`, `Walks.disp` identities (`sum_prefix_eq_disp`, `sum_disp_ext_le`). -/
theorem n1_core_len {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
        corePairLen G d P l ≤ C * ∑ j ∈ range P.length, ∑ s ∈ Icc 1 l, Lfail G d (prefixAt P j) s :=
  n1_core_len_proof hd

/-- **[N1LA] Leaf labels, fixed length** (W-M Lemma N1L, second display; levels.md §1: "Leaves on
the backbone or shared by two distinct attachments cost `C Σ_j (L_{j,1} + L_{j,2})` in number. …
For the remaining leaf endpoints add their attachments and cancel immediate reversals at the two
ends. This changes length by at most two and costs bounded multiplicity. … A repeated endpoint gives
an initial or final simple cycle and a residual walk. At fixed length use `Σ_a D(v_a)` and the
bounded total mass of the remaining walks from one vertex."). Here `D = cycleSum`. Statement
review, round 1: the core lengths on the right are `l' ∈ [l−2, l+2]` ("This changes length by at
most two"; round 0 summed all `l' ≤ l+2`, which loses a factor `≈ 4l/27` in [N1DA]).
May use: [N1CA] is **not** needed (the core term appears on the right). -/
theorem n1_leaf_len {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
        pairLen G d P l ≤ corePairLen G d P l +
          C * (∑ j ∈ range P.length,
                (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) +
              ∑ l' ∈ Icc (l - 2) (l + 2), corePairLen G d P l' +
              ∑ x ∈ P.toFinset, cycleSum G d x) :=
  n1_leaf_len_proof hd

/-- **[N1DA] (N1), first bound, pathwise** (levels.md (N1): "`Σ_{ij} T_{ij,l} ≤ C(1+l)² Z(P)`"):
combination of [N1CA] and [N1LA] with `Σ_{s ≤ l'} L_{j,s} ≤ (1+l')² Σ_s (1+s)^{-2} L_{j,s}` and
`(1+l')² ≤ 9(1+l)²` for `l' ≤ l+2`. Stated for `l ≤ n` (longer simple paths do not exist).
May use: [N1CA], [N1LA]. -/
theorem n1_det_a {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P → ∀ l : ℕ,
        l ≤ Fintype.card V →
        pairLen G d P l ≤
          C * (1 + (l : ℝ)) ^ 2 * (1 + lCharge G d P + ∑ x ∈ P.toFinset, cycleSum G d x) :=
  n1_det_a_proof hd (n1_core_len hd) (n1_leaf_len hd)

/-- **[N1CB] Core pairs, lag-discounted** (levels.md §1): "For a simple alternative on a segment of
length `h` starting at `a`, follow the first `k` common steps and then the detour up to first
return to this segment. It returns further ahead since the path is simple. The remaining suffix has
bounded total weight by first arrival. Hence the sum for the two endpoints is at most
`C Σ_{k+s ≤ h, s ≥ 1} d^{-k} J_{a+k,s}`. Summation with `e^{-ηh}` proves the result on core
vertices." `η` precedes `C`.
May use: `Walks.green_square_sum` (first arrival: `Σ_π d^{-|π|} = G(u,v) ≤ √B`). -/
theorem n1_core_disc {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
        corePairDisc G d η P ≤ C * jCharge G d η P :=
  n1_core_disc_proof hd η hη

/-- **[N1LB] Leaf labels, lag-discounted** (W-M Lemma N1L, third display: "`Σ_{a≠b, not both core}
e^{-η h(a,b)} T_{ab} ≤ C_{d,η}[|Deg| + Σ_{i≠j} q^{|i-j|} T^{cc}_{ij} + Σ_i D(v_i)]`", `q = e^{-η}`,
with "`|Deg| ≤ 2d Σ_j L_{j,1} + 2d² Σ_j L_{j,2}`"). `η` precedes `C`.
May use: nothing beyond the formal Green bounds. -/
theorem n1_leaf_disc {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
        pairDisc G d η P ≤ corePairDisc G d η P +
          C * (∑ j ∈ range P.length,
                (Lfail G d (prefixAt P j) 1 + Lfail G d (prefixAt P j) 2) +
              corePairDisc G d η P + ∑ x ∈ P.toFinset, cycleSum G d x) :=
  n1_leaf_disc_proof hd η hη

/-- **[N1DB] (N1), second bound, pathwise** (levels.md (N1): "`Σ_{ij} e^{-ηh(i,j)} T_{ij} ≤ C_η Z(P)`"):
combination of [N1CB] and [N1LB]. `η` precedes `C`.
May use: [N1CB], [N1LB]. -/
theorem n1_det_b {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ P : List V, IsSimplePath G P →
        pairDisc G d η P ≤
          C * (1 + lCharge G d P + jCharge G d η P + ∑ x ∈ P.toFinset, cycleSum G d x) :=
  n1_det_b_proof hd (@n1_core_disc d hd) (@n1_leaf_disc d hd) η hη

/-- **[N1L] The failure charge is a path cost** (levels.md §1): "Let `L_{j,s}` be the probability
given the live prefix at position `j` that the first bare failure occurs exactly `s` steps later,
zero on failed prefixes. For fixed `s` its sum in `j` has conditional remaining expectation at most
one, by uniqueness of the first failure. Thus `Σ_{j,s≥1}(1+s)^{-2}L_{j,s}`, including the start in
the `j` sum, is a cost by restart and convexity."
May use: `Walks.om_list`, `Walks.om_list_root`, `Walks.vertE_le_stopE` (OM-LIST, root),
`isPathCost_of_vert`. -/
theorem n1_cost_L {d : ℕ} (hd : 2 ≤ d) :
    IsPathCost d (fun _ _ _ G _ P => 1 + lCharge G d P) :=
  n1_cost_L_proof hd

/-- **[N1JC] The alternative charge has bounded remaining expectation** (levels.md §1: "Each
`J_{a,s}` is bounded by first arrival. Its expectation given the live prefix at `a` is at most
`C D(v_a)` by summing oriented simple cycles with a prescribed first `s` steps along the backbone.
… Since `Σ_a D(v_a)` is a cost …"), in the ordered-moment form of OM-LIST (`Walks.om_list_root`).
The charge revealed at a display `l` (newest first) is
`F_η(l) = Σ_{1 ≤ s ≤ n} e^{-ηs} J_{|l|-1-s, s}(l)`, the alternatives whose segment ends at the
newest vertex. Its conditional remaining expectation from every live prefix `τ` is at most `M`:
segments started before the head of `τ` by first arrival (`J ≤ G ≤ √B`, at most `s` of them for
each `s`), later ones by the oriented-cycle bound `≤ 2D(X_a)` and the bounded Green potential of `D`
(`Walks.rem_green`, `green_cycle_bound`). Sub-node of [N1J] (statement review, round 1); `η`
precedes `M`.
May use: `Walks.rem_green`, `green_cycle_bound`, `Walks.green_square_sum`, `Walks.green_le_sqrt`,
`Walks.greenFn_eq_pl`, `Walks.sufCls_split`. -/
theorem n1_jcond {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (a : V) (τ : List V), τ ∈ liveSet G a →
        ∑ l ∈ sufCls G a τ, liveWt d l * (∑ s ∈ Icc 1 (Fintype.card V),
            Real.exp (-η * s) * Jalt G d l.reverse (l.length - 1 - s) s) ≤
          M * liveWt d τ :=
  n1_jcond_proof hd η hη

/-- **[N1J] The alternative charge is a path cost** (levels.md §1): "Each `J_{a,s}` is bounded by
first arrival. Its expectation given the live prefix at `a` is at most `C D(v_a)` by summing
oriented simple cycles with a prescribed first `s` steps along the backbone. Use zero when the
segment fails. On each residue class modulo `s` the next such start reveals the current variable.
Exponentiating a fixed small multiple and subtracting `C` times this multiple of `D(v_a)` at each
start gives a supermartingale, by boundedness and the conditional estimate. Since `Σ_a D(v_a)` is a
cost, Cauchy–Schwarz and convexity show that `Σ_a J_{a,s}/s` is a cost uniformly in `s`." Summed
against `s e^{-ηs}` (convexity).
Round 1: with the sub-node [N1JC] the residue-class supermartingale is not needed; `jCharge η` of a
display is the prefix charge of `F_η`, so OM-LIST applies directly.
May use: [N1JC]; `Walks.om_list_root`, `Walks.vertE_le_stopE`, `isPathCost_of_vert` (or the source
route: `SCGreen.residue_class_ineq`, `SCGreen.residue_comp_ineq`, `pc_charge` with `D = cycleSum`). -/
theorem n1_cost_J {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) :
    IsPathCost d (fun _ _ _ G _ P => 1 + jCharge G d η P) :=
  n1_cost_J_proof hd (@n1_jcond d hd) η hη

end SCPathCount
end CritFPTAS

/-! # Part 3. Verbatim body of `SCTransport.lean` (the TRANSPORT-A targets) -/

namespace CritFPTAS
namespace SCTransport

open Finset Walks Matrix

/-! ## Path costs (Q1) -/

/-- **[T-PC-Θ] W-K Theorem 2** (`reports/WK-theta.md` §3.1, CORRECTIONS R-G15): "For `K ≥ K₀(d)`,
`1 + Θ_K` is a path cost in the sense of (Q1), with `c = c_T/C_Θ` and the same `C_T`, from every
vertex or dart start." transport.md §1: "For large enough fixed `K`, `1 + Θ` is a path cost."
Dyadic `Θ` (G2 S6). Assembled from [WKL] and the root theorem `Walks.t2_poly` ((T2)). -/
theorem pc_theta {d : ℕ} (hd : 2 ≤ d) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    IsPathCost d (fun _ _ _ G _ P => 1 + thetaDy G d K (setA G P)) := by
  obtain ⟨K₀, CΘ, hK₀, hCΘ, hL⟩ := wk_lemma1 hd
  obtain ⟨cT, CT, hcT, hT⟩ := t2_poly hd
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  set c : ℝ := min 1 (cT / (CΘ + 1)) with hc
  have hc0 : 0 < c := lt_min one_pos (div_pos hcT (by linarith))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcC : c * CΘ ≤ cT := by
    have h1 : c ≤ cT / (CΘ + 1) := min_le_right _ _
    calc c * CΘ ≤ cT / (CΘ + 1) * CΘ := mul_le_mul_of_nonneg_right h1 hCΘ
      _ ≤ cT / (CΘ + 1) * (CΘ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hcT.le (by linarith))
      _ = cT := by field_simp
  refine isPathCost_of_vert (by omega) (c := c) (C := CT + 2) hc0
    (fun V _ _ G _ hdeg => ⟨fun P => ?_, fun a t => ?_⟩)
  · have : 0 ≤ thetaDy G d K (setA G P) := tsum_nonneg fun k => by positivity
    show 1 ≤ 1 + thetaDy G d K (setA G P)
    linarith
  · have hcost0 : ∀ l : List V, 0 ≤ costT2 G d l.reverse := fun l =>
      Finset.sum_nonneg fun i _ => tsum_nonneg fun j => div_nonneg (sq_nonneg _) (by positivity)
    have hpt : ∀ l ∈ liveSet G a, Real.exp (c * (1 + thetaDy G d K (setA G l.reverse))) ≤
        Real.exp c * Real.exp (cT * costT2 G d l.reverse) := by
      intro l hl
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := hL K hK V G hdeg l.reverse (isSimplePath_reverse_of_live hl)
      have h2 : c * thetaDy G d K (setA G l.reverse) ≤ cT * costT2 G d l.reverse := by
        calc c * thetaDy G d K (setA G l.reverse) ≤ c * (CΘ * costT2 G d l.reverse) :=
              mul_le_mul_of_nonneg_left h1 hc0.le
          _ = (c * CΘ) * costT2 G d l.reverse := by ring
          _ ≤ cT * costT2 G d l.reverse := mul_le_mul_of_nonneg_right hcC (hcost0 l)
      linarith
    show vertE G d a t (fun l => Real.exp (c * (1 + thetaDy G d K (setA G l.reverse)))) ≤ _
    refine (vertE_mono_live a t hpt).trans ?_
    rw [vertE_smul (F := fun l => Real.exp (cT * costT2 G d l.reverse))]
    have hT1 := (hT V G hdeg).1 a t
    have hv0 : 0 ≤ vertE G d a t (fun l => Real.exp (cT * costT2 G d l.reverse)) := by
      unfold vertE
      exact Finset.sum_nonneg fun l _ => mul_nonneg (liveWt_nonneg d l) (Real.exp_pos _).le
    have he : Real.exp c ≤ 3 :=
      (Real.exp_le_exp.2 hc1).trans (Real.exp_one_lt_three).le
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hN1 : (Fintype.card V : ℝ) + 2 ≤ 2 * (Fintype.card V : ℝ) + 2 := by linarith
    calc Real.exp c * vertE G d a t (fun l => Real.exp (cT * costT2 G d l.reverse))
        ≤ 3 * ((Fintype.card V : ℝ) + 2) ^ CT := mul_le_mul he hT1 hv0 (by norm_num)
      _ ≤ (2 * (Fintype.card V : ℝ) + 2) ^ 2 * (2 * (Fintype.card V : ℝ) + 2) ^ CT := by
          refine mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by linarith) hN1 CT)
            (by positivity) (by positivity)
      _ = (2 * (Fintype.card V : ℝ) + 2) ^ (CT + 2) := by ring

/-- **[T-PC-V0]** transport.md §2: "Its sum on `A` is a path cost up to addition of one". -/
theorem pc_V0 {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) (h : ChargeFam)
    (hh : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, 0 ≤ h V G x ∧ h V G x ≤ Ch)
    (hGh : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ x, ∑ y, greenFn G d x y * h V G y ≤ Ch) :
    IsPathCost d (fun V _ _ G _ P => 1 + ∑ v ∈ setA G P, V0 G d (h V G) v) := by
  obtain ⟨C, hC, H⟩ := v0_bundle_node hd Ch
  refine pc_charge hd C (fun V _ _ G _ => V0 G d (h V G)) (fun V _ _ G _ hdeg v => ?_)
    (fun V _ _ G _ hdeg x => ((H V G hdeg (h V G) (hh V G hdeg) (hGh V G hdeg)).2.2.1 x))
  exact le_trans (inv_nonneg.2 (Nat.cast_nonneg _))
    ((H V G hdeg (h V G) (hh V G hdeg) (hGh V G hdeg)).1 v).1

/-! ## (Q2) -/

/-- **[T-Q2R] Restricted (Q2)** = [Q2] (transport.md (Q2), R-7, G2 S5/S6). -/
theorem q2r {d : ℕ} (hd : 2 ≤ d) (K C₁ : ℝ) (m : ℕ) (hK : 0 < K) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (S : Finset ℕ) (src : ℕ → Finset V) (w : ℕ → V → ℝ),
        (∀ k ∈ S, src k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A) →
        (∀ x, (S.filter (fun k => x ∈ src k)).card ≤ m) →
        (∀ k ∈ S, ∀ z, 0 ≤ w k z ∧
          w k z ≤ C₁ * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (src k)) z) →
        ∀ f : V → ℝ, ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
          C * (thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4) :=
  q2r_node hd K C₁ m hK hC₁

/-- **[T-Q2U] (Q2) for `w ≤ C₁ 1_A`** (transport.md: "This also holds for `w = 1_A`, either by using
`R = 1`, or directly"). At `R = 1`, `H_1 = ∅` because `R_1 1_A ≤ R_1 1 = 1 ≤ K`, and
`1_A ≤ 2 R_1 1_A`. Consumers: (Q6) case 1, (P18), (P17). -/
theorem q2_unit {d : ℕ} (hd : 2 ≤ d) (K C₁ : ℝ) (hK : 1 ≤ K) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (A : Finset V) (w : V → ℝ), (∀ z, 0 ≤ w z ∧ w z ≤ C₁ * ind A z) →
        ∀ f : V → ℝ, ∑ z, w z * f z ^ 2 ≤
          C * (thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4) := by
  obtain ⟨C, hC, H⟩ := q2r_node hd K (2 * C₁) 1 (by linarith) (by linarith)
  refine ⟨C, hC, fun V _ _ G _ hdeg A w hw f => ?_⟩
  obtain ⟨-, h0, hrow, -, hdiag, -⟩ := resolv_basic hd G hdeg (s := 1) one_pos
  have hle1 : ∀ x, (resolv G d 1 *ᵥ ind A) x ≤ 1 := by
    intro x
    have : (resolv G d 1 *ᵥ ind A) x ≤ ∑ y, resolv G d 1 x y := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_le_sum fun y _ => ?_
      unfold ind; split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h0 x y
    rw [hrow x] at this; simpa using this
  have hH : Hset G d K 1 A = ∅ := by
    apply Finset.filter_false_of_mem
    intro x _ hx
    linarith [hle1 x]
  have h := H V G hdeg A {0} (fun _ => A) (fun _ => w) ?_ ?_ ?_ f
  · simpa using h
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    simp [hH]
  · intro x
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro k hk z
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(hw z).1, ?_⟩
    simp only [pow_zero, mul_one]
    by_cases hz : z ∈ A
    · have hge : 1 / 2 ≤ (resolv G d 1 *ᵥ ind A) z := by
        have hd' : (1 : ℝ) / (1 + 1) ≤ resolv G d 1 z z := hdiag z
        have : resolv G d 1 z z ≤ (resolv G d 1 *ᵥ ind A) z := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
          have hrest : 0 ≤ ∑ y ∈ Finset.univ.erase z, resolv G d 1 z y * ind A y :=
            Finset.sum_nonneg fun y _ => mul_nonneg (h0 z y) (by unfold ind; split_ifs <;> norm_num)
          have : resolv G d 1 z z * ind A z = resolv G d 1 z z := by
            unfold ind; rw [if_pos hz, mul_one]
          linarith
        norm_num at hd'
        linarith
      have hw1 : w z ≤ C₁ := by have := (hw z).2; unfold ind at this; rwa [if_pos hz, mul_one] at this
      nlinarith
    · have hw1 : w z ≤ 0 := by have := (hw z).2; unfold ind at this; rwa [if_neg hz, mul_zero] at this
      have : 0 ≤ (resolv G d 1 *ᵥ ind A) z := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun y _ => mul_nonneg (h0 z y) (by unfold ind; split_ifs <;> norm_num)
      nlinarith

/-! ## (Q3), spheres -/

/-- **[T-Q3]** = [Q3]. -/
theorem q3 {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ R : ℕ, 1 ≤ R → ∀ x y : V,
        ∑ j ∈ range (B * R + 1), nbMat G d j x y ≤ C * resolv G d (1 / (R : ℝ)) x y :=
  q3_node hd B

/-! ## Scales and (Q4) -/

/-- **[T-V0]** = [V0]. -/
theorem v0_bundle {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) →
        (∀ x, (Fintype.card V : ℝ)⁻¹ ≤ V0 G d h x ∧ V0 G d h x ≤ 1) ∧
        (∀ x, SCPos0.posE G d x ≤ C * V0 G d h x ∧ h x ≤ C * V0 G d h x) ∧
        (∀ x, ∑ y, greenFn G d x y * V0 G d h y ≤ C) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * V0 G d h y ≤
          C * (1 + (j : ℝ)) ^ 5 * V0 G d h x) ∧
        (∀ x y, G.Adj x y → V0 G d h x ≤ C * V0 G d h y) :=
  v0_bundle_node hd Ch

/-- **[T-V]** = [V]. -/
theorem v_bundle {d : ℕ} (hd : 2 ≤ d) (Ch : ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (h : V → ℝ), (∀ x, 0 ≤ h x ∧ h x ≤ Ch) →
        (∀ x, ∑ y, greenFn G d x y * h y ≤ Ch) → ∀ (W : V → ℝ), (∀ x, 0 ≤ W x) →
        (∀ x, 0 < Vfun G d h W x ∧ Vfun G d h W x ≤ 1 ∧ V0 G d h x ≤ Vfun G d h W x) ∧
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * Vfun G d h W y ≤
          C * (1 + (j : ℝ)) ^ 5 * Vfun G d h W x) ∧
        (∀ x y, G.Adj x y → Vfun G d h W x ≤ C * Vfun G d h W y) ∧
        (∑ x, Sop G d W x ≤ C * ∑ x, W x) :=
  v_bundle_node hd Ch

/-- **[T-Q4B]** transport.md §2: "If we retain only the sources with `t_x ≤ 1/R` then
`w_R ≤ C_B/R` by the maximum principle." Assembled from [Q4A] and [MAX]. -/
theorem q4_bounded {d : ℕ} (hd : 2 ≤ d) (B : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (K c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (k : ℕ) (z : V),
        0 ≤ K → q4Maj G d c₀ B h W (retSet G d K c₀ h W A k) k z ≤ C * K * (1 / 2 : ℝ) ^ k := by
  obtain ⟨C, hC, H⟩ := q4_admissible hd B
  refine ⟨C, hC, fun V _ _ G _ hdeg K c₀ h W A k z hK => ?_⟩
  refine (H V G hdeg c₀ h W _ k z).trans ?_
  have hsub : retSet G d K c₀ h W A k ⊆ A \ Hset G d K ((1 / 2 : ℝ) ^ k) A := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hx1).1, hx2⟩
  have hm := maxPrinciple_ret hd G hdeg (by positivity) hK A _ hsub z
  have : 0 ≤ C * (1 / 2 : ℝ) ^ k := by positivity
  calc C * (1 / 2 : ℝ) ^ k * (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (retSet G d K c₀ h W A k)) z
      ≤ C * (1 / 2 : ℝ) ^ k * K := mul_le_mul_of_nonneg_left hm this
    _ = C * K * (1 / 2 : ℝ) ^ k := by ring

/-- **[T-Q2Q4] (Q2) for (Q4) weights from retained sources** (transport.md §2: "By (Q3), (Q2)
applies to (Q4)"; R-7: only retained sources are used, batches §4.2–4.3, large §1). The scales of
distinct `k` have disjoint source sets (each `x` has one `R(x)`), so the multiplicity is one.
Consumers: (Q6) case 2, (L7). Assembled from [Q4A] and [Q2]. -/
theorem q2_q4 {d : ℕ} (hd : 2 ≤ d) (K C₂ : ℝ) (B : ℕ) (hK : 0 < K) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (c₀ : ℝ) (h W : V → ℝ) (A : Finset V) (S : Finset ℕ) (w : ℕ → V → ℝ),
        (∀ k ∈ S, ∀ z, 0 ≤ w k z ∧
          w k z ≤ C₂ * q4Maj G d c₀ B h W (retSet G d K c₀ h W A k) k z) →
        ∀ f : V → ℝ, ∑ z, (∑ k ∈ S, w k z) * f z ^ 2 ≤
          C * (thetaDy G d K A + SCGen.energyP0 G d f + ∑ z, f z ^ 4) := by
  obtain ⟨CB, hCB, HB⟩ := q4_admissible hd B
  obtain ⟨C, hC, H⟩ := q2r_node hd K (C₂ * CB) 1 hK (mul_nonneg hC₂ hCB)
  refine ⟨C, hC, fun V _ _ G _ hdeg c₀ h W A S w hw f => ?_⟩
  refine H V G hdeg A S (fun k => retSet G d K c₀ h W A k) w ?_ ?_ ?_ f
  · intro k _ x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_filter.1 hx1).1, hx2⟩
  · intro x
    have hsub : S.filter (fun k => x ∈ retSet G d K c₀ h W A k) ⊆
        {scIdx d c₀ (Vfun G d h W x)} := by
      intro k hk
      have hx := (Finset.mem_filter.1 hk).2
      have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
      rw [Finset.mem_singleton, this]
    exact (Finset.card_le_card hsub).trans (by simp)
  · intro k hk z
    refine ⟨(hw k hk z).1, (hw k hk z).2.trans ?_⟩
    have := HB V G hdeg c₀ h W (retSet G d K c₀ h W A k) k z
    calc C₂ * q4Maj G d c₀ B h W (retSet G d K c₀ h W A k) k z
        ≤ C₂ * (CB * (1 / 2 : ℝ) ^ k *
            (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (retSet G d K c₀ h W A k)) z) :=
          mul_le_mul_of_nonneg_left this hC₂
      _ = C₂ * CB * (1 / 2 : ℝ) ^ k *
            (resolv G d ((1 / 2 : ℝ) ^ k) *ᵥ ind (retSet G d K c₀ h W A k)) z := by ring

/-! ## (Q5) -/

/-- **[T-Q5]** transport.md (Q5): "For any nonnegative `f`, `sup_j G_j f ≤ C Mf + E_f`,
`Mf = sup_{k≥0} P₀^k f`, `‖E_f‖₂² + 𝓔(Mf) ≤ C𝓔(f)`, `‖Mf‖₄ ≤ C‖f‖₄`." The fifth clause
`‖Mf‖₂ ≤ C‖f‖₂` is the "same maximal inequality at exponent two" used by POSITIVE (F6) for
`‖T‖ ≤ C` (positive.md §3: "For the second use the same maximal inequality at exponent two with the
bounded weights"; statement review, round 1). Assembled from [Q5D], [Q5S], [Q5E], [Q5L]. -/
theorem q5 {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ f : V → ℝ, (∀ x, 0 ≤ f x) →
        (∀ (j : ℕ) (x : V), ∑ y, greenLen G d j x y * f y ≤
          C * (maxFn G d f x + errFn G d f x)) ∧
        (∑ x, errFn G d f x ^ 2 ≤ C * SCGen.energyP0 G d f) ∧
        (SCGen.energyP0 G d (maxFn G d f) ≤ C * SCGen.energyP0 G d f) ∧
        (∑ x, maxFn G d f x ^ 4 ≤ C * ∑ x, f x ^ 4) ∧
        (∑ x, maxFn G d f x ^ 2 ≤ C * ∑ x, f x ^ 2) := by
  obtain ⟨C1, hC1, H1⟩ := q5_dom hd
  obtain ⟨C2, hC2, H2⟩ := q5_square hd
  obtain ⟨C4, hC4, H4⟩ := q5_lp hd 4 (by norm_num)
  obtain ⟨C6, hC6, H6⟩ := q5_lp hd 2 (by norm_num)
  refine ⟨max (max C1 C2) (max (max C4 C6) 1), by positivity, fun V _ _ G _ hdeg f hf => ?_⟩
  set C := max (max C1 C2) (max (max C4 C6) 1)
  have h1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : C4 ≤ C :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h6 : C6 ≤ C :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have h0 : 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hE0 : 0 ≤ SCGen.energyP0 G d f := by
    rw [SCGen.energyP0_eq]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (sq_nonneg _) (by positivity)
  have hf4 : 0 ≤ ∑ x, f x ^ 4 := Finset.sum_nonneg fun x _ => by positivity
  have hf2 : 0 ≤ ∑ x, f x ^ 2 := Finset.sum_nonneg fun x _ => by positivity
  refine ⟨fun j x => ?_, ?_, ?_, ?_, ?_⟩
  · have hM0 : 0 ≤ maxFn G d f x + errFn G d f x := by
      have hm : 0 ≤ maxFn G d f x := by
        by_cases hb : BddAbove (Set.range fun k : ℕ => ((SCGen.holdP0 G d ^ k) *ᵥ f) x)
        · have := le_ciSup hb 0
          simp only [pow_zero, Matrix.one_mulVec] at this
          exact (hf x).trans this
        · unfold maxFn; rw [Real.iSup_of_not_bddAbove hb]
      have : 0 ≤ errFn G d f x := Real.sqrt_nonneg _
      linarith
    exact (H1 V G hdeg f hf j x).trans (mul_le_mul_of_nonneg_right h1 hM0)
  · exact (H2 V G hdeg f).2.trans (mul_le_mul_of_nonneg_right h2 hE0)
  · exact (q5_energy hd G hdeg f hf).trans (le_mul_of_one_le_left hE0 h0)
  · have h := H4 V G hdeg f hf
    simp only [Real.rpow_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right h4 hf4)
  · have h := H6 V G hdeg f hf
    simp only [Real.rpow_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_right h6 hf2)

end SCTransport
end CritFPTAS

/-! # Part 4. Verbatim body of `SCPathCount.lean` (the PATHCOUNT-N1 targets) -/

namespace CritFPTAS
namespace SCPathCount

open Finset Walks SCTransport

/-- **[T-N1a] (N1), first bound**: `pcN1a d = 1 + max_{l ≤ n} Σ_{a≠b} T_{ab,l}/(1+l)²` is a path cost.
Assembled from [N1DA], [N1L], `pc_cycle`. -/
theorem n1a {d : ℕ} (hd : 2 ≤ d) : IsPathCost d (pcN1a d) := by
  obtain ⟨C, hC, H⟩ := n1_det_a hd
  have hsum := isPathCost_const_mul (isPathCost_add (n1_cost_L hd) (pc_cycle hd)) (k := C + 1)
    (by linarith)
  refine isPathCost_mono_live (fun V _ _ G _ _ P => ?_) (fun V _ _ G _ hdeg P hP => ?_) hsum
  · show 1 ≤ 1 + (range (Fintype.card V + 1)).sup' nonempty_range_add_one
      (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2)
    have h0 : 0 ≤ pairLen G d P 0 / ((1 : ℝ) + (0 : ℕ)) ^ 2 :=
      div_nonneg (pairLen_nonneg P 0) (by positivity)
    have := Finset.le_sup' (fun l : ℕ => pairLen G d P l / ((1 : ℝ) + l) ^ 2)
      (Finset.mem_range.2 (Nat.succ_pos (Fintype.card V)))
    linarith
  · show 1 + (range (Fintype.card V + 1)).sup' nonempty_range_add_one
        (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2) ≤
      (C + 1) * ((1 + lCharge G d P) + (1 + ∑ v ∈ setA G P, cycleSum G d v))
    have hL0 := lCharge_nonneg (G := G) (by omega) hdeg P
    have hS := sum_P_le_setA (G := G) (d := d) P
    have hP0 : 0 ≤ ∑ x ∈ P.toFinset, cycleSum G d x :=
      Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
    have hsup : (range (Fintype.card V + 1)).sup' nonempty_range_add_one
        (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2) ≤
          C * (1 + lCharge G d P + ∑ x ∈ P.toFinset, cycleSum G d x) := by
      refine Finset.sup'_le _ _ fun l hl => ?_
      have hl' : l ≤ Fintype.card V := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have h := H V G hdeg P hP l hl'
      rw [div_le_iff₀ (by positivity)]
      calc pairLen G d P l ≤ C * (1 + (l : ℝ)) ^ 2 *
            (1 + lCharge G d P + ∑ x ∈ P.toFinset, cycleSum G d x) := h
        _ = C * (1 + lCharge G d P + ∑ x ∈ P.toFinset, cycleSum G d x) * (1 + (l : ℝ)) ^ 2 := by
          ring
    nlinarith

/-- **[T-N1b] (N1), second bound**: for every `η > 0`, `pcN1b d η = 1 + Σ_{a≠b} e^{-ηh(a,b)} T_{ab}`
is a path cost. Assembled from [N1DB], [N1L], [N1J], `pc_cycle`. -/
theorem n1b {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : IsPathCost d (pcN1b d η) := by
  obtain ⟨C, hC, H⟩ := n1_det_b hd η hη
  have hsum := isPathCost_const_mul
    (isPathCost_add (isPathCost_add (n1_cost_L hd) (n1_cost_J hd η hη)) (pc_cycle hd))
    (k := C + 1) (by linarith)
  refine isPathCost_mono_live (fun V _ _ G _ _ P => ?_) (fun V _ _ G _ hdeg P hP => ?_) hsum
  · show 1 ≤ 1 + pairDisc G d η P
    linarith [pairDisc_nonneg (G := G) (d := d) η P]
  · show 1 + pairDisc G d η P ≤ (C + 1) * (((1 + lCharge G d P) + (1 + jCharge G d η P)) +
      (1 + ∑ v ∈ setA G P, cycleSum G d v))
    have h := H V G hdeg P hP
    have hL0 := lCharge_nonneg (G := G) (by omega) hdeg P
    have hJ0 := jCharge_nonneg (G := G) (d := d) η P
    have hS := sum_P_le_setA (G := G) (d := d) P
    have hP0 : 0 ≤ ∑ x ∈ P.toFinset, cycleSum G d x :=
      Finset.sum_nonneg fun x _ => SCPos0.cycleSum_nonneg G d x
    nlinarith

/-- **(N1a) in the source's shape** (levels.md (N1), first bound): there is a path cost `Z` with
`Σ_{a≠b} T_{ab,l}(P) ≤ (1+l)² Z(P)` for every graph, every path and every `l` (`Z = pcN1a d`).
(Consumers: cuts (P5) sums over `l ≤ J+2`, large (L4) over `l ≤ C_B'(1+R)`.) -/
theorem n1a_path {d : ℕ} (hd : 2 ≤ d) : IsPathCost d (pcN1a d) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : List V) (l : ℕ), pairLen G d P l ≤ (1 + (l : ℝ)) ^ 2 * pcN1a d V G P := by
  refine ⟨n1a hd, fun V _ _ G _ P l => ?_⟩
  have hsup0 : 0 ≤ (range (Fintype.card V + 1)).sup' nonempty_range_add_one
      (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2) := by
    have h0 : 0 ≤ pairLen G d P 0 / ((1 : ℝ) + (0 : ℕ)) ^ 2 :=
      div_nonneg (pairLen_nonneg P 0) (by positivity)
    exact h0.trans (Finset.le_sup' (fun l : ℕ => pairLen G d P l / ((1 : ℝ) + l) ^ 2)
      (Finset.mem_range.2 (Nat.succ_pos (Fintype.card V))))
  have hpos : (0 : ℝ) < (1 + (l : ℝ)) ^ 2 := by positivity
  show pairLen G d P l ≤ (1 + (l : ℝ)) ^ 2 * (1 + (range (Fintype.card V + 1)).sup'
    nonempty_range_add_one (fun l => pairLen G d P l / ((1 : ℝ) + l) ^ 2))
  by_cases hl : l ≤ Fintype.card V
  · have h := Finset.le_sup' (fun l : ℕ => pairLen G d P l / ((1 : ℝ) + l) ^ 2)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    have e : pairLen G d P l = (1 + (l : ℝ)) ^ 2 * (pairLen G d P l / ((1 : ℝ) + l) ^ 2) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    linarith
  · rw [pairLen_eq_zero G d P (by omega)]
    positivity

/-- **(N1b) in the source's shape**: `Σ_{a≠b} e^{-ηh(a,b)} T_{ab}(P) ≤ Z(P)` with the path cost
`Z = pcN1b d η`. -/
theorem n1b_path {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη : 0 < η) : IsPathCost d (pcN1b d η) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : List V), pairDisc G d η P ≤ pcN1b d η V G P := by
  refine ⟨n1b hd η hη, fun V _ _ G _ P => ?_⟩
  show pairDisc G d η P ≤ 1 + pairDisc G d η P
  linarith

end SCPathCount
end CritFPTAS

/-! ## Statement identity of the Prop forms with the restated nodes (`rfl`) -/

namespace CritFPTAS
namespace SCTransport

example {d : ℕ} (hd : 2 ≤ d) : Q2WStmt d = type_of% (@q2_density d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q2Stmt d = type_of% (@q2r_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : NBStmt.{0} d = type_of% (@nbMat_walk.{0} d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : GNStmt.{0} d = type_of% (@greenLen_le_nbMat.{0} d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q3Stmt d = type_of% (@q3_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : SPLStmt d = type_of% (@sop_splice d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : SGRStmt d = type_of% (@sop_green d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : SL1Stmt d = type_of% (@sop_l1 d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : V0Stmt d = type_of% (@v0_bundle_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : VStmt d = type_of% (@v_bundle_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q4AStmt d = type_of% (@q4_admissible d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q4FStmt d = type_of% (@q4_floor d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q4OStmt d = type_of% (@q4_overlap d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : WK1Stmt.{0} d = type_of% (@wk_step1.{0} d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : WK5TStmt.{0} d = type_of% (@wk_step5_trunc.{0} d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : WK5HStmt d = type_of% (@wk_step5_horizon d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : WK5Stmt d = type_of% (@wk_step5 d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : WKLStmt d = type_of% (@wk_lemma1 d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q5LStmt d = type_of% (@q5_lp d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q5PStmt d = type_of% (@q5_poly d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q5SStmt d = type_of% (@q5_square d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : Q5DStmt d = type_of% (@q5_dom d hd) := rfl

end SCTransport

namespace SCPathCount

example {d : ℕ} (hd : 2 ≤ d) : N1CAStmt d = type_of% (@n1_core_len d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1LAStmt d = type_of% (@n1_leaf_len d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1DAStmt d = type_of% (@n1_det_a d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1CBStmt d = type_of% (@n1_core_disc d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1LBStmt d = type_of% (@n1_leaf_disc d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1DBStmt d = type_of% (@n1_det_b d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1LStmt d = type_of% (@n1_cost_L d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1JCStmt d = type_of% (@n1_jcond d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : N1JStmt d = type_of% (@n1_cost_J d hd) := rfl

end SCPathCount
end CritFPTAS
