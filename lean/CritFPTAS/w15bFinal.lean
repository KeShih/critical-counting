import CritFPTAS.WalksT2Stmts
import CritFPTAS.WalksT2Help
import CritFPTAS.w15bN_det35
import CritFPTAS.w15bN_restart
import CritFPTAS.w15bN_jump
import CritFPTAS.w15bN_bridge
import CritFPTAS.w15bN_ordsq
import CritFPTAS.w15bN_ear26
import CritFPTAS.w15bN_ext23
import CritFPTAS.w15bN_splice24
import CritFPTAS.w15bN_ext21
import CritFPTAS.w15bN_ext22
import CritFPTAS.w15bN_first28
import CritFPTAS.w15bN_incr29
import CritFPTAS.w15bN_n25_asm
import CritFPTAS.w15bN_dv
import CritFPTAS.w15bN_miss
import CritFPTAS.w15bN_kill31a
import CritFPTAS.w15bN_kill31b
import CritFPTAS.w15bN_exc32
import CritFPTAS.w15bN_cap32
import CritFPTAS.w15bN_lam33
import CritFPTAS.w15bN_edgeh1
import CritFPTAS.w15bN_edgeh2
import CritFPTAS.w15bN_edgep
import CritFPTAS.w15bN_n30_asm

/-!
# WALKS-15, part (T2): the assembly (round 1 of the parallel proving round)

This file closes the (T2) obligation of `proof/walks.md` (lines 9–16 and 474; (35) at lines
445–461) on the 24 node proof files `w15bN_*.lean` of the parallel round. It imports only
sorry-free modules: `WalksT2Stmts`, `WalksT2Help` and the 24 proof files. It never imports
`WalksT2Nodes`, `WalksT2Sub` or `WalksT2` (which carry the frozen `sorry`s and, for `WalksT2Help`
versus `WalksT2Nodes`, duplicate names). Design and proof log: `reports/WALKS15-design.md` §8.

Contents, in order:

1. The 24 node statements of `WalksT2Sub.lean` (frozen file sha256
   `27ca2e283b7f28d25347aeaea79e5ad4382bb649fa8c22814a3fea15f9c88eea`),
   each restated verbatim as an `example` and proved by the node proof lemma `x_proof` of
   `w15bN_x.lean`.
2. The wiring `n25_of_nodes`, `n30_of_nodes`, `det35_of_nodes`, verbatim from `WalksT2Sub.lean`. It
   composes the `may_assume` implications in topological order:
   * `ext23 → ext21`;
   * `ext21, splice24, ordsq → ext22`;
   * `ear26, ordsq → first28`;
   * `first28, ext22, ear26, bridge → incr29`;
   * `restart, jump, incr29 → n25_asm = (25)`;
   * `dv, miss → lam33`;
   * `dv, kill31a, kill31b, exc32, cap32, lam33, edgeh1, edgeh2, edgep → n30_asm = (30)`;
   * `det35` (no assumptions).
3. The frozen statements `t2_n30` ((30)), `t2_n25` ((25)) and `t2_det35` of `WalksT2Nodes.lean`
   (frozen file sha256
   `81cdc1768ab18ebecf7b6d807a32ee86c29d9151fa51ba94e00edf462000ffe9`),
   restated verbatim under the same names in `CritFPTAS.Walks` and proved by the wiring, and
   `t2_n25_dart`, verbatim with its proof.
4. A verbatim copy of the body of `WalksT2.lean`: `t2_core35` ((35)), `t2_unif`, `t2_fixed`,
   `t2_sup`, `t2_poly` and their lemmas.

No hypotheses remain. Every target is sorry-free exactly when the 24 node files are. All of this is
AI work and has not been reviewed by a person. The node statements still await the adversarial
statement review (report §8.9, R7).

**Integration note (coordinator).** This module replaces `WalksT2Nodes`, `WalksT2Sub` and `WalksT2`
in the build: never import it together with any of them (duplicate names `t2_n30`, …, `x_node`,
`t2_core35`, …).
-/

namespace CritFPTAS
namespace Walks
namespace W15b

/-! ### The 24 node statements (verbatim from `WalksT2Sub.lean`), proved by the node proof lemmas

Each `example` below is the frozen template `theorem x_node …` of `WalksT2Sub.lean` with
`theorem x_node` replaced by `example` and `sorry` replaced by the node proof lemma `x_proof` of
`w15bN_x.lean` applied to the template's explicit arguments (the `may_assume` statements stay
hypotheses, exactly as in the template). The constants `W15b.x_node` themselves are defined in the
proof files (same name and type as the template; `pp.all` identity checked in the report). -/

/-! ### (35), deterministic part -/

/-- **DET35** (walks.md lines 445–457: "Write `a_{i,r} = Σ_{s≤r}(e^+_{i,s}+e^-_{i,s})`,
`F_{i,r} = b_r(X_i)+a_{i,r}`. For any sequence `u_s` on dyadic scales, `Σ_r (1/r)(Σ_{s≤r}u_s)² ≤
(1−2^{−1/2})^{−2} Σ_s u_s²/s`. … Applying this to the two directions …"). -/
example {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := det35_proof hd

/-! ### (25) -/

/-- **RESTART** (walks.md line 17: "a uniform expected future increase bound and bounded overshoot
likewise give an exponential tail by Markov's inequality and restart"). -/
example : RestartStmt := restart_proof

/-- **JUMP** (walks.md line 320: "The upward jump of `Y` at any arrival `X_j` is bounded by a
constant."). -/
example {d : ℕ} (hd : 2 ≤ d) : JumpStmt d := jump_proof hd

/-- **BRIDGE** (walks.md line 304: "The actual continuation is a prefix of this fresh path"; line
306: "let `Q` be the resulting suffix starting at `X_{t+1}` with its incoming dart, killed also on
reaching `S`"). -/
example {d : ℕ} (hd : 2 ≤ d) : BridgeStmt d := bridge_proof hd

/-- **ORDSQ = (27)** (walks.md line 282: "`E[(Σ_{j≥i,j<T} f(X_j))² | F_i] ≤ 2B‖f‖²`"). -/
example {d : ℕ} (hd : 2 ≤ d) : OrdSqStmt d := ordsq_proof hd

/-- **(26)** (walks.md line 277: "`K^{(j)}_{ij,r} ≤ Pr{I=i, r ≤ T−j < 2r | F_j}` (`i<j`)"). -/
example {d : ℕ} (hd : 2 ≤ d) : Ear26Stmt d := ear26_proof hd

/-- **(23)** (walks.md line 227: "`p_{j,b}^{(<2r)} ≤ C_d E[1_{T−j<2r} Π_b(w) | F_j]`"). -/
example {d : ℕ} (hd : 2 ≤ d) : Ext23Stmt d := ext23_proof hd

/-- **(24)** (walks.md line 247: "`Σ_{y∉S} G^S(x,y) K_{b,r}(y) ≤ 2rB Π_b(x)`"). -/
example {d : ℕ} (hd : 2 ≤ d) : Splice24Stmt d := splice24_proof hd

/-- **(21)** (walks.md line 211: "`Σ_{x∉S} G^S(z,x) Σ_{b∈S} Π_b(x)² ≤ C_d`"). May assume (23). -/
example {d : ℕ} (hd : 2 ≤ d) (h23 : Ext23Stmt d) : Ext21Stmt d := ext21_proof hd h23

/-- **(22)** (walks.md line 216: "`E Σ_{b∈S,r} (1/r)(Σ_{x∈Q} K_{b,r}(x))² ≤ C_d`"). May assume
(21), (24), (27). -/
example {d : ℕ} (hd : 2 ≤ d) (h21 : Ext21Stmt d) (h24 : Splice24Stmt d)
    (hsq : OrdSqStmt d) : Ext22Stmt d := ext22_proof hd h21 h24 hsq

/-- **(28)** (walks.md line 296: "`sup_{starts} E sup_{t<T} Y(P_t) ≤ C_d`"). May assume (26),
(27). -/
example {d : ℕ} (hd : 2 ≤ d) (h26 : Ear26Stmt d) (hsq : OrdSqStmt d) :
    First28Stmt d := first28_proof hd h26 hsq

/-- **(29)** (walks.md line 301: "`E[sup_{t≤l<T}(Y(P_l)−Y(P_t)) | F_t] ≤ C_d`"). May assume (28),
(22), (26), BRIDGE. -/
example {d : ℕ} (hd : 2 ≤ d) (h28 : First28Stmt d) (h22 : Ext22Stmt d)
    (h26 : Ear26Stmt d) (hbr : BridgeStmt d) : Incr29Stmt d := incr29_proof hd h28 h22 h26 hbr

/-- **(25) = RESTART(JUMP, (29))** (walks.md line 320: "This proves (25)."). May assume RESTART,
JUMP, (29). -/
example {d : ℕ} (hd : 2 ≤ d) (hR : RestartStmt) (hJ : JumpStmt d)
    (h29 : Incr29Stmt d) : N25Stmt d := n25_asm_proof hd hR hJ h29

/-! ### (30) -/

/-- **DV** (walks.md line 426: "The entropy variational formula on the finite path space implies
(30), by taking `c_d` so that `c_d C_d < 1`."). -/
example : DVStmt := dv_proof

/-- **M** (walks.md line 396: "the conditional expected remaining sum of `m` is at most one, giving
an exponential moment by the ordered moment argument"). -/
example {d : ℕ} (hd : 2 ≤ d) : MissStmt d := miss_proof hd

/-- **(31a)** (walks.md line 351: "We claim `b_r(x) ≤ C_d E min(1,W)`."). -/
example {d : ℕ} (hd : 2 ≤ d) : Kill31AStmt d := kill31a_proof hd

/-- **(31b)** (walks.md line 357: "the conditional killing probability is at least
`c_d min(1,W)`. Averaging proves (31)."). -/
example {d : ℕ} (hd : 2 ≤ d) : Kill31BStmt d := kill31b_proof hd

/-- **(32a), excursions** (walks.md line 372: "`Σ_x w_x f(x)² h_l(x)² = w_∂ E_∂ Σ_{0<j<ζ}
f(Z_j)² 1{j ≤ l, ζ−j ≤ l}`"). -/
example {d : ℕ} (hd : 2 ≤ d) : Exc32Stmt d := exc32_proof hd

/-- **(32b), capacity** (walks.md line 380: "`w_∂ Pr_∂{visit A before ζ} ≤ 𝓔(g)`"). -/
example {d : ℕ} (hd : 2 ≤ d) : Cap32Stmt d := cap32_proof hd

/-- **(33)** (walks.md line 398: "`Σ_x λ(x) f(x)² ≤ C_d(1+H_ν)`"). May assume DV, M. -/
example {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (hm : MissStmt d) : Lam33Stmt d := lam33_proof hd hdv hm

/-- **EDGE-H1** (walks.md line 410: "`H_ν ≥ Σ_{v,p≠q} W_v(p,q) log(dW_v(p,q)/l_v(p))`"). -/
example {d : ℕ} (hd : 2 ≤ d) : EdgeH1Stmt d := edgeh1_proof hd

/-- **EDGE-H2** (walks.md line 414: "`Σ_{v,p≠q}(√l_v(p)−√r_v(q))² ≤ 4dH_ν`"). -/
example {d : ℕ} (hd : 2 ≤ d) : EdgeH2Stmt d := edgeh2_proof hd

/-- **EDGE-P** (walks.md line 420: "`Σ_{{u,v}∈E}(f(u)−f(v))² ≤ C_d(1+H_ν)`"). -/
example {d : ℕ} (hd : 2 ≤ d) : EdgePStmt d := edgep_proof hd

/-- **(30) = DV ∘ ((31), (32), (33), EDGE)** (walks.md line 422: "Together with (33) and (32) this
proves `E_ν Σ_{i=0}^t J(X_i) ≤ C_d(1+H_ν)`. The entropy variational formula on the finite path space
implies (30)"). May assume DV, (31a), (31b), (32a), (32b), (33), EDGE-H1, EDGE-H2, EDGE-P. -/
example {d : ℕ} (hd : 2 ≤ d) (hdv : DVStmt) (h31a : Kill31AStmt d)
    (h31b : Kill31BStmt d) (hexc : Exc32Stmt d) (hcap : Cap32Stmt d) (h33 : Lam33Stmt d)
    (hh1 : EdgeH1Stmt d) (hh2 : EdgeH2Stmt d) (hp : EdgePStmt d) : N30Stmt d :=
  n30_asm_proof hd hdv h31a h31b hexc hcap h33 hh1 hh2 hp

/-! ### Wiring (the assembly, on the templates) -/

theorem n25_of_nodes {d : ℕ} (hd : 2 ≤ d) : N25Stmt d :=
  n25_asm_node hd restart_node (jump_node hd)
    (incr29_node hd (first28_node hd (ear26_node hd) (ordsq_node hd))
      (ext22_node hd (ext21_node hd (ext23_node hd)) (splice24_node hd) (ordsq_node hd))
      (ear26_node hd) (bridge_node hd))

theorem n30_of_nodes {d : ℕ} (hd : 2 ≤ d) : N30Stmt d :=
  n30_asm_node hd dv_node (kill31a_node hd) (kill31b_node hd) (exc32_node hd) (cap32_node hd)
    (lam33_node hd dv_node (miss_node hd)) (edgeh1_node hd) (edgeh2_node hd) (edgep_node hd)

theorem det35_of_nodes {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := det35_node hd

/-- The wiring gives the frozen types. -/
example {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ N t : ℕ, unifE G d t (fun l => Real.exp (c * pathSum (Jdy G d N) l)) ≤ K :=
  n30_of_nodes hd

example {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, stopE G d a (fun l => Real.exp (c * supPref (fun σ => earY G d σ.reverse) l)) ≤
        K :=
  n25_of_nodes hd

end W15b

open Finset

/-! ### The three frozen nodes of `WalksT2Nodes.lean`, restated verbatim and proved by the wiring

Statements and docstrings verbatim from the frozen `WalksT2Nodes.lean` (lines 292–353); the
proofs `by sorry` are replaced by the wiring above. `t2_n25_dart` is verbatim, proof included. -/

/-- **N30 = walks.md (30)** (§5, lines 329–332): "For a uniform vertex start and any fixed `t`, with
the original mass on paths live through time `t`,
`E[1_{t<T} exp(c_d Σ_{i=0}^t J(X_i))] ≤ C_d`," with `J(x) = Σ_{r=1,2,4,…} b_r(x)²/r`
(line 326). Stated for the truncations `J_N` of `J` to `r = 2^j`, `j < N`, uniformly in `N`
(equivalent to the full sum by monotone convergence, since `b_r² ≥ 0`).

Proof route (report §4.3): (31) `b_r ≤ C h_{Mr}` (static killing rule, lift to the regular tree),
(32) `Σ f²J ≤ C 𝓔(f)` (excursions, capacity), (33) and the edge term (entropy, `(15)` = `walks15_walk`
and the missing-slot charge `m`), the finite Donsker–Varadhan inequality. -/
theorem t2_n30 {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ N t : ℕ, unifE G d t (fun l => Real.exp (c * pathSum (Jdy G d N) l)) ≤ K :=
  W15b.n30_of_nodes hd

/-- **N25 = walks.md (25)** (§4, lines 268–271): "If `T` is the first failed step, uniformly over
starts, `E exp(c_d sup_{t<T} Y(P_t)) ≤ C_d`," with `Y(P_t) = Σ_{i≤t, r} h_{i,r}(P_t)²/r`
(line 264), here at every vertex start (dart starts: `t2_n25_dart`, proved from this node).

Proof route (report §4.2): (21)–(24) of §3, (26)–(28), the conditional increase (29) from every live
prefix, bounded jumps, and the generic restart lemma. -/
theorem t2_n25 {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ a : V, stopE G d a (fun l => Real.exp (c * supPref (fun σ => earY G d σ.reverse) l)) ≤
        K :=
  W15b.n25_of_nodes hd

/-- **DET35**, the deterministic part of the proof of (35) (walks.md lines 445–457: "In either
direction let `e^±_{i,s}` be the total weight of these edges or the ears at scale `s` from `X_i` to
later or earlier sites, respectively. … The sum of their squares is bounded by a constant times this
sum. Write `a_{i,r} = Σ_{s≤r}(e^+_{i,s}+e^-_{i,s})`, `F_{i,r} = b_r(X_i)+a_{i,r}`. … Applying this
[the dyadic Hardy inequality] to the two directions …"). For every simple path `P = [X_0, …, X_t]`
the truncated (T2) exponent is at most a constant `A = A_d` times
`Σ_i J_N(X_i) + Y(P) + Y(reversed P) + (scale-one chords)`: the backward ears of `P` are the
forward ears of the reversed path, and `chordSum G d P.reverse` counts each chord once.
Inputs: `dyadic_hardy` (proved), the scale decomposition of `a_{i,r}`, the chord count. -/
theorem t2_det35 {d : ℕ} (hd : 2 ≤ d) : ∃ A : ℝ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ (N : ℕ) (P : List V), P.Nodup → P.IsChain G.Adj →
        costT2N G d N P ≤ A * (pathSum (Jdy G d N) P + earY G d P + earY G d P.reverse +
          chordSum G d P.reverse) :=
  W15b.det35_of_nodes hd

/-- (25) at incoming-dart starts (tail not visited), from `t2_n25` and `dartStopE_le`. -/
theorem t2_n25_dart {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ x p : V, G.Adj x p →
        dartStopE G d x p (fun l => Real.exp (c * supPref (fun σ => earY G d σ.reverse) l)) ≤
          K := by
  obtain ⟨c, K, hc, hK⟩ := t2_n25 hd
  refine ⟨c, 3 / 2 * K, hc, fun V _ _ G _ hdeg x p hxp => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  refine (dartStopE_le hd1 hdeg hxp _ (fun _ => (Real.exp_pos _).le)).trans ?_
  have hfac : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hd0]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : 0 ≤ stopE G d x (fun l => Real.exp (c * supPref (fun σ => earY G d σ.reverse) l)) :=
    Finset.sum_nonneg fun l hl => mul_nonneg (disp_nonneg x hd1 hdeg hl) (Real.exp_pos _).le
  exact mul_le_mul hfac (hK V G hdeg x) h0 (by norm_num)

namespace W15b

/-! ### The frozen statements are the `Stmt`s (verbatim from `WalksT2Sub.lean`) -/

example {d : ℕ} (hd : 2 ≤ d) : N30Stmt d := t2_n30 hd
example {d : ℕ} (hd : 2 ≤ d) : N25Stmt d := t2_n25 hd
example {d : ℕ} (hd : 2 ≤ d) : Det35Stmt d := t2_det35 hd

end W15b

end Walks
end CritFPTAS

/-! ## Verbatim copy of the body of the frozen `WalksT2.lean` (the (T2) targets)

Everything below, up to the end of the file, is byte-identical to `WalksT2.lean` from its line
`namespace CritFPTAS` to its end (frozen file sha256
`a5eb9078253c251ed73de903f3198c38923ea2a3a2013a9d07575ca83ebc44d1`); it now
rests on the restatements `t2_n30`, `t2_n25`, `t2_det35` above instead of the `sorry`s of
`WalksT2Nodes.lean`. -/

namespace CritFPTAS
namespace Walks

open Finset Filter Topology

/-- `e^{(x₁+x₂)/2} ≤ (e^{x₁} + e^{x₂})/2`. -/
lemma exp_mid_le (a b : ℝ) : Real.exp ((a + b) / 2) ≤ (Real.exp a + Real.exp b) / 2 := by
  have h1 : Real.exp ((a + b) / 2) = Real.exp (a / 2) * Real.exp (b / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp a = Real.exp (a / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp b = Real.exp (b / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (a / 2) - Real.exp (b / 2))]

/-- Convexity of `exp` for four terms (sums of path costs are path costs). -/
lemma exp_quarter_le (x₁ x₂ x₃ x₄ : ℝ) :
    Real.exp ((x₁ + x₂ + x₃ + x₄) / 4) ≤
      (Real.exp x₁ + Real.exp x₂ + Real.exp x₃ + Real.exp x₄) / 4 := by
  have e : (x₁ + x₂ + x₃ + x₄) / 4 = ((x₁ + x₂) / 2 + (x₃ + x₄) / 2) / 2 := by ring
  rw [e]
  refine (exp_mid_le _ _).trans ?_
  have h1 := exp_mid_le x₁ x₂
  have h2 := exp_mid_le x₃ x₄
  linarith

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

omit [Fintype V] [DecidableEq V] in
lemma pathSum_reverse (f : V → ℝ) (l : List V) : pathSum f l.reverse = pathSum f l := by
  simp [pathSum, List.map_reverse, List.sum_reverse]

lemma Jdy_nonneg (N : ℕ) (x : V) : 0 ≤ Jdy G d N x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by positivity)

omit [Fintype V] [DecidableEq V] in
lemma pathSum_nonneg {f : V → ℝ} (hf : ∀ v, 0 ≤ f v) (l : List V) : 0 ≤ pathSum f l :=
  List.sum_nonneg fun y hy => by obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy; exact hf v

lemma earY_nonneg (P : List V) : 0 ≤ earY G d P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (sq_nonneg _) (by positivity)

lemma chordSum_nonneg (l : List V) : 0 ≤ chordSum G d l :=
  prefCharge_nonneg (fun _ => by positivity) l

end

/-! ### (35), assembled -/

/-- **(35)** (walks.md lines 457–461: "Applying this to the two directions, then using (25), its
reversed version under `ρ_t`, and (30), yields `E[1_{t<T} exp(c_d Σ_{i≤t,r} F_{i,r}²/r)] ≤ C_d`"),
uniform vertex start, fixed horizon, original masses, for the exponent truncated to `r = 2^j`,
`j < N`, uniformly in `N`. -/
theorem t2_core35 {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ N t : ℕ, unifE G d t (fun l => Real.exp (c * costT2N G d N l.reverse)) ≤ K := by
  obtain ⟨c1, K1, hc1, h30⟩ := t2_n30 hd
  obtain ⟨c2, K2, hc2, h25⟩ := t2_n25 hd
  obtain ⟨c4, K4, hc4, hch⟩ := t2_chord hd
  obtain ⟨A, hA⟩ := t2_det35 hd
  set A' : ℝ := max A 1 with hA'
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c0 : ℝ := min c1 (min c2 c4) with hc0def
  have hc0 : 0 < c0 := lt_min hc1 (lt_min hc2 hc4)
  have hc01 : c0 ≤ c1 := min_le_left _ _
  have hc02 : c0 ≤ c2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc04 : c0 ≤ c4 := (min_le_right _ _).trans (min_le_right _ _)
  set c : ℝ := c0 / (4 * A') with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, (max K1 0 + 2 * max K2 0 + max K4 0) / 4, hc, by positivity,
    fun V _ _ G _ hdeg N t => ?_⟩
  have hd1 : 1 ≤ d := by omega
  set X1 : List V → ℝ := fun l => pathSum (Jdy G d N) l with hX1
  set X2 : List V → ℝ := fun l => earY G d l.reverse with hX2
  set X3 : List V → ℝ := fun l => earY G d l with hX3
  set X4 : List V → ℝ := fun l => chordSum G d l with hX4
  have hX10 : ∀ l, 0 ≤ X1 l := fun l => pathSum_nonneg (fun x => Jdy_nonneg N x) l
  have hX20 : ∀ l, 0 ≤ X2 l := fun l => earY_nonneg _
  have hX30 : ∀ l, 0 ≤ X3 l := fun l => earY_nonneg _
  have hX40 : ∀ l, 0 ≤ X4 l := fun l => chordSum_nonneg _
  -- the pointwise comparison on live displays
  have hpt : ∀ a, ∀ l ∈ liveSet G a, Real.exp (c * costT2N G d N l.reverse) ≤
      1 / 4 * (Real.exp (c0 * X1 l) + Real.exp (c0 * X2 l) + Real.exp (c0 * X3 l) +
        Real.exp (c0 * X4 l)) := by
    intro a l hl
    have hl' := (mem_liveSet G).1 hl
    have hdet := hA V G hdeg N l.reverse (List.nodup_reverse.2 hl'.2.1)
      (List.isChain_reverse.2 (hl'.2.2.imp fun _ _ h => h.symm))
    rw [pathSum_reverse, List.reverse_reverse] at hdet
    have hS0 : 0 ≤ X1 l + X2 l + X3 l + X4 l := by
      linarith [hX10 l, hX20 l, hX30 l, hX40 l]
    have h1 : c * costT2N G d N l.reverse ≤
        (c0 * X1 l + c0 * X2 l + c0 * X3 l + c0 * X4 l) / 4 := by
      have h2 : costT2N G d N l.reverse ≤ A' * (X1 l + X2 l + X3 l + X4 l) :=
        hdet.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0)
      have h3 : c * (A' * (X1 l + X2 l + X3 l + X4 l)) =
          (c0 * X1 l + c0 * X2 l + c0 * X3 l + c0 * X4 l) / 4 := by
        rw [hcdef]; field_simp
      rw [← h3]
      exact mul_le_mul_of_nonneg_left h2 hc.le
    refine (Real.exp_le_exp.2 h1).trans ?_
    have := exp_quarter_le (c0 * X1 l) (c0 * X2 l) (c0 * X3 l) (c0 * X4 l)
    linarith
  refine (unifE_mono t hpt).trans ?_
  rw [unifE_smul, unifE_add, unifE_add, unifE_add]
  -- the four path costs
  have b1 : unifE G d t (fun l => Real.exp (c0 * X1 l)) ≤ max K1 0 := by
    refine le_trans (unifE_mono t fun a l _ => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hc01 (hX10 l))) ?_
    exact (h30 V G hdeg N t).trans (le_max_left _ _)
  have b2 : unifE G d t (fun l => Real.exp (c0 * X2 l)) ≤ max K2 0 := by
    refine unifE_le_of_vertE_le t (le_max_right _ _) fun a => ?_
    refine le_trans (vertE_mono a t fun l _ => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hc02 (hX20 l))) ?_
    refine (vertE_le_stopE_sup hd1 hdeg a t (fun σ => earY G d σ.reverse) hc2.le).trans ?_
    exact (h25 V G hdeg a).trans (le_max_left _ _)
  have b3 : unifE G d t (fun l => Real.exp (c0 * X3 l)) ≤ max K2 0 := by
    rw [unifE_reverse t (fun l => Real.exp (c0 * X3 l))]
    exact b2
  have b4 : unifE G d t (fun l => Real.exp (c0 * X4 l)) ≤ max K4 0 := by
    refine unifE_le_of_vertE_le t (le_max_right _ _) fun a => ?_
    refine le_trans (vertE_mono a t fun l _ => Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hc04 (hX40 l))) ?_
    refine (vertE_le_stopE hd1 hdeg a t _ (fun _ => (Real.exp_pos _).le)
      (fun τ l hs => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (prefCharge_mono (fun _ => by positivity) hs) hc4.le))).trans ?_
    exact (hch V G hdeg a).trans (le_max_left _ _)
  have := add_le_add (add_le_add (add_le_add b1 b2) b3) b4
  linarith

/-! ### From the truncations to the full exponent -/

section limit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

lemma costF_abs_le (P : List V) (i : ℕ) (x : V) (r : ℕ) :
    |costF G d P i x r| ≤ 1 + ∑ l ∈ liveSet G x, liveWt d l + ∑ γ ∈ pfrom G x, wd d γ := by
  unfold costF failProb retW
  have hS : ∑ l ∈ (liveSet G x).filter (fun l => l.length = r + 1), liveWt d l ≤
      ∑ l ∈ liveSet G x, liveWt d l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ => liveWt_nonneg d l
  have hS0 : 0 ≤ ∑ l ∈ (liveSet G x).filter (fun l => l.length = r + 1), liveWt d l :=
    Finset.sum_nonneg fun l _ => liveWt_nonneg d l
  set R := (pfrom G x).filter (fun γ => 2 ≤ γ.length ∧ γ.length ≤ 2 * r ∧
      γ.getLastD x ∈ P ∧ (∀ z ∈ γ.tail.dropLast, z ∉ P) ∧
      ¬ (γ.length = 2 ∧ IsPathNbr P i (γ.getLastD x)))
  have hR : ∑ γ ∈ R, wd d γ ≤ ∑ γ ∈ pfrom G x, wd d γ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun γ _ _ => wd_nonneg d γ
  have hR0 : 0 ≤ ∑ γ ∈ R, wd d γ := Finset.sum_nonneg fun γ _ => wd_nonneg d γ
  rw [abs_le]
  constructor <;> linarith

lemma costF_summable (P : List V) (i : ℕ) (x : V) :
    Summable (fun j : ℕ => costF G d P i x (2 ^ j) ^ 2 / (2 : ℝ) ^ j) := by
  set B : ℝ := 1 + ∑ l ∈ liveSet G x, liveWt d l + ∑ γ ∈ pfrom G x, wd d γ
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (sq_nonneg _) (by positivity))
    (fun j => ?_) ((summable_geometric_two).mul_left (B ^ 2))
  have h := costF_abs_le (G := G) (d := d) P i x (2 ^ j)
  have h2 : costF G d P i x (2 ^ j) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [div_eq_mul_inv, ← inv_pow, show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

lemma costT2N_tendsto (P : List V) :
    Tendsto (fun N => costT2N G d N P) atTop (𝓝 (costT2 G d P)) := by
  unfold costT2N costT2
  exact tendsto_finset_sum _ fun i _ => (costF_summable P i (P.get i)).hasSum.tendsto_sum_nat

lemma unifE_exp_tendsto (t : ℕ) (c : ℝ) :
    Tendsto (fun N => unifE G d t (fun l => Real.exp (c * costT2N G d N l.reverse))) atTop
      (𝓝 (unifE G d t (fun l => Real.exp (c * costT2 G d l.reverse)))) := by
  unfold unifE vertE
  refine Tendsto.const_mul _ (tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun l _ => ?_)
  refine Tendsto.const_mul _ ?_
  exact (Real.continuous_exp.tendsto _).comp ((costT2N_tendsto l.reverse).const_mul c)

end limit

/-! ### The (T2) targets -/

/-- **(T2) at the uniform vertex start** = walks.md (35) for the full exponent
`Σ_{i≤t} Σ_{r dyadic} (b_r(X_i)+a_{i,r})²/r`: fixed horizon `t`, original (unnormalized) masses on
`{t < T}`, bound independent of `n`. -/
theorem t2_unif {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      ∀ t : ℕ, unifE G d t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤ K := by
  obtain ⟨c, K, hc, hK0, h⟩ := t2_core35 hd
  exact ⟨c, K, hc, hK0, fun V _ _ G _ hdeg t =>
    le_of_tendsto' (unifE_exp_tendsto t c) fun N => h V G hdeg N t⟩

/-- **(T2) at a fixed start** (walks.md line 474: "(35) proves (T2) with the stated polynomial cost
for a fixed start, by the same comparison of path masses as in (30)"; the binding convention: "a
fixed start costs a factor `n`"): for every vertex start `a` and every incoming dart `(x, p)`
(`p ~ x`, tail not visited), at every fixed horizon `t`, with the original masses,
`E[1_{t<T} e^{c Y(P_t)}] ≤ K n`. -/
theorem t2_fixed {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤
        K * Fintype.card V) ∧
      (∀ x p : V, G.Adj x p → ∀ t : ℕ,
        dartE G d x p t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤ K * Fintype.card V) := by
  obtain ⟨c, K, hc, hK0, h⟩ := t2_unif hd
  refine ⟨c, 3 / 2 * K, hc, by positivity, fun V _ _ G _ hdeg => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hfac : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hd0]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hF : ∀ l : List V, 0 ≤ Real.exp (c * costT2 G d l.reverse) := fun _ => (Real.exp_pos _).le
  have hv : ∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤
      K * Fintype.card V := by
    intro a t
    refine (vertE_le_card_mul_unifE a t hF).trans ?_
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (h V G hdeg t) (Nat.cast_nonneg _)
  refine ⟨fun a t => (hv a t).trans ?_, fun x p hxp t => ?_⟩
  · have : 0 ≤ K * (Fintype.card V : ℝ) := by positivity
    nlinarith
  · refine (dartE_le hd1 x p t _ hF).trans ?_
    have h0 : 0 ≤ vertE G d x t (fun l => Real.exp (c * costT2 G d l.reverse)) :=
      vertE_nonneg x t hF
    calc ((d : ℝ) + 1) / d * vertE G d x t (fun l => Real.exp (c * costT2 G d l.reverse))
        ≤ 3 / 2 * (K * Fintype.card V) := mul_le_mul hfac (hv x t) h0 (by norm_num)
      _ = 3 / 2 * K * Fintype.card V := by ring

section supremum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d : ℕ}

/-- The supremum over the live prefixes of the stopped display is at most the sum over the
horizons: `E e^{c sup_{t<T} Φ(P_t)} ≤ Σ_{t<n} E[1_{t<T} e^{cΦ(P_t)}]` (walks.md line 474,
"taking a supremum over all live prefixes only costs an additional factor of `n`"). -/
theorem stopE_supPref_le (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V)
    {Φ : List V → ℝ} (hΦ : ∀ l, 0 ≤ Φ l) {c : ℝ} :
    stopE G d a (fun l => Real.exp (c * supPref Φ l)) ≤
      ∑ t ∈ range (Fintype.card V), vertE G d a t (fun l => Real.exp (c * Φ l)) := by
  have hpt : ∀ l ∈ liveSet G a, Real.exp (c * supPref Φ l) ≤
      ∑ τ ∈ liveSet G a, (if τ <:+ l then Real.exp (c * Φ τ) else 0) := by
    intro l hl
    have hl' := (mem_liveSet G).1 hl
    obtain ⟨σ, hs, hne, he⟩ := supPref_attained hΦ l (live_ne_nil hl')
    have hσ : σ ∈ liveSet G a := (mem_liveSet G).2 (live_of_suffix hl' hs hne)
    rw [he]
    refine le_trans (le_of_eq (by rw [if_pos hs])) (Finset.single_le_sum (f := fun τ =>
      if τ <:+ l then Real.exp (c * Φ τ) else 0) (fun τ _ => ?_) hσ)
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  unfold stopE
  calc ∑ l ∈ liveSet G a, disp G d l * Real.exp (c * supPref Φ l)
      ≤ ∑ l ∈ liveSet G a, disp G d l *
          ∑ τ ∈ liveSet G a, (if τ <:+ l then Real.exp (c * Φ τ) else 0) :=
        Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left (hpt l hl) (disp_nonneg a hd hdeg hl)
    _ = ∑ τ ∈ liveSet G a, liveWt d τ * Real.exp (c * Φ τ) :=
        (sum_prefix_eq_disp a (fun τ => Real.exp (c * Φ τ))).symm
    _ = ∑ t ∈ range (Fintype.card V), vertE G d a t (fun l => Real.exp (c * Φ l)) := by
        unfold vertE
        rw [← Finset.sum_fiberwise_of_maps_to (s := liveSet G a) (t := range (Fintype.card V))
          (g := fun τ => τ.length - 1)]
        · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr ?_ fun _ _ => rfl
          ext τ
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hτ, h⟩
            have := live_ne_nil ((mem_liveSet G).1 hτ)
            have : 1 ≤ τ.length := List.length_pos_iff.2 this
            exact ⟨hτ, by omega⟩
          · rintro ⟨hτ, h⟩; exact ⟨hτ, by omega⟩
        · intro τ hτ
          have hτ' := (mem_liveSet G).1 hτ
          have h1 : 1 ≤ τ.length := List.length_pos_iff.2 (live_ne_nil hτ')
          have h2 := hτ'.2.1.length_le_card
          rw [Finset.mem_range]; omega

end supremum

/-- **(T2), supremum over live prefixes** (walks.md line 474; the binding convention: "a supremum
over live prefixes costs `n²`"): for every vertex start and every incoming-dart start, over the
whole stopped display, `E exp(c sup_{t<T} Y(P_t)) ≤ K n²`. -/
theorem t2_sup {d : ℕ} (hd : 2 ≤ d) : ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ a : V, stopE G d a
        (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) ≤
          K * (Fintype.card V : ℝ) ^ 2) ∧
      (∀ x p : V, G.Adj x p → dartStopE G d x p
        (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) ≤
          K * (Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨c, K, hc, hK0, h⟩ := t2_fixed hd
  refine ⟨c, 3 / 2 * K, hc, by positivity, fun V _ _ G _ hdeg => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hfac : ((d : ℝ) + 1) / d ≤ 3 / 2 := by
    rw [div_le_iff₀ hd0]; have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hΦ : ∀ l : List V, 0 ≤ costT2 G d l.reverse := fun l =>
    Finset.sum_nonneg fun i _ => tsum_nonneg fun j => div_nonneg (sq_nonneg _) (by positivity)
  have hv : ∀ a : V, stopE G d a
      (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) ≤
        K * (Fintype.card V : ℝ) ^ 2 := by
    intro a
    refine (stopE_supPref_le hd1 hdeg a hΦ).trans ?_
    refine (Finset.sum_le_sum fun t _ => (h V G hdeg).1 a t).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; ring
  refine ⟨fun a => (hv a).trans ?_, fun x p hxp => ?_⟩
  · have : 0 ≤ K * (Fintype.card V : ℝ) ^ 2 := by positivity
    nlinarith
  · refine (dartStopE_le hd1 hdeg hxp _ (fun _ => (Real.exp_pos _).le)).trans ?_
    have h0 : 0 ≤ stopE G d x
        (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) :=
      Finset.sum_nonneg fun l hl => mul_nonneg (disp_nonneg x hd1 hdeg hl) (Real.exp_pos _).le
    calc ((d : ℝ) + 1) / d * stopE G d x
          (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l))
        ≤ 3 / 2 * (K * (Fintype.card V : ℝ) ^ 2) := mul_le_mul hfac (hv x) h0 (by norm_num)
      _ = 3 / 2 * K * (Fintype.card V : ℝ) ^ 2 := by ring

/-- `K n² ≤ (n+2)^C` for a natural exponent `C` depending only on `K`. -/
lemma poly_absorb {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℕ, ∀ n : ℕ, K * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ C ∧
    K * (n : ℝ) ≤ ((n : ℝ) + 2) ^ C := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨m + 2, fun n => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpow : (2 : ℝ) ^ m ≤ ((n : ℝ) + 2) ^ m := pow_le_pow_left₀ (by norm_num) hn2 m
  have hKle : K ≤ ((n : ℝ) + 2) ^ m := hm.le.trans hpow
  have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    have := Nat.cast_nonneg (α := ℝ) n; nlinarith
  have hlin : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by
    have := Nat.cast_nonneg (α := ℝ) n; nlinarith
  have hp0 : 0 ≤ ((n : ℝ) + 2) ^ m := by positivity
  rw [pow_add]
  constructor
  · exact mul_le_mul hKle hsq (by positivity) hp0
  · exact mul_le_mul hKle hlin (Nat.cast_nonneg _) hp0

/-- **(T2), polynomial form** (walks.md lines 11–13:
`E[1_{t<T} exp(c Σ_{i=0}^t Σ_r (b_r(X_i)+a_{i,r})²/r)] ≤ (n+2)^C`; transport.md (Q1)): constants `c > 0`
and `C` depending only on `d`, then every graph of maximum degree `≤ d+1`, every vertex start and
every incoming-dart start, every fixed horizon `t` (original masses on `{t < T}`), and also the
supremum over the live prefixes of the stopped display. -/
theorem t2_poly {d : ℕ} (hd : 2 ≤ d) : ∃ (c : ℝ) (C : ℕ), 0 < c ∧ ∀ (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) →
      (∀ (a : V) (t : ℕ), vertE G d a t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤
        ((Fintype.card V : ℝ) + 2) ^ C) ∧
      (∀ x p : V, G.Adj x p → ∀ t : ℕ,
        dartE G d x p t (fun l => Real.exp (c * costT2 G d l.reverse)) ≤
          ((Fintype.card V : ℝ) + 2) ^ C) ∧
      (∀ a : V, stopE G d a
        (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) ≤
          ((Fintype.card V : ℝ) + 2) ^ C) ∧
      (∀ x p : V, G.Adj x p → dartStopE G d x p
        (fun l => Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l)) ≤
          ((Fintype.card V : ℝ) + 2) ^ C) := by
  obtain ⟨c1, K1, hc1, hK1, h1⟩ := t2_fixed hd
  obtain ⟨c2, K2, hc2, hK2, h2⟩ := t2_sup hd
  obtain ⟨C, hC⟩ := poly_absorb (add_nonneg hK1 hK2)
  set c := min c1 c2 with hcdef
  have hc : 0 < c := lt_min hc1 hc2
  refine ⟨c, C, hc, fun V _ _ G _ hdeg => ?_⟩
  have hd1 : 1 ≤ d := by omega
  set n := Fintype.card V
  have hΦ : ∀ l : List V, 0 ≤ costT2 G d l.reverse := fun l =>
    Finset.sum_nonneg fun i _ => tsum_nonneg fun j => div_nonneg (sq_nonneg _) (by positivity)
  have hS : ∀ l : List V, 0 ≤ supPref (fun σ => costT2 G d σ.reverse) l :=
    supPref_nonneg _
  have e1 : ∀ l : List V, Real.exp (c * costT2 G d l.reverse) ≤
      Real.exp (c1 * costT2 G d l.reverse) := fun l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (hΦ l))
  have e2 : ∀ l : List V, Real.exp (c * supPref (fun σ => costT2 G d σ.reverse) l) ≤
      Real.exp (c2 * supPref (fun σ => costT2 G d σ.reverse) l) := fun l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) (hS l))
  have hn1 : K1 * (n : ℝ) ≤ ((n : ℝ) + 2) ^ C := by
    have := (hC n).2
    have : K1 * (n : ℝ) ≤ (K1 + K2) * n := by
      have := Nat.cast_nonneg (α := ℝ) n; nlinarith
    linarith
  have hn2 : K2 * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ C := by
    have := (hC n).1
    have : K2 * (n : ℝ) ^ 2 ≤ (K1 + K2) * (n : ℝ) ^ 2 := by
      have := sq_nonneg (n : ℝ); nlinarith
    linarith
  refine ⟨fun a t => ?_, fun x p hxp t => ?_, fun a => ?_, fun x p hxp => ?_⟩
  · exact ((vertE_mono a t fun l _ => e1 l).trans ((h1 V G hdeg).1 a t)).trans hn1
  · refine le_trans ?_ (((h1 V G hdeg).2 x p hxp t).trans hn1)
    unfold dartE
    exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (e1 l) (by unfold dartWt; positivity)
  · refine le_trans ?_ (((h2 V G hdeg).1 a).trans hn2)
    unfold stopE
    exact Finset.sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (e2 l) (disp_nonneg a hd1 hdeg hl)
  · refine le_trans ?_ (((h2 V G hdeg).2 x p hxp).trans hn2)
    unfold dartStopE
    exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (e2 l) (by
      rw [dartDisp_eq hd1 hxp hl]
      exact mul_nonneg (by positivity)
        (disp_nonneg x hd1 hdeg (Finset.mem_filter.1 hl).1))

end Walks
end CritFPTAS
