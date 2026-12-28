import CritFPTAS.SCStaticBasic
import CritFPTAS.SCStaticN_y1
import CritFPTAS.SCStaticN_y2
import CritFPTAS.SCStaticN_y6
import CritFPTAS.SCStaticN_y3
import CritFPTAS.SCStaticN_transport
import CritFPTAS.SCStaticN_v9_of_v9q

/-!
# SC-STATIC: final assembly

The six frozen node statements of `SCStaticNodes.lean` are restated verbatim and proved from
`SCStaticN_*.lean`; the two targets of `SCStatic.lean` retain their frozen proofs. The glue lemmas
`absorb_of_parts` and `v9q_of_parts` are reused from `SCStaticBasic.lean`. This module imports no
skeleton file.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCStatic
namespace N

/-- **[Y1]** (`static.md:13–20`): "For any fixed radius `l` and `0≤f≤1` deterministic,
`Σ_i Σ_{v:dist(v,v_i)≤l} f(v) ≤ C_l Σ_i f(v_i)+Z`. (Y1) Indeed charge all prefixes with possible bare
failure within `l` steps by the short-failure bound. Otherwise, for each nonreversing extension of
length `j≤l` avoiding the incoming slot use `d^j` times the conditional expectation of `f(v_{i+j})`,
taken zero upon failure. For each fixed `j>0` sum by residue classes modulo `j`, using
`E[exp(cE[X∣𝓕]−X)∣𝓕]≤1` for `0≤X≤1`, `c≤1−e^{−1}`, with the last `j` departures paid separately.
For an initial reversal follow the path back until leaving it, charging the extension to the earlier
pivot, with bounded multiplicity and a constant for the first `l` pivots." -/
theorem y1 {d : ℕ} (hd : 2 ≤ d) : Y1Stmt d := by
  exact N.y1_proof hd

/-- **[Y2]** (`static.md:22–55`): "Let `h(v)` be the indicator of deficiency plus the largest absolute
covariance of two distinct neighbors after deleting `v` and any subset of its remaining neighbors.
Then `𝒢h≤C` by the single-star estimate (C40) and the missing-slot bound of (C4). For `0<η<1` put
`T(z)=sgn(z)|z|^{1−η/2}`. We have a uniform conditional remaining expectation bound on the bare path
for `Σ_i(|y(v_i)|³+Σ_{w∼v_i}|T(y(w))+T(y(v_i))|²)`. (Y2)" — the (C40) input is the frozen
CLOCKS-SIB statement `SCClkSib.C40CostStmt` (its cost-norm form along the bare path); the
missing-slot bound is GREEN-AUX (`SCGreen.green_miss_le`, G1 S12). -/
theorem y2 {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) : Y2Stmt d := by
  exact N.y2_proof hd H_c40cost

/-- **[Y6]** (`static.md:157–161`): "For any weights `0≤L_z≤t_z`, even chosen from the entire path
and its priorities, one has `Σ_zL_zΔ_z² ≤ C(I+Σ_zL_z²)`. (Y6) Use the test
`α Σ_{z:t_z>0}(L_zΔ_z/t_z)(1_{z∈B}−t_zE_Gσ_z)`. Its `π_H` mean is `αΣL_zΔ_z²`. Its log moment under
`π_G` costs `Cα²ΣL_zΔ_z²` for the conditional Bernoulli noise by the bounded scalar exponential
estimate. For the conditional mean apply (F10) with fields `αL_zΔ_z`. The cost is at most
`CΣ(α²L_zΔ_z²+L_z²)` by Young's inequality. The entropy variational inequality with small fixed `α`
proves (Y6)." R-6: the use is linear, so (F3) suffices: `SCPositive.pos_lin_diag` at `τ = L`
(`SCPOSITIVE-design.md` §8 item 1, `y6_form`), DV = `SCProb.dv_gibbs`. -/
theorem y6 {d : ℕ} (hd : 2 ≤ d) : Y6Stmt d := by
  exact NP.y6 hd

/-- **[Y3]** (`static.md:56–153`, §2 with (Y4), (Y5), §2.1, §2.2): "We claim, for some fixed `C_0`
independent of small `ε`, `E_live(UA)²exp{c[D_0+(I−C_0ε𝒴)_+]} ≤ (2n+2)^C`. (Y3)" — with
"`E_live(A^B)^{h_1} exp(−C[1+R_t+Σ_i(t_{v_i}+1_{dist(v_i,B)≤l})]) ≤ C` (Y4) for some `h_1>1`" (R-16:
`h₂ = 3/2`, `α = 1/2`), "(Y5)", and §2.2: "Take a small positive power and use Hölder to remove the
bare charges, supplying any missing power of `UA_ρ` by its moment of order greater than two in (I4)
… Likewise (I6) gives a first moment with a small exponential of `D_0` … Hölder with the higher
actual moment in (I4) raises the exponent one to two, reducing the entropy coefficient, and gives
(Y3)." R-14: the moments of order `> 2` are HYP-M (`hypm`, `DampedMoments`); (I6) at `ρ` is Lemma S1
(`SCGen.lemmaS1`) with HYP-M. "Indeed the expected number of reports within radius `l` is bounded by
the sum of the local `t_z`, and (Y1) applies" — hence the hypothesis `H_y1`. -/
theorem y3 {d : ℕ} (hd : 2 ≤ d) (H_y1 : Y1Stmt d) : Y3Stmt d hd := by
  exact N.y3_proof hd H_y1

/-- **[TRANSPORT]** (`static.md:164–245`, §4 (Y7)–(Y12) and §5 up to "`Y_0≤C(D_0+Z+Σ_{i,z}a_iB_i(z)
|Δ_z|)`. The constant outside the parentheses is independent of `ε,a_0`"): "Take a powered angle
exponent `b>2` from (C5) … Use this `η` in (Y2). Drop exceptional pivots and those with `|y(v_i)|≥a_0`
at cost `Z` … For each remaining pivot choose one ordinary side neighbor `r_i` … `Σ_zB_*(z)² ≤
Z+CΣ_id^{−s_i}/s_i` (Y7) … `|y(v_i)|≤C(e_i+d_i)`, `Σ_id_i²≤CD_0+Z` (Y8) … `Σ_iF_{i,h}≤ChZ_h` (Y9)
… `Σ_{i:a_i=a}P_i≤Cs²a^{η−2}Z_a` (Y10) … `Σ_{i:a_i=a}L_i≤CsZ'_a` (Y11) … `e_i≤C(s²F_{i,Cs²}+a^νP_i+
F_{i,Cm}^β+L_i^β+Σ_zB_i(z)|Δ_z|)` (Y12) … If a bounded number of nonnegative terms sum to at least
`ca`, the sum of their squared values capped at `a²` is at least `c'a²`. Apply this to (Y8) and (Y12)
… All powers of `a` are positive". Inputs: (Y2) (`H_y2`, for (Y8), (Y10) and the cubic drop), (Y1)
(`H_y1`), and from the root C5T/ANG-POWER (stopped `b`-moment of (C5), PSH), TC (the (P7) instance,
`static.md:209`), GREEN-AUX (splice, (C1)-type path bounds), walks cycle charges. -/
theorem transport {d : ℕ} (hd : 2 ≤ d) (H_y2 : Y2Stmt d) (H_y1 : Y1Stmt d) : TransportStmt d := by
  exact N.transport_proof hd H_y2 H_y1

/-- **[RESTRICT]** (`algorithm.md:7`: "A directed problem consists of an induced graph `G` on at most
`n` vertices"; `RQ1-design.md` §2.2): the clause `Fintype.card V ≤ n` of `V9Hypq` is free, since the
walk, the bare walk, the Gibbs law of `G[S]`, `D(v)`, the damping and `𝒴` only see `S`: restrict the
problem to the subtype `{v // v ∈ P.S}` (slots to vertices outside `S` become empty, which is the bare
walk's "original missing slot" rule, `bareStep`), with the same words, masses and constants. -/
theorem v9_of_v9q {d : ℕ} (hd : 2 ≤ d) (H : AH.V9Hypq d hd) : AH.V9Hyp d hd := by
  exact N.v9_of_v9q_proof hd H

end N
end SCStatic
end CritFPTAS

namespace CritFPTAS
namespace SCStatic

/-- **(V9), primed** (`static.md`; `pivots.md:113`): for suitable fixed damping and fixed `c>0`, in
every problem with `|S|, |V| ≤ n`, for every rational `D⁺` in the sandwich and every level `t`,
`E_live(UA)²e^{c𝒴} ≤ (2n+2)^C`. -/
theorem v9Hypq {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) : AH.V9Hypq d hd :=
  v9q_of_parts hd (N.y3 hd (N.y1 hd))
    (absorb_of_parts hd (N.transport hd (N.y2 hd H_c40cost) (N.y1 hd)) (N.y1 hd) (N.y6 hd))

/-- **(V9)**, the frozen unprimed form (`AHV8.lean:134`), via [RESTRICT]. -/
theorem v9Hyp {d : ℕ} (hd : 2 ≤ d) (H_c40cost : SCClkSib.C40CostStmt d) : AH.V9Hyp d hd :=
  N.v9_of_v9q hd (v9Hypq hd H_c40cost)

end SCStatic
end CritFPTAS
