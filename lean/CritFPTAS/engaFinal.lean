import CritFPTAS.engaDefsEng
import CritFPTAS.engaDefsDamp
import CritFPTAS.engaN_exInt_gram_rep
import CritFPTAS.engaN_extend_sum
import CritFPTAS.engaN_herdPool_error
import CritFPTAS.engaN_step_error
import CritFPTAS.engaN_step_grid
import CritFPTAS.engaN_engA_size_le
import CritFPTAS.engaN_step_length_le
import CritFPTAS.engaN_avoidRow_inv
import CritFPTAS.engaN_engAM_vals
import CritFPTAS.engaN_engAM_val
import CritFPTAS.engaN_avoidM_time_le
import CritFPTAS.engaN_herdPoolM_time_le
import CritFPTAS.engaN_stepM_time_le
import CritFPTAS.engaN_engAM_time_le
import CritFPTAS.engaN_dampExInt_eq_greenTail
import CritFPTAS.engaN_dampQM_time_of_engine

/-!
# ENGINE-A + DAMP-Q: the final assembly (obligation `enga`, round 1)

This module replaces the skeleton files `EngANodes.lean`, `EngA.lean`, `DampQNodes.lean` and
`DampQ.lean` (frozen v1; copies in `frozen/enga/` and
`formalization/frozen-snapshots/enga/`). It never imports them. It restates, **verbatim** and
in the same namespaces, sections, `open`s and `variable`s:

1. the 16 frozen node statements (12 + 2 + 2 of `EngANodes.lean`, `DampQNodes.lean`); each is
   proved by its node theorem `N.<node>` (`engaN_<node>.lean`) applied to the restated nodes it
   assumes, in topological order;
2. the derived theorems `pot_runFrom`, `engA_error` (`EngANodes.lean`) and `dampTarget_eq`,
   `dampHatX_err`, `dampHatXM_val` (`DampQNodes.lean`), with their skeleton proofs (`*_of`);
3. the four targets `engA_spec` (`EngA.lean`) and `dampSpecT_dampQ`, `dampQM_val`,
   `dampQM_time_le` (`DampQ.lean`), with their skeleton proofs.

Only the proofs of the 16 nodes differ from the skeleton (`sorry` there, the node theorem here).
Each restated node is followed by `example : P_<node> := @<node>`, as in the skeleton.

DAG of the nodes (`may_assume`, report `ENGA-design.md` §12.5.3; every node is proved):

```
exInt_gram_rep ──> herdPool_error ─┐
extend_sum ────────────────────────┴─> step_error ─> pot_runFrom, engA_error
step_grid ─> engA_size_le
engAM_vals ─> engAM_val
engAM_vals, avoidRow_inv ─> avoidM_time_le ─> herdPoolM_time_le ─> stepM_time_le
stepM_time_le, step_grid, step_length_le, engAM_vals ─> engAM_time_le
dampExInt_eq_greenTail ─> dampTarget_eq, dampHatX_err (with step_error)
dampQM_time_of_engine (with engAM_time_le, engA_size_le) ─> dampQM_time_le
```
-/

namespace CritFPTAS.EngA

/-! ## Engine nodes (`EngANodes.lean`, verbatim statements) -/

section Nodes

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open scoped RealInnerProductSpace

variable {U X : Type} [DecidableEq U] [DecidableEq X]

/-! ### Nodes of the analysis -/

/-- **Node E-REP (Corollary 3, choice of `Φ` and `Λ`).** contact.md §5.3: "`H_{j,u} = L²(raw
continuation law from the dart of u)`. `Φ_j(p) = live(p)·Π_{i<j}a_i · α_p`, with
`α_p(x) = Π_l 1{y_l(x) ∉ E(p)}` … `Λ_{j,u}(x)` is the product of the internal factors of `x`, its
unary weights and `f`, read along `x` from `u`. … Then `‖Φ‖ ≤ 1`, `|Λ| ≤ 1` and the consistency
identity holds … with the **exact** Gram `⟨Φ_j(p),Φ_j(p')⟩ = w(p)w(p')·Pr_x[x avoids
E(p) ∪ E(p')]`." Here `w(p)` is factored out: `Φ E = α_E`. -/
theorem exInt_gram_rep (I : Inst U X) (hI : WtBd I) (j r : ℕ) (u : U) :
    ∃ (Λ : EuclideanSpace ℝ (Fin r → Fin I.L)) (Φ : List X → EuclideanSpace ℝ (Fin r → Fin I.L)),
      ‖Λ‖ ≤ 1 ∧ (∀ E, ‖Φ E‖ ≤ 1) ∧ (∀ E, (exInt I j r u E : ℝ) = ⟪Φ E, Λ⟫) ∧
      ∀ E E', (avoid I (E ++ E') u r : ℝ) = ⟪Φ E, Φ E'⟫ :=
  N.exInt_gram_rep I hI j r u

example : P_exInt_gram_rep := @exInt_gram_rep

/-- **Node E-EXT (Theorem 2, proof step 2: extension is exact).** contact.md §5.2: "By
consistency at `j` and at `j−1`, `Σ_{𝓛'_j} m'⟨Φ_j(p'),Λ⟩ = Σ_{𝓛_{j−1}} m Σ_z π(z)Σ_x π(x)F(pzx)
= V_{j−1}`. Dropped candidates contribute zero." And "extension preserves the total mass" (here
`≤`, since candidates of weight `0` are dropped). -/
theorem extend_sum (I : Inst U X) (hI : WtBd I) (j r : ℕ) (c : Rec U X) (hc : |c.w| ≤ 1 ∧ 0 ≤ c.m)
    (hL : 0 < I.L) :
    ((extend I j c).map fun p => p.2.m * p.2.w * exInt I (j + 1) r p.1 p.2.E).sum =
      c.m * c.w * exInt I j (r + 1) c.u c.E ∧
    ((extend I j c).map fun p => p.2.m).sum ≤ c.m ∧
    ∀ p ∈ extend I j c, |p.2.w| ≤ 1 ∧ 0 ≤ p.2.m :=
  N.extend_sum I hI j r c hc hL

example : P_extend_sum := @extend_sum

/-- **Node E-HERD (Theorem 2, proof step 3).** contact.md §5.2: "Herding at `u` replaces
`Σ_c m_cΦ_j(p_c) = m_u g_u` by `(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and Cauchy–Schwarz against
`Λ_{j,u}`, this changes `V` by at most `m_u γ(β/√M + √(8ζ))`" (here `β = γ = 1`, `ζ = 0`); and
"Herding preserves the mass at each state". -/
theorem herdPool_error (I : Inst U X) (hI : WtBd I) (M j r : ℕ) (hM : 1 ≤ M) (u : U)
    (cs : List (Cand X)) (hcs : CandBd cs) :
    |((pot I j r (herdPool I M r u cs) : ℚ) : ℝ) -
        ((cs.map fun c => c.m * c.w * exInt I j r u c.E).sum : ℝ)| ≤
      ((cs.map Cand.m).sum : ℝ) / Real.sqrt (M : ℝ) ∧
    mass (herdPool I M r u cs) = (cs.map Cand.m).sum ∧ RecBd (herdPool I M r u cs) :=
  N.herdPool_error @exInt_gram_rep I hI M j r hM u cs hcs

example : P_herdPool_error := @herdPool_error

/-- **Node E-STEP (one cut of Theorem 2).** contact.md §5.2, proof steps 2–4: the potential
changes by at most `Σ_u m_u /√M ≤ (mass)/√M`; the mass does not increase. -/
theorem step_error (I : Inst U X) (hI : WtBd I) (hL : 0 < I.L) (M j r : ℕ) (hM : 1 ≤ M)
    (recs : List (Rec U X)) (hr : RecBd recs) :
    |((pot I (j + 1) r (step I M j r recs) : ℚ) : ℝ) - (pot I j (r + 1) recs : ℝ)| ≤
      (mass recs : ℝ) / Real.sqrt (M : ℝ) ∧
    mass (step I M j r recs) ≤ mass recs ∧ RecBd (step I M j r recs) :=
  N.step_error @extend_sum @herdPool_error I hI hL M j r hM recs hr

example : P_step_error := @step_error

/-- Theorem 2 summed over the cuts (proof step 5: "Sum over `j = 1..s`"). Proved from
`step_error` (`pot_runFrom_of`, `engaDefsEng.lean`). -/
theorem pot_runFrom (I : Inst U X) (hI : WtBd I) (hL : 0 < I.L) (M : ℕ) (hM : 1 ≤ M) :
    ∀ (r j : ℕ) (recs : List (Rec U X)), RecBd recs →
      |((pot I (j + r) 0 (runFrom I M j r recs) : ℚ) : ℝ) - (pot I j r recs : ℝ)| ≤
        (r : ℝ) * (mass recs : ℝ) / Real.sqrt (M : ℝ) :=
  pot_runFrom_of @step_error I hI hL M hM

/-- **Node E-ERR = Corollary 3 (Engine A).** contact.md §5.3: "so `|T̂ − T| ≤ s/√M` with the
**exact** Gram". Proved from `step_error` (`engA_error_of`, `engaDefsEng.lean`). -/
theorem engA_error (I : Inst U X) (start : List (Rec U X)) (D M : ℕ) (hv : I.Valid D start)
    (hM : 1 ≤ M) :
    |(engA I M start : ℝ) - (target I start : ℝ)| ≤ (I.s : ℝ) / Real.sqrt (M : ℝ) :=
  engA_error_of @step_error I start D M hv hM

/-! ### Size, value and time -/

/-- **Node E-GRID (v1 sub-node: the grid invariant of one cut).** contact.md §5.3: "the avoidance
dynamic program … has rational values with denominator `|L|^{s−j}`"; ENGA-design §10 risk 2: "masses
on `D(LM)^j`, weights on `D^{j+1}`"; the docstring of `engA_size_le`: "every rational of the run lies
on the grid … with modulus `≤ 1` (masses sum to `≤ 1`)". One cut multiplies the mass grid by `L·M`
(extension divides by `L`, herding gives `count · m_u / M`), the weight grid by `D`, and adds at
most `nE` to the erased sets; the mass stays `≤ 1`, and at most `M` records survive per pool. -/
theorem step_grid (I : Inst U X) (D nE M j r Q W e : ℕ)
    (hwt : ∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) (hers : ∀ u ℓ, (I.ers u ℓ).length ≤ nE)
    (recs : List (Rec U X))
    (hrec : ∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e)
    (hmass : mass recs ≤ 1) :
    (∀ c ∈ step I M j r recs, OnGrid (Q * I.L * M) 1 c.m ∧ 0 ≤ c.m ∧ OnGrid (W * D) 1 c.w ∧
        c.E.length ≤ e + nE) ∧
      mass (step I M j r recs) ≤ 1 ∧ (step I M j r recs).length ≤ recs.length * I.L * M :=
  N.step_grid I D nE M j r Q W e hwt hers recs hrec hmass

example : P_step_grid := @step_grid

/-- **Node E-BITS (output size).** contact.md §5.3 with COMPUTABLE-SIMPLIFIED.md §3 Step 3
("`engA_spec`: … with size and time bounds"): every rational of the run lies on the grid
`1/(D^{s+3}(LM)^s)` with modulus `≤ 1` (masses sum to `≤ 1`). -/
theorem engA_size_le : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [DecidableEq X]
    (I : Inst U X) (start : List (Rec U X)) (D M : ℕ), I.Valid D start →
      sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C :=
  N.engA_size_le @step_grid

example : P_engA_size_le := @engA_size_le

/-- **Node E-LEN (v1 sub-node: records per cut).** contact.md §5.9: "Engine A: at most `s` cuts ×
`|darts|·|Ξ|` states × …": after a cut there is at most one pool per state, and each pool keeps
at most `M` distinct herded records. -/
theorem step_length_le [Fintype U] (I : Inst U X) (M j r : ℕ) (recs : List (Rec U X)) :
    (step I M j r recs).length ≤ Fintype.card U * M :=
  N.step_length_le I M j r recs

example : P_step_length_le := @step_length_le

/-- **Node E-AVROW (v1 sub-node: the avoidance rows).** contact.md §5.3: "The probability is the
avoidance dynamic program `h_s ≡ 1`, `h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))` … It
has rational values with denominator `|L|^{s−j}`." The forward rows (merged by state) are
nonnegative, on the grid `1/L^r`, of total mass `≤ 1`, with at most one entry per state. -/
theorem avoidRow_inv [Fintype U] (I : Inst U X) (F : List X) (u : U) (r : ℕ) :
    (∀ p ∈ avoidRow I F u r, OnGrid (I.L ^ r) 1 p.2 ∧ 0 ≤ p.2) ∧
    ((avoidRow I F u r).map Prod.snd).sum ≤ 1 ∧ (avoidRow I F u r).length ≤ Fintype.card U :=
  N.avoidRow_inv I F u r

example : P_avoidRow_inv := @avoidRow_inv

/-- **Node E-VALS (v1 sub-node: values of the engine mirrors).** LOCAL_WORKFLOW §1 cost standard:
"a value theorem `fptasAlgM.val = fptasAlg`"; here for every engine mirror below `engAM`, with
honest callbacks and the casts `Lq = (I.L : ℚ)`, `Mq = (M : ℚ)` that `engAM` passes. -/
theorem engAM_vals (I : Inst U X) (IM : InstM I) (cI : ℕ) (hIM : IM.Honest cI) :
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidRowM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoidRow I F u r) ∧
    (∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).val = avoid I F u r) ∧
    (∀ (u : U) (r : ℕ) (c c' : Cand X),
      (gramEM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) u r c c').val = gramE I u r c c') ∧
    (∀ (M r : ℕ) (u : U) (cs : List (Cand X)),
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).val =
        herdPool I M r u cs) ∧
    (∀ (j : ℕ) (c : Rec U X),
      (extendM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceX (I.L : ℚ) j c).val = extend I j c) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).val =
        step I M j r recs) ∧
    (∀ (M j r : ℕ) (recs : List (Rec U X)),
      (runFromM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r
        recs).val = runFrom I M j r recs) :=
  N.engAM_vals I IM cI hIM

example : P_engAM_vals := @engAM_vals

/-- **Node E-VAL (value of the mirror).** LOCAL_WORKFLOW §1 cost standard: "a value theorem
`fptasAlgM.val = fptasAlg`"; here for the engine, given honest callbacks. -/
theorem engAM_val (I : Inst U X) (IM : InstM I) (cI : ℕ) (hIM : IM.Honest cI) (M : ℕ)
    (start : List (Rec U X)) :
    (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).val =
      engA I M start :=
  N.engAM_val @engAM_vals I IM cI hIM M start

example : P_engAM_val := @engAM_val

/-- **Node E-T-AVOID (v1 sub-node: time of the avoidance program).** contact.md §5.9: "Engine A:
at most `s` cuts × `|darts|·|Ξ|` states × `(M_A|L|(d+2))²` Gram entries per state × an
`O(s·N_D·|L|)` dynamic program." The program of length `r` against a forbidden list `F`, with
honest callbacks. -/
theorem avoidM_time_le : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (cI : ℕ), IM.Honest cI → ∀ (F : List X) (u : U) (r : ℕ),
      (avoidM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) F u r).time ≤
        (r + I.L + Fintype.card U + F.length + cI + IM.ceU + IM.ceX + 2) ^ C :=
  N.avoidM_time_le @engAM_vals @avoidRow_inv

example : P_avoidM_time_le := @avoidM_time_le

/-- **Node E-T-HERD (v1 sub-node: time of herding one pool).** contact.md §5.9 (as above: "×
`(M_A|L|(d+2))²` Gram entries per state × an `O(s·N_D·|L|)` dynamic program"). One pool whose
masses lie on the grid `1/Q` (nonnegative, total `≤ 1`), weights on `1/W` (modulus `≤ 1`),
erased sets of length `≤ e`. -/
theorem herdPoolM_time_le : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (cI : ℕ), IM.Honest cI → 0 < I.L →
    ∀ (M r : ℕ) (u : U) (cs : List (Cand X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ cs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      (cs.map Cand.m).sum ≤ 1 →
      (herdPoolM I IM.nextM IM.arrM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M r u cs).time ≤
        (cs.length + M + r + I.L + Fintype.card U + e + Nat.size Q + Nat.size W + cI + IM.ceU +
          IM.ceX + 2) ^ C :=
  N.herdPoolM_time_le @avoidM_time_le @engAM_vals @avoidRow_inv

example : P_herdPoolM_time_le := @herdPoolM_time_le

/-- **Node E-T-STEP (v1 sub-node: time of one cut).** contact.md §5.9 (as above). One cut on a
record list whose masses lie on `1/Q` (nonnegative, total `≤ 1`), weights on `1/W`, erased sets of
length `≤ e`, for an instance with unary weights on `1/D` and erased sets of length `≤ nE`. -/
theorem stepM_time_le : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (cI D nE : ℕ), IM.Honest cI → 0 < I.L → 0 < D →
    (∀ j u ℓ, OnGrid D 1 (I.wt j u ℓ)) → (∀ u ℓ, (I.ers u ℓ).length ≤ nE) →
    ∀ (M j r : ℕ) (recs : List (Rec U X)) (Q W e : ℕ), 0 < Q → 0 < W →
      (∀ c ∈ recs, OnGrid Q 1 c.m ∧ 0 ≤ c.m ∧ OnGrid W 1 c.w ∧ c.E.length ≤ e) →
      mass recs ≤ 1 →
      (stepM I IM.nextM IM.arrM IM.ersM IM.wtM IM.ceU IM.ceX (I.L : ℚ) (M : ℚ) M j r recs).time ≤
        (recs.length + M + r + I.L + Fintype.card U + e + nE + Nat.size Q + Nat.size W +
          Nat.size D + cI + IM.ceU + IM.ceX + 2) ^ C :=
  N.stepM_time_le @herdPoolM_time_le @engAM_vals

example : P_stepM_time_le := @stepM_time_le

/-- **Node E-TIME (time of the mirror).** COMPUTABLE-SIMPLIFIED.md §3 Step 3: "`engA_spec`: …
with size and time bounds"; contact.md §5.9: "Engine A: at most `s` cuts × `|darts|·|Ξ|` states
× `(M_A|L|(d+2))²` Gram entries per state × an avoidance DP …". -/
theorem engAM_time_le : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI →
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C :=
  N.engAM_time_le @stepM_time_le @step_grid @step_length_le @engAM_vals

example : P_engAM_time_le := @engAM_time_le

end Nodes

/-! ## Engine target (`EngA.lean`, verbatim) -/

section Target

open CriticalCounting.Ising.Cost

/-- **ENGINE-A specification** (frozen; COMPUTABLE-SIMPLIFIED.md §3 Step 3). v1: the mirror takes
the callbacks of `IM` and the declared prices explicitly (`engAM I IM.nextM … IM.ceX`). -/
theorem engA_spec : ∃ C : ℕ, ∀ (U X : Type) [DecidableEq U] [Fintype U] [DecidableEq X]
    (I : Inst U X) (IM : InstM I) (start : List (Rec U X)) (M D nE cI : ℕ),
    I.Valid D start → ErsLE I start nE → IM.Honest cI → 1 ≤ M →
      |(engA I M start : ℝ) - (target I start : ℝ)| ≤ (I.s : ℝ) / Real.sqrt (M : ℝ) ∧
      sizeQ (engA I M start) ≤ (I.s + I.L + M + Nat.size D + 2) ^ C ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).val =
        engA I M start ∧
      (engAM I IM.nextM IM.arrM IM.ersM IM.wtM IM.finM IM.ceU IM.ceX M start).time ≤
        (I.s + I.L + M + Fintype.card U + nE + start.length + Nat.size D + cI + IM.ceU + IM.ceX +
          2) ^ C :=
  engA_spec_of @step_error engA_size_le @engAM_val engAM_time_le

end Target

end CritFPTAS.EngA

namespace CritFPTAS.DampQ

/-! ## DAMP nodes (`DampQNodes.lean`, verbatim statements) -/

section Nodes

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CritFPTAS.EngA Finset

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- **Node D-TARGET (damp.md Lemma 1, per neighbour).** damp.md §4.1 Lemma 1: "`R(v) = … =
(2d/(d+1)) D(v)`. In Lean form, `D(v) = ½ Σ_{u∼v} d^{-1} greenTail(H,d,2,u,v) = ((d+1)/(2d))R(v)`";
proof step 3: "The map to oriented simple cycles through `v` (with successor `Y_1`) is bijective.
Equivalently, it maps to simple paths `Y_1 → v` of length `ℓ−1 ≥ 2` in `H`." Here: the absorbed
mass of the DAMP automaton started at the dart `(v,u)` with `E = [u]`, after `n − 1` letters, is
the Green tail of simple `H`-paths `u → v` of length `≥ 2` (they have length `≤ |S| − 1 ≤ n − 1`). -/
theorem dampExInt_eq_greenTail (P : DirectedProblem V d) (n : ℕ) (v u : V) (hS : P.S.card ≤ n)
    (hu : P.GS.Adj v u) :
    (exInt (dampInst P n v) 0 (n - 1) (.dart v u) [u] : ℝ) = Walks.greenTail P.GS d 2 u v :=
  N.dampExInt_eq_greenTail P n v u hS hu

example : P_dampExInt_eq_greenTail := @dampExInt_eq_greenTail

/-- **Node D-TARGET-SUM (damp.md Lemma 1).** `target = (2d/(d+1)) · cycleSum`. Proved from
`nbrList_spec` and `dampExInt_eq_greenTail`. -/
theorem dampTarget_eq (hd : 1 ≤ d) (P : DirectedProblem V d) (n : ℕ) (v x0 : V)
    (hS : P.S.card ≤ n) (h : P.GS.Adj v x0) :
    (target (dampInst P n v) (dampStart P v x0) : ℝ) =
      2 * (d : ℝ) / ((d : ℝ) + 1) * cycleSum P.GS d v :=
  dampTarget_eq_of @dampExInt_eq_greenTail hd P n v x0 hS h

/-- **Node D-ERR (damp.md Theorem 9, step 1).** "By Lemma 1 and Theorem 8,
`|D̂ − D| ≤ ((d+1)/(2d))·((n−1)/(2n(n+1))) ≤ ¾ · 1/(2(n+1)) = 3/(8(n+1))`." Proved from
`engA_error` (Theorem 8's bound `(n−1)/√M`, `M = 4n²(n+1)²`), `dampValid`, `dampTarget_eq`. -/
theorem dampHatX_err (hd : 2 ≤ d) (P : DirectedProblem V d) (n : ℕ) (v x0 : V)
    (hS : P.S.card ≤ n) (h : P.GS.Adj v x0) :
    |(dampHatX P n v x0 : ℝ) - cycleSum P.GS d v| ≤ 3 / (8 * ((n : ℝ) + 1)) :=
  dampHatX_err_of @step_error @dampExInt_eq_greenTail hd P n v x0 hS h

/-- **Node DM-VAL-X.** The mirror of one run has the value of the run (from `engAM_val`,
`dampInstM_honest` and the value lemmas of the arithmetic). -/
theorem dampHatXM_val (P : DirectedProblem V d) (n : ℕ) (v x0 : V) :
    (dampHatXM P n v x0).val = dampHatX P n v x0 :=
  dampHatXM_val_of @engAM_val P n v x0

/-- **Node DM-TIME-OV (v1; replaces `dampQM_time_le_node`).** COMPUTABLE-SIMPLIFIED.md §3 Step 3
("`dampQM_val`, `dampQM_time_le`") and the v0 docstring of the replaced node: "The DAMP mirror runs
in time polynomial in `|vs| + |V| + n` (fixed `d`): `|vs|` adjacency tests, at most `|vs|` engine
runs …, the fold of `min` on rationals of size `≤ (n−1+d+M+size(d+1)+2)^C` (`engA_size_le`) and one
rounding." Given the engine's time bound and output size bound at the DAMP instance (exactly the
clauses of `engAM_time_le` and `engA_size_le` instantiated at `U = DSt V`, `IM = dampInstM P n v`,
`start = dampStart P v x0`, `M = dampM n`, `D = d + 1`, `nE = 1`, `cI = 3·gT V d`, with one
exponent `CA`), the whole DAMP mirror is polynomial. -/
theorem dampQM_time_of_engine (hd : 2 ≤ d) (CA : ℕ)
    (hT : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      (engAM (dampInst P n v) (dampInstM P n v).nextM (dampInstM P n v).arrM
          (dampInstM P n v).ersM (dampInstM P n v).wtM (dampInstM P n v).finM
          (dampInstM P n v).ceU (dampInstM P n v).ceX (dampM n) (dampStart P v x0)).time ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Fintype.card (DSt V) + 1 +
          (dampStart P v x0).length + Nat.size (d + 1) + 3 * gT V d + (dampInstM P n v).ceU +
          (dampInstM P n v).ceX + 2) ^ CA)
    (hB : ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v x0 : V),
      sizeQ (engA (dampInst P n v) (dampM n) (dampStart P v x0)) ≤
        ((dampInst P n v).s + (dampInst P n v).L + dampM n + Nat.size (d + 1) + 2) ^ CA) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ) (v : V)
      (vs : List V), (dampQM vs P n v).time ≤ (vs.length + Fintype.card V + n + 2) ^ C :=
  N.dampQM_time_of_engine hd CA hT hB

example : P_dampQM_time_of_engine := @dampQM_time_of_engine

end Nodes

/-! ## DAMP targets (`DampQ.lean`, verbatim) -/

section Targets

open CriticalCounting.Ising.Cost Finset

variable {d : ℕ}

/-- **DAMP-Q meets the unchanged damping specification** (frozen). -/
theorem dampSpecT_dampQ (hd : 2 ≤ d) : DampSpecT (dampQ (d := d)) :=
  dampSpecT_dampQ_of @EngA.step_error @dampExInt_eq_greenTail hd

/-- **The value of the DAMP mirror** (frozen): for a complete vertex list. -/
theorem dampQM_val (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (n : ℕ)
    (v : V) (vs : List V) (hvs : ∀ u, u ∈ vs) : (dampQM vs P n v).val = dampQ V P n v :=
  dampQM_val_of @EngA.engAM_val V P n v vs hvs

/-- **The time of the DAMP mirror** (frozen): polynomial in `|vs| + |V| + n` on every input. -/
theorem dampQM_time_le (hd : 2 ≤ d) : ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (n : ℕ) (v : V) (vs : List V),
      (dampQM vs P n v).time ≤ (vs.length + Fintype.card V + n + 2) ^ C :=
  dampQM_time_le_of EngA.engAM_time_le EngA.engA_size_le @dampQM_time_of_engine hd

end Targets

end CritFPTAS.DampQ
