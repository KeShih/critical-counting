import CritFPTAS.SCPositiveStmts
import CritFPTAS.SCPositiveBasic
import CritFPTAS.SCPositiveSplit
import CritFPTAS.SCPositiveN_ext_sup
import CritFPTAS.SCPositiveN_f5
import CritFPTAS.SCPositiveN_f3core
import CritFPTAS.SCPositiveN_nlcore
import CritFPTAS.SCPositiveN_nl_red
import CritFPTAS.SCPositiveN_u_form
import CritFPTAS.SCPositiveN_u_exc
import CritFPTAS.SCPositiveN_u_inv
import CritFPTAS.SCPositiveN_mm_sion
import CritFPTAS.SCPositiveN_minimax
import CritFPTAS.SCPositiveN_f8_bar
import CritFPTAS.SCPositiveN_f8_up
import CritFPTAS.SCPositiveN_f8_gauss
import CritFPTAS.SCPositiveN_f8
import CritFPTAS.SCPositiveN_f9_gauss
import CritFPTAS.SCPositiveN_f9_exp
import CritFPTAS.SCPositiveN_g2
import CritFPTAS.SCPositiveN_f4
import CritFPTAS.SCPositiveN_ext_dom_gen
import CritFPTAS.SCPositiveN_root_gen
import CritFPTAS.SCPositiveN_ext_dom
import CritFPTAS.SCPositiveN_query
import CritFPTAS.SCPositiveN_unroll
import CritFPTAS.SCPositiveN_cycle
import CritFPTAS.SCPositiveN_late_ker
import CritFPTAS.SCPositiveN_nl_late
import CritFPTAS.SCPositiveN_nl_early
import CritFPTAS.SCPositiveN_nl_step
import CritFPTAS.SCPositiveN_nl_cstep
import CritFPTAS.SCPositiveN_clock
import CritFPTAS.SCPositiveN_nl_zero
import CritFPTAS.SCPositiveN_nl_chain
import CritFPTAS.SCTransportFinal

/-!
# SC-POSITIVE (obligation `scpositive`): the assembly (round 1)

This file closes the obligation `scpositive` (POSITIVE = positive.md (F1)–(F10), Route B) on the
26 node proof files of the parallel proving round 1 and the six round-0 proof files
(`SCPositiveN_{ext_sup,f5,f3core,nlcore,nl_red,u_form}`). It imports only sorry-free modules:
`SCPositiveStmts`, `SCPositiveBasic`, `SCPositiveSplit`, the 32 node proof files and the root module
`SCTransportFinal` (TRANSPORT-A). It never imports `SCPositiveNodes` or `SCPositive`, which carry the
frozen `sorry`s and would duplicate every name below. Design and proof log:
`reports/SCPOSITIVE-design.md` §14, §15, §16, §17.

Contents, in order:

1. **Leaf split nodes** of `SCPositiveSplit.lean` (frozen sha256
   `0c0e53a501749a5158ececc020844b13bf370f7c04e3129c68fe2521e944eeee`) used by level-1 nodes:
   `mm_sion_node`, `f8_bar_node`, `f8_up_node`, `f8_gauss_node`, `f9_gauss_node`, each of type its
   frozen Prop form.
2. **Level-1 nodes** of `SCPositiveNodes.lean` (frozen sha256
   `551be34531ca120963b347430c0cf5dcec83d29bd40532d36f067a37ff1415bf`) that do not need (F1):
   `u_exc`, `u_inv`, `u_form`, `minimax`, `f8`, `f9_exp`, `nl_red`, each block (docstring and
   signature) copied verbatim with `sorry` replaced by its wiring.
3. A verbatim copy of `SCPositive.lean` (frozen sha256
   `b137bb438c0584c2c080481093cd10de82b4e3dc031e81dadc768cbc168e0c8e`) from
   `open Finset Walks Matrix` through `pos_U_diag_stmt` (POS-U, (F1) and its diagonal form).
4. **Level-2 and split nodes** (Prop forms of `SCPositiveStmts.lean`, frozen sha256
   `e9a9e22964456359d335e50504e05a6ef0610fe5e8a21f131a6c87571396e321`, and of `SCPositiveSplit.lean`),
   proved in topological order of the `may_assume` edges (report §14):
   `ext_dom_gen → root_gen → query, nl_step`; `ext_dom_gen → ext_dom`; `ext_sup → f5`;
   `pos_U_stmt → g2`; `unroll, g2, pos_U_stmt, pos_U_diag_stmt → cycle`; `cycle, pos_U_stmt →
   nl_early`; `unroll, late_ker → nl_late`; `nl_cstep, clock, nl_zero → nl_chain`; `f4` directly.
   Then the remaining level-1 nodes `f3_core` and `nl_core`, verbatim blocks of
   `SCPositiveNodes.lean` wired through `f3_core_proof` and `nl_core_proof`.
5. A verbatim copy of the rest of `SCPositive.lean`, from the section header `POS-LIN (F3)`
   through `pos_sq_stmt`: the targets `pos_lin`, `pos_lin_diag`, `pos_nl`, `pos_f6_case1`, `pos_f6_case2`,
   `pos_pot`, `pos_sq` and their `…_stmt` aliases.
6. **Unconditional (F6)**: `pos_f6_case1_final`, `pos_f6_case2_final` discharge the TRANSPORT-A
   interface hypotheses `TrQ5Stmt`, `TrQ2UnitStmt`, `TrQ2Q4Stmt`, `TrQ4BStmt` (verbatim copies of
   `SCTransport.q5`, `q2_unit`, `q2_q4`, `q4_bounded`; frozen `SCTransport.lean` sha256
   `b779c39c0a801dceb4d9eee3451fddf1e25b8630335ebc3cf20a62f5903c86f8`) by the proved root theorems
   of `SCTransportFinal` (same names).
7. **Statement identity**: `XStmt d = type_of% (@x d hd)` by `rfl` for every node and target.

No hypotheses remain: every node and target is sorry-free (the TRANSPORT-A hypotheses of
`pos_f6_case1/2` are kept exactly as frozen and discharged in item 6). The statement texts are
checked against the frozen files by a text comparison and by a `pp.all` comparison of the
elaborated types with those of the frozen `SCPositiveNodes`/`SCPositive` (report §17). All of this
is AI work and has not been reviewed by a person.

**Integration note (coordinator).** This module replaces `SCPositiveNodes` and `SCPositive` in the
build: never import it together with either of them (duplicate names `u_exc`, …, `pos_U`, …).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

/-! # Part 1. Leaf split nodes of `SCPositiveSplit.lean` used by level-1 nodes -/

/-- **[MM-SION]** `PosMMSionStmt` (Split:202; sub-node of [MINIMAX]). -/
theorem mm_sion_node {d : ℕ} (hd : 2 ≤ d) : PosMMSionStmt d := mm_sion_proof hd

/-- **[F8-BAR]** `PosF8BarStmt` (Split:215; sub-node of [F8]). -/
theorem f8_bar_node : PosF8BarStmt := f8_bar_proof

/-- **[F8-UP]** `PosF8UpStmt` (Split:224; sub-node of [F8]). -/
theorem f8_up_node : PosF8UpStmt := f8_up_proof

/-- **[F8-GAUSS]** `PosF8GaussStmt` (Split:241; sub-node of [F8]). -/
theorem f8_gauss_node : PosF8GaussStmt := f8_gauss_proof

/-- **[F9-GAUSS]** `PosF9GaussStmt` (Split:252; sub-node of [F9-EXP]). -/
theorem f9_gauss_node : PosF9GaussStmt := f9_gauss_proof

/-! # Part 2. Level-1 nodes of `SCPositiveNodes.lean` (verbatim blocks), wired -/

/-- **[U-EXC]** positive.md §1: "It suffices to prove it at `τ=0`. For an induced subgraph `J`
put `e_J=2Σ_l d^{-l}G_l^J D_J` … We claim `F_J(x) ≤ a_x e_J(x) ≤ 1−a_x`. … Applying the same
deletion of excursions to a general walk, allowing them also at the initial and final vertices,
proves the two bounds on `U`." (Summability: "Absolute convergence holds by the preceding bound".)
Statement: `PosUExcStmt`. -/
theorem u_exc {d : ℕ} (hd : 2 ≤ d) : PosUExcStmt d := u_exc_proof hd

/-- **[U-INV]** positive.md §1: "For edge weights `s_{xy}=r_{xy}e^{-(τ_x+τ_y)/2}` the sum of walk
matrices is the inverse of the symmetric matrix with off-diagonals `−s_{xy}/(1−s_{xy}²)` on edges and
diagonal `1+Σ_{y∼x}s_{xy}²/(1−s_{xy}²)`. To check this for a vector of sources, write `u_x` for the
total and `u_{xy}` for the total from `y` with predecessor `x`. Solve `u_{xy}=u_y−s_{xy}u_{yx}` and
substitute into `u_x=f_x+Σ_y s_{xy}u_{xy}`." Statement: `PosUInvStmt`. -/
theorem u_inv {d : ℕ} (hd : 2 ≤ d) : PosUInvStmt d := u_inv_proof hd

/-- **[U-FORM]** positive.md §1: "Thus the exact edge coefficient on `(f(x)−f(y))²` is
`s_{xy}/(1−s_{xy}²)≍1`. The remaining diagonal at `x` is `m(x)+Σ_{y∼x}(1/(d+1)−s_{xy}/(1+s_{xy}))`.
Each summand is comparable to `e(x)+e(y)+τ_x+τ_y`. For the upper bound use
`τ_y f(x)² ≤ 2τ_y f(y)²+2(f(x)−f(y))²`, and for an isolated vertex use `m=1`."
Statement: `PosUFormStmt`. -/
theorem u_form {d : ℕ} (hd : 2 ≤ d) : PosUFormStmt d := u_form_proof hd

/-- **[MINIMAX]** positive.md §3: "For any positive semidefinite matrix `B` of trace one put
`u_x=√B_{xx}`. Then `Tr(BT^⊤T) ≤ ‖Tu‖² ≤ C(Tr(BL)+max_{η≥0,‖η‖_2≤√Θ}Tr(Bη))` by `|B_{xy}|≤u_xu_y`
and the signs of the entries. Apply bilinear minimax on the two compact convex sets to obtain a
common `η` with `T^⊤T≼C(L+η)`. Use `τ=min(1,η)`. … Hence `T^⊤T≼C(L+τ)`."
Statement: `PosMinimaxStmt`. -/
theorem minimax {d : ℕ} (hd : 2 ≤ d) : PosMinimaxStmt d := minimax_proof hd (mm_sion_node hd)

/-- **[F8]** positive.md §4: "For any tuple `I=(i_1,…,i_k)` with repetitions permitted, we have
`E_μΠ_aX_{i_a}² ≤ e^{CΘ+Ck}EΠ_ag_{i_a}²`. Take the `k×k` matrix `A=(J_{i_ai_b})` … The function
`½u^⊤Au−Σ_a log u_a` on the positive orthant attains its minimum in the interior … Bound each square
by `Cu_a^{-2}exp(u_a|X_{i_a}|)`. Summing over signs and applying (F7) gives an upper bound
`e^{CΘ+Ck}Π_au_a^{-2}` … Tilt the Gaussian on the tuple by the linear functional with coefficients
`u` … Jensen after the change of measure therefore gives `log EΠ_ag_{i_a}² ≥ −Ck−2Σ_a log u_a`."
Statement: `PosF8Stmt` (generic in the law, the vector and `J`). -/
theorem f8 : PosF8Stmt := f8_proof f8_bar_node f8_up_node f8_gauss_node

/-- **[F9-EXP]** positive.md §4: "Expanding the exponential with nonnegative terms and using the
bounded norm of `J` now gives, for a small enough absolute `c>0`,
`log E_μ exp(c‖X‖²) ≤ C(Θ+Tr J)`." Statement: `PosF9ExpStmt` (generic). -/
theorem f9_exp : PosF9ExpStmt := f9_exp_proof f9_gauss_node

/-- **[NL-RED]** positive.md §5: "For `h_x>1` set those coordinates to zero in `B`, at cost at most
`2Σ_{h_x>1}h_x` in the centered log moment. Both bounds absorb this cost, finishing the proof."
Statement: `PosNLRedStmt`. -/
theorem nl_red {d : ℕ} (hd : 2 ≤ d) : PosNLRedStmt d := nl_red_proof hd

/-! # Part 3. `SCPositive.lean` (verbatim): POS-U, (F1) and its diagonal form -/

open Finset Walks Matrix

/-! ## POS-U (F1) -/

/-- **POS-U = (F1)** (positive.md §1, quoted at `PosUStmt`). Assembled from [U-EXC], [U-INV],
[U-FORM] and the proved monotonicity in `τ` (`posUl_le_zero`, "It suffices to prove it at `τ=0`").
-/
theorem pos_U {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        (∀ x y : V, Summable (fun l : ℕ => posUl G d τ l x y)) ∧
        (∀ x y : V, 0 ≤ posU G d τ x y ∧ posU G d τ x y ≤ posU G d 0 x y ∧
          posU G d 0 x y ≤ C * greenFn G d x y) ∧
        (∀ x : V, posU G d 0 x x ≤ 1 + SCPos0.posE G d x) ∧
        (∀ x y : V, posU G d τ x y = posU G d τ y x) ∧
        posM G d τ * posU G d τ = 1 ∧ posU G d τ * posM G d τ = 1 ∧
        (∀ f : V → ℝ, posQ G d τ f ≤ C * dotProduct f (posM G d τ *ᵥ f) ∧
          dotProduct f (posM G d τ *ᵥ f) ≤ C * posQ G d τ f) := by
  obtain ⟨C₁, hC₁, H₁⟩ := u_exc hd
  obtain ⟨C₂, hC₂, H₂⟩ := u_form hd
  refine ⟨max C₁ C₂, le_trans hC₁ (le_max_left _ _), fun V _ _ G _ hdeg τ hτ => ?_⟩
  obtain ⟨hs0, hUG, hdiag⟩ := H₁ V G hdeg
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hs : ∀ x y, Summable (fun l => posUl G d τ l x y) := fun x y =>
    summable_posUl_of_zero G d hτ0 (hs0 x y)
  have hinv := u_inv hd V G hdeg τ hτ0 hs
  refine ⟨hs, fun x y => ⟨posU_nonneg G d τ x y, posU_le_zero G d hτ0 (hs0 x y),
    (hUG x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (greenFn_nonneg G d x y))⟩,
    hdiag, posU_symm_of_inv G d hinv, hinv, posU_mul_posM G d hinv, fun f => ?_⟩
  obtain ⟨h1, h2⟩ := H₂ V G hdeg τ hτ f
  have hq := posQ_nonneg G d hdeg hτ0 f
  have hm : 0 ≤ dotProduct f (posM G d τ *ᵥ f) := by
    by_contra hneg
    push Not at hneg
    have : C₂ * dotProduct f (posM G d τ *ᵥ f) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)⟩

theorem pos_U_stmt {d : ℕ} (hd : 2 ≤ d) : PosUStmt d := pos_U hd

/-- The quadratic form of a matrix as a double sum. -/
lemma dot_mulVec_eq (A : Matrix V V ℝ) (f g : V → ℝ) [Fintype V] :
    dotProduct f (A *ᵥ g) = ∑ x, ∑ y, f x * A x y * g y := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- **POS-U, diagonal form** (quoted at `PosUDiagStmt`): from (F1), `Σ τ φ² ≤ posQ φ ≤ C φ^⊤Mφ`
at `φ = U^τ h`, and `h^⊤U^τh = φ^⊤Mφ`; then `h·φ ≤ (C/2)Σh²/τ + (1/(2C))Στφ²`. -/
theorem pos_U_diag {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) →
        ∀ h : V → ℝ, (∀ x, τ x = 0 → h x = 0) →
          ∑ x, ∑ y, h x * posU G d τ x y * h y ≤
            C * ∑ x, (if τ x = 0 then 0 else h x ^ 2 / τ x) := by
  obtain ⟨C, hC, H⟩ := pos_U hd
  refine ⟨C, by linarith, fun V _ _ G _ hdeg τ hτ h hsupp => ?_⟩
  obtain ⟨-, -, -, -, hinv, -, hform⟩ := H V G hdeg τ hτ
  set φ := posU G d τ *ᵥ h with hφ
  have hMφ : posM G d τ *ᵥ φ = h := by
    rw [hφ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hQ : ∑ x, ∑ y, h x * posU G d τ x y * h y = dotProduct h φ := by
    rw [hφ, dot_mulVec_eq]
  have hφφ : dotProduct φ (posM G d τ *ᵥ φ) = dotProduct h φ := by
    rw [hMφ, dotProduct_comm]
  have htau : ∑ x, τ x * φ x ^ 2 ≤ C * dotProduct h φ := by
    rw [← hφφ]; exact (sum_tau_sq_le_posQ G d hdeg φ).trans (hform φ).1
  set S := ∑ x, (if τ x = 0 then 0 else h x ^ 2 / τ x) with hS
  have hCpos : 0 < C := by linarith
  have hpt : ∀ x, h x * φ x ≤ C / 2 * (if τ x = 0 then 0 else h x ^ 2 / τ x) +
      1 / (2 * C) * (τ x * φ x ^ 2) := by
    intro x
    by_cases h0 : τ x = 0
    · rw [if_pos h0, hsupp x h0]; simp [h0]
    · rw [if_neg h0]
      have htp : 0 < τ x := lt_of_le_of_ne (hτ x).1 (Ne.symm h0)
      have key : 0 ≤ (C * h x - τ x * φ x) ^ 2 / (2 * C * τ x) := by positivity
      have e : C / 2 * (h x ^ 2 / τ x) + 1 / (2 * C) * (τ x * φ x ^ 2) - h x * φ x =
          (C * h x - τ x * φ x) ^ 2 / (2 * C * τ x) := by
        field_simp; ring
      linarith
  have hsum : dotProduct h φ ≤ C / 2 * S + 1 / (2 * C) * ∑ x, τ x * φ x ^ 2 := by
    unfold dotProduct
    calc ∑ x, h x * φ x ≤ ∑ x, (C / 2 * (if τ x = 0 then 0 else h x ^ 2 / τ x) +
          1 / (2 * C) * (τ x * φ x ^ 2)) := Finset.sum_le_sum fun x _ => hpt x
      _ = C / 2 * S + 1 / (2 * C) * ∑ x, τ x * φ x ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : 1 / (2 * C) * ∑ x, τ x * φ x ^ 2 ≤ 1 / 2 * dotProduct h φ := by
    have := mul_le_mul_of_nonneg_left htau (show (0 : ℝ) ≤ 1 / (2 * C) by positivity)
    calc 1 / (2 * C) * ∑ x, τ x * φ x ^ 2 ≤ 1 / (2 * C) * (C * dotProduct h φ) := this
      _ = 1 / 2 * dotProduct h φ := by field_simp
  rw [hQ]
  linarith

theorem pos_U_diag_stmt {d : ℕ} (hd : 2 ≤ d) : PosUDiagStmt d := pos_U_diag hd

/-! # Part 4. Level-2 and split nodes (frozen Prop forms), in topological order; then
`f3_core` and `nl_core` (verbatim blocks of `SCPositiveNodes.lean`), wired -/

/-- **[F4]** `PosF4Stmt` (Stmts:346; input of [F3-CORE], [NL-CORE]). -/
theorem f4_node {d : ℕ} (hd : 2 ≤ d) : PosF4Stmt d := f4_proof hd

/-- **[EXT-SUP]** `PosExtSupStmt` (Stmts:353; round 0). -/
theorem ext_sup_node {d : ℕ} (hd : 2 ≤ d) : PosExtSupStmt d := ext_sup_proof hd

/-- **[F5]** `PosF5Stmt` (Stmts:389; from [EXT-SUP]). -/
theorem f5_node {d : ℕ} (hd : 2 ≤ d) : PosF5Stmt d := f5_proof hd (ext_sup_node hd)

/-- **[EXT-DOM-GEN]** `PosExtDomGenStmt` (Split:134). -/
theorem ext_dom_gen_node {d : ℕ} (hd : 2 ≤ d) : PosExtDomGenStmt d := ext_dom_gen_proof hd

/-- **[ROOT-GEN]** `PosRootGenStmt` (Split:151; from [EXT-DOM-GEN]). -/
theorem root_gen_node {d : ℕ} (hd : 2 ≤ d) : PosRootGenStmt d :=
  root_gen_proof hd (ext_dom_gen_node hd)

/-- **[EXT-DOM]** `PosExtDomStmt` (Stmts:365; from [EXT-DOM-GEN]; no target uses it). -/
theorem ext_dom_node {d : ℕ} (hd : 2 ≤ d) : PosExtDomStmt d :=
  ext_dom_proof hd (ext_dom_gen_node hd)

/-- **[QUERY]** `PosQueryStmt` (Stmts:378; from [ROOT-GEN]). -/
theorem query_node {d : ℕ} (hd : 2 ≤ d) : PosQueryStmt d := query_proof hd (root_gen_node hd)

/-- **[F2]** `PosG2Stmt` (Stmts:330; from (F1)). -/
theorem g2_node {d : ℕ} (hd : 2 ≤ d) : PosG2Stmt d := g2_proof hd (pos_U_stmt hd)

/-- **[UNROLL]** `PosUnrollStmt` (Split:175). -/
theorem unroll_node {d : ℕ} (hd : 2 ≤ d) : PosUnrollStmt d := unroll_proof hd

/-- **[CYCLE]** `PosCycleStmt` (Stmts:400; from [UNROLL], (F2), (F1) and its diagonal form). -/
theorem cycle_node {d : ℕ} (hd : 2 ≤ d) : PosCycleStmt d :=
  cycle_proof hd (unroll_node hd) (g2_node hd) (pos_U_stmt hd) (pos_U_diag_stmt hd)

/-- **[LATE-KER]** `PosLateKerStmt` (Split:187). -/
theorem late_ker_node {d : ℕ} (hd : 2 ≤ d) : PosLateKerStmt d := late_ker_proof hd

/-- **[NL-LATE]** `PosNLLateStmt` (Stmts:454; from [UNROLL], [LATE-KER]). -/
theorem nl_late_node {d : ℕ} (hd : 2 ≤ d) : PosNLLateStmt d :=
  nl_late_proof hd (unroll_node hd) (late_ker_node hd)

/-- **[NL-EARLY]** `PosNLEarlyStmt` (Stmts:443; from [CYCLE], (F1)). -/
theorem nl_early_node {d : ℕ} (hd : 2 ≤ d) : PosNLEarlyStmt d :=
  nl_early_proof hd (cycle_node hd) (pos_U_stmt hd)

/-- **[NL-STEP]** `PosNLStepStmt` (Stmts:429; from [ROOT-GEN]). -/
theorem nl_step_node {d : ℕ} (hd : 2 ≤ d) : PosNLStepStmt d := nl_step_proof hd (root_gen_node hd)

/-- **[NL-CSTEP]** `PosNLCStepStmt` (Split:266). -/
theorem nl_cstep_node : PosNLCStepStmt := nl_cstep_proof

/-- **[CLOCK]** `PosClockStmt` (Split:277). -/
theorem clock_node : PosClockStmt := clock_proof

/-- **[NL-ZERO]** `PosNLZeroStmt` (Split:288). -/
theorem nl_zero_node : PosNLZeroStmt := nl_zero_proof

/-- **[NL-CHAIN]** `PosNLChainStmt` (Stmts:415; from [NL-CSTEP], [CLOCK], [NL-ZERO]). -/
theorem nl_chain_node {d : ℕ} (hd : 2 ≤ d) : PosNLChainStmt d :=
  nl_chain_proof hd nl_cstep_node clock_node nl_zero_node

/-- **[F3-CORE]** positive.md §2: "First suppose `b=|h|≤1` entrywise and tilt by `th` … Then
`u+cu³ ≤ Cb_head+(Nu^q)^{1/q}` … Consequently `𝓔(f)+Σmf²+Σf⁴ ≤ CM` (F5) … Cauchy–Schwarz with (F1)
gives … `M ≤ C(b^⊤U^τb+‖τ‖_2²)`. At a vertex query the last update has bounded derivatives, so the
spin mean changes by at most `C(b(v)+Σ_{y∼v}f(y))`. Pairing with `b` costs `CM` by (F5) and
Cauchy–Schwarz on differences across edges." (At the endpoint `t = 1` of the tilt; the slope
integration is replaced by `log E e^F ≤ E_{ν_F}F`, `logMGF_le_expect_tilt`.)
Statement: `PosF3CoreStmt`; level-2 split in `SCPositiveN_f3core.lean`. -/
theorem f3_core {d : ℕ} (hd : 2 ≤ d) : PosF3CoreStmt d := f3_core_proof hd (pos_U_stmt hd) (f4_node hd)
  (query_node hd) (f5_node hd) (cycle_node hd)

/-- **[NL-CORE]** positive.md §5 for `h ≤ 1`: "First suppose `h≤1` and put `ν=e^Bμ/E_μe^B`. … By
the entropy chain rule for the random reveal order, `log E_μe^{B−E_μB}=KL(μ‖ν) ≤ C∫_0^∞Σ_xρ_xEa_t(x)²dt`.
… Integrating proves the first estimate. Choose `τ_x=h_x^{2/3}` and use (F1) to obtain the second."
(Route B: `ρ = τ = h^{2/3}`.) Statement: `PosNLCoreStmt`; level-2 split in
`SCPositiveN_nlcore.lean`. -/
theorem nl_core {d : ℕ} (hd : 2 ≤ d) : PosNLCoreStmt d := nl_core_proof hd (pos_U_diag_stmt hd) (f4_node hd)
  (nl_chain_node hd) (nl_step_node hd) (nl_early_node hd) (nl_late_node hd)

/-! # Part 5. `SCPositive.lean` (verbatim): POS-LIN, POS-NL, POS-POT, POS-SQ -/

/-! ## POS-LIN (F3) -/

section lin

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `log E_μ e^F ≤ log E_μ e^{F'} + c` when `F ≤ F' + c` (a probability `μ`). -/
lemma logMGF_le_add (μ F F' : (V → Bool) → ℝ) (c : ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (h : ∀ σ, F σ ≤ F' σ + c) : logMGF μ F ≤ logMGF μ F' + c := by
  have hpos : ∀ F₀ : (V → Bool) → ℝ, 0 < ∑ σ, μ σ * Real.exp (F₀ σ) := by
    intro F₀
    obtain ⟨σ, hσ⟩ : ∃ σ, 0 < μ σ := by
      by_contra hcon; push Not at hcon
      have : ∑ σ, μ σ = 0 := Finset.sum_eq_zero fun σ _ => le_antisymm (hcon σ) (hμ σ)
      linarith
    exact lt_of_lt_of_le (mul_pos hσ (Real.exp_pos _))
      (Finset.single_le_sum (fun σ _ => mul_nonneg (hμ σ) (Real.exp_pos _).le) (Finset.mem_univ σ))
  unfold logMGF
  have hle : ∑ σ, μ σ * Real.exp (F σ) ≤ (∑ σ, μ σ * Real.exp (F' σ)) * Real.exp c := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h σ)) (hμ σ)
  calc Real.log (∑ σ, μ σ * Real.exp (F σ))
      ≤ Real.log ((∑ σ, μ σ * Real.exp (F' σ)) * Real.exp c) :=
        Real.log_le_log (hpos F) hle
    _ = Real.log (∑ σ, μ σ * Real.exp (F' σ)) + c := by
        rw [Real.log_mul (hpos F').ne' (Real.exp_pos c).ne', Real.log_exp]

/-- `E_ν[h^⊤(σ − E_μσ)] = Σ_x h_x (E_ν σ_x − E_μ σ_x)` for a probability `ν`. -/
lemma expect_linStat (ν : (V → Bool) → ℝ) (hν1 : ∑ σ, ν σ = 1) (lam h : V → ℝ) :
    expect ν (linStat G lam h) = ∑ x, h x * (expect ν (fun σ => spinR σ x) - hcMean G lam x) := by
  unfold expect linStat centSpin
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∑ σ, ν σ * (h x * (spinR σ x - hcMean G lam x)) =
      h x * (∑ σ, ν σ * spinR σ x) - h x * hcMean G lam x * ∑ σ, ν σ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [this, hν1]; ring

lemma linStat_add (lam h h' : V → ℝ) (σ : V → Bool) :
    linStat G lam (fun x => h x + h' x) σ = linStat G lam h σ + linStat G lam h' σ := by
  unfold linStat; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

lemma linStat_le_abs {lam : V → ℝ} (hlam : ∀ x, 0 ≤ lam x) (h : V → ℝ) (σ : V → Bool) :
    linStat G lam h σ ≤ ∑ x, |h x| := by
  unfold linStat
  refine Finset.sum_le_sum fun x _ => ?_
  calc h x * centSpin G lam σ x ≤ |h x * centSpin G lam σ x| := le_abs_self _
    _ = |h x| * |centSpin G lam σ x| := abs_mul _ _
    _ ≤ |h x| * 1 := mul_le_mul_of_nonneg_left (abs_centSpin_le G hlam σ x) (abs_nonneg _)
    _ = |h x| := mul_one _

end lin

/-- **POS-LIN = (F3)** (positive.md §2, quoted at `PosLinStmt`). Assembled from [F3-CORE], the
truncation "For general `h`, replace entries of magnitude greater than one by zero. The discarded
part costs at most `‖h‖_2² ≤ |h|^⊤U^τ|h|` in log moment, and replacing entries by zero only reduces
the positive comparison", the tilt identity (`tilt_hcMu_linStat`) and Gibbs
(`logMGF_le_expect_tilt`). -/
theorem pos_lin {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ h : V → ℝ,
          logMGF (SCProb.hcMu G lam) (linStat G lam h) ≤
            C * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|) := by
  obtain ⟨C₃, hC₃, H₃⟩ := f3_core hd
  obtain ⟨C₁, hC₁, H₁⟩ := pos_U hd
  refine ⟨C₃ + 1, by linarith, fun V _ _ G _ hdeg lam hlam τ hτ h => ?_⟩
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
  obtain ⟨hs, hU, -, -, -, -, -⟩ := H₁ V G hdeg τ hτ
  set h' : V → ℝ := fun x => if |h x| ≤ 1 then h x else 0 with hh'
  set h'' : V → ℝ := fun x => if |h x| ≤ 1 then 0 else h x with hh''
  have hsplit : ∀ σ, linStat G lam h σ = linStat G lam h' σ + linStat G lam h'' σ := by
    intro σ
    rw [← linStat_add]
    congr 1; funext x; simp only [hh', hh'']; split_ifs <;> ring
  have habs' : ∀ x, |h' x| ≤ |h x| := by
    intro x; simp only [hh']; split_ifs <;> simp [abs_nonneg]
  have hb' : ∀ x, |h' x| ≤ 1 := by
    intro x; simp only [hh']; split_ifs with hx
    · exact hx
    · simp
  -- the discarded part
  have hdisc : ∑ x, |h'' x| ≤ ∑ x, ∑ y, |h x| * posU G d τ x y * |h y| := by
    have hrow : ∀ x, |h'' x| ≤ ∑ y, |h x| * posU G d τ x y * |h y| := by
      intro x
      have hdiag : |h x| * posU G d τ x x * |h x| ≤ ∑ y, |h x| * posU G d τ x y * |h y| :=
        Finset.single_le_sum (f := fun y => |h x| * posU G d τ x y * |h y|)
          (fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hU x y).1) (abs_nonneg _))
          (Finset.mem_univ x)
      have h1 : 1 ≤ posU G d τ x x := one_le_posU_diag G d τ (hs x x)
      simp only [hh'']
      split_ifs with hx
      · simp only [abs_zero]
        exact le_trans (by positivity) hdiag
      · push Not at hx
        refine le_trans ?_ hdiag
        calc |h x| ≤ |h x| * |h x| := by nlinarith
          _ = |h x| * 1 * |h x| := by ring
          _ ≤ |h x| * posU G d τ x x * |h x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (abs_nonneg _)
    exact Finset.sum_le_sum fun x _ => hrow x
  have hmono : ∑ x, ∑ y, |h' x| * posU G d τ x y * |h' y| ≤
      ∑ x, ∑ y, |h x| * posU G d τ x y * |h y| :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul (mul_le_mul_of_nonneg_right (habs' x) (hU x y).1) (habs' y) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (hU x y).1)
  have hμ0 := hcMu_nonneg G hlam0
  have hμ1 := hcMu_sum_one G hlam0
  have step1 := logMGF_le_add (SCProb.hcMu G lam) (linStat G lam h) (linStat G lam h')
    (∑ x, |h'' x|) hμ0 hμ1 (fun σ => by rw [hsplit σ]; linarith [linStat_le_abs G hlam0 h'' σ])
  have step2 := logMGF_le_expect_tilt (SCProb.hcMu G lam) (linStat G lam h') hμ0 hμ1
  rw [tilt_hcMu_linStat G hlam0 h'] at step2
  have htilt0 : ∀ x, 0 ≤ tiltAct lam h' x := fun x => mul_nonneg (hlam0 x) (Real.exp_pos _).le
  rw [expect_linStat G _ (hcMu_sum_one G htilt0)] at step2
  have step3 := H₃ V G hdeg lam hlam τ hτ h' hb'
  have hτ2 : 0 ≤ ∑ x, τ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hQ : 0 ≤ ∑ x, ∑ y, |h x| * posU G d τ x y * |h y| :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hU x y).1) (abs_nonneg _)
  have e2 : ∑ x, h' x * (expect (SCProb.hcMu G (tiltAct lam h')) (fun σ => spinR σ x) -
      hcMean G lam x) = ∑ v, h' v * (hcMean G (tiltAct lam h') v - hcMean G lam v) := rfl
  rw [e2] at step2
  have : C₃ * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h' x| * posU G d τ x y * |h' y|) ≤
      C₃ * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₃
  nlinarith

theorem pos_lin_stmt {d : ℕ} (hd : 2 ≤ d) : PosLinStmt d := pos_lin hd

/-- **POS-LIN, diagonal form** (quoted at `PosLinDiagStmt`): `pos_lin` with `pos_U_diag` at `|h|`.
-/
theorem pos_lin_diag {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ τ : V → ℝ, (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) → ∀ h : V → ℝ, (∀ x, τ x = 0 → h x = 0) →
          logMGF (SCProb.hcMu G lam) (linStat G lam h) ≤
            C * ∑ x, (τ x ^ 2 + (if τ x = 0 then 0 else h x ^ 2 / τ x)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := pos_lin hd
  obtain ⟨C₂, hC₂, H₂⟩ := pos_U_diag hd
  refine ⟨C₁ * (1 + C₂), by positivity, fun V _ _ G _ hdeg lam hlam τ hτ h hsupp => ?_⟩
  have h1 := H₁ V G hdeg lam hlam τ hτ h
  have h2 := H₂ V G hdeg τ hτ (fun x => |h x|) (fun x hx => by simp [hsupp x hx])
  have hsq : ∀ x, (if τ x = 0 then (0 : ℝ) else |h x| ^ 2 / τ x) =
      (if τ x = 0 then 0 else h x ^ 2 / τ x) := by
    intro x; rw [sq_abs]
  simp only [hsq] at h2
  have hS : 0 ≤ ∑ x, (if τ x = 0 then (0 : ℝ) else h x ^ 2 / τ x) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (hτ x).1
  have hτ2 : 0 ≤ ∑ x, τ x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [Finset.sum_add_distrib]
  have : C₁ * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |h x| * posU G d τ x y * |h y|) ≤
      C₁ * (∑ x, τ x ^ 2 + C₂ * ∑ x, (if τ x = 0 then 0 else h x ^ 2 / τ x)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₁
  nlinarith [mul_nonneg hC₁ hτ2, mul_nonneg (mul_nonneg hC₁ hC₂) hτ2, mul_nonneg hC₁ hS]

theorem pos_lin_diag_stmt {d : ℕ} (hd : 2 ≤ d) : PosLinDiagStmt d := pos_lin_diag hd

/-! ## POS-NL ((F10)(II)) -/

/-- **POS-NL = (F10)(II)** (positive.md §5, quoted at `PosNLStmt`). Assembled from [NL-RED] and
[NL-CORE]: `truncH ≤ h` and `h ≤ h^{4/3}` for `h > 1`. -/
theorem pos_nl {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ lam : V → ℝ, IsSubcrit d lam →
        ∀ (B : (V → Bool) → ℝ) (h : V → ℝ), (∀ x, 0 ≤ h x) → IsFlipBound G lam B h →
          centLogMGF (SCProb.hcMu G lam) B ≤ C * ∑ x, h x ^ ((4 : ℝ) / 3) := by
  obtain ⟨C, hC, H⟩ := nl_core hd
  refine ⟨C + 2, by linarith, fun V _ _ G _ hdeg lam hlam B h hh hB => ?_⟩
  obtain ⟨hB', hred⟩ := nl_red hd V G lam (fun x => (hlam x).1) B h hh hB
  have htr : ∀ x, 0 ≤ truncH h x ∧ truncH h x ≤ 1 := by
    intro x; unfold truncH; split_ifs with hx
    · exact ⟨hh x, hx⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hcore := H V G hdeg lam hlam (truncB h B) (truncH h) htr hB'
  have hpow : ∀ x, truncH h x ^ ((4 : ℝ) / 3) ≤ h x ^ ((4 : ℝ) / 3) := by
    intro x
    exact Real.rpow_le_rpow (htr x).1 (by unfold truncH; split_ifs <;> simp [hh x]) (by norm_num)
  have hbig : ∑ x ∈ univ.filter (fun x => 1 < h x), h x ≤ ∑ x, h x ^ ((4 : ℝ) / 3) := by
    calc ∑ x ∈ univ.filter (fun x => 1 < h x), h x
        ≤ ∑ x ∈ univ.filter (fun x => 1 < h x), h x ^ ((4 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have h1 : 1 ≤ h x := (Finset.mem_filter.1 hx).2.le
          calc h x = h x ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ h x ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ ≤ ∑ x, h x ^ ((4 : ℝ) / 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun x _ _ => Real.rpow_nonneg (hh x) _
  have hsum : ∑ x, truncH h x ^ ((4 : ℝ) / 3) ≤ ∑ x, h x ^ ((4 : ℝ) / 3) :=
    Finset.sum_le_sum fun x _ => hpow x
  have hS : 0 ≤ ∑ x, h x ^ ((4 : ℝ) / 3) :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hh x) _
  nlinarith [mul_le_mul_of_nonneg_left hsum hC]

theorem pos_nl_stmt {d : ℕ} (hd : 2 ≤ d) : PosNLStmt d := pos_nl hd

/-! ## POS-POT (F6): the two row classes of (Q6) -/

section f6

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)

/-- `𝓔(|u|) ≤ 𝓔(u)`. -/
lemma energyP0_abs_le (u : V → ℝ) :
    SCGen.energyP0 G d (fun x => |u x|) ≤ SCGen.energyP0 G d u := by
  rw [SCGen.energyP0_eq, SCGen.energyP0_eq]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h := abs_abs_sub_abs_le_abs_sub (u x) (u y)
  have h0 : 0 ≤ |(|u x| - |u y|)| := abs_nonneg _
  calc (|u x| - |u y|) ^ 2 = |(|u x| - |u y|)| ^ 2 := (sq_abs _).symm
    _ ≤ |u x - u y| ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = (u x - u y) ^ 2 := sq_abs _

/-- `𝓔(f) ≤ 2 Σ f²` (degrees `≤ d+1`; copied from the TRANSPORT-A consumer check `energy_le_two`,
which is a scratch file). -/
lemma energyP0_le_two (hdeg : ∀ v, G.degree v ≤ d + 1) (f : V → ℝ) :
    SCGen.energyP0 G d f ≤ 2 * ∑ x, f x ^ 2 := by
  rw [SCGen.energyP0_eq]
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have e1 : ∀ x, ∑ y ∈ G.neighborFinset x, f x ^ 2 / ((d : ℝ) + 1) =
      (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) := by
    intro x; rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have e2 : ∑ x, ∑ y ∈ G.neighborFinset x, f y ^ 2 / ((d : ℝ) + 1) =
      ∑ y, (G.degree y : ℝ) * (f y ^ 2 / ((d : ℝ) + 1)) := by
    rw [SCGen.sum_nbr_swap G (fun _ y => f y ^ 2 / ((d : ℝ) + 1))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  have e3 : ∀ x, (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) ≤ f x ^ 2 := by
    intro x
    have hx : (G.degree x : ℝ) ≤ d + 1 := by exact_mod_cast hdeg x
    rw [mul_div_assoc', div_le_iff₀ hd1]
    nlinarith [sq_nonneg (f x)]
  have hpt : ∀ x y : V, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) ≤
      f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1) := by
    intro x y
    have h : (f x - f y) ^ 2 ≤ 2 * (f x ^ 2 + f y ^ 2) := by nlinarith [sq_nonneg (f x + f y)]
    calc (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1)) ≤ 2 * (f x ^ 2 + f y ^ 2) / (2 * ((d : ℝ) + 1)) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1) := by field_simp
  calc ∑ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 / (2 * ((d : ℝ) + 1))
      ≤ ∑ x, ∑ y ∈ G.neighborFinset x, (f x ^ 2 / ((d : ℝ) + 1) + f y ^ 2 / ((d : ℝ) + 1)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, f x ^ 2 / ((d : ℝ) + 1) +
          ∑ x, ∑ y ∈ G.neighborFinset x, f y ^ 2 / ((d : ℝ) + 1) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ x, (G.degree x : ℝ) * (f x ^ 2 / ((d : ℝ) + 1)) +
          ∑ y, (G.degree y : ℝ) * (f y ^ 2 / ((d : ℝ) + 1)) := by
        rw [Finset.sum_congr rfl fun x _ => e1 x, e2]
    _ ≤ ∑ x, f x ^ 2 + ∑ x, f x ^ 2 :=
        add_le_add (Finset.sum_le_sum fun x _ => e3 x) (Finset.sum_le_sum fun x _ => e3 x)
    _ = 2 * ∑ x, f x ^ 2 := by ring

/-- `Σ_x Σ_{y∼x} (f y − f x)² = 2(d+1) 𝓔(f)`. -/
lemma sum_nbr_sq_eq (f : V → ℝ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, (f y - f x) ^ 2 = 2 * ((d : ℝ) + 1) * SCGen.energyP0 G d f := by
  rw [SCGen.energyP0_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (2 : ℝ) * ((d : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma orgWt_nonneg {CK : ℝ} {R : PosRows ι V} (hR : RowsKernel G d CK R) (z : V) :
    0 ≤ orgWt R z := Finset.sum_nonneg fun i _ => (hR i).1

/-- Grouping by origin: `Σ_i w_i F(z_i) = Σ_z W(z) F(z)`. -/
lemma sum_wt_org (R : PosRows ι V) (F : V → ℝ) :
    ∑ i, R.wt i * F (R.org i) = ∑ z, orgWt R z * F z := by
  unfold orgWt
  rw [← Finset.sum_fiberwise univ R.org (fun i => R.wt i * F (R.org i))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- Shifted origins with bounded weights: `Σ_i w_i g(z'_i) ≤ C_W (d+2) Σ g` for `g ≥ 0`. -/
lemma sum_wt_sorg_le (hdeg : ∀ v, G.degree v ≤ d + 1) {CK CW : ℝ} (hCW : 0 ≤ CW) {R : PosRows ι V}
    (hR : RowsKernel G d CK R) (hW : ∀ z, orgWt R z ≤ CW) (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ i, R.wt i * g (R.sorg i) ≤ CW * ((d : ℝ) + 2) * ∑ x, g x := by
  have hpt : ∀ i, R.wt i * g (R.sorg i) ≤
      R.wt i * (g (R.org i) + ∑ y ∈ G.neighborFinset (R.org i), g y) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (hR i).1
    rcases (hR i).2.1 with h | h
    · rw [h]; linarith [Finset.sum_nonneg fun y (_ : y ∈ G.neighborFinset (R.org i)) => hg y]
    · have : g (R.sorg i) ≤ ∑ y ∈ G.neighborFinset (R.org i), g y :=
        Finset.single_le_sum (f := g) (fun y _ => hg y) ((SimpleGraph.mem_neighborFinset _ _ _).2 h)
      linarith [hg (R.org i)]
  have hW0 := orgWt_nonneg G d hR
  calc ∑ i, R.wt i * g (R.sorg i)
      ≤ ∑ i, R.wt i * (g (R.org i) + ∑ y ∈ G.neighborFinset (R.org i), g y) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = ∑ z, orgWt R z * (g z + ∑ y ∈ G.neighborFinset z, g y) :=
        sum_wt_org R (fun z => g z + ∑ y ∈ G.neighborFinset z, g y)
    _ ≤ ∑ z, CW * (g z + ∑ y ∈ G.neighborFinset z, g y) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hW z)
          (add_nonneg (hg z) (Finset.sum_nonneg fun y _ => hg y))
    _ = CW * (∑ z, g z + ∑ z, ∑ y ∈ G.neighborFinset z, g y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ CW * (∑ z, g z + ((d : ℝ) + 1) * ∑ z, g z) := by
        refine mul_le_mul_of_nonneg_left ?_ hCW
        have hsw : ∑ z, ∑ y ∈ G.neighborFinset z, g y = ∑ y, (G.degree y : ℝ) * g y := by
            rw [SCGen.sum_nbr_swap G (fun _ y => g y)]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        rw [hsw, Finset.mul_sum]
        have : ∑ y, (G.degree y : ℝ) * g y ≤ ∑ y, ((d : ℝ) + 1) * g y :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast hdeg y) (hg y)
        linarith
    _ = CW * ((d : ℝ) + 2) * ∑ x, g x := by ring

/-- `𝓔(c u) = c² 𝓔(u)`. -/
lemma energyP0_smul (c : ℝ) (u : V → ℝ) :
    SCGen.energyP0 G d (fun x => c * u x) = c ^ 2 * SCGen.energyP0 G d u := by
  rw [SCGen.energyP0_eq, SCGen.energyP0_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

end f6

/-- **The scaling step of (F6)** (positive.md §3: "Apply the bound at all positive multiples of `u`
and optimize to obtain the first inequality"): from `sX ≤ K(Θ + sE + s²Q)` for all `s > 0`,
`X ≤ 2K(E + √Θ√Q)`. -/
lemma f6_scale {X E Q Θ K : ℝ} (hK : 0 ≤ K) (hΘ : 0 ≤ Θ) (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hX : 0 ≤ X)
    (hQ0 : Q = 0 → X = 0) (h : ∀ s : ℝ, 0 < s → s * X ≤ K * (Θ + s * E + s ^ 2 * Q)) :
    X ≤ 2 * K * (E + Real.sqrt Θ * Real.sqrt Q) := by
  rcases hQ.eq_or_lt with hQ' | hQpos
  · rw [hQ0 hQ'.symm]; positivity
  rcases hΘ.eq_or_lt with hΘ' | hΘpos
  · rw [← hΘ']
    simp only [Real.sqrt_zero, zero_mul, add_zero]
    by_contra hcon
    push Not at hcon
    have hXKE : 0 < X - K * E := by nlinarith
    have hden : 0 < K * Q + 1 := by positivity
    have hs0 : 0 < (X - K * E) / (K * Q + 1) := div_pos hXKE hden
    have h0 := h _ hs0
    rw [← hΘ', zero_add] at h0
    set s := (X - K * E) / (K * Q + 1) with hs
    have h1 : X ≤ K * E + K * s * Q := by
      have : s * X ≤ s * (K * E + K * s * Q) := by nlinarith
      exact le_of_mul_le_mul_left this hs0
    have h2 : K * s * Q < X - K * E := by
      have e : K * s * Q = (X - K * E) * (K * Q / (K * Q + 1)) := by rw [hs]; field_simp
      have : K * Q / (K * Q + 1) < 1 := by rw [div_lt_one hden]; linarith
      rw [e]; nlinarith
    linarith
  · have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQpos
    have hst : 0 < Real.sqrt Θ := Real.sqrt_pos.2 hΘpos
    have hs0 : 0 < Real.sqrt Θ / Real.sqrt Q := div_pos hst hsq
    have hmain := h _ hs0
    set s := Real.sqrt Θ / Real.sqrt Q with hs
    have e1 : s ^ 2 * Q = Θ := by
      rw [hs, div_pow, Real.sq_sqrt hΘ, Real.sq_sqrt hQ]; field_simp
    have e2 : s * (Real.sqrt Θ * Real.sqrt Q) = Θ := by
      rw [hs]; field_simp; rw [Real.sq_sqrt hΘ]
    rw [e1] at hmain
    have : s * X ≤ s * (2 * K * (E + Real.sqrt Θ * Real.sqrt Q)) := by
      have hsE : 0 ≤ s * E := mul_nonneg hs0.le hE
      nlinarith [mul_nonneg hK hsE]
    exact le_of_mul_le_mul_left this hs0

/-- **(F6) from bounded weights with a (Q2) bound** (positive.md §3: "Indeed apply (Q5) to `|u|`
and (Q2) to its maximal function. The weights at any origin have bounded sum. Apply the bound at all
positive multiples of `u` and optimize to obtain the first inequality. For the second use the same
maximal inequality at exponent two with the bounded weights."). Shifted origins: the maximal
function at a neighbour costs the squared edge difference (energy of `M|u|`), the square function
at a neighbour costs bounded multiplicity. Interface: `TrQ5Stmt` (= `SCTransport.q5`). -/
lemma f6_of_weights {d : ℕ} (hq5 : TrQ5Stmt d) {CK CQ CW : ℝ} (hCK : 0 ≤ CK)
    (hCQ : 0 ≤ CQ) (hCW : 0 ≤ CW) : ∃ CT : ℝ, 0 ≤ CT ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ Θ : ℝ, 0 ≤ Θ →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : PosRows ι V), RowsKernel G d CK R →
        (∀ z, orgWt R z ≤ CW) →
        (∀ f : V → ℝ, ∑ z, orgWt R z * f z ^ 2 ≤
          CQ * (Θ + SCGen.energyP0 G d f + ∑ z, f z ^ 4)) →
          IsF6 G d CT Θ (absMat R.mat) := by
  obtain ⟨C5, hC5, H5⟩ := hq5
  have hA1 : 0 ≤ 2 * CK ^ 2 * C5 ^ 2 := by positivity
  set A1 := 2 * CK ^ 2 * C5 ^ 2 with hA1def
  set K1 := A1 * (2 * CQ * (1 + 2 * C5) + CW * (4 * ((d : ℝ) + 1) + ((d : ℝ) + 2)) * C5) with hK1
  set K2 := A1 * CW * ((d : ℝ) + 2) * (3 * C5) with hK2
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  refine ⟨max (2 * K1) K2, by positivity, fun V _ _ G _ hdeg Θ hΘ ι _ _ R hR hW hQ2 => ?_⟩
  have hT0 : ∀ i y, 0 ≤ absMat R.mat i y := fun i y => abs_nonneg _
  -- per-row bound through (Q5) domination at the kernel origin
  have hrow : ∀ (u : V → ℝ) (i : ι), rowAp (absMat R.mat) u i ^ 2 ≤ A1 * R.wt i *
      (SCTransport.maxFn G d (fun x => |u x|) (R.sorg i) ^ 2 +
        SCTransport.errFn G d (fun x => |u x|) (R.sorg i) ^ 2) := by
    intro u i
    obtain ⟨hw, -, hK⟩ := hR i
    have hdom := (H5 V G hdeg (fun x => |u x|) (fun x => abs_nonneg _)).1 (R.len i) (R.sorg i)
    set Mz := SCTransport.maxFn G d (fun x => |u x|) (R.sorg i)
    set Ez := SCTransport.errFn G d (fun x => |u x|) (R.sorg i)
    have h1 : |rowAp (absMat R.mat) u i| ≤ Real.sqrt (R.wt i) * CK *
        ∑ y, greenLen G d (R.len i) (R.sorg i) y * |u y| := by
      unfold rowAp
      calc |∑ y, absMat R.mat i y * u y| ≤ ∑ y, |absMat R.mat i y * u y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y, Real.sqrt (R.wt i) * |R.coef i y| * |u y| := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [absMat, PosRows.mat, abs_mul, abs_abs,
              abs_of_nonneg (Real.sqrt_nonneg (R.wt i))]
        _ ≤ ∑ y, Real.sqrt (R.wt i) * (CK * greenLen G d (R.len i) (R.sorg i) y) * |u y| := by
            refine Finset.sum_le_sum fun y _ => ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hK y) (Real.sqrt_nonneg _)) (abs_nonneg _)
        _ = Real.sqrt (R.wt i) * CK * ∑ y, greenLen G d (R.len i) (R.sorg i) y * |u y| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    have h2 : |rowAp (absMat R.mat) u i| ≤ Real.sqrt (R.wt i) * CK * (C5 * (Mz + Ez)) :=
      h1.trans (mul_le_mul_of_nonneg_left hdom (by positivity))
    have h3 : rowAp (absMat R.mat) u i ^ 2 ≤ (Real.sqrt (R.wt i) * CK * (C5 * (Mz + Ez))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsw : Real.sqrt (R.wt i) ^ 2 = R.wt i := Real.sq_sqrt hw
    calc rowAp (absMat R.mat) u i ^ 2 ≤ (Real.sqrt (R.wt i) * CK * (C5 * (Mz + Ez))) ^ 2 := h3
      _ = R.wt i * CK ^ 2 * C5 ^ 2 * (Mz + Ez) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hsw]; ring
      _ ≤ R.wt i * CK ^ 2 * C5 ^ 2 * (2 * (Mz ^ 2 + Ez ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [sq_nonneg (Mz - Ez)]
      _ = A1 * R.wt i * (Mz ^ 2 + Ez ^ 2) := by rw [hA1def]; ring
  -- the two sums
  have hsum1 : ∀ u : V → ℝ, ∑ i, rowAp (absMat R.mat) u i ^ 2 ≤
      K1 * (Θ + SCGen.energyP0 G d u + ∑ x, u x ^ 4) := by
    intro u
    obtain ⟨-, hE2, hen, h4, -⟩ := H5 V G hdeg (fun x => |u x|) (fun x => abs_nonneg _)
    set M := SCTransport.maxFn G d (fun x => |u x|)
    set E := SCTransport.errFn G d (fun x => |u x|)
    have hEa := energyP0_abs_le G d u
    have h4u : ∑ x, |u x| ^ 4 = ∑ x, u x ^ 4 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    have hM : ∀ i, M (R.sorg i) ^ 2 ≤ 2 * M (R.org i) ^ 2 +
        2 * ∑ z' ∈ G.neighborFinset (R.org i), (M z' - M (R.org i)) ^ 2 := by
      intro i
      have hD0 : 0 ≤ ∑ z' ∈ G.neighborFinset (R.org i), (M z' - M (R.org i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rcases (hR i).2.1 with h | h
      · rw [h]; nlinarith [sq_nonneg (M (R.org i))]
      · have hone : (M (R.sorg i) - M (R.org i)) ^ 2 ≤
            ∑ z' ∈ G.neighborFinset (R.org i), (M z' - M (R.org i)) ^ 2 :=
          Finset.single_le_sum (f := fun z' => (M z' - M (R.org i)) ^ 2)
            (fun _ _ => sq_nonneg _) ((SimpleGraph.mem_neighborFinset _ _ _).2 h)
        nlinarith [sq_nonneg (M (R.sorg i) - 2 * M (R.org i))]
    have hW0 := orgWt_nonneg G d hR
    have hsM : ∑ i, R.wt i * M (R.sorg i) ^ 2 ≤
        2 * ∑ z, orgWt R z * M z ^ 2 + 2 * CW * (2 * ((d : ℝ) + 1) * SCGen.energyP0 G d M) := by
      calc ∑ i, R.wt i * M (R.sorg i) ^ 2
          ≤ ∑ i, R.wt i * (2 * M (R.org i) ^ 2 +
              2 * ∑ z' ∈ G.neighborFinset (R.org i), (M z' - M (R.org i)) ^ 2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (hR i).1
        _ = 2 * ∑ z, orgWt R z * M z ^ 2 + 2 * ∑ z, orgWt R z *
              ∑ z' ∈ G.neighborFinset z, (M z' - M z) ^ 2 := by
            rw [← sum_wt_org R (fun z => M z ^ 2),
              ← sum_wt_org R (fun z => ∑ z' ∈ G.neighborFinset z, (M z' - M z) ^ 2),
              Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * ∑ z, orgWt R z * M z ^ 2 + 2 * (CW * ∑ z,
              ∑ z' ∈ G.neighborFinset z, (M z' - M z) ^ 2) := by
            have hD : ∑ z, orgWt R z * ∑ z' ∈ G.neighborFinset z, (M z' - M z) ^ 2 ≤
                CW * ∑ z, ∑ z' ∈ G.neighborFinset z, (M z' - M z) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hW z)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
        _ = 2 * ∑ z, orgWt R z * M z ^ 2 + 2 * CW * (2 * ((d : ℝ) + 1) * SCGen.energyP0 G d M) := by
            rw [sum_nbr_sq_eq G d M]; ring
    have hsE : ∑ i, R.wt i * E (R.sorg i) ^ 2 ≤ CW * ((d : ℝ) + 2) * ∑ x, E x ^ 2 :=
      sum_wt_sorg_le G d hdeg hCW hR hW (fun x => E x ^ 2) (fun x => sq_nonneg _)
    have hq2 := hQ2 M
    have hrows : ∑ i, rowAp (absMat R.mat) u i ^ 2 ≤
        A1 * (∑ i, R.wt i * M (R.sorg i) ^ 2 + ∑ i, R.wt i * E (R.sorg i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hrow u i).trans (le_of_eq (by ring))
    have hEu := energyP0_nonneg G d u
    have hu4 : 0 ≤ ∑ x, u x ^ 4 := Finset.sum_nonneg fun x _ => by positivity
    have hEM := energyP0_nonneg G d M
    have hEa0 := energyP0_nonneg G d (fun x => |u x|)
    -- combine
    have hfin : ∑ i, R.wt i * M (R.sorg i) ^ 2 + ∑ i, R.wt i * E (R.sorg i) ^ 2 ≤
        (2 * CQ * (1 + 2 * C5) + CW * (4 * ((d : ℝ) + 1) + ((d : ℝ) + 2)) * C5) *
          (Θ + SCGen.energyP0 G d u + ∑ x, u x ^ 4) := by
      have e1 : SCGen.energyP0 G d M ≤ C5 * SCGen.energyP0 G d u :=
        hen.trans (mul_le_mul_of_nonneg_left hEa hC5)
      have e2 : ∑ x, M x ^ 4 ≤ C5 * ∑ x, u x ^ 4 := by rw [← h4u]; exact h4
      have e3 : ∑ x, E x ^ 2 ≤ C5 * SCGen.energyP0 G d u :=
        hE2.trans (mul_le_mul_of_nonneg_left hEa hC5)
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith [mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2 * CQ + 4 * CW * ((d : ℝ) + 1) by positivity),
        mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * CQ by positivity),
        mul_le_mul_of_nonneg_left e3 (show 0 ≤ CW * ((d : ℝ) + 2) by positivity),
        mul_nonneg hCQ hΘ, mul_nonneg (mul_nonneg hCQ hC5) hΘ, mul_nonneg (mul_nonneg hCQ hC5) hEu,
        mul_nonneg (mul_nonneg hCQ hC5) hu4, mul_nonneg (mul_nonneg hCW hC5) hΘ,
        mul_nonneg (mul_nonneg hCW hC5) hu4, mul_nonneg (mul_nonneg hCW hC5) hEu,
        mul_nonneg (mul_nonneg (mul_nonneg hCW hC5) hd0) hΘ,
        mul_nonneg (mul_nonneg (mul_nonneg hCW hC5) hd0) hu4,
        mul_nonneg (mul_nonneg (mul_nonneg hCW hC5) hd0) hEu, mul_nonneg hCQ hEu,
        mul_nonneg hCQ hu4]
    calc ∑ i, rowAp (absMat R.mat) u i ^ 2
        ≤ A1 * (∑ i, R.wt i * M (R.sorg i) ^ 2 + ∑ i, R.wt i * E (R.sorg i) ^ 2) := hrows
      _ ≤ A1 * ((2 * CQ * (1 + 2 * C5) + CW * (4 * ((d : ℝ) + 1) + ((d : ℝ) + 2)) * C5) *
            (Θ + SCGen.energyP0 G d u + ∑ x, u x ^ 4)) := mul_le_mul_of_nonneg_left hfin hA1
      _ = K1 * (Θ + SCGen.energyP0 G d u + ∑ x, u x ^ 4) := by rw [hK1]; ring
  have hsum2 : ∀ u : V → ℝ, ∑ i, rowAp (absMat R.mat) u i ^ 2 ≤ K2 * ∑ x, u x ^ 2 := by
    intro u
    obtain ⟨-, hE2, -, -, h2⟩ := H5 V G hdeg (fun x => |u x|) (fun x => abs_nonneg _)
    set M := SCTransport.maxFn G d (fun x => |u x|)
    set E := SCTransport.errFn G d (fun x => |u x|)
    have hsq : ∑ x, |u x| ^ 2 = ∑ x, u x ^ 2 := Finset.sum_congr rfl fun x _ => sq_abs _
    have hsM := sum_wt_sorg_le G d hdeg hCW hR hW (fun x => M x ^ 2) (fun x => sq_nonneg _)
    have hsE := sum_wt_sorg_le G d hdeg hCW hR hW (fun x => E x ^ 2) (fun x => sq_nonneg _)
    have hEa2 : SCGen.energyP0 G d (fun x => |u x|) ≤ 2 * ∑ x, u x ^ 2 := by
      rw [← hsq]; exact energyP0_le_two G d hdeg _
    have hu2 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hrows : ∑ i, rowAp (absMat R.mat) u i ^ 2 ≤
        A1 * (∑ i, R.wt i * M (R.sorg i) ^ 2 + ∑ i, R.wt i * E (R.sorg i) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hrow u i).trans (le_of_eq (by ring))
    have hME : ∑ x, M x ^ 2 + ∑ x, E x ^ 2 ≤ 3 * C5 * ∑ x, u x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hEa2 hC5
      rw [hsq] at h2
      nlinarith
    have hcw : 0 ≤ CW * ((d : ℝ) + 2) := by positivity
    calc ∑ i, rowAp (absMat R.mat) u i ^ 2
        ≤ A1 * (∑ i, R.wt i * M (R.sorg i) ^ 2 + ∑ i, R.wt i * E (R.sorg i) ^ 2) := hrows
      _ ≤ A1 * (CW * ((d : ℝ) + 2) * (∑ x, M x ^ 2 + ∑ x, E x ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hA1; rw [mul_add]; exact add_le_add hsM hsE
      _ ≤ A1 * (CW * ((d : ℝ) + 2) * (3 * C5 * ∑ x, u x ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hME hcw) hA1
      _ = K2 * ∑ x, u x ^ 2 := by rw [hK2]; ring
  refine ⟨hT0, fun u => ?_, fun u => (hsum2 u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun x _ => sq_nonneg _))⟩
  -- scaling
  have hX0 : 0 ≤ ∑ i, rowAp (absMat R.mat) u i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ0 : ∑ x, u x ^ 4 = 0 → ∑ i, rowAp (absMat R.mat) u i ^ 2 = 0 := by
    intro hq
    have hu : ∀ x, u x = 0 := by
      intro x
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hq x
        (Finset.mem_univ x)
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.1 this
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [rowAp, hu]
  have hscale : ∀ s : ℝ, 0 < s → s * ∑ i, rowAp (absMat R.mat) u i ^ 2 ≤
      K1 * (Θ + s * SCGen.energyP0 G d u + s ^ 2 * ∑ x, u x ^ 4) := by
    intro s hs
    have h := hsum1 (fun x => Real.sqrt s * u x)
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have e1 : ∀ i, rowAp (absMat R.mat) (fun x => Real.sqrt s * u x) i =
        Real.sqrt s * rowAp (absMat R.mat) u i := by
      intro i; unfold rowAp; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    have e2 : ∑ i, rowAp (absMat R.mat) (fun x => Real.sqrt s * u x) i ^ 2 =
        s * ∑ i, rowAp (absMat R.mat) u i ^ 2 := by
      simp only [e1, mul_pow, hss, Finset.mul_sum]
    have e3 : SCGen.energyP0 G d (fun x => Real.sqrt s * u x) = s * SCGen.energyP0 G d u := by
      rw [energyP0_smul, hss]
    have e4 : ∑ x, (Real.sqrt s * u x) ^ 4 = s ^ 2 * ∑ x, u x ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hss]
    rw [e2, e3, e4] at h
    exact h
  have := f6_scale hK10 hΘ (energyP0_nonneg G d u) (Finset.sum_nonneg fun x _ => by positivity)
    hX0 hQ0 hscale
  refine this.trans ?_
  have hR0 : 0 ≤ SCGen.energyP0 G d u + Real.sqrt Θ * Real.sqrt (∑ x, u x ^ 4) :=
    add_nonneg (energyP0_nonneg G d u) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR0

/-- **(F6), case 1** (quoted at `PosF6C1Stmt`). Assembled from `f6_of_weights` with the interface
hypotheses `TrQ5Stmt` (= `SCTransport.q5`) and `TrQ2UnitStmt` (= `SCTransport.q2_unit`): the total
weight per origin is `W ≤ C₁ 1_A`, so (Q2) for `w = 1_A` applies. -/
theorem pos_f6_case1 {d : ℕ} (hd : 2 ≤ d) (hq5 : TrQ5Stmt d) (hq2u : TrQ2UnitStmt d) :
    PosF6C1Stmt d := by
  intro K C₁ CK hK hC₁ hCK
  obtain ⟨CQ, hCQ, HQ⟩ := hq2u K C₁ hK hC₁
  obtain ⟨CT, hCT, HT⟩ := f6_of_weights hq5 hCK hCQ hC₁
  refine ⟨CT, hCT, fun V _ _ G _ hdeg A ι _ _ R hR hW => ?_⟩
  have hind : ∀ z, SCTransport.ind A z ≤ 1 := fun z => by
    unfold SCTransport.ind; split_ifs <;> norm_num
  have hW' : ∀ z, orgWt R z ≤ C₁ := fun z =>
    (hW z).trans (by have := hind z; nlinarith)
  have hΘ : 0 ≤ SCTransport.thetaDy G d K A := tsum_nonneg fun k => by positivity
  exact HT V G hdeg _ hΘ ι R hR hW' (fun f => HQ V G hdeg A (orgWt R)
    (fun z => ⟨orgWt_nonneg G d hR z, hW z⟩) f)

/-- **(F6), case 2** (quoted at `PosF6C2Stmt`). Assembled from `f6_of_weights` with the interface
hypotheses `TrQ5Stmt`, `TrQ2Q4Stmt` (= `SCTransport.q2_q4`) and `TrQ4BStmt`
(= `SCTransport.q4_bounded`, "`w_R ≤ C_B/R` by the maximum principle"): the total weight per origin
is `Σ_k w_k ≤ C Σ_k 2^{-k} ≤ 2C`. -/
theorem pos_f6_case2 {d : ℕ} (hd : 2 ≤ d) (hq5 : TrQ5Stmt d) (hq2q4 : TrQ2Q4Stmt d)
    (hq4b : TrQ4BStmt d) : PosF6C2Stmt d := by
  intro K C₂ CK B hK hC₂ hCK
  obtain ⟨CQ, hCQ, HQ⟩ := hq2q4 K C₂ B hK hC₂
  obtain ⟨Cb, hCb, Hb⟩ := hq4b B
  have hCW : 0 ≤ C₂ * (Cb * K) * 2 := by positivity
  obtain ⟨CT, hCT, HT⟩ := f6_of_weights hq5 hCK hCQ hCW
  refine ⟨CT, hCT, fun V _ _ G _ hdeg c₀ h W A S ι _ _ R hR hsc hw => ?_⟩
  have hsplit : ∀ z, orgWt R z = ∑ k ∈ S, orgScWt R k z := by
    intro z
    unfold orgWt orgScWt
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun i => R.org i = z)) (t := S)
      (g := R.sc) (fun i _ => hsc i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext i; simp [Finset.mem_filter]
  have hsc0 : ∀ k z, 0 ≤ orgScWt R k z := fun k z => Finset.sum_nonneg fun i _ => (hR i).1
  have hW' : ∀ z, orgWt R z ≤ C₂ * (Cb * K) * 2 := by
    intro z
    rw [hsplit z]
    have hgeom : ∑ k ∈ S, (1 / 2 : ℝ) ^ k ≤ 2 := by
      have := (summable_geometric_two).sum_le_tsum S (fun k _ => by positivity)
      rwa [tsum_geometric_two] at this
    calc ∑ k ∈ S, orgScWt R k z ≤ ∑ k ∈ S, C₂ * (Cb * K * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k hk => (hw k hk z).trans
            (mul_le_mul_of_nonneg_left (Hb V G hdeg K c₀ h W A k z hK.le) hC₂)
      _ = C₂ * (Cb * K) * ∑ k ∈ S, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ C₂ * (Cb * K) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hΘ : 0 ≤ SCTransport.thetaDy G d K A := tsum_nonneg fun k => by positivity
  refine HT V G hdeg _ hΘ ι R hR hW' (fun f => ?_)
  have := HQ V G hdeg c₀ h W A S (fun k z => orgScWt R k z) (fun k hk z => ⟨hsc0 k z, hw k hk z⟩) f
  simpa only [← hsplit] using this

theorem pos_f6_case1_stmt {d : ℕ} (hd : 2 ≤ d) (hq5 : TrQ5Stmt d) (hq2u : TrQ2UnitStmt d) :
    PosF6C1Stmt d := pos_f6_case1 hd hq5 hq2u

theorem pos_f6_case2_stmt {d : ℕ} (hd : 2 ≤ d) (hq5 : TrQ5Stmt d) (hq2q4 : TrQ2Q4Stmt d)
    (hq4b : TrQ4BStmt d) : PosF6C2Stmt d := pos_f6_case2 hd hq5 hq2q4 hq4b

/-! ## POS-POT (F7) and POS-SQ (F9) -/

section pot

variable {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `s^⊤(T U T^⊤)s = g^⊤Ug` with `g = T^⊤s`. -/
lemma quad_rearr (s : ι → ℝ) (T : ι → V → ℝ) (U : Matrix V V ℝ) :
    ∑ i, ∑ j, s i * (∑ x, ∑ y, T i x * U x y * T j y) * s j =
      ∑ x, ∑ y, (∑ i, s i * T i x) * U x y * (∑ j, s j * T j y) := by
  have e1 : ∑ i, ∑ j, s i * (∑ x, ∑ y, T i x * U x y * T j y) * s j =
      ∑ i, ∑ j, ∑ x, ∑ y, s i * T i x * U x y * (s j * T j y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ∑ y, (∑ i, s i * T i x) * U x y * (∑ j, s j * T j y) =
      ∑ x, ∑ y, ∑ i, ∑ j, s i * T i x * U x y * (s j * T j y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [e1, e2]
  calc ∑ i, ∑ j, ∑ x, ∑ y, s i * T i x * U x y * (s j * T j y)
      = ∑ i, ∑ x, ∑ j, ∑ y, s i * T i x * U x y * (s j * T j y) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ j, ∑ y, s i * T i x * U x y * (s j * T j y) := Finset.sum_comm
    _ = ∑ x, ∑ i, ∑ y, ∑ j, s i * T i x * U x y * (s j * T j y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ i, ∑ j, s i * T i x * U x y * (s j * T j y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `𝓔(f) + Σ τ f² ≤ posQ f`. -/
lemma energy_tau_le_posQ (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (τ f : V → ℝ) :
    SCGen.energyP0 G d f + ∑ x, τ x * f x ^ 2 ≤ posQ G d τ f := by
  unfold posQ
  have : ∑ x, τ x * f x ^ 2 ≤
      ∑ x, (SCGen.degDefect G d x + SCPos0.posE' G d x + τ x) * f x ^ 2 :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
      (by linarith [degDefect_nonneg G d hdeg x, SCPos0.posE'_nonneg G d x]) (sq_nonneg _)
  linarith

end pot

/-- **POS-POT = (F7)** (positive.md §3, quoted at `PosPotStmt`). Assembled from [MINIMAX], POS-U
and POS-LIN: `‖J‖ ≤ C` from `T^⊤T ≼ C(L+τ)` and `(U^τ)^{-1} ≽ c(L+τ)` ("By (F1), `J` has bounded
norm"); the MGF from (F3) at `h = K'^⊤s` with `|h| ≤ T^⊤|s|` ("by (F3)"); the entropy half by DV
("For the latter use entropy duality and optimize over the linear test", `SCProb.dv_gibbs`). -/
theorem pos_pot {d : ℕ} (hd : 2 ≤ d) : PosPotStmt d := by
  intro CT hCT
  obtain ⟨Cm, hCm, Hm⟩ := minimax hd CT hCT
  obtain ⟨C₁, hC₁, H₁⟩ := pos_U hd
  obtain ⟨C₃, hC₃, H₃⟩ := pos_lin hd
  have hCJ0 : 0 ≤ Cm * C₁ := by positivity
  set CJ := Cm * C₁ with hCJ
  have hCent0 : 0 ≤ 4 * (C₃ * CJ + 1) * (C₃ + 1) := by positivity
  set Cent := 4 * (C₃ * CJ + 1) * (C₃ + 1) with hCent
  refine ⟨max (max CJ C₃) (max Cent Cm), by positivity,
    fun V _ _ G _ hdeg Θ hΘ ι _ _ K hF6 => ?_⟩
  obtain ⟨τ, hτ, hτ2, hTg⟩ := Hm V G hdeg Θ hΘ ι (absMat K) hF6
  obtain ⟨-, hU, -, -, hinv, -, hform⟩ := H₁ V G hdeg τ hτ
  have hτ0 : ∀ x, 0 ≤ τ x := fun x => (hτ x).1
  have hJ0 : ∀ i j, 0 ≤ jMat G d τ (absMat K) i j := fun i j =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (hU x y).1) (abs_nonneg _)
  -- the quadratic form of J
  have hJq : ∀ s : ι → ℝ, 0 ≤ ∑ i, ∑ j, s i * jMat G d τ (absMat K) i j * s j ∧
      ∑ i, ∑ j, s i * jMat G d τ (absMat K) i j * s j ≤ CJ * ∑ i, s i ^ 2 := by
    intro s
    set g : V → ℝ := fun x => ∑ i, s i * absMat K i x with hg
    set φ := posU G d τ *ᵥ g with hφ
    have hMφ : posM G d τ *ᵥ φ = g := by
      rw [hφ, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    have hq : ∑ i, ∑ j, s i * jMat G d τ (absMat K) i j * s j = dotProduct g φ := by
      unfold jMat; rw [quad_rearr, hφ, dot_mulVec_eq]
    have hφφ : dotProduct φ (posM G d τ *ᵥ φ) = dotProduct g φ := by
      rw [hMφ, dotProduct_comm]
    have hpQ : posQ G d τ φ ≤ C₁ * dotProduct g φ := by rw [← hφφ]; exact (hform φ).1
    have hQnn : 0 ≤ dotProduct g φ := by
      have h0 := posQ_nonneg G d hdeg hτ0 φ
      by_contra hneg; push Not at hneg
      have : C₁ * dotProduct g φ < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
    have hTφ : ∑ i, rowAp (absMat K) φ i ^ 2 ≤ CJ * dotProduct g φ := by
      calc ∑ i, rowAp (absMat K) φ i ^ 2
          ≤ Cm * (SCGen.energyP0 G d φ + ∑ x, τ x * φ x ^ 2) := hTg φ
        _ ≤ Cm * posQ G d τ φ :=
            mul_le_mul_of_nonneg_left (energy_tau_le_posQ G d hdeg τ φ) hCm
        _ ≤ Cm * (C₁ * dotProduct g φ) := mul_le_mul_of_nonneg_left hpQ hCm
        _ = CJ * dotProduct g φ := by rw [hCJ]; ring
    have hgφ : dotProduct g φ = ∑ i, s i * rowAp (absMat K) φ i := by
      unfold dotProduct rowAp
      simp only [hg, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ s (fun i => rowAp (absMat K) φ i)
    rw [← hgφ] at hCS
    refine ⟨hq ▸ hQnn, ?_⟩
    rw [hq]
    rcases hQnn.eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg hCJ0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · have hS0 : 0 ≤ ∑ i, s i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have : dotProduct g φ * dotProduct g φ ≤ dotProduct g φ * (CJ * ∑ i, s i ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hTφ hS0]
      exact le_of_mul_le_mul_left this hpos
  have hCmax1 : CJ ≤ max (max CJ C₃) (max Cent Cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCmax3 : C₃ ≤ max (max CJ C₃) (max Cent Cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCmaxE : Cent ≤ max (max CJ C₃) (max Cent Cm) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hCmaxm : Cm ≤ max (max CJ C₃) (max Cent Cm) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  -- the MGF bound
  have hmgf : ∀ lam : V → ℝ, IsSubcrit d lam → ∀ s : ι → ℝ,
      logMGF (SCProb.hcMu G lam) (fun σ => ∑ i, s i * rowX G lam K σ i) ≤
        C₃ * (Θ + ∑ i, ∑ j, |s i| * jMat G d τ (absMat K) i j * |s j|) := by
    intro lam hlam s
    set hh : V → ℝ := fun y => ∑ i, s i * K i y with hhh
    have hF : (fun σ => ∑ i, s i * rowX G lam K σ i) = linStat G lam hh := by
      funext σ
      unfold rowX linStat
      simp only [hhh, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hF]
    have h1 := H₃ V G hdeg lam hlam τ hτ hh
    have habs : ∀ y, |hh y| ≤ ∑ i, |s i| * absMat K i y := by
      intro y
      calc |hh y| ≤ ∑ i, |s i * K i y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |s i| * absMat K i y := by simp [absMat, abs_mul]
    have h2 : ∑ x, ∑ y, |hh x| * posU G d τ x y * |hh y| ≤
        ∑ i, ∑ j, |s i| * jMat G d τ (absMat K) i j * |s j| := by
      unfold jMat
      rw [quad_rearr]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul (mul_le_mul_of_nonneg_right (habs x) (hU x y).1) (habs y) (abs_nonneg _)
          (mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (hU x y).1)
    calc logMGF (SCProb.hcMu G lam) (linStat G lam hh)
        ≤ C₃ * (∑ x, τ x ^ 2 + ∑ x, ∑ y, |hh x| * posU G d τ x y * |hh y|) := h1
      _ ≤ C₃ * (Θ + ∑ i, ∑ j, |s i| * jMat G d τ (absMat K) i j * |s j|) :=
          mul_le_mul_of_nonneg_left (add_le_add hτ2 h2) hC₃
  refine ⟨τ, hτ, hτ2, fun g => ?_, hJ0, fun s => ⟨(hJq s).1, (hJq s).2.trans
    (mul_le_mul_of_nonneg_right hCmax1 (Finset.sum_nonneg fun i _ => sq_nonneg _))⟩,
    fun lam hlam => ⟨fun s => ?_, fun ν hν hν1 hac => ?_⟩⟩
  · exact (hTg g).trans (mul_le_mul_of_nonneg_right hCmaxm
      (add_nonneg (energyP0_nonneg G d g) (Finset.sum_nonneg fun x _ =>
        mul_nonneg (hτ0 x) (sq_nonneg _))))
  · have hq0 : 0 ≤ Θ + ∑ i, ∑ j, |s i| * jMat G d τ (absMat K) i j * |s j| :=
      add_nonneg hΘ (hJq (fun i => |s i|)).1
    exact (hmgf lam hlam s).trans (mul_le_mul_of_nonneg_right hCmax3 hq0)
  · -- entropy half
    have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
    have hμ0 := hcMu_nonneg G hlam0
    have hμ1 := hcMu_sum_one G hlam0
    set v : ι → ℝ := fun i => rowExpect G ν lam K i with hv
    have hKL : 0 ≤ SCProb.kl ν (SCProb.hcMu G lam) :=
      SCProb.kl_nonneg_of_le ν _ hν hμ0 hac (by rw [hμ1, hν1])
    have hlin : ∀ s : ι → ℝ, ∑ i, s i * v i ≤ SCProb.kl ν (SCProb.hcMu G lam) +
        C₃ * Θ + C₃ * CJ * ∑ i, s i ^ 2 := by
      intro s
      have hdv := SCProb.dv_gibbs ν (SCProb.hcMu G lam) (fun σ => ∑ i, s i * rowX G lam K σ i)
        hν hν1 hμ0 hac
      have hev : ∑ σ, ν σ * (∑ i, s i * rowX G lam K σ i) = ∑ i, s i * v i := by
        simp only [hv, rowExpect, expect, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hev] at hdv
      have hm := hmgf lam hlam s
      unfold logMGF at hm
      have hJs := (hJq (fun i => |s i|)).2
      have hsq : ∑ i, |s i| ^ 2 = ∑ i, s i ^ 2 := Finset.sum_congr rfl fun i _ => sq_abs _
      rw [hsq] at hJs
      nlinarith [mul_le_mul_of_nonneg_left hJs hC₃]
    set t : ℝ := 1 / (2 * (C₃ * CJ + 1)) with ht
    have hA : 0 < C₃ * CJ + 1 := by positivity
    have ht0 : 0 < t := by positivity
    have h1 := hlin (fun i => t * v i)
    have e1 : ∑ i, t * v i * v i = t * ∑ i, v i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (t * v i) ^ 2 = t ^ 2 * ∑ i, v i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h1
    have hV0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have htt : C₃ * CJ * t ^ 2 ≤ t / 2 := by
      have : (C₃ * CJ + 1) * t = 1 / 2 := by rw [ht]; field_simp
      nlinarith
    have h2 : t / 2 * ∑ i, v i ^ 2 ≤ SCProb.kl ν (SCProb.hcMu G lam) + C₃ * Θ := by
      nlinarith [mul_le_mul_of_nonneg_right htt hV0]
    have h3 : ∑ i, v i ^ 2 ≤ 4 * (C₃ * CJ + 1) * (SCProb.kl ν (SCProb.hcMu G lam) + C₃ * Θ) := by
      have e : 4 * (C₃ * CJ + 1) = 2 / t := by rw [ht]; field_simp; ring
      rw [e, div_mul_eq_mul_div, le_div_iff₀ ht0]
      nlinarith
    have h4 : 4 * (C₃ * CJ + 1) * (SCProb.kl ν (SCProb.hcMu G lam) + C₃ * Θ) ≤
        Cent * (Θ + SCProb.kl ν (SCProb.hcMu G lam)) := by
      rw [hCent]
      have hA4 : 0 ≤ 4 * (C₃ * CJ + 1) := by positivity
      nlinarith [mul_nonneg hA4 hKL, mul_nonneg hA4 hΘ, mul_nonneg (mul_nonneg hA4 hC₃) hKL,
        mul_nonneg (mul_nonneg hA4 hC₃) hΘ]
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right hCmaxE (add_nonneg hΘ hKL)))

theorem pos_pot_stmt {d : ℕ} (hd : 2 ≤ d) : PosPotStmt d := pos_pot hd

/-- `J = TU^τT^⊤` is symmetric (`U^τ` is symmetric). -/
lemma jMat_symm {V : Type} [Fintype V] [DecidableEq V] {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (τ : V → ℝ) (T : ι → V → ℝ)
    (hsym : ∀ x y, posU G d τ x y = posU G d τ y x) (i j : ι) :
    jMat G d τ T i j = jMat G d τ T j i := by
  unfold jMat
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hsym]; ring

/-- **POS-SQ = (F9)** (positive.md §4, quoted at `PosSqStmt`). Assembled from POS-POT (the common
`τ`, `‖J‖ ≤ C`, the MGF bound), [F8] and [F9-EXP]. -/
theorem pos_sq {d : ℕ} (hd : 2 ≤ d) : PosSqStmt d := by
  intro CT hCT
  obtain ⟨Cp, hCp, Hp⟩ := pos_pot hd CT hCT
  obtain ⟨C₁, hC₁, H₁⟩ := pos_U hd
  obtain ⟨C₈, hC₈, H₈⟩ := f8 Cp hCp
  obtain ⟨c, C₉, hc, hC₉, H₉⟩ := f9_exp C₈ Cp hC₈ hCp
  refine ⟨c, max Cp C₉, hc, by positivity, fun V _ _ G _ hdeg Θ hΘ ι _ _ K hF6 => ?_⟩
  obtain ⟨τ, hτ, hτ2, -, hJ0, hJq, hlaw⟩ := Hp V G hdeg Θ hΘ ι K hF6
  obtain ⟨-, -, -, hUsym, -, -, -⟩ := H₁ V G hdeg τ hτ
  refine ⟨τ, hτ, hτ2, fun lam hlam => ?_⟩
  have hlam0 : ∀ x, 0 ≤ lam x := fun x => (hlam x).1
  set J := jMat G d τ (absMat K) with hJ
  have hPSD : J.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact Matrix.IsHermitian.ext fun i j => by
        rw [star_trivial, hJ, jMat_symm G d τ (absMat K) hUsym]
    · have hx : star x = x := by funext i; simp
      rw [hx, dot_mulVec_eq]
      exact (hJq x).1
  have hmgf := (hlaw lam hlam).1
  have h8 := H₈ (V → Bool) (SCProb.hcMu G lam) (hcMu_nonneg G hlam0) (hcMu_sum_one G hlam0) ι
    (fun σ i => rowX G lam K σ i) J hPSD hJ0 (Cp * Θ) (mul_nonneg hCp hΘ)
    (fun s => by have := hmgf s; unfold logMGF at this; linarith)
  have h9 := H₉ (V → Bool) (SCProb.hcMu G lam) (hcMu_nonneg G hlam0) (hcMu_sum_one G hlam0) ι
    (fun σ i => rowX G lam K σ i) J hPSD (fun s => (hJq s).2) (Cp * Θ) (mul_nonneg hCp hΘ) h8
  have htr : 0 ≤ Matrix.trace J := Finset.sum_nonneg fun i _ => hJ0 i i
  calc Real.log (∑ σ, SCProb.hcMu G lam σ * Real.exp (c * ∑ i, rowX G lam K σ i ^ 2))
      ≤ Cp * Θ + C₉ * Matrix.trace J := h9
    _ ≤ max Cp C₉ * (Θ + Matrix.trace J) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left Cp C₉) hΘ,
          mul_le_mul_of_nonneg_right (le_max_right Cp C₉) htr]

theorem pos_sq_stmt {d : ℕ} (hd : 2 ≤ d) : PosSqStmt d := pos_sq hd

/-! # Part 6. Unconditional (F6): the TRANSPORT-A hypotheses discharged by the root theorems -/

/-- **(F6), case 1** (row class (Q6)(i)), unconditional: `pos_f6_case1_stmt` with the frozen
TRANSPORT-A inputs `SCTransport.q5`, `SCTransport.q2_unit` proved in the root (`SCTransportFinal`). -/
theorem pos_f6_case1_final {d : ℕ} (hd : 2 ≤ d) : PosF6C1Stmt d :=
  pos_f6_case1_stmt hd (SCTransport.q5 hd) (SCTransport.q2_unit hd)

/-- **(F6), case 2** (row class (Q6)(ii)), unconditional: `pos_f6_case2_stmt` with the frozen
TRANSPORT-A inputs `SCTransport.q5`, `SCTransport.q2_q4`, `SCTransport.q4_bounded` proved in the root
(`SCTransportFinal`). -/
theorem pos_f6_case2_final {d : ℕ} (hd : 2 ≤ d) : PosF6C2Stmt d :=
  pos_f6_case2_stmt hd (SCTransport.q5 hd) (SCTransport.q2_q4 hd) (SCTransport.q4_bounded hd)

/-! # Part 7. Statement identity with the frozen Prop forms (by `rfl`) -/

example {d : ℕ} (hd : 2 ≤ d) : PosUExcStmt d = type_of% (@u_exc d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosUInvStmt d = type_of% (@u_inv d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosUFormStmt d = type_of% (@u_form d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosF3CoreStmt d = type_of% (@f3_core d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosMinimaxStmt d = type_of% (@minimax d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLRedStmt d = type_of% (@nl_red d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLCoreStmt d = type_of% (@nl_core d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosMMSionStmt d = type_of% (@mm_sion_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosF4Stmt d = type_of% (@f4_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosExtSupStmt d = type_of% (@ext_sup_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosF5Stmt d = type_of% (@f5_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosExtDomGenStmt d = type_of% (@ext_dom_gen_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosRootGenStmt d = type_of% (@root_gen_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosExtDomStmt d = type_of% (@ext_dom_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosQueryStmt d = type_of% (@query_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosG2Stmt d = type_of% (@g2_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosUnrollStmt d = type_of% (@unroll_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosCycleStmt d = type_of% (@cycle_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosLateKerStmt d = type_of% (@late_ker_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLLateStmt d = type_of% (@nl_late_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLEarlyStmt d = type_of% (@nl_early_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLStepStmt d = type_of% (@nl_step_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLChainStmt d = type_of% (@nl_chain_node d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosUStmt d = type_of% (@pos_U d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosUDiagStmt d = type_of% (@pos_U_diag d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosLinStmt d = type_of% (@pos_lin d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosLinDiagStmt d = type_of% (@pos_lin_diag d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosNLStmt d = type_of% (@pos_nl d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosPotStmt d = type_of% (@pos_pot d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosSqStmt d = type_of% (@pos_sq d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosF6C1Stmt d = type_of% (@pos_f6_case1_final d hd) := rfl
example {d : ℕ} (hd : 2 ≤ d) : PosF6C2Stmt d = type_of% (@pos_f6_case2_final d hd) := rfl
example : PosF8Stmt = type_of% @f8 := rfl
example : PosF9ExpStmt = type_of% @f9_exp := rfl
example : PosF8BarStmt = type_of% @f8_bar_node := rfl
example : PosF8UpStmt = type_of% @f8_up_node := rfl
example : PosF8GaussStmt = type_of% @f8_gauss_node := rfl
example : PosF9GaussStmt = type_of% @f9_gauss_node := rfl
example : PosNLCStepStmt = type_of% @nl_cstep_node := rfl
example : PosClockStmt = type_of% @clock_node := rfl
example : PosNLZeroStmt = type_of% @nl_zero_node := rfl

end CritFPTAS.SCPositive
