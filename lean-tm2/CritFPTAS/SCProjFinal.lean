import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjK5Asm
import CritFPTAS.SCProjLayout
import CritFPTAS.d6phi2N_layoutT0_last_le
import CritFPTAS.SCProjN_easy
import CritFPTAS.SCProjN_blkC_omit
import CritFPTAS.SCProjN_k1_mean_zero
import CritFPTAS.SCProjN_lemmaT
import CritFPTAS.SCProjN_k1_holo
import CritFPTAS.SCProjN_k1_ofReal
import CritFPTAS.SCProjN_last_ident
import CritFPTAS.SCProjN_exp_ident
import CritFPTAS.SCProjN_k3C_omit
import CritFPTAS.SCProjN_k3_local
import CritFPTAS.SCProjN_layout_pieces_ok
import CritFPTAS.SCProjN_k4c_reach
import CritFPTAS.SCProjN_realize_bridge
import CritFPTAS.SCProjN_k4_divdiff
import CritFPTAS.SCProjN_layout_k5_short
import CritFPTAS.SCProjN_k5_chain
import CritFPTAS.SCProjN_shell_in_sand
import CritFPTAS.SCProjN_k6_mixed_block
import CritFPTAS.SCProjN_k6_first
import CritFPTAS.SCProjN_k6_term
import CritFPTAS.SCProjN_k6_switch
import CritFPTAS.SCProjN_k6_switch_term
import CritFPTAS.SCProjN_active_law

/-!
# SC-PROJECTION: final assembly

This module restates the frozen node and target statements from `SCProjNodes.lean` verbatim.
Every node is discharged by its proof in `SCProjN_*.lean`, with the three interface hypotheses
composed in topological order. The targets retain their frozen proofs. No skeleton or `*Nodes`
module is imported.
-/

noncomputable section

namespace CritFPTAS.SC.Proj

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson

variable {n : ℕ}

/-! ## Small proved facts -/

theorem pN_pos (hd : 2 ≤ n + 1) : 0 < pN n := by
  unfold pN; positivity

theorem pN_lt_one (hd : 2 ≤ n + 1) : pN n < 1 := by
  unfold pN
  have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  rw [div_lt_one (by linarith)]; linarith

theorem dpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ dpow n x := by
  unfold dpow; positivity

/-- `Y_{u,x} = (p − t)V_u + Y^t_{u,x}` (`projection.md:52`, the first term of (K3)). -/
theorem yUX_split (σu : Bool) (σ : Pos n → Bool) (t : ℝ) :
    yUX σu σ = (pN n - t) * (1 - bv σu) + yT t σu σ [] := by
  simp only [yUX, SC.Words.yInc, yT, parS, if_true, pN]
  ring

/-! ## (K1): one block -/

section K1

/-- **Node K1-MEAN** (the (K2) derivation; `projection.md:29–44`): "condition first on the incoming
vacancy and view the block as a finite Gibbs law with activities `t_s/(1−t_s)` on the shell and
critical activities above it. We construct `A_s` by requiring equality against every shell
function, with the interior terms omitted … Consequently the required coefficient at `s` in branch
`j` is the child's coefficient multiplied by (K2) … At each fixed shell assignment the remaining
difference has mean zero under the actual conditional interior law." For every shell assignment
`τ`, the block remainder `blkW` (with `A_s` = the (K2) product `blkA`) has mean zero under the
interior hard-core law at `λ_c` given `τ`. (Acceptance test: exact rationals,
`scratch/scproj/py/k1_check.out`, five block shapes, non-neutral shells; controls fail.) -/
theorem k1_mean_zero (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ s ∈ leaves (full h : PTree n), 0 < t s ∧ t s < 1) (τ : Pos n → Bool) :
    ∑ I : hcΩ (tG n) (blkFree h τ),
      hcWt (tG n) (blkFree h τ) (fun _ => lamc (n + 1)) I * blkW (𝕜 := ℝ) h t τ I.1 = 0 := by
  exact N.k1_mean_zero_proof hd h t ht τ

/-- **Node BLK-CFG** (encoding): a feasible block assignment gives a configuration of the free
interior sites ("At each fixed shell assignment … the actual conditional interior law"). -/
theorem blk_occ_cfg (h : ℕ) (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) :
    blkOcc h σ ∈ CritFPTAS.indepSets (tG n) (blkFree h σ) := by
  exact N.blk_occ_cfg h σ hσ

/-- **Node BLK-W** (encoding): the remainder at the actual interior configuration is
`(t_v − σ_v) − Σ_s A_s Y^t_{par(s),s}` (`projection.md:27`, (K1) at a vacant incoming parent). -/
theorem blkW_occ (h : ℕ) (t : Pos n → ℝ) (σ : Pos n → Bool) :
    blkW (𝕜 := ℝ) h t σ (blkOcc h σ) =
      (fullV (𝕜 := ℝ) h t - sp σ []) -
        ∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s * yT (t s) false σ s := by
  exact N.blkW_occ h t σ

/-- **Node BLK-D** (encoding; `projection.md:46`: "For `P_z` given all other spins,
`(I−P_z)h = D_z(h(1)−h(0))`, using zero when an occupied neighbor forbids a flip"): on a feasible
block assignment the hard-core residual of the free-site system is the tree residual `D_z`, and a
forced-vacant interior site has `D_z = 0`. -/
theorem blk_trD_bridge (h : ℕ) (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) (c : Pos n → ℝ) :
    ∑ z ∈ blkFree h σ, hcD (tG n) (fun _ => lamc (n + 1)) z (blkOcc h σ) * c z =
      ∑ z ∈ nodes (full h : PTree n), trD false σ z * c z := by
  exact N.blk_trD_bridge h σ hσ c

/-- **Target (K1), the shell identity** (`projection.md:27`): "There are coefficients giving the
pointwise identity on feasible assignments `Y^t_{u,v} = Σ_z c_z D_z + Σ_s A_s Y^t_{par(s),s}`" — at a
vacant incoming parent, for every block assignment and real shell probabilities in `(0,1)`, with
`A_s` the (K2) product and `c_z` the Poisson coefficient. -/
theorem k1_ident (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ s ∈ leaves (full h : PTree n), 0 < t s ∧ t s < 1)
    (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) :
    fullV (𝕜 := ℝ) h t - sp σ [] =
      ∑ z ∈ nodes (full h : PTree n), blkC (𝕜 := ℝ) h t σ z * trD false σ z +
        ∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s * yT (t s) false σ s := by
  have hlam : ∀ v ∈ blkFree h σ, 0 < (fun _ : Pos n => lamc (n + 1)) v :=
    fun _ _ => lamc_pos hd
  have hW := k1_mean_zero hd h t ht σ
  have hexp := hc_poisson_expansion (𝕜 := ℝ) (tG n) hlam (fun I => blkW (𝕜 := ℝ) h t σ I.1)
    (by simpa using hW) ⟨blkOcc h σ, blk_occ_cfg h σ hσ⟩
  have h1 : blkW (𝕜 := ℝ) h t σ (blkOcc h σ) =
      ∑ z ∈ blkFree h σ, hcD (tG n) (fun _ => lamc (n + 1)) z (blkOcc h σ) *
        blkC (𝕜 := ℝ) h t σ z := by
    simpa [blkC, poisC] using hexp
  rw [blk_trD_bridge h σ hσ, blkW_occ] at h1
  have h2 : ∑ z ∈ nodes (full h : PTree n), blkC (𝕜 := ℝ) h t σ z * trD false σ z =
      ∑ z ∈ nodes (full h : PTree n), trD false σ z * blkC (𝕜 := ℝ) h t σ z :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h2]
  linarith

/-- **Node A-OMIT** (`projection.md:28`: "`A_s` depends on the shell spins except at `s`"). -/
theorem blkA_omit {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n)
    (b : Bool) : blkA h t (Function.update τ s b) s = blkA h t τ s := by
  exact N.blkA_omit h t τ s b

/-- **Node C-OMIT** (`projection.md:28`: "The coefficients `c_z` omit the spin at `z`"). -/
theorem blkC_omit {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜) (σ : Pos n → Bool) (z : Pos n)
    (hz : z ∉ leaves (full h : PTree n)) (b : Bool) :
    blkC h t (Function.update σ z b) z = blkC h t σ z := by
  exact N.blkC_omit_proof h t σ z hz b

/-- **Node LEMMA-T (K1-REAL)** (K5-VERDICT §2.2 Lemma T, §8 item 1: "the real-range transfer bound
(Lemma T): for complete blocks with shell probabilities in `I_b` and every feasible `τ`,
`|A_s| ≤ d^{−L}∏_{h<L}φ(h,b)`, with `∀α<1 ∃L₀ (b₀)` such that this is `≤ d^{−αL}`";
`projection.md:29`: "For any `α<1` as close to one as desired, choose `L` sufficiently large, then
`b` sufficiently large … `|A_s| ≤ d^{−αL}`"; statement guard §8 item 3). -/
theorem lemmaT (hd : 2 ≤ n + 1) : LemmaTStmt n := by
  exact N.lemmaT_proof hd

/-- **Node K1-HOLO** (`projection.md:29`: "On a fixed complex neighborhood of the neutral vector of
shell probabilities, all coefficients are holomorphic with bounded derivatives through order two
and `|A_s| ≤ d^{−αL}`. Real shell probabilities lie in a smaller such neighborhood by uniform
critical scalar comparison"; `projection.md:42`: "For fixed large `L`, continuity gives the required
holomorphic bound with slack"). Order `α → L → (r, M) → b₀` (PARAMS-SC U-5: "'b after L' is needed
only for the complex polydisc"). The polydisc is the sup-norm ball in shell coordinates. -/
theorem k1_holo (hd : 2 ≤ n + 1) :
    ∀ α : ℝ, α < 1 → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧
      (∀ (τ : Pos n → Bool) (s : Pos n),
        DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s)
          (Metric.ball (neut n L) r) ∧
        (∀ x ∈ Metric.ball (neut n L) r, ‖blkA (𝕜 := ℂ) L (extV x) τ s‖ ≤ dpow n (α * L)) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkA (𝕜 := ℂ) L (extV x) τ s) x‖ ≤ M) ∧
      (∀ (σ : Pos n → Bool) (z : Pos n),
        DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z)
          (Metric.ball (neut n L) r) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => blkC (𝕜 := ℂ) L (extV x) σ z) x‖ ≤ M) ∧
      (DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
          (Metric.ball (neut n L) r) ∧
        ∀ k : ℕ, k ≤ 2 → ∀ x ∈ Metric.ball (neut n L) r,
          ‖iteratedFDeriv ℂ k (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x)) x‖ ≤ M) ∧
      ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ y ∈ SCAng.sandI (n + 1) b,
        ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2 := by
  exact N.k1_holo_proof hd (lemmaT hd)

/-- **Node K1-REAL-PART** (`projection.md:29`, the coefficients of the real identity are the
restrictions of the holomorphic ones; shortening §2: "This defines an extension of the numerical
terms selected from the real identity"). -/
theorem k1_ofReal (h : ℕ) (t : Pos n → ℝ) :
    fullV (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) = (fullV (𝕜 := ℝ) h t : ℂ) ∧
    (∀ (τ : Pos n → Bool) (s : Pos n),
      blkA (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) τ s = (blkA (𝕜 := ℝ) h t τ s : ℂ)) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      blkC (𝕜 := ℂ) h (fun γ => (t γ : ℂ)) σ z = (blkC (𝕜 := ℝ) h t σ z : ℂ)) := by
  exact N.k1_ofReal_proof h t

/-- **Node LAST** (`projection.md:46`: "In a last piece use the interior calculation directly with
the true pins and no output transfers"): `t_v − σ_v = Σ_z c_z D_z` at a vacant incoming parent, with
the Poisson coefficients of the last piece. -/
theorem last_ident (hd : 2 ≤ n + 1) (s : PTree n) (σ : Pos n → Bool) (hσ : TFeas s false σ) :
    Bridge.val s (sp σ) - sp σ [] = ∑ z ∈ nodes s, lastC s σ z * trD false σ z := by
  exact N.last_ident_proof hd s σ hσ

end K1

/-! ## (K3), (K4): the expansion along the actual tree -/

section K3

/-- **Node EXP-IDENT** (concatenation; `projection.md:50–52`: "Concatenate (K1). If the block below a
shell site is opened, its new expansion includes the indicated incoming vacancy exactly as in (K1)
… `Y_{u,x}=(p−t_x)V_u+Σ_z C_z D_z`. The sum runs over the interior"; with an override,
`projection.md:70–72`: "Compute a new expansion with `t_a=p`, terminating the shell innovation at
the **actual spin** `σ_a`. Recalculate all probabilities and coefficients above `a` … With `Q_a`
the product of transfers to `a`"). For every piece structure with complete regular blocks
(`PiecesOK`), every feasible assignment, and an optional override at a shell site reached through
regular blocks. -/
theorem exp_ident (hd : 2 ≤ n + 1) {L : ℕ} (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (hok : PiecesOK L T isReg) (σu : Bool) (σ : Pos n → Bool) (hσ : TFeas T σu σ)
    (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → Reach L isReg a ∧ 0 < pa ∧ pa < 1) :
    yT (tf T σ ov []) σu σ [] =
      ∑ z ∈ nodes T, k3C L T isReg ov σu σ z * trD σu σ z +
        (match ov with
          | none => 0
          | some (a, pa) => k3Q L T isReg ov σu σ a * yT pa σu σ a) := by
  exact N.exp_ident_proof hd hL T isReg hok σu σ hσ ov hov

/-- **Node K3-OMIT** (`projection.md:50`: "It omits `σ_z`, since all earlier blocks are above `z` or
omit their selected shell site"). -/
theorem k3C_omit (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T) (b : Bool) :
    k3C L T isReg ov σu (Function.update σ z b) z = k3C L T isReg ov σu σ z := by
  exact N.k3C_omit_proof L T isReg ov σu σ z hz b

/-- **Node K3-LOCAL** (`projection.md:50`: "Apart from the pins of the tree, its spin arguments are
inside a fixed block neighborhood of that route including the incoming parent"; §4 "declared
arguments"). -/
theorem k3_local (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ σ' : Pos n → Bool) (z : Pos n) (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ)
    (hnb : ∀ γ ∈ k3Nb L T isReg z, σ γ = σ' γ) :
    k3C L T isReg ov σu σ z = k3C L T isReg ov σu σ' z := by
  exact N.k3_local_proof L T isReg ov σu σ σ' z hpin hnb

/-- **Node K3-OCC** (`projection.md:12`: "the whole expansion at an occupied issuing pivot
vanishes"; `projection.md:46`: "At an occupied incoming parent use zero for all coefficients"). -/
theorem k3C_occ_zero (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) (z : Pos n) : k3C L T isReg ov true σ z = 0 := by
  exact N.k3C_occ_zero L T isReg ov σ z

/-- **Node LAYOUT-PIECES** (REALIZE-LAYOUT, tree side; LAYOUT L2/L3/L5, `regular_after_short_prom`):
on the actual tree (shortened at admissible stops, then promoted) every regular root of the inherited
layout of `T⁰` has a complete block with interior shell children ("Unchanged blocks retain their full
shells with at least `b` levels below, even after the one-step promotions", `shortening.md:13`). -/
theorem layout_pieces_ok {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) :
    PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped) := by
  exact layout_pieces_ok_proof hL hb T0 stopped hstop st

/-- **Node K4-REACH** (LAYOUT L6 (c): "`c_0…c_{l_a/L}` all regular, so `a` is an interior shell site
and never promoted"; `projection.md:70`: "Otherwise the successor chain reaches `a` through regular
blocks"): in case (c) of the ONE case list, `a` is reached through regular roots of the inherited
layout. -/
theorem k4c_reach {L b Bbuf : ℕ} (hL : 1 ≤ L) {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) :
    Reach L (isRegOf L b T0 stopped) (k4a L Bbuf ω g J) := by
  exact N.k4c_reach_proof hL hc

/-- **Target (K3)** on the actual tree (`projection.md:52`): `Y_{u,x} = (p−t_x)V_u + Σ_z C_z D_z`,
pointwise on feasible assignments, for every `T⁰`, admissible stops and status table. -/
theorem k3 (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) (σu : Bool)
    (σ : Pos n → Bool) (hσ : TFeas (actT b T0 stopped st) σu σ) :
    yUX σu σ = (pN n - tv (actT b T0 stopped st) σ []) * (1 - bv σu) +
      ∑ z ∈ nodes (actT b T0 stopped st),
        k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z * trD σu σ z := by
  have he := exp_ident hd hL (actT b T0 stopped st) (isRegOf L b T0 stopped)
    (layout_pieces_ok hL hb T0 stopped hstop st) σu σ hσ none (fun _ _ h => by cases h)
  simp only [tf, add_zero] at he
  rw [yUX_split σu σ (tv (actT b T0 stopped st) σ []), he]

/-- **Target (K4)** (`projection.md:66–75`): `Y_{u,x} = (p−t_x)V_u + U + Σ_{z∉I[a]} Ĉ_z D_z` in the
switch case, (K3) unchanged with `U = 0` in cases (b), (d), and no residuals in case (a), by the ONE
case list `k4case2`. Pointwise on feasible assignments. -/
theorem k4 (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (ω : ℝ) (g : ℕ)
    (T0 : PTree n) (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    (J : ℕ → Fin (n + 1)) (σu : Bool) (σ : Pos n → Bool)
    (hσ : TFeas (actT b T0 stopped st) σu σ) :
    yUX σu σ = (pN n - tv (actT b T0 stopped st) σ []) * (1 - bv σu) +
      k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
        (isRegOf L b T0 stopped) σu σ +
      ∑ z ∈ nodes (actT b T0 stopped st),
        k4C L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
          (isRegOf L b T0 stopped) σu σ z * trD σu σ z := by
  have hK3 := k3 hd hL hb T0 stopped hstop st σu σ hσ
  cases hcase : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | a =>
      simp only [k4U, k4C, hcase, zero_mul, Finset.sum_const_zero, add_zero]
      exact yUX_split σu σ _
  | b => simpa only [k4U, k4C, hcase, add_zero] using hK3
  | d => simpa only [k4U, k4C, hcase, add_zero] using hK3
  | c =>
      simp only [k4U, k4C, hcase]
      have he := exp_ident hd hL (actT b T0 stopped st) (isRegOf L b T0 stopped)
        (layout_pieces_ok hL hb T0 stopped hstop st) σu σ hσ
        (some (k4a L Bbuf ω g J, pN n))
        (fun a pa h => by
          cases h
          exact ⟨k4c_reach hL hcase, pN_pos hd, pN_lt_one hd⟩)
      simp only [tf] at he
      rw [yUX_split σu σ (tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []), he]
      simp only [yT, parS, if_true]
      ring

/-- **Node REALIZE-BRIDGE** (REALIZE-LAYOUT, graph side; `projection.md:7, 12`; PROBE3-SYNTHESIS
§3.2 rank 3: "`D_z` is the full-graph heat-bath residual on induced trees"): the pulled-back spins of
a hard-core configuration of the law graph are feasible on the tree, and at a vacant issuing pivot
the tree residual `trD` is the graph residual `D_z = σ_z − λ_c/(1+λ_c)∏_{w∼z}V_w`. -/
theorem realize_bridge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (T : PTree n) (R : Realize G u T) (ω : Finset V)
    (hω : ω ∈ CritFPTAS.indepSets G univ) :
    TFeas T (decide (u ∈ ω)) (pullS R.lab ω) ∧
      ∀ z ∈ nodes T, ∀ v, R.lab z = some v → u ∉ ω →
        trD (decide (u ∈ ω)) (pullS R.lab ω) z = hcD G (fun _ => lamc (n + 1)) v ω := by
  exact N.realize_bridge_proof G u T R ω hω

/-- **Target (K3), graph form** (the form SC-LEVELS (N7)/(N8) consumes: "`D_z` the single-site
residual of (K3)" on the law graph). -/
theorem k3_graph (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {V : Type} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    (R : Realize G u (actT b T0 stopped st)) (ω : Finset V)
    (hω : ω ∈ CritFPTAS.indepSets G univ) :
    yUX (decide (u ∈ ω)) (pullS R.lab ω) =
      (pN n - tv (actT b T0 stopped st) (pullS R.lab ω) []) * (1 - bv (decide (u ∈ ω))) +
        ∑ z ∈ nodes (actT b T0 stopped st),
          k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none (decide (u ∈ ω))
              (pullS R.lab ω) z *
            (match R.lab z with
              | some v => hcD G (fun _ => lamc (n + 1)) v ω
              | none => 0) := by
  obtain ⟨hF, hD⟩ := realize_bridge G u _ R ω hω
  rw [k3 hd hL hb T0 stopped hstop st _ _ hF]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (R.node_some z hz)
  rw [hv]
  by_cases hu : u ∈ ω
  · simp only [hu, decide_true, k3C_occ_zero, zero_mul]
  · simp only [hD z hz v hv hu]

/-- **Node K4-DIVDIFF** (`stops.md:69–71`: "`t_x−t̂_x` in (K4) factors into `t_a−p` times successive
divided differences on the chain … with side input multiplier `c=λ∏(1−t_side)` and chain inputs
`v,v̂`, each divided difference is `−c/([1+c(1−v)][1+c(1−v̂)])`"). Exact, for any tree whose chain
vertices above `a` are interior, at any artificial value `pa ≤ 1` (source: `t_a = p`). Repaired 12-25. -/
theorem k4_divdiff (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ) (pa : ℝ)
    (hpa : pa ≤ 1) (hnode : ∀ k < l, Phi.K4.chainPath J k ∈ nodes T) :
    tv T σ [] - tvO T σ (Phi.K4.chainPath J l) pa [] =
      (tv T σ (Phi.K4.chainPath J l) - pa) *
        ∏ k ∈ range l,
          (-(lamc (n + 1) * ∏ i ∈ univ.erase (J k), (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
            ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
              (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1)))))) := by
  exact N.k4_divdiff_proof T σ J l pa hpa hnode

end K3

/-! ## (K5) -/

section K5

/-- **Node LAYOUT-K5-SHORT** (LAYOUT-VERDICT N2: "The multi-block version restricts `Short` to the
subtrees at unstopped chain roots"; §6.1 LAYOUT-K5 "plus the post-shortening version (N2): Short then
Prom, b levels at sides and the bottom, chain roots unstopped. Base it on `post_short_side` and a
`Short` restriction lemma"): the post-shortening form of the promoted `layout_k5_bridge`. -/
theorem layout_k5_short (hd : 2 ≤ n + 1) {L b m : ℕ} (hL : 1 ≤ L) (hm : 0 < m) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    (J : ℕ → Fin (n + 1))
    (hreg : ∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ IsRegular L b s)
    (hns : ∀ j < m, stopped (K5.node J (j * L)) = false) (σ : Pos n → Bool) :
    (∀ k < m * L, tv (actT b T0 stopped st) σ (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => tv (actT b T0 stopped st) σ (K5.node J k ++ [i]))) ∧
      (∀ k < m * L, ∀ i, i ≠ J k →
        SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J k ++ [i] ++ δ))) ∧
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J (m * L) ++ δ)) := by
  exact N.layout_k5_short_proof hd hL hm T0 stopped hstop st J hreg hns σ

/-- **Node K5-CHAIN** (K5-VERDICT §2.2 Lemma C, FORMAL as `K5.k5_tree_chain_hat`; R1: "By the exact
telescoping `t_x − t̂_x = (t_a − p)∏δ_k` … `|t_x − t̂_x| ≤ |I_b|d^{−αl}` once the blocks are chosen
after `α`"): in case (c), `|t_x − t̂_x| ≤ (C/√b) d^{−α l_a}`. -/
theorem k5_chain (hd : 2 ≤ n + 1) :
    ∀ α : ℝ, α < 1 → ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧ 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (L Bbuf : ℕ), 1 ≤ L → ∀ (ω : ℝ) (g : ℕ) (T0 : PTree n) (stopped : Pos n → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (J : ℕ → Fin (n + 1)) (σ : Pos n → Bool),
        Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        |tv (actT b T0 stopped st) σ [] -
            tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []| ≤
          C / Real.sqrt b * dpow n (α * (la L (lamK ω g Bbuf) : ℝ)) := by
  exact N.k5_chain_proof (fun hd {L b m} hL hm T0 stopped hstop st J hreg hns σ =>
    layout_k5_short hd hL hm T0 stopped hstop st J hreg hns σ) hd

/-- **Node SHELL-SAND** (K5-VERDICT §2.2 Lemma S: "Replacing one value by `p` keeps the conclusion,
since `p ∈` every `I_k`"; Lemma T: "This bound is needed only at real shell probabilities. The
hatted ones are real and in `I_b` by Lemma S"): in case (c) every shell probability of a chain
block, hatted, lies in `I_b`. -/
theorem shell_in_sand (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {ω : ℝ} {g : ℕ}
    {T0 : PTree n} {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    {J : ℕ → Fin (n + 1)}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) (σ : Pos n → Bool) :
    ∀ k < la L (lamK ω g Bbuf) / L, ∀ s ∈ leaves (full L : PTree n),
      tf (actT b T0 stopped st) σ (some (k4a L Bbuf ω g J, pN n)) (Phi.K4.chainPath J (k * L) ++ s) ∈
        SCAng.sandI (n + 1) b := by
  exact N.shell_in_sand_proof hd hL hb hstop st hc σ

/-- **Node Q-PROD** (`projection.md:72`: "With `Q_a` the product of transfers to `a`"). -/
theorem k3Q_prod (L : ℕ) (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (a : Pos n) (m : ℕ)
    (hm : a.length = m * L) (hreg : ∀ k < m, isReg (a.take (k * L)) = true) :
    k3Q L T isReg ov σu σ a =
      ∏ k ∈ range m, bA L T ov σu σ (a.take (k * L)) ((a.take ((k + 1) * L)).drop (k * L)) := by
  exact N.k3Q_prod L hL T isReg ov σu σ a m hm hreg

/-- The (K4) boundary depth is a multiple of `L` (definition of `la`). -/
theorem la_dvd (L : ℕ) (lam : ℝ) : la L lam = L * ⌊(lam - 1) / L⌋₊ := rfl

/-- Case (c) has a positive boundary (root `k4case2_pos`). -/
theorem k4c_pos {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n} {J : ℕ → Fin (n + 1)}
    {stopped : Pos n → Prop} (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J stopped = .c) :
    la L (lamK ω g Bbuf) ≠ 0 :=
  Phi.K4.k4case2_pos (by rw [hc]; decide)

/-- Case (a) is exactly a zero boundary (definition of `k4case2`). -/
theorem k4a_zero {L b Bbuf : ℕ} {ω : ℝ} {g : ℕ} {T0 : PTree n} {J : ℕ → Fin (n + 1)}
    {stopped : Pos n → Prop} (ha : Phi.K4.k4case2 L b Bbuf ω g T0 J stopped = .a) :
    la L (lamK ω g Bbuf) = 0 := by
  by_contra h
  unfold Phi.K4.k4case2 at ha
  simp only [h, if_false] at ha
  split_ifs at ha

/-- `|yT| ≤ 1` for a probability in `[0,1]`. -/
theorem abs_yT_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (σu : Bool) (σ : Pos n → Bool) (γ : Pos n) :
    |yT t σu σ γ| ≤ 1 := by
  unfold yT sp bv
  rw [abs_le]
  split_ifs <;> constructor <;> nlinarith

/-- The (K5) arithmetic (K5-VERDICT §2.3): `d^{-α l} ≤ d^{L+4B+5} d^{-α(1-ω)g}` when `l` is the last
boundary, and `1 ≤ d^{L+4B+5} d^{-α(1-ω)g}` in the bounded case. -/
theorem k5_arith (hd : 2 ≤ n + 1) {α ω : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {L Bbuf : ℕ} (l : ℝ)
    (hl0 : 0 ≤ l) (g : ℕ) (hlast : (1 - ω) * g - 4 * Bbuf - 4 < 1 + (l + L)) :
    dpow n (α * l) ≤ ((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α * (1 - ω) * g) := by
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have h1 := K5.rpow_shift_le (d := n + 1) hd hα0 (ω := ω) (g := (g : ℝ)) (B := (Bbuf : ℝ))
    (L := (L : ℝ)) (l := l) hlast
  unfold dpow
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hd1
  push_cast
  have : 0 ≤ (4 * (Bbuf : ℝ) + 5 + L) := by positivity
  nlinarith

/-- **Target (K5)** (`projection.md:76`: "For every fixed `α<1` the parameters can be chosen with
`|U| ≤ C_α d^{−α(1−ω)g}`"; K5-VERDICT §0, §8 item 3: "∀α<1 ∃L₀ ∃b₀ ∀L≥L₀ ∀b≥b₀", `C_α =
2d^{L+4B+5}` "independent of `ω` and `g`"; "It holds pointwise and uniformly in `g, ω, n`, the
graph, the pins, the statuses, the cap, the layout and the stretch geometry"). -/
theorem k5 (hd : 2 ≤ n + 1) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∀ (Bbuf : ℕ) (ω : ℝ), 0 ≤ ω → ω < 1 → ∀ (g : ℕ) (T0 : PTree n) (stopped : Pos n → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (J : ℕ → Fin (n + 1)) (σu : Bool)
        (σ : Pos n → Bool),
        |k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
            (isRegOf L b T0 stopped) σu σ| ≤
          CK5 n L Bbuf * dpow n (α * (1 - ω) * g) := by
  intro α hα
  -- work at α' = max α (1/2) ∈ [1/2, 1)
  obtain ⟨α', hα'1, hα'0, hαα'⟩ : ∃ α' : ℝ, α' < 1 ∧ 0 ≤ α' ∧ α ≤ α' :=
    ⟨max α (1 / 2), max_lt hα (by norm_num), le_trans (by norm_num) (le_max_right α (1 / 2)),
      le_max_left _ _⟩
  obtain ⟨C, b₁, hC, hb₁, hchain⟩ := k5_chain hd α' hα'1
  obtain ⟨L₀, b₂, hL₀, hb₂, hT⟩ := lemmaT hd α' hα'1
  refine ⟨L₀, max (max b₁ b₂) (max (⌈C ^ 2⌉₊ + 1) 2), hL₀,
    le_trans (le_max_right _ _) (le_max_right _ _),
    fun L hL b hb Bbuf ω hω0 hω1 g T0 stopped hstop st J σu σ => ?_⟩
  have hb1 : b₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb2 : b₂ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb3 : ⌈C ^ 2⌉₊ + 1 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbpos : 1 ≤ b := le_trans hb₁ hb1
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  have hd1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  -- the target exponent is weaker at α than at α'
  have hmono : dpow n (α' * (1 - ω) * g) ≤ dpow n (α * (1 - ω) * g) := by
    unfold dpow
    apply Real.rpow_le_rpow_of_exponent_le hd1
    have : 0 ≤ (1 - ω) * (g : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg g)
    nlinarith
  have hCK : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) := by positivity
  have hP : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α' * (1 - ω) * g) :=
    mul_nonneg hCK (dpow_nonneg _ _)
  suffices H : |k4U L b Bbuf ω g T0 J (fun p => stopped p = true) (actT b T0 stopped st)
      (isRegOf L b T0 stopped) σu σ| ≤
      2 * (((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α' * (1 - ω) * g)) by
    refine H.trans ?_
    unfold CK5
    calc 2 * (((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α' * (1 - ω) * g))
        ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α * (1 - ω) * g)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono hCK) (by norm_num)
      _ = 2 * ((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α * (1 - ω) * g) := by ring
  have hvu : |1 - bv σu| ≤ 1 := by unfold bv; split_ifs <;> norm_num
  have hlamdef : lamK ω g Bbuf = (1 - ω) * g - 4 * Bbuf - 4 := rfl
  cases hcase : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | b => simp only [k4U, hcase, abs_zero]; linarith
  | d => simp only [k4U, hcase, abs_zero]; linarith
  | a =>
      simp only [k4U, hcase]
      have hla := k4a_zero hcase
      have hm01 := Bridge.occ_mem hd (actT b T0 stopped st) (σ := sp σ)
        (fun γ => by unfold sp bv; split_ifs <;> norm_num) []
      have hU : |yT (tv (actT b T0 stopped st) σ []) σu σ []| ≤ 1 :=
        abs_yT_le hm01.1 hm01.2 σu σ []
      have hlast : (1 - ω) * g - 4 * Bbuf - 4 < 1 + ((0 : ℝ) + L) := by
        by_cases hlam : 1 ≤ lamK ω g Bbuf
        · have h2 := (la_spec hL1 hlam).2
          have h0 : ⌊(lamK ω g Bbuf - 1) / L⌋₊ = 0 := by
            have := hla; unfold la at this
            rcases Nat.mul_eq_zero.1 this with h | h
            · omega
            · exact h
          rw [h0] at h2
          simp only [CharP.cast_eq_zero, zero_add, mul_one] at h2
          linarith
        · have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          linarith
      have h1 := k5_arith hd hα'0 hα'1.le (L := L) (Bbuf := Bbuf) 0 le_rfl g hlast
      have h0 : dpow n (α' * 0) = 1 := by simp [dpow]
      rw [h0] at h1
      linarith
  | c =>
      simp only [k4U, hcase]
      have hlA := k4c_pos hcase
      have hch := hchain b hb1 L Bbuf hL1 ω g T0 stopped hstop st J σ hcase
      have hsq : C / Real.sqrt b ≤ 1 := by
        have hC2 : C ^ 2 ≤ (b : ℝ) := by
          have h1 := Nat.le_ceil (C ^ 2)
          have h2 : ((⌈C ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb3
          push_cast at h2
          linarith
        have hsb : C ≤ Real.sqrt b := by
          rw [show C = Real.sqrt (C ^ 2) by rw [Real.sqrt_sq hC]]
          exact Real.sqrt_le_sqrt hC2
        have hbpos' : 0 < Real.sqrt b := Real.sqrt_pos.2 (by exact_mod_cast hbpos)
        rw [div_le_one hbpos']; exact hsb
      obtain ⟨m, hm1, hma, hmreg⟩ := k4c_reach hL1 hcase
      have hlen : (k4a L Bbuf ω g J).length = la L (lamK ω g Bbuf) := by
        simp only [k4a, Phi.K4.chainPath, List.length_map, List.length_range]
      have hmL : m = la L (lamK ω g Bbuf) / L := by
        rw [hlen] at hma; rw [hma, Nat.mul_div_cancel _ (by omega)]
      have hlAm : (la L (lamK ω g Bbuf) : ℝ) = (m : ℝ) * L := by
        rw [← hlen, hma]; push_cast; ring
      have hQ : |k3Q L (actT b T0 stopped st) (isRegOf L b T0 stopped)
          (some (k4a L Bbuf ω g J, pN n)) σu σ (k4a L Bbuf ω g J)| ≤
          dpow n (α' * (la L (lamK ω g Bbuf) : ℝ)) := by
        rw [k3Q_prod L hL1 (actT b T0 stopped st) _ _ σu σ _ m hma hmreg, abs_prod]
        calc ∏ k ∈ range m, |bA L (actT b T0 stopped st) (some (k4a L Bbuf ω g J, pN n)) σu σ
                ((k4a L Bbuf ω g J).take (k * L))
                (((k4a L Bbuf ω g J).take ((k + 1) * L)).drop (k * L))|
            ≤ ∏ _k ∈ range m, dpow n (α' * L) := by
              apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              intro k hk
              have hk' : k < la L (lamK ω g Bbuf) / L := by
                rw [← hmL]; exact Finset.mem_range.1 hk
              have hkL : k * L ≤ la L (lamK ω g Bbuf) := by
                rw [← hlen, hma]
                exact Nat.mul_le_mul_right L (Finset.mem_range.1 hk).le
              have htake : (k4a L Bbuf ω g J).take (k * L) = Phi.K4.chainPath J (k * L) := by
                simp only [k4a, Phi.K4.chainPath]
                rw [← List.map_take, List.take_range, min_eq_left hkL]
              unfold bA
              split_ifs
              · rw [abs_zero]; exact dpow_nonneg _ _
              · have hsand := shell_in_sand hd hL1 hbpos hstop st hcase σ k hk'
                exact hT L hL b hb2
                  (fun γ => tf (actT b T0 stopped st) σ (some (k4a L Bbuf ω g J, pN n))
                    ((k4a L Bbuf ω g J).take (k * L) ++ γ))
                  (fun s hs => by rw [htake]; exact hsand s hs)
                  (fun γ => σ ((k4a L Bbuf ω g J).take (k * L) ++ γ))
                  (((k4a L Bbuf ω g J).take ((k + 1) * L)).drop (k * L))
          _ = dpow n (α' * (la L (lamK ω g Bbuf) : ℝ)) := by
              rw [Finset.prod_const, Finset.card_range]
              unfold dpow
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hlAm]
              congr 1
              ring
      -- the last boundary
      have hlam : 1 ≤ lamK ω g Bbuf := by
        by_contra hlt
        apply hlA
        unfold la
        rw [Nat.floor_eq_zero.2, mul_zero]
        have hL' : (0 : ℝ) < L := by exact_mod_cast hL1
        rw [div_lt_one hL']
        have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
        linarith
      have hlast : (1 - ω) * g - 4 * Bbuf - 4 < 1 + ((la L (lamK ω g Bbuf) : ℝ) + L) := by
        have h2 := (la_spec hL1 hlam).2
        have h3 : (la L (lamK ω g Bbuf) : ℝ) = L * ⌊(lamK ω g Bbuf - 1) / L⌋₊ := by
          simp only [la]; push_cast; ring
        rw [h3]; rw [hlamdef] at h2 ⊢
        nlinarith
      have hE := k5_arith hd hα'0 hα'1.le (L := L) (Bbuf := Bbuf) (la L (lamK ω g Bbuf) : ℝ)
        (Nat.cast_nonneg _) g hlast
      have hpa : |yT (pN n) σu σ (k4a L Bbuf ω g J)| ≤ 1 :=
        abs_yT_le (pN_pos hd).le (pN_lt_one hd).le σu σ _
      have hE0 := dpow_nonneg n (α' * (la L (lamK ω g Bbuf) : ℝ))
      have hchE : |tv (actT b T0 stopped st) σ [] -
          tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []| ≤
          dpow n (α' * (la L (lamK ω g Bbuf) : ℝ)) :=
        hch.trans (by nlinarith)
      calc |(tv (actT b T0 stopped st) σ [] -
              tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []) * (1 - bv σu) +
            k3Q L (actT b T0 stopped st) (isRegOf L b T0 stopped)
                (some (k4a L Bbuf ω g J, pN n)) σu σ (k4a L Bbuf ω g J) *
              yT (pN n) σu σ (k4a L Bbuf ω g J)|
          ≤ dpow n (α' * (la L (lamK ω g Bbuf) : ℝ)) * 1 +
              dpow n (α' * (la L (lamK ω g Bbuf) : ℝ)) * 1 := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul hchE hvu (abs_nonneg _) hE0
            · rw [abs_mul]; exact mul_le_mul hQ hpa (abs_nonneg _) hE0
        _ ≤ 2 * (((n + 1 : ℕ) : ℝ) ^ (L + 4 * Bbuf + 5) * dpow n (α' * (1 - ω) * g)) := by
            linarith

end K5

/-! ## (K6) -/

section K6

/-- **Node K6-MIXED-BLOCK** (the named step; PROBE3-SYNTHESIS §2.8: "a mixed-second-derivative bound in
the branching block: 'bounded by a block constant … `C(1+m)d^{−α′m}`'. No round probed that bound";
`projection.md:89`). -/
theorem k6_mixed_block (hd : 2 ≤ n + 1) : MixedBlock n := by
  exact N.k6_mixed_block_proof hd

/-- **Node K6-FIRST** (`projection.md:83, 87–88`: "the first bound always … Choose the preliminary
block exponent strictly between `α` and one. Derivatives of forward inputs along a single chain cost
`C d^{−α′r}` … All undifferentiated complete transfers retain their usual decay"). -/
theorem k6_first (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6First n α L b C := by
  exact N.k6_first_proof hd hT

/-- **Node K6-TERM** (`projection.md:81, 89–91`: "A mixed second derivative for two descending routes
of union length `m` costs at most `C(1+m)d^{−α′m}` … For the product of transfers ending at `z`, the
corresponding differences apply either to two factors or to one factor with these same derivative
estimates … Integrate derivatives between the real input values at the tops of the changed pieces
… A local status change that changes a piece type, or removes `z`, occurs within bounded tree
distance of the route"). Uses the named step `MixedBlock`. -/
theorem k6_term (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6Term n α L b C := by
  exact N.k6_term_proof hd hT hM

/-- **Node K6-SWITCH** (`projection.md:83–85`: "`|K̂−K| ≤ C_α d^{−α|Γ∪[x,a]|}` in the switch case …
It is important to replace the input in every ancestor in (K4), even for a residual in another
branch"; `projection.md:91`: "Bound the change at `a` separately in its two states … When `z` … lies
below `a`, `Γ` already contains the whole route to `a`"). -/
theorem k6_switch (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6Switch n α L b C := by
  exact N.k6_switch_proof (fun hd hT => k6_first hd hT) hd hT hM

/-- **Node K6-SWITCH-TERM** (`projection.md:83, 90`: "The extra routes to the tested terminal and to
`a` together with the retained transfers cover precisely the required union up to a bounded number
of blocks, allowing any duplicated edges"). -/
theorem k6_switch_term (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6SwitchTerm n α L b C := by
  exact N.k6_switch_term_proof hd hT hM

theorem K6First.mono {α : ℝ} {L b : ℕ} {C C' : ℝ} (hC : C ≤ C') (h : K6First n α L b C) :
    K6First n α L b C' := fun T0 hb s hs st σu σ hσ z =>
  (h T0 hb s hs st σu σ hσ z).trans (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _))

theorem K6Term.mono {α : ℝ} {L b : ℕ} {C C' : ℝ} (hC : C ≤ C') (h : K6Term n α L b C) :
    K6Term n α L b C' := fun T0 hb s hs st σu σ e he h1 h2 z =>
  (h T0 hb s hs st σu σ e he h1 h2 z).trans (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _))

theorem K6Switch.mono {α : ℝ} {L b : ℕ} {C C' : ℝ} (hC : C ≤ C') (h : K6Switch n α L b C) :
    K6Switch n α L b C' := fun T0 hb s hs st σu σ hσ Bbuf ω g J hc z =>
  ⟨(h T0 hb s hs st σu σ hσ Bbuf ω g J hc z).1.trans
      (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _)),
    (h T0 hb s hs st σu σ hσ Bbuf ω g J hc z).2.trans
      (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _))⟩

theorem K6SwitchTerm.mono {α : ℝ} {L b : ℕ} {C C' : ℝ} (hC : C ≤ C') (h : K6SwitchTerm n α L b C) :
    K6SwitchTerm n α L b C' := fun T0 hb s hs st σu σ e he h1 h2 Bbuf ω g J hc z =>
  ⟨(h T0 hb s hs st σu σ e he h1 h2 Bbuf ω g J hc z).1.trans
      (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _)),
    (h T0 hb s hs st σu σ e he h1 h2 Bbuf ω g J hc z).2.trans
      (mul_le_mul_of_nonneg_right hC (dpow_nonneg _ _))⟩

/-- **Target (K6)** (`projection.md:83–84`; PROBE3-SYNTHESIS §2.8 / §4.3: "State (K6) in SC-PROJECTION
with the guard `∀α<1 ∃L₀ ∃b₀`, exactly as round 1 froze for (K5)"): all four parts at common
constants, with the named step `k6_mixed_block`. -/
theorem k6 (hd : 2 ≤ n + 1) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6All n α L b C := by
  intro α hα
  have hT := lemmaT hd
  have hM := k6_mixed_block hd
  obtain ⟨L1, b1, hL1, hb1, h1⟩ := k6_first hd hT α hα
  obtain ⟨L2, b2, hL2, hb2, h2⟩ := k6_term hd hT hM α hα
  obtain ⟨L3, b3, hL3, hb3, h3⟩ := k6_switch hd hT hM α hα
  obtain ⟨L4, b4, hL4, hb4, h4⟩ := k6_switch_term hd hT hM α hα
  refine ⟨max (max L1 L2) (max L3 L4), max (max b1 b2) (max b3 b4),
    le_trans hL1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    le_trans hb1 (le_trans (le_max_left _ _) (le_max_left _ _)), fun L hL b hb => ?_⟩
  obtain ⟨C1, hC1, k1⟩ := h1 L (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) b
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb)
  obtain ⟨C2, hC2, k2⟩ := h2 L (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) b
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb)
  obtain ⟨C3, hC3, k3'⟩ := h3 L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) b
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb)
  obtain ⟨C4, hC4, k4'⟩ := h4 L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) b
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hb)
  refine ⟨max (max C1 C2) (max C3 C4), le_trans hC1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    k1.mono (le_trans (le_max_left _ _) (le_max_left _ _)),
    k2.mono (le_trans (le_max_right _ _) (le_max_left _ _)),
    k3'.mono (le_trans (le_max_left _ _) (le_max_right _ _)),
    k4'.mono (le_trans (le_max_right _ _) (le_max_right _ _))⟩

end K6

/-! ## (K7)–(K10), §4 -/

section K7

/-- **Node PROM-KILLS** (`projection.md:112`: "Indeed any of them removes `z` when promoted"): a node
with a promoted pin child is not interior after the promotions. -/
theorem prom_kills (T : PTree n) (st : Pos n → Bool) (e : Pos n) (he : e ∈ leaves T)
    (hne : e ≠ []) (hst : st e = true) : e.dropLast ∉ nodes (promAt T st) := by
  exact N.prom_kills T st e he hne hst

/-- **Target (K7)** (`projection.md:106–115`): the status average of `C_z D_z`, with the
recalculated coefficient under an optional `(K4)` override, factors through the forced omissions
`T_z`; reused root `SCCube.k7_status_factor`. -/
theorem k7 (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (z : Pos n) (π : ↥(leaves (shortAt b T0 stopped)) → ℝ) :
    SCCube.statusAvg π (fun st => ((k3C L (promAt (shortAt b T0 stopped) (extSt st))
        (isRegOf L b T0 stopped) ov σu σ z * trD σu σ z : ℝ) : ℂ)) =
      SCCube.statusAvg π (fun st => ((k3C L (promAt (shortAt b T0 stopped)
          (extSt (SCCube.forceAbsent
            (univ.filter fun e : ↥(leaves (shortAt b T0 stopped)) => e.1 ≠ [] ∧ e.1.dropLast = z) st)))
          (isRegOf L b T0 stopped) ov σu σ z * trD σu σ z : ℝ) : ℂ)) *
        ∏ e ∈ univ.filter (fun e : ↥(leaves (shortAt b T0 stopped)) => e.1 ≠ [] ∧ e.1.dropLast = z),
          ((1 - π e : ℝ) : ℂ) := by
  apply SCCube.k7_status_factor
  rintro st ⟨e, he, hse⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  have hk : z ∉ nodes (promAt (shortAt b T0 stopped) (extSt st)) := by
    have := prom_kills (shortAt b T0 stopped) (extSt st) e.1 e.2 he.1 (by
      simp only [extSt, dif_pos e.2]; exact hse)
    rwa [he.2] at this
  simp only [k3C, if_neg hk, zero_mul, Complex.ofReal_zero]

/-- **Target (K8)** (`projection.md:115–122`), reused verbatim from the root `SCCube.k8_field`
(PROVED, sncube). -/
theorem k8 {Q : Type*} [Fintype Q] [DecidableEq Q] [LinearOrder Q] (Qz : Finset Q)
    (R0 : (Q → ℝ) → ℂ) (W f : Q → ℝ → ℝ)
    (hW : ∀ q, Continuous (W q)) (hf : ∀ q, Continuous (f q))
    (hf1 : ∀ q, ∫ s in (0 : ℝ)..1, f q s = 1)
    (hR0 : ∀ q ∈ Qz, ∀ u x, R0 (Function.update u q x) = R0 u) :
    (∀ q u, (u q = 0 ∨ u q = 1) → SCCube.k8Field Qz R0 W f q u = 0) ∧
    (∀ u, ∑ q ∈ Qz, SCCube.pderiv (SCCube.k8Field Qz R0 W f q) q u =
      SCCube.k8R Qz R0 W u - SCCube.k8Rt Qz R0 W f u) :=
  SCCube.k8_field Qz R0 W f hW hf hf1 hR0

/-- **Target (K9), directional row** (`projection.md:134`: "the `d` forward slots of coefficients
`a_{ix}=1−d𝟙_{J_i=x}` on a directional row … The input is `Y_i=Σ_x a_{ix}Y_{v_i,x}`"): the row input
is SC-WORDS' direction `M_i` (reused `SC.Words.w1_proj`). -/
theorem k9_dir_row (a : ℝ) (σ : Fin (n + 1) → ℝ) (J side : Fin (n + 1)) :
    SC.Words.dirM (n + 1) a σ J = ∑ x, rowA true J x side * SC.Words.yInc (n + 1) a (σ x) := by
  rw [SC.Words.w1_proj]
  rfl

/-- **Target (K9), side row** ("Use a single slot of coefficient `a_{ix}=1` on a side row"). -/
theorem k9_side_row (a : ℝ) (σ : Fin (n + 1) → ℝ) (J side : Fin (n + 1)) :
    ∑ x, rowA false J x side * SC.Words.yInc (n + 1) a (σ x) = SC.Words.yInc (n + 1) a (σ side) := by
  simp [rowA]

open MeasureTheory in
/-- **Target (K10)** at the projection rows, from the frozen interface `K10Iface` (sncube
`SCCube.k10`, sha256 `3a60562d…`; INTERFACE hypothesis, discharged at integration by the proved
`SCCube.k10`). -/
theorem k10_rows (h10 : K10Iface) {Q ι : Type} [Fintype Q] [DecidableEq Q] [DecidableEq ι]
    (I : Finset ι) (Y : ι → ℂ) (V : ι → Q → (Q → ℝ) → ℂ) (hV : ∀ i q, ContDiff ℝ 2 (V i q))
    (hface : ∀ i q u, u ∈ SCCube.unitCube Q → (u q = 0 ∨ u q = 1) → V i q u = 0)
    {K : ℕ} (p : Fin K → ℝ) (W : Fin K → ℂ) (hlaw : SCCube.PhaseLaw K I.card p W) :
    ∏ i ∈ I, Y i =
      ∫ u in SCCube.unitCube Q, SCCube.rhoAvg p W
        (fun ρ => SCCube.k10Sum I Y (fun i q e => SCCube.Bmat V i q e u) ρ) :=
  h10 I Y V hV hface p W hlaw

/-- **Target §4, centering** (`projection.md:176`: "In a term of (K10) each physical output therefore
has a centered input `D_z` with coefficient omitting its spin … If such an input is unique and no
other factor has it among its declared arguments, the entire expectation vanishes"): under the
hard-core law, `D_z` times any function not reading `σ_z` has mean zero. -/
theorem vanish_center {V 𝕜 : Type*} [DecidableEq V] [RCLike 𝕜] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) {z : V}
    (hz : z ∈ S) (F : Finset V → 𝕜) (hF : ∀ J, F (insert z J) = F (J.erase z)) :
    ∑ I : hcΩ G S, (hcWt G S lam I : 𝕜) * (hcD G lam z I.1 : 𝕜) * F I.1 = 0 := by
  classical
  set g : hcΩ G S → 𝕜 := fun I => if z ∈ I.1 then 1 else 0 with hg
  have hFe : ∀ J, F J = F (J.erase z) := by
    intro J
    by_cases hJ : z ∈ J
    · conv_lhs => rw [← Finset.insert_erase hJ]
      rw [hF, Finset.erase_idem]
    · rw [Finset.erase_eq_of_notMem hJ]
  have key : ∀ I : hcΩ G S,
      (hcD G lam z I.1 : 𝕜) = g I - condExp (hcWt G S lam) (hcAgree G S) z g I := by
    intro I
    rw [hc_flip G hlam hz g I]
    obtain ⟨hIS, hII⟩ := (mem_indepSets_iff G).1 I.2
    have herase : I.1.erase z ∈ CritFPTAS.indepSets G S :=
      (mem_indepSets_iff G).2 ⟨(Finset.erase_subset _ _).trans hIS,
        fun x hx y hy => hII x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩
    have h0 : gExt G g (I.1.erase z) = 0 := by
      simp only [gExt, dif_pos herase, hg, Finset.notMem_erase, if_false]
    rw [h0, sub_zero]
    by_cases hins : insert z (I.1.erase z) ∈ CritFPTAS.indepSets G S
    · simp only [gExt, dif_pos hins, hg, Finset.mem_insert_self, if_true, mul_one]
    · simp only [gExt, dif_neg hins, mul_zero]
      -- hcD z I = 0
      have hzI : z ∉ I.1 := by
        intro hzI; apply hins; rw [Finset.insert_erase hzI]; exact I.2
      have hadj : ¬ ∀ w ∈ I.1, ¬ G.Adj z w := by
        intro hno; apply hins
        refine (mem_indepSets_iff G).2 ⟨Finset.insert_subset hz ((Finset.erase_subset _ _).trans hIS), ?_⟩
        intro x hx y hy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact G.irrefl
        · exact hno y (Finset.mem_of_mem_erase hy)
        · exact fun h => hno x (Finset.mem_of_mem_erase hx) h.symm
        · exact hII x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      simp only [hcD, if_neg hzI, if_neg hadj]
      simp
  have hcen := sum_mul_sub_condExp (𝕜 := 𝕜) (hcWt_pos G hlam) (hcAgree_equiv G S z)
    (fun I : hcΩ G S => F I.1) g (by
      intro a b hab
      simp only [hcAgree] at hab
      rw [hFe a.1, hFe b.1, hab])
  rw [← hcen]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [key I]; ring

/-- **Node ACTIVE-LAW** (`projection.md:174`: "Given the inactive spins the active spins are
independent with the single-site laws used in `D_z`"): for an independent set `A` of free sites, the
conditional law of the spins on `A` given the configuration off `A` is the product of the heat-bath
Bernoulli laws `P(σ_z=1 | ·) = λ/(1+λ)·𝟙{no occupied neighbour}`. -/
theorem active_law {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {lam : V → ℝ} (hlam : ∀ v ∈ S, 0 < lam v) (A : Finset V) (hAS : A ⊆ S)
    (hA : ∀ z ∈ A, ∀ w ∈ A, ¬ G.Adj z w) (I₀ : hcΩ G S) (f : V → Bool → ℝ) :
    ∑ I : hcΩ G S, (if I.1 \ A = I₀.1 \ A then hcWt G S lam I * ∏ z ∈ A, f z (decide (z ∈ I.1))
        else 0) =
      (∑ I : hcΩ G S, if I.1 \ A = I₀.1 \ A then hcWt G S lam I else 0) *
        ∏ z ∈ A, (let π := if ∀ w ∈ I₀.1 \ A, ¬ G.Adj z w then lam z / (1 + lam z) else 0
          (1 - π) * f z false + π * f z true) := by
  exact N.active_law_proof G hlam A hAS hA I₀ f

end K7

/-! ## LAYOUT, LAYOUT-K5 (reused and promoted) -/

section Layout

/-- **Target LAYOUT** (LAYOUT-VERDICT §6.1 SC-PROJECTION.LAYOUT; all root theorems): (1a)/(1c) the
layout of a 4-balanced tree exists with last pieces of depth `≤ B_last = 4(L+b+1)`; the last pieces of
the D6e layout `layoutT0` have depth `≤ B_last`; (1b) regular roots are complete with interior shell
sites having `b+2` levels; after promotion `L+b+1`, after shortening and promotion `L+b`; (L2) the
layout is a function of `T⁰` by definition. -/
theorem layout_facts {L b : ℕ} (hL : 1 ≤ L) :
    (∀ t : PTree n, Balanced 4 t → LayoutOK L b (Blast L b) t) ∧
    (∀ (t : PTree n) {p : Pos n} {s : PTree n}, Balanced 4 t →
      (p, PieceKind.last) ∈ Phi.Layout2.layoutT0 L b t → t.sub p = some s → s.mx ≤ Blast L b) ∧
    (∀ t : PTree n, IsRegular L b t → ∀ p : Pos n, p.length = L →
      ∃ s, t.sub p = some s ∧ b + 2 ≤ s.mn ∧ ∃ c, s = node c) ∧
    (∀ t t' : PTree n, IsRegular L b t → Prom t t' → L + b + 1 ≤ t'.mn) ∧
    (∀ t t₁ t₂ : PTree n, IsRegular L b t → Short b L t t₁ → Prom t₁ t₂ → L + b ≤ t₂.mn) ∧
    (∀ t : PTree n, Phi.Layout2.layoutT0 L b t = Phi.Layout2.layoutAux L b t.mx t) :=
  ⟨fun t ht => layoutOK_of_balanced hL t.mx t le_rfl ht,
    fun t _ _ ht hp hs => Phi.N2.layoutT0_last_le hL ht hp hs,
    fun _ ht p hp => regular_shell ht p hp,
    fun _ _ ht hp => regular_after_prom ht hp,
    fun _ _ _ ht hs hp => regular_after_short_prom ht hs hp,
    fun t => Phi.Layout2.layoutT0_fun L b t⟩

/-- **Target LAYOUT, witnesses and controls** (LAYOUT-VERDICT §6.1: "Witnesses (P16):
`last_piece_tight` and `off_by_one`. Controls: `unbalanced_last_unbounded`,
`optional_last_unbounded`, `prom_flips_test`"). -/
theorem layout_controls (L b : ℕ) :
    (∃ t : PTree (n + 1), Balanced 4 t ∧ ¬ IsRegular L b t ∧ t.mn = L + b + 1 ∧
      t.mx = 4 * (L + b + 1)) ∧
    (∃ t t₁ t₂ : PTree n, IsRegular L b t ∧ Short b L t t₁ ∧ Prom t₁ t₂ ∧ t₂.mn = L + b ∧
      ¬ NoPinBelow (L + b + 1) t₂) ∧
    (∀ H : ℕ, ∃ t : PTree (n + 1), ¬ IsRegular L b t ∧ H + 1 ≤ t.mx) ∧
    (∃ t t' : PTree n, IsRegular L b t ∧ Prom t t' ∧ ¬ IsRegular L b t') :=
  ⟨last_piece_tight L b, off_by_one L b, fun H => Layout.unbalanced_last_unbounded L b H,
    Layout.prom_flips_test L b⟩

/-- **Target LAYOUT-K5, pre-shortening** (LAYOUT-VERDICT §6.1: "`layout_k5_bridge` and
`layout_k5_chain`"), promoted verbatim (`SCProjBridge`). -/
theorem layout_k5_pre (hd : 2 ≤ n + 1) {α : ℝ} (hα : α < 1) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ (L m : ℕ), 1 ≤ L → 0 < m →
      ∀ (t t₁ : PTree n) (J : ℕ → Fin (n + 1)),
      (∀ j < m, ∃ s, t.sub (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s) →
      Prom t t₁ → ∀ (σ : List (Fin (n + 1)) → ℝ), (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) →
      ∀ q' : List (Fin (n + 1)) → ℝ,
      (∀ k, k < m * L →
        q' (K5.node J k) = SCAng.fwdV (lamc (n + 1)) (fun i => q' (K5.node J k ++ [i]))) →
      (∀ k, k < m * L → ∀ i, i ≠ J k →
        Bridge.occ t₁ σ (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
      q' (K5.node J (m * L)) ∈ SCAng.sandI (n + 1) b →
      |Bridge.occ t₁ σ [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α * (m * L : ℕ))) *
        |Bridge.occ t₁ σ (K5.node J (m * L)) - q' (K5.node J (m * L))| :=
  Bridge.layout_k5_chain hd hα

end Layout

end CritFPTAS.SC.Proj
