import CritFPTAS.citnDefsNodes
import CritFPTAS.citnN_herd_approx
import CritFPTAS.citnN_hrun_error
import CritFPTAS.citnN_centres_mass
import CritFPTAS.citnN_avoid_eq
import CritFPTAS.citnN_cinst_target
import CritFPTAS.citnN_crun_live
import CritFPTAS.citnN_stepK_eq
import CritFPTAS.citnN_nys_contr
import CritFPTAS.citnN_nys_resid
import CritFPTAS.citnN_ldl_whiten
import CritFPTAS.citnN_clip_tail
import CritFPTAS.citnN_kcol_split
import CritFPTAS.citnN_ghat_target
import CritFPTAS.citnN_gEnt_target
import CritFPTAS.citnN_gamT_target
import CritFPTAS.citnN_engA_err_c
import CritFPTAS.citnN_centre_hs
import CritFPTAS.citnN_sub_nys
import CritFPTAS.citnN_hyb_error
import CritFPTAS.citnN_layer_ccp
import CritFPTAS.citnN_cuts_nc
import CritFPTAS.citnN_cuts_sub
import CritFPTAS.citnN_cuts_core
import CritFPTAS.citnN_citN_size
import CritFPTAS.engaFinal
import CritFPTAS.klakitFinal

/-!
# CIT-N: the final assembly (obligation `citn`, round 1)

This module replaces the skeleton files `CITNNodes.lean` and `CITN.lean` (frozen v1; copies in
`frozen/citn/` and `formalization/frozen-snapshots/citn/`, sha256
`f741dcd0…` and `203eab8e…`). It never imports them. Design log
`formalization/reports/CITN-design.md` (§12.5.5 the plan of this file, §12.8 the assembly log).
It restates, **verbatim** and in the same namespace, `open`s and `variable`s (the contexts of the two
skeleton files are the sections `NodesFile` and `TargetFile`):

1. the 24 frozen node statements of `CITNNodes.lean`; each is proved by its node theorem
   `N.<node>` (`citnN_<node>.lean`) applied to the restated nodes it assumes, in topological order
   (so the v1 sub-nodes of the `Walks` section come before the v0 walk nodes that assume them);
   the skeleton's block of checks `example : P_<node> := @<node>` follows them, verbatim;
2. the target `citN_spec_of`, the definition `suppEnumOf`, the consumer theorem
   `citN_contact_integration` and its `type_of%` check of `CITN.lean`, whole blocks (statement and
   proof) verbatim;
3. the hypothesis-free target `citN_spec` (planned in the design report §12.5.5): `citN_spec_of`
   with the interface hypotheses discharged by the root theorems `EngA.engA_spec`
   (`engaFinal.lean`) and `KLA.invQ_unitLower` (`klakitFinal.lean`).

Only the proofs of the 24 nodes differ from the skeleton (`sorry` there, the node theorem here).

DAG of the nodes (the `may_assume` entries each node file actually uses; every node is proved):

```
herd_approx ─> hrun_error
hrun_error, kcol_split, avoid_eq ─> centre_hs
cinst_target, crun_live ─> ghat_target, gEnt_target
cinst_target, crun_live, stepK_eq ─> gamT_target
ldl_whiten, engA_err_c, gEnt_target, centres_mass ─> cuts_nc
gamT_target, engA_err_c, cuts_nc ─> cuts_core
centre_hs, clip_tail, nys_resid, nys_contr, ldl_whiten, sub_nys, engA_err_c, ghat_target,
  gEnt_target, centres_mass ─> cuts_sub
no assumption: herd_approx, centres_mass, avoid_eq, cinst_target, crun_live, stepK_eq,
  nys_contr, nys_resid, ldl_whiten, clip_tail, kcol_split, engA_err_c, sub_nys, hyb_error,
  layer_ccp, citN_size
cuts_nc, cuts_sub, cuts_core, citN_size, hyb_error, layer_ccp ─> citN_spec_of
  (by the sorry-free conditional assembly citN_spec_of_nodes, citnDefsNodes.lean)
```
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.CITN

/-! # Part 1: the nodes (context of `CITNNodes.lean`, verbatim) -/

section NodesFile

open Finset
open scoped RealInnerProductSpace
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum
open CriticalCounting.Walks.Cost (OnGrid)
open scoped Matrix

/-! ## Abstract linear algebra (no walks) -/

section Abstract

/-- **Node CN-H1 (contact.md Lemma 1, greedy herding with an approximate Gram), for the main
line's `Walks.herd`.**  Source: "`Ĝ` is symmetric with `|Ĝ(a,b) − ⟨f_a,f_b⟩| ≤ ζ`. For `k = 1..M`,
choose `c_k` minimizing `σ̂_k(c)` … *Conclusion.* `‖M^{-1}Σ_{k≤M} f_{c_k} − g‖ ≤ β/√M + √(8ζ)`."
`herd` minimizes the centred Gram score `cgram` (built from `K` and `w`), whose entries carry error
`≤ 4ζ`; the same proof gives the constant `16` in place of `8` (design report §4, CN-H1).  With
`ζ = 0` this is the main line's `norm_herd_sub_le`. -/
theorem herd_approx {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : ℕ}
    (M : ℕ) (hM : 1 ≤ M) (w : Fin s → ℚ) (K : Fin s → Fin s → ℚ) (f : Fin s → E) (β ζ : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ β) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hK : ∀ i j, |(K i j : ℝ) - ⟪f i, f j⟫| ≤ ζ) :
    ‖(M : ℝ)⁻¹ • ((CriticalCounting.Walks.herd M w K).map f).sum - ∑ i, (w i : ℝ) • f i‖ ≤
      β / Real.sqrt M + Real.sqrt (16 * ζ) :=
  N.herd_approx M hM w K f β ζ hf hw0 hw1 hK

/-- **Node CN-C2 (contact.md Lemma 7, Nyström residual).**  Source: "`K = VV^*` and `K₀ = K₀^*`,
and suppose `‖K − K₀‖_HS ≤ δ₁`. Let `Y : ℝ^m → 𝓗` (columns `y_i`), let `C = diag(c_i)` with
`0 < c_i ≤ 1`, and suppose `‖YCY^* − K₀²‖_HS ≤ δ₂`. Put `G = Y^*Y`, `Λ = δ²C^{-1}`,
`Π = Y(G+Λ)^{-1}Y^*` and `R = I − Π`. *Conclusion.* … 4. `‖RV‖² ≤ (δ₂ + δ²/4)^{1/2} + δ₁`."
Here `𝓗 = L²(μ)` on a finite set, operators by kernels (`(Af)(p) = Σ_q μ_q A(p,q) f(q)`),
`V a = Σ_S a_S v_S`. -/
theorem nys_resid {ι σ : Type*} [Fintype ι] [Fintype σ] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p)
    (v : σ → ι → ℝ) (K₀ : ι → ι → ℝ) (hK₀ : ∀ p q, K₀ p q = K₀ q p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℝ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ δ₁ δ₂ : ℝ)
    (hδ : 0 < δ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : hsSq μ (fun p q => ∑ S, v S p * v S q - K₀ p q) ≤ δ₁ ^ 2)
    (h2 : hsSq μ (fun p q => ∑ i, c i * y i p * y i q - ∑ r, μ r * K₀ p r * K₀ r q) ≤ δ₂ ^ 2)
    (a : σ → ℝ) :
    wsq μ (fun p => (∑ S, a S * v S p) -
        nysProj μ y (fun i => δ ^ 2 / c i) (fun p' => ∑ S, a S * v S p') p) ≤
      (Real.sqrt (δ₂ + δ ^ 2 / 4) + δ₁) * ∑ S, a S ^ 2 :=
  N.nys_resid μ hμ v K₀ hK₀ y c hc δ δ₁ δ₂ hδ hδ₁ hδ₂ h1 h2 a

/-- **Node CN-C2a (contact.md Lemma 7 (1)).**  Source: "1. `0 ⪯ Π ⪯ I`" (proof: "By push-through,
`Π = (T + δ²)^{-1}T` with `T = ŶŶ^* ⪰ 0`. So `R = δ²(T+δ²)^{-1}` and `0 ⪯ R ⪯ I`"); stated as
`‖(1 − Π)f‖_μ ≤ ‖f‖_μ` for any positive regularization `Λ` (`Λ_i = δ²/c_i` in CIT-N).  Used with
CN-C3 for `‖1 − UU*‖ ≤ 1 + ρ'` (the hypothesis of CN-D). -/
theorem nys_contr {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (Λ : Fin m → ℝ) (hΛ : ∀ i, 0 < Λ i) (f : ι → ℝ) :
    wsq μ (fun p => f p - nysProj μ y Λ f p) ≤ wsq μ f :=
  N.nys_contr μ hμ y Λ hΛ f

/-- **Node CN-C3 (contact.md Lemma 8, approximate Gram and LDL whitening).**  Source: "`G̃` is
symmetric with `‖G̃ − G‖ ≤ ζ_G ≤ δ²/2`, and `Π̃ = Y(G̃+Λ)^{-1}Y^*`. `LDLᵀ = G̃ + Λ` is the exact
rational LDLᵀ. … `D̂` is diagonal and rational with `|d̂_i² d_i − 1| ≤ ρ ≤ 1/2`. `U = YL^{-T}D̂`.
*Conclusion.* 1. `‖Π̃ − Π‖ ≤ 2ζ_G/δ²`; 2. `‖U‖² ≤ 1 + ρ + 4ζ_G/δ²`; 3. `‖UU^* − Π̃‖ ≤
ρ(1 + 2ζ_G/δ²)`."  Stated as (2) and (1)+(3) combined, in `L²(μ)`; `U`'s columns are
`u_k = Σ_i W[k,i] y_i` with `W = D̂ L⁻¹` (`L Li = 1`), and `‖G̃ − G‖ ≤ ζ_G` is the quadratic-form
bound. -/
theorem ldl_whiten {ι : Type*} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ p, 0 ≤ μ p) {m : ℕ}
    (y : Fin m → ι → ℝ) (c : Fin m → ℚ) (hc : ∀ i, 0 < c i ∧ c i ≤ 1) (δ : ℚ) (hδ : 0 < δ)
    (Gt : Matrix (Fin m) (Fin m) ℚ) (hGs : ∀ i k, Gt i k = Gt k i) (ζG : ℝ) (hζ0 : 0 ≤ ζG)
    (hζ : ζG ≤ (δ : ℝ) ^ 2 / 2)
    (hG : ∀ x : Fin m → ℝ,
      |∑ i, ∑ k, x i * x k * ((Gt i k : ℝ) - gramM μ y i k)| ≤ ζG * ∑ i, x i ^ 2)
    (L : Matrix (Fin m) (Fin m) ℚ) (D : Fin m → ℚ)
    (hLDL : Gt + Matrix.diagonal (fun i => δ ^ 2 / c i) = L * Matrix.diagonal D * Lᵀ)
    (Li : Matrix (Fin m) (Fin m) ℚ) (hLi : L * Li = 1)
    (dh : Fin m → ℚ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2)
    (hdh : ∀ i, |(dh i : ℝ) ^ 2 * (D i : ℝ) - 1| ≤ ρ) :
    (∀ x : Fin m → ℝ, wsq μ (fun p => ∑ k, x k * ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p) ≤
        (1 + ρ + 4 * ζG / (δ : ℝ) ^ 2) * ∑ k, x k ^ 2) ∧
    ∀ f : ι → ℝ,
      wsq μ (fun p => colProj μ (fun k p' => ∑ i, ((dh k * Li k i : ℚ) : ℝ) * y i p') f p -
          nysProj μ y (fun i => (δ : ℝ) ^ 2 / (c i : ℝ)) f p) ≤
        (2 * ζG / (δ : ℝ) ^ 2 + ρ * (1 + 2 * ζG / (δ : ℝ) ^ 2)) ^ 2 * wsq μ f :=
  N.ldl_whiten μ hμ y c hc δ hδ Gt hGs ζG hζ0 hζ hG L D hLDL Li hLi dh ρ hρ0 hρ hdh

end Abstract

/-! ## Walk nodes -/

section Walks

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ### v1 sub-nodes (statement review; design report §12.1 S2) -/

/-- **Node CN-H2 (contact.md Theorem 2, per-state herding with an approximate Gram, for the centre
herding `hRun`; v1 sub-node of CN-B2).**  Source (§5.2): "**Theorem 2 (per-state herding)
[RIGOROUS].** `|T̂ − T| ≤ s·γ·(β/√M + √(8ζ))`. *Proof.* 1. Put `V_j = Σ_{(p,m)∈𝓛_j}
m⟨Φ_j(p),Λ_{j,u(p)}⟩`. … 3. Herding at `u` replaces `Σ_c m_cΦ_j(p_c) = m_u g_u` by
`(m_u/M)ΣΦ_j(p_{c_i})`. By Lemma 1 and Cauchy–Schwarz against `Λ_{j,u}`, this changes `V` by at most
`m_u γ(β/√M + √(8ζ))`. 4. Herding preserves the mass at each state, and extension preserves the
total mass. So `Σ_u m_u ≤ 1`. 5. Sum over `j = 1..s`."  Here for `hRun` (states = darts, records
`(u, E, D)`, dead and hitting candidates dropped by `hExtend`), with the constant `16` of CN-H1 in
place of `8`; the consistency identity and the Gram accuracy are hypotheses on the records
satisfying an invariant `Inv` (reachable records), which holds at the root and is preserved by
`hExtend`. -/
theorem hrun_error (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (J s MA Mc : ℕ)
    (hMc : 1 ≤ Mc) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Inv : ℕ → WSt V → List V → List (V × MoveType V d) → Prop)
    (Ψ : ℕ → WSt V → List V → List (V × MoveType V d) → F) (Λ : ℕ → WSt V → F)
    (β γ ζ : ℝ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hζ : 0 ≤ ζ)
    (hI0 : Inv 0 (rootRec P).u (rootRec P).E (rootRec P).D)
    (hIS : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D → ∀ x ∈ hExtend P c,
      Inv (j + 1) x.2.u x.2.E x.2.D)
    (hΨ : ∀ j ≤ s, ∀ u E D, Inv j u E D → ‖Ψ j u E D‖ ≤ β)
    (hΛ : ∀ j ≤ s, ∀ u, ‖Λ j u‖ ≤ γ)
    (hcons : ∀ j < s, ∀ c : HRec V d, Inv j c.u c.E c.D →
      ⟪Ψ j c.u c.E c.D, Λ j c.u⟫ =
        ((hExtend P c).map fun x => ⟪Ψ (j + 1) x.2.u x.2.E x.2.D, Λ (j + 1) x.2.u⟫).sum /
          (nL d : ℝ))
    (hGr : ∀ j < s, ∀ c c' : HRec V d, Inv (j + 1) c.u c.E c.D →
      Inv (j + 1) c'.u c'.E c'.D → c.u = c'.u →
      |(hGram P θ B J s MA (s - (j + 1)) c.u c c' : ℝ) -
          ⟪Ψ (j + 1) c.u c.E c.D, Ψ (j + 1) c'.u c'.E c'.D⟫| ≤ ζ) :
    |((centres P θ B J MA Mc s).map fun c => (c.m : ℝ) * ⟪Ψ s c.u c.E c.D, Λ s c.u⟫).sum -
        ⟪Ψ 0 (rootRec P).u (rootRec P).E (rootRec P).D, Λ 0 (rootRec P).u⟫| ≤
      (s : ℝ) * γ * (β / Real.sqrt (Mc : ℝ) + Real.sqrt (16 * ζ)) :=
  N.hrun_error @herd_approx hd P θ B J s MA Mc hMc Inv Ψ Λ β γ ζ hβ hγ hζ hI0 hIS hΨ hΛ
    hcons hGr

/-- **Node CN-H3 (the herded centre masses; v1 sub-node).**  Source (Theorem 2, proof step 4):
"Herding preserves the mass at each state, and extension preserves the total mass. So
`Σ_u m_u ≤ 1`."  With positivity of every herded mass (`hExtend` divides by `|L| > 0`, `hPool`
gives `count · m_u / M_c` with `count ≥ 1`); so the masses `c_i` of the centres lie in `(0, 1]`,
the hypothesis `0 < c_i ≤ 1` of Lemmas 7–8 (CN-C2, CN-C3). -/
theorem centres_mass (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (J MA Mc s : ℕ)
    (hMc : 1 ≤ Mc) :
    (∀ c ∈ centres P θ B J MA Mc s, 0 < c.m) ∧
      ((centres P θ B J MA Mc s).map HRec.m).sum ≤ 1 :=
  N.centres_mass hd P θ B J MA Mc s hMc

/-- **Node CN-B0 (the avoidance dynamic program is the avoidance probability; v1 sub-node of
CN-B2).**  Source (§5.3, Corollary 3): "the **exact** Gram `⟨Φ_j(p),Φ_j(p')⟩ =
w(p)w(p')·Pr_x[x avoids E(p) ∪ E(p')]` … The probability is the avoidance dynamic program
`h_s ≡ 1`, `h_l(δ) = |L|^{-1} Σ_ℓ 1{y(δ,ℓ) ∉ F}·h_{l+1}(next(δ,ℓ))`, with dead or missing
arrivals counted as avoiding."  Here `avoid (wInst P) F (u,0,0,0) r` is the program for the plain
walk from the state `u`, and `alphaE P F u x` the crossing factor of a continuation `x` (CITNSem). -/
theorem avoid_eq (hd : 1 ≤ d) (P : DirectedProblem V d) (F : List V) (u : WSt V) (r : ℕ) :
    (avoid (wInst P) F (u, 0, 0, 0) r : ℝ) = ∑ x : Word d r, mass d r * alphaE P F u x :=
  N.avoid_eq hd P F u r

/-- **Node CN-F0 (the Engine-A target of a counter instance is a live word sum; v1 sub-node of
CN-F1, CN-F2, CN-F3).**  Source (§5.3, Setting): "`live(w) = Π_j c_j(u_j,ℓ_j) · Π_{i<j} 1{y_j ∉
ε_i}` … Weights: unary `a_j(u,ℓ) ∈ [−1,1]` and a final weight `f(u_s) ∈ [−1,1]`. Target:
`T = Σ_w mass_s live(w) Π_j a_j f(u_s)`."  For the instances `cInst` of CIT-N, started at
`cStart`: the automaton's liveness (`cStep` alive and every arrival outside the erased sets of the
earlier moves) is `P.live` (`lm`), and `cRun` gives the unary product and the final state. -/
theorem cinst_target (hd : 1 ≤ d) (P : DirectedProblem V d) (cs : CSpec V d) (K s : ℕ)
    (fin : CSt V cs.J K → ℚ) :
    (target (cInst P cs K s fin) [cStart P cs.J K] : ℝ) =
      ∑ q : Word d s, lm P q * ((cRun P cs K q).2.2 : ℝ) * (fin (cRun P cs K q).1 : ℝ) :=
  N.cinst_target hd P cs K s fin

/-- **Node CN-F0b (counters, tracker and avoidance of the automaton on live words; v1 sub-node of
CN-F1, CN-F2, CN-F3).**  Source (Proposition 11): "**Counters.** Two capped counters, against
`D(W_{j,k})` and `D(W_{j−1,i})`. … **Arrival avoidance.** `1{x ∉ E(p)}` for the fixed vertex `x`
… is a product of unary factors `1{x ∉ ε_i}`. **Report tracker.** For each address `a ∈ T_rep`,
`pastType p a` must equal `rep(a)`. On live words each site departs at most once, so a counter of
matched non-empty addresses (at most `|T_rep| + 1` states) suffices, with a unary kill on a
departure from an address whose prescribed type differs or is `none`."  On a live word `q` (end
state `st`): the walk component of the final state is the end dart; the counters are
`min(|D(q) ∩ D_a|, J+1)`, `min(|D(q) ∩ D_b|, J+1)`; the unary product is `0` or `1`; and (distinct
addresses, at most `K` of them, avoided vertex in `S`) "unary product `1` and tracker count
`= nReq`" iff every listed address has its prescribed past type and the avoided vertex is still
in `st.R`. -/
theorem crun_live (P : DirectedProblem V d) (cs : CSpec V d) (K : ℕ) {s : ℕ} (q : Word d s)
    (st : WalkState V) (hst : P.run q = some st) :
    (cRun P cs K q).1.1 = .dart st.pred st.cur ∧
    ((cRun P cs K q).1.2.1 : ℕ) = min (nCnt P q cs.Da) (cs.J + 1) ∧
    ((cRun P cs K q).1.2.2.1 : ℕ) = min (nCnt P q cs.Db) (cs.J + 1) ∧
    ((cRun P cs K q).2.2 = 0 ∨ (cRun P cs K q).2.2 = 1) ∧
    ((cs.req.map Prod.fst).Nodup → cs.req.length ≤ K → (∀ y, cs.xa = some y → y ∈ P.S) →
      ((cRun P cs K q).2.2 = 1 ∧ ((cRun P cs K q).1.2.2.2 : ℕ) = nReq cs.req ↔
        (∀ x ∈ cs.req, P.pastType q x.1 = x.2) ∧ ∀ y, cs.xa = some y → y ∈ st.R)) :=
  N.crun_live P cs K q st hst

open Classical in
/-- **Node CN-F3a (the scalar step operator of a key; v1 sub-node of CN-F3).**  Source
(Proposition 11): "`T_rep` is the list of addresses in `rep`; it fixes `T`."  With "*Basis.*
`tableStep` sums over `T ∈ piFinset supp` with weight `Π law`, and keys `(t, pred, cur, ℓ, report w
T)`. `report` lists `(a, pastType w a)`."  On a live history only `T = T_rep` can produce the key,
and it does iff the dart and letter match and every listed address has the listed past type; a
`T_rep` outside the supports has law `0` (`law_supp`). -/
theorem stepK_eq (P : DirectedProblem V d) (𝔗 : PublicTable V d) (κ : TKey V d) {t : ℕ}
    (p : Word d t) (ℓ : Letter d) (st : WalkState V) (hst : P.run p = some st) (hκ : κ.1 = t)
    (hlen : κ.2.2.2.2.length = 𝔗.k) :
    stepK P 𝔗 κ p ℓ =
      if κ.2.1 = st.pred ∧ κ.2.2.1 = st.cur ∧ κ.2.2.2.1 = ℓ ∧
          ∀ x ∈ κ.2.2.2.2.flatten, P.pastType p x.1 = x.2 then
        ∏ i : Fin 𝔗.k,
          (𝔗.law i t st.pred st.cur ℓ ((κ.2.2.2.2.getD i.val []).map Prod.fst) : ℝ)
      else 0 :=
  N.stepK_eq P 𝔗 κ p ℓ st hst hκ hlen

/-! ### v0 walk nodes (after the v1 sub-nodes they assume: topological order) -/

/-- **Node CN-C1 (contact.md Lemma 6, clipping tail), global form.**  Source: "Suppose
`4 log(1+θ) ≤ c`, where `(c, C)` are the constants of `intersection_exp_moment` / `hs_bound` …
Then `‖K − K₀‖²_HS ≤ C(n+1)^C e^{−cJ₀/2}` and `‖K‖²_HS ≤ C(n+1)^C`" (per dart; "Sum over darts
for the global statement", contact.check.md §2).  Plan: `N ≤ |sites ∩ sites'|`
(`card_typeSet_inter_le`), `(1+θ)^{2N}1{N > J₀} ≤ e^{cN}e^{−cJ₀/2}`, `intersection_exp_moment`. -/
theorem clip_tail (hd : 2 ≤ d) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (θ : ℝ), 0 ≤ θ →
      4 * Real.log (1 + θ) ≤ c → ∀ (s J : ℕ),
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q' - K0 P θ J q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C *
              Real.exp (-(c * J / 2)) ∧
        hsSq (lm P) (fun q q' : Word d s => Kf P θ q q') ≤
            (Fintype.card (Option V × V) : ℝ) * C * ((Fintype.card V : ℝ) + 1) ^ C :=
  N.clip_tail hd

open Classical in
/-- **Node CN-B1 (contact.md Lemma 4, cut decomposition of clipped kernel columns).**  Source:
"For all raw `p`, `x` and `q`: `y_{px}(q) = Σ_{a=0}^{J₀} Φ_j(p)(x,q,a)·m_a(x,q)`" with
`Φ_j(p)(x,q,a) = live(p)·α_p(x)·g_p(q,a)`, `g_p(q,a) = 1{N_p(q) = a}(1+θ)^a`, and
`m_a(x,q) = (1+θ)^{N_x(q)}·1{a + N_x(q) ≤ J₀}·ilive_δ(x)·1{endDart_δ(x) = endDart q}` — the
multiplier depends on the prefix only through its end dart `δ` ("The `p`-independence of `m_a` is
the whole point"). Here for a live prefix `p` (run state `st`) and the joined word `x ++ p`
(`I14.joinW`); `α`, `m` from the automaton run (`alphaE`, `mMul`). -/
theorem kcol_split (P : DirectedProblem V d) (θ : ℝ) (hθ : 0 ≤ θ) (J : ℕ) {j m : ℕ}
    (p : Word d j) (x : Word d m) (q : Word d (j + m)) (st : WalkState V)
    (hst : P.run p = some st) :
    K0 P θ J q (I14.joinW x p) * (if P.live (I14.joinW x p) then 1 else 0) =
      ∑ a ∈ Finset.range (J + 1), alphaE P (ersOf P p) (.dart st.pred st.cur) x *
        (if (I14.typeSet P q ∩ I14.typeSet P p).card = a then (1 + θ) ^ a else 0) *
        mMul P θ J (st.pred, st.cur) x q a :=
  N.kcol_split P θ hθ J p x q st hst

/-- **Node CN-F1 (Proposition 11 for the centre Gram).**  Source (Theorem 5 (1)): "This is an
Engine-A integral: the extra state is the pair of capped counters, the final weight is
`φ/B² ∈ [0,1]`, and the counters count against the **explicit** words `p` and `p'`." -/
theorem ghat_target (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (J s : ℕ)
    (D D' : List (V × MoveType V d)) :
    (target (cInst P ⟨J, D, D', [], none⟩ 0 s (cgFin θ B J)) [cStart P J 0] : ℝ) =
      gExact P θ B J s D D' :=
  N.ghat_target @cinst_target @crun_live hd P θ B J s D D'

/-- **Node CN-F2 (Proposition 11 for the Gram of the centres).**  Source (§5.1 Stage 1):
"`G̃_s[i,k] ← ENGINE-A(two counters; integrand K₀(q,W_i)K₀(q,W_k)/B²)·B²`". -/
theorem gEnt_target (hd : 1 ≤ d) (P : DirectedProblem V d) (θ B : ℚ) (hB : B ≠ 0) (J s : ℕ)
    (c c' : HRec V d) :
    (B : ℝ) ^ 2 * (target (cInst P ⟨J, c.D, c'.D, [], none⟩ 0 s
        (ygFin θ B J c.u.toDart c'.u.toDart)) [cStart P J 0] : ℝ) =
      ∑ q : Word d s, lm P q * yC P θ J c q * yC P θ J c' q :=
  N.gEnt_target @cinst_target @crun_live hd P θ B hB J s c c'

/-- **Node CN-F3 (contact.md Proposition 11: core entries are Engine-A integrals).**  Source:
"For `κ = (j−1, pred, cur, ℓ_κ, rep)`: `T_rep` is the list of addresses in `rep`; it fixes `T`.
`Γ_{j,κ}[k,i] := ⟨y_{j,k}, L_{j,κ} y_{j−1,i}⟩_{μ_j}` equals `|L|^{-1}·Π law(T_rep)·E_raw[F(p)]` …
Counters … Arrival avoidance … Report tracker … (deduplicate addresses, contact.check.md P5)";
at the last layer `y_{h,k}` is replaced by `1` ("integration against one").  Hypotheses: the key
has the layer's time and a report of the table's arity (true for every listed key). -/
theorem gamT_target (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (θ B : ℚ)
    (hB : B ≠ 0) (J t : ℕ) (last : Bool) (κ : TKey V d) (hκ : κ.1 = t)
    (hlen : κ.2.2.2.2.length = 𝔗.k) (ca cb : HRec V d) :
    (gamTgt P 𝔗 θ B J t last κ ca cb : ℝ) =
      ∑ w : Word d (t + 1), lm P w * (if last then 1 else yC P θ J ca w) *
        stepK P 𝔗 κ (Fin.tail w) (w 0) * yC P θ J cb (Fin.tail w) :=
  N.gamT_target @cinst_target @crun_live @stepK_eq hd P 𝔗 θ B hB J t last κ hκ hlen ca cb

/-- **Node CN-A (ENGINE-A accuracy on the CIT-N instances), from the interface `engA_spec`.**
Source (Corollary 3): "`|T̂ − T| ≤ s/√M` with the **exact** Gram"; the instance is valid when the
final weight lies on a grid `1/D` with modulus `≤ 1` (the unary weights are `0/1`, the start record
has weight and mass `1`). -/
theorem engA_err_c (hEA : EngASpecStmt) (hd : 1 ≤ d) (P : DirectedProblem V d) (cs : CSpec V d)
    (K s : ℕ) (fin : CSt V cs.J K → ℚ) (D : ℕ) (hD : 0 < D) (hfin : ∀ u, OnGrid D 1 (fin u))
    (M : ℕ) (hM : 1 ≤ M) :
    |(engA (cInst P cs K s fin) M [cStart P cs.J K] : ℝ) -
        (target (cInst P cs K s fin) [cStart P cs.J K] : ℝ)| ≤ (s : ℝ) / Real.sqrt (M : ℝ) :=
  N.engA_err_c hEA hd P cs K s fin D hD hfin M hM

/-- **Node CN-B2 (contact.md Theorem 5, centre herding replaces (I16)).**  Source: "Suppose the
Gram entries are computed with Engine-A error `ζ_A` on `⟨g,g'⟩/B²`. Then the final lists
`(W_i, c_i)` at cut `s` satisfy `‖Ĉ − C₀‖_HS ≤ s(J₀+1)B⁴(1/√M_c + √(24ζ_A))`, where
`Ĉ = Σ_i c_i y_{W_i} ⊗ y_{W_i}`; `C₀ = E_raw[y_W ⊗ y_W] = K₀ ∘ K₀`" — with `√(48ζ_A)` for the
main line's `herd` (CN-H1's constant `16`; design report §4).  Proof: Theorem 2 (per-state
herding, telescoping over the cuts) with `Ψ_j(p) = Φ_j(p)^{⊗2}/B²`, `β = 1`,
`γ = (J₀+1)B⁴‖H‖_HS`, `ζ = 3ζ_A`, the consistency identity from CN-B1, the Gram factorization
from the avoidance DP and CN-F1, applied with `H = Ĉ − C₀`. -/
theorem centre_hs (hd : 1 ≤ d) (P : DirectedProblem V d) (θ : ℚ) (hθ : 0 < θ) (J MA Mc s : ℕ)
    (hMc : 1 ≤ Mc) (ζA : ℝ) (hζA0 : 0 ≤ ζA) (hζA1 : ζA ≤ 1)
    (hA : ∀ D D' : List (V × MoveType V d),
      |(ghat P θ ((1 + θ) ^ J) J s MA D D' : ℝ) - gExact P θ ((1 + θ) ^ J) J s D D'| ≤ ζA) :
    hsSq (lm P) (fun q q' : Word d s =>
        ((centres P θ ((1 + θ) ^ J) J MA Mc s).map fun c =>
          (c.m : ℝ) * yC P θ J c q * yC P θ J c q').sum -
        ∑ W : Word d s, lm P W * K0 P θ J q W * K0 P θ J q' W) ≤
      ((s : ℝ) * ((J : ℝ) + 1) * (1 + (θ : ℝ)) ^ (4 * J) *
        (1 / Real.sqrt (Mc : ℝ) + Real.sqrt (48 * ζA))) ^ 2 :=
  N.centre_hs @hrun_error @kcol_split @avoid_eq hd P θ hθ J MA Mc s hMc ζA hζA0 hζA1 hA

/-- **Node CN-D (contact.md Lemma 9, the continuation is captured), global over darts.**  Source:
"(I14) gives `c_S` with `Σθ^{-|S|}‖c_S‖² ≤ W₁` and `errSq ≤ ε₁²` at dart `δ`. Write the
approximant as `(V⊗1)c̃` with `c̃_S = θ^{-|S|/2}c_S` (`I4.approx_eq_vS`, `I4.wNorm_eq_vS`). `UU^*`
is self-adjoint … Bound `‖(1−UU^*)(b_j − (V⊗1)c̃)‖ ≤ (1+ρ')ε₁`. Bound
`‖((1 − UU^*)V ⊗ 1)c̃‖ ≤ ‖(1−UU^*)V‖·‖c̃‖`; tensoring with `id_E` preserves the operator norm
(`I4.vec_quad_le` pattern)."  The hypotheses are the scalar bounds `‖(1 − UU^*)V‖ ≤ β` (features
`vD`, all darts) and `‖1 − UU^*‖ ≤ 1 + ρ'`; `Cθ` is the (I14) exponent
(`I14.continuation_vector_decomp_T`, in the root). -/
theorem sub_nys (hd : 2 ≤ d) (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ Cθ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 →
      ∀ (h s r : ℕ) (u : Fin r → Word d s → ℝ) (β ρ' ε₁ : ℝ), 0 ≤ β → 0 ≤ ρ' → 0 < ε₁ → ε₁ ≤ 1 →
        (∀ x : (Option V × V) × Finset (V × MoveType V d) → ℝ,
          wsq (lm P) (fun q => ∑ y, x y * vD P θ y q -
              colProj (lm P) u (fun q' => ∑ y, x y * vD P θ y q') q) ≤ β ^ 2 * ∑ y, x y ^ 2) →
        (∀ f : Word d s → ℝ,
          wsq (lm P) (fun q => f q - colProj (lm P) u f q) ≤ (1 + ρ') ^ 2 * wsq (lm P) f) →
        SubAt P 𝔗 h s u
          ((1 + ρ') * Real.sqrt (Fintype.card (Option V × V)) * ε₁ +
            β * Real.sqrt (Fintype.card (Option V × V)) *
              Real.sqrt ((((Fintype.card V : ℝ) + 2) / ε₁) ^ Cθ)) :=
  N.sub_nys hd a CJ k₀ ha hCJ θ hθ0 hθ1

/-- **Node CN-E (contact.md Theorem 10, whitened projected chain; generalizes `I4.chain_err`).**
Source: "Near-contractions `U_j : ℝ^{r_j} → L²(μ_j)` …, with `U_0` the identity on `ℝ = L²(μ_0)`
and `‖U_j‖ ≤ 1 + κ`. **(SUB)** For `1 ≤ j ≤ h−1` and all `Z`: `|⟨b_j, (1 − U_jU_j^*)Z⟩_{μ_j}| ≤
ε‖Z‖`. **(CORES)** … `Σ_κ ‖Ĉ_{j,κ} − U_j^*L_{j,κ}U_{j−1}‖ ≤ ζ` and `Σ_κ‖ê_κ − e_κ‖ ≤ ζ` …
*Conclusion.* For unit data `(u, v, M)` in a complete space,
`|o.valT h M u v − liveInt| ≤ ((h−1)(1+κ)(ε + ζ) + ζ)·((1+κ)² + ζ)^{h−1}`."  Here the cores are
measured in entrywise `ℓ¹` (an upper bound of the operator norm), `U_0` is `e₀` (padded), and the
keys are complete (`KeysOK`). -/
theorem hyb_error (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ε ζ : ℝ) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hζ : 0 ≤ ζ) (hU0 : ∀ (k : Fin r) (w : Word d 0), u 0 k w = if k.val = 0 then 1 else 0)
    (hNC : ∀ j < h, NCAt P (u j) κ) (hSUB : ∀ j, 1 ≤ j → j < h → SubAt P 𝔗 h j (u j) ε)
    (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u₀ v : E)
      (M : TKey V d → E →L[ℝ] E), UnitData u₀ v M →
        |(mkObj r h ks core).valT h M u₀ v - I4.liveInt P 𝔗 h u₀ v M| ≤
          (((h - 1 : ℕ) : ℝ) * (1 + κ) * (ε + ζ) + ζ) * ((1 + κ) ^ 2 + ζ) ^ (h - 1) :=
  N.hyb_error hd P 𝔗 h r hr u ks core κ ε ζ hκ hε hζ hU0 hNC hSUB hK hC

/-- **Node CN-P13 (contact.md Proposition 13, CCP of the output; operator form).**  Source:
"**[RIGOROUS, operator form].** For every `E` and unit `M`,
`‖Σ_κ Ĉ_{j,κ} ⊗ M_κ‖ ≤ ‖U_j‖‖U_{j−1}‖ + ζ ≤ (1+κ)² + ζ`. Reason:
`Σ_κ U_j^*L_{j,κ}U_{j−1} ⊗ M_κ = (U_j^*⊗1)∘stepF∘(U_{j−1}⊗1)`. With `κ, ζ ≤ 1/(8h)` this is the CCP
bound `θ_t = 1 + 1/(t+1)`."  (At the last layer `U_h^*` is integration against one, of norm
`≤ 1`.) -/
theorem layer_ccp (hd : 1 ≤ d) (P : DirectedProblem V d) (𝔗 : PublicTable V d) (h r : ℕ)
    (hr : 1 ≤ r) (u : (j : ℕ) → Fin r → Word d j → ℝ) (ks : ℕ → List (TKey V d))
    (core : ℕ → TKey V d → Matrix (Fin r) (Fin r) ℚ) (κ ζ : ℝ) (hκ : 0 ≤ κ) (hζ : 0 ≤ ζ)
    (hNC : ∀ j < h, NCAt P (u j) κ) (hK : KeysOK P 𝔗 ks h) (hC : CoreErr P 𝔗 h r u ks core ζ)
    (hθ : (1 + κ) ^ 2 + ζ ≤ 1 + 1 / ((h : ℝ) + 1)) :
    (mkObj r h ks core).LayerCCP h :=
  N.layer_ccp hd P 𝔗 h r hr u ks core κ ζ hκ hζ hNC hK hC hθ

end Walks

/-! ## The CIT-N bundles (assemblies of the nodes above at the parameters `mkPar`) -/

section Bundles

variable {d : ℕ}

/-- **Node CN-G1 (near-contraction of CIT-N's columns).**  Source: Lemma 8 (2) "`‖U‖² ≤ 1 + ρ +
4ζ_G/δ²`" with §5.9 item 4 "`ζ_G, ρ ≤ …` … Also `κ ≤ 1/(4h)`": at `mkPar`, `ρ + 4ζ_G/δ² ≤ 1/(3X)`,
so `‖U_j‖ ≤ 1 + 1/X`; `U_0 = [1]`.  Plan: CN-C3 at `μ = lm`, `y_i = yC(c_i)`, `c_i` the herded
masses (in `(0,1]`), `Gt = gTil` (symmetric), `ldlQ_sound`/`ldlQ_posDef` (K-LA, proved) and the
interface `InvQUnitLowerStmt` for `L Li = 1`, `sqrtLoRel_bracket` (proved) for `D̂`, and the Gram
accuracy from CN-A, CN-F2 and `M_A2`. -/
theorem cuts_nc (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (h : ℕ) (η : ℚ)
    (hη : 0 < η) :
    ∀ j < h, NCAt P (citU P (mkPar p (Fintype.card V) h η) h j)
      (1 / (Xb (Fintype.card V) h η : ℝ)) :=
  N.cuts_nc @ldl_whiten @engA_err_c @gEnt_target @centres_mass hEA hInv hd p V P h η hη

/-- **Node CN-G2 (SUB at every interior cut of CIT-N).**  Source: §5.9 items 1–5 ("`ε₁ =
η/(32h√N_D)` and `W₁ = ((n+2)/ε₁)^{C_θ}` … `J₀ = ⌈(2/c)(log C + C log(n+1) + 2 log(1/δ₁))⌉` …
`M_c` and `ζ_A` with `s(J₀+1)B⁴(1/√M_c + √(24ζ_A)) ≤ δ₂`"), corrected by contact.check.md P1–P2:
`kθ` (fixing `θ` and the clipping coefficient) first, then the table constants, then `kp ≥ C_θ`.
Plan: `kθ₀` from CN-C1's `(c, C)`; `kp₀` = CN-D's `Cθ` at `θ = 1/(kθ+1)`; then CN-B2 (with CN-A,
CN-F1) gives `δ₂ = δ²/4`, CN-C1 gives `δ₁ ≤ δ`, CN-C2 gives `‖RV‖² ≤ 2δ`, CN-C3 gives `ρ'`, and
CN-D gives `ε ≤ min(η,1)/(8(h+1))` at `ε₁ = 1/X`. -/
theorem cuts_sub (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
        ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
          (𝔗 : PublicTable V d), TabConst a CJ k₀ 𝔗 → ∀ (h : ℕ) (η : ℚ), 0 < η →
          ∀ j, 1 ≤ j → j < h →
            SubAt P 𝔗 h j (citU P (mkPar ⟨kθ, kp, kc⟩ (Fintype.card V) h η) h j)
              (min (η : ℝ) 1 / (8 * ((h : ℝ) + 1))) :=
  N.cuts_sub @centre_hs @clip_tail @nys_resid @nys_contr @ldl_whiten @sub_nys @engA_err_c
    @ghat_target @gEnt_target @centres_mass hEA hInv hd

/-- **Node CN-G3 (the cores of CIT-N are accurate).**  Source: §5.9 item 7 "Core accuracy: entries
of `Γ̃` to `ζ_Γ` with `(4/δ²)·r_j r_{j−1}|keys_j|ζ_Γ + (rounding) ≤ ζ`" (with the `1/m` factor of
contact.check.md P5): here the Engine-A sample size `M_A3` uses the computed `Σ|W|`, and the
rounding grid `N` the key count and the width, so the total is `≤ ζ/4 + ζ/4`; the clamp to
`[−2, 2]` does not hurt since `|exact core| ≤ (1 + 1/X)² ≤ 2` (CN-G1).  Plan: CN-F3 (with the key
facts `κ.1 = t`, report arity `k`), CN-A, the bilinear identity `exactCore = W_{t+1} Γ W_tᵀ`,
`|rndC N x − x| ≤ 1/N` on `[−2,2]`. -/
theorem cuts_core (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) (p : Prec)
    (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d)
    (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ) (hη : 0 < η) :
    CoreErr P 𝔗 h (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h)
      (citU P (mkPar p (Fintype.card V) h η) h) (citKs P sE)
      (coreOf P 𝔗 sE (mkPar p (Fintype.card V) h η) h
        (citCuts P (mkPar p (Fintype.card V) h η) h)
        (widthOf P (citCuts P (mkPar p (Fintype.card V) h η) h) h))
      (1 / (Xb (Fintype.card V) h η : ℝ)) :=
  N.cuts_core @gamT_target @engA_err_c @cuts_nc hEA hInv hd p V P 𝔗 sE h η hη

/-- **Node CN-G6 (size of CIT-N).**  Source: §5.9 "Size. Width `r ≤ 1 + N_D·M_c`. Entries
`≤ h·|keysAt|`; `|keysAt| ≤ (n+1)n|L|·Ns^K q^{K mm}` (`I4.card_keysAt_le`). Dyadic core entries
with `O(log(h r |keys|/η) + log(1/δ))` bits. … The size is therefore
`≤ (n + tabW + h + ⌈1/η⌉ + 2)^{C(κ)}`, which is `contact_integration`'s size clause."  The exponent
`C` depends on `(kθ, kp)` (contact.check.md P2: `C` after the precision).  Plan: herded lists have
`≤ M_c` records per dart; deduplicated keys of a layer are distinct effective keys
(`effKeysAtList_subset`); entries `rndC N x ∈ [−2,2]` on the grid `1/N`; key sizes `≤ h + K·mm + 1`. -/
theorem citN_size (hd : 2 ≤ d) (kθ kp : ℕ) : ∃ C : ℕ, ∀ (kc : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] (P : DirectedProblem V d) (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ)
    (η : ℚ), 0 < η → ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
      (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
        (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C :=
  N.citN_size hd kθ kp

end Bundles

/-! ## Frozen-match checks: every node has the type `P_<node>` (`citnDefsNodes.lean`) -/

example : P_herd_approx := @herd_approx
example : P_nys_resid := @nys_resid
example : P_nys_contr := @nys_contr
example : P_ldl_whiten := @ldl_whiten
example : P_clip_tail := @clip_tail
example : P_kcol_split := @kcol_split
example : P_ghat_target := @ghat_target
example : P_gEnt_target := @gEnt_target
example : P_gamT_target := @gamT_target
example : P_engA_err_c := @engA_err_c
example : P_centre_hs := @centre_hs
example : P_sub_nys := @sub_nys
example : P_hyb_error := @hyb_error
example : P_layer_ccp := @layer_ccp
example : P_cuts_nc := @cuts_nc
example : P_cuts_sub := @cuts_sub
example : P_cuts_core := @cuts_core
example : P_citN_size := @citN_size
example : P_hrun_error := @hrun_error
example : P_centres_mass := @centres_mass
example : P_avoid_eq := @avoid_eq
example : P_cinst_target := @cinst_target
example : P_crun_live := @crun_live
example : P_stepK_eq := @stepK_eq

end NodesFile

/-! # Part 2: the target and the consumer check (context of `CITN.lean`, verbatim) -/

section TargetFile

open Finset
open scoped RealInnerProductSpace
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum

variable {d : ℕ}

/-- **Target `citN_spec`** (with the upstream interface hypotheses; COMPUTABLE-SIMPLIFIED.md §3
Step 5), **v1: monotone in `kθ`** (`∃ kθ₀, ∀ kθ ≥ kθ₀`; statement review S1, design report §12.1),
proved from the nodes `cuts_nc`, `cuts_sub`, `cuts_core`, `citN_size`, `hyb_error`, `layer_ccp` by
the conditional assembly `citN_spec_of_nodes` (`citnDefsNodes.lean`), which also uses the proved
`citKs_ok`, `final_arith`, `citU_zero`, `citN_endpointLE`. -/
theorem citN_spec_of (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
            (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |(citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).valT h M u v - I4.liveInt P 𝔗 h u v M| ≤ η) ∧
        (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
            (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).LayerCCP h ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).EndpointLE 1 :=
  citN_spec_of_nodes @cuts_nc @cuts_sub @cuts_core @citN_size @hyb_error @layer_ccp hEA hInv hd

/-! ## Consumer check: CIT-N gives the root's CIT statement -/

/-- The support enumeration by `Finset.toList` (noncomputable; used only in proofs). -/
noncomputable def suppEnumOf {V : Type} [DecidableEq V] (𝔗 : PublicTable V d) : SuppEnum 𝔗 :=
  ⟨fun i t p c ℓ => (𝔗.supp i t p c ℓ).toList, fun _ _ _ _ _ _ => Finset.mem_toList⟩

/-- **Consumer check (proved from the target):** CIT-N's outputs witness the statement of
`I4.contact_integration` (integration.md §4, the CIT node consumed by `jterm_approx`). -/
theorem citN_contact_integration (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d)
    (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ) :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
      (𝔗 : PublicTable V d) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
      ∃ o : ObjRepT V d,
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
            (u v : E) (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |o.valT h M u v - I4.liveInt P 𝔗 h u v M| ≤ η) ∧
        ∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          o.size ≤ (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C := by
  obtain ⟨kθ₀, hspec⟩ := citN_spec_of hEA hInv hd
  obtain ⟨kp₀, hkp⟩ := hspec kθ₀ le_rfl a CJ k₀ ha hCJ
  obtain ⟨C, hC⟩ := hkp kp₀ 0 le_rfl
  refine ⟨C, fun V _ _ P 𝔗 h η hη hT => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hC V P 𝔗 (suppEnumOf 𝔗) h η hη hT
  exact ⟨_, h1, h2⟩

/-- The statement of `citN_contact_integration` **is** the root's `I4.contact_integration`. -/
example (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    ∀ (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ),
      type_of% (I4.contact_integration hd a CJ k₀ ha hCJ) :=
  citN_contact_integration hEA hInv hd


/-! ## The hypothesis-free target (the upstream interfaces are root theorems) -/

/-- The interface `EngASpecStmt` (ENGINE-A) is the root theorem `EngA.engA_spec`
(`engaFinal.lean`). -/
example : EngASpecStmt := EngA.engA_spec

/-- The interface `InvQUnitLowerStmt` (K-LA) is the root theorem `KLA.invQ_unitLower`
(`klakitFinal.lean`). -/
example : InvQUnitLowerStmt := @KLA.invQ_unitLower

/-- **Target `citN_spec`** (COMPUTABLE-SIMPLIFIED.md §3 Step 5: "`citN_spec`: `∃ kθ, ∀ a CJ k₀,
0 < a → 0 ≤ CJ → ∃ kp₀, ∀ kp ≥ kp₀, ∃ C,` the `I4.contact_integration` statement for
`citN ⟨kθ, kp, _⟩`, plus Proposition 13 (layer norms `≤ (1+κ)² + ζ`) and an endpoint bound"), in
the v1 monotone form of `citN_spec_of`, with no hypothesis but `2 ≤ d`: the interface hypotheses
`EngASpecStmt` and `InvQUnitLowerStmt` of `citN_spec_of` are discharged by the root theorems
`EngA.engA_spec` and `KLA.invQ_unitLower` (design report §5, §12.1 S4, §12.5.5). -/
theorem citN_spec (hd : 2 ≤ d) :
    ∃ kθ₀ : ℕ, ∀ kθ : ℕ, kθ₀ ≤ kθ → ∀ (a CJ : ℝ) (k₀ : ℕ), 0 < a → 0 ≤ CJ →
      ∃ kp₀ : ℕ, ∀ kp kc : ℕ, kp₀ ≤ kp →
      ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
        (𝔗 : PublicTable V d) (sE : SuppEnum 𝔗) (h : ℕ) (η : ℚ), 0 < η → TabConst a CJ k₀ 𝔗 →
        (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (u v : E)
            (M : TKey V d → E →L[ℝ] E), UnitData u v M →
          |(citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).valT h M u v - I4.liveInt P 𝔗 h u v M| ≤ η) ∧
        (∀ K Ns mm B : ℕ, TabBound 𝔗 K Ns mm B →
          (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).size ≤
            (Fintype.card V + tabW d K Ns mm B + h + ⌈η⁻¹⌉₊ + 2) ^ C) ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).LayerCCP h ∧
        (citN ⟨kθ, kp, kc⟩ V P 𝔗 sE h η).EndpointLE 1 :=
  citN_spec_of EngA.engA_spec @KLA.invQ_unitLower hd

/-- The statement of `citN_spec` **is** the conclusion of the frozen target `citN_spec_of`. -/
example (hEA : EngASpecStmt) (hInv : InvQUnitLowerStmt) (hd : 2 ≤ d) :
    type_of% (citN_spec (d := d) hd) :=
  citN_spec_of hEA hInv hd

/-- **Consumer check, hypothesis-free:** CIT-N's outputs witness the statement of the root's
`I4.contact_integration` with no interface hypothesis left. -/
example (hd : 2 ≤ d) :
    ∀ (a CJ : ℝ) (k₀ : ℕ) (ha : 0 < a) (hCJ : 0 ≤ CJ),
      type_of% (I4.contact_integration hd a CJ k₀ ha hCJ) :=
  citN_contact_integration EngA.engA_spec @KLA.invQ_unitLower hd

end TargetFile

end CritFPTAS.CITN
