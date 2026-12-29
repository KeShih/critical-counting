import CritFPTAS.SCN10Defs
import CritFPTAS.SCN10Lemmas
import CritFPTAS.SCN10N_hellG_hcE_le
import CritFPTAS.SCN10N_hEdge_bound
import CritFPTAS.SCN10N_ent_bound
import CritFPTAS.SCN10N_wtRec_colsum_le
import CritFPTAS.SCN10N_entStep_le_var
import CritFPTAS.SCN10N_postE_succ_ratio
import CritFPTAS.SCN10N_postE_pin_set
import CritFPTAS.SCN10N_varStep_le
import CritFPTAS.SCN10N_occ_lower
import CritFPTAS.SCN10N_hcEnt_nonneg
import CritFPTAS.SCN10N_Phi_grid
import CritFPTAS.SCN10N_Phi_step
import CritFPTAS.SCN10N_ann_eps
import CritFPTAS.SCN10N_cov_rowsum_le_opMass
import CritFPTAS.SCN10N_var_opMass_le
import CritFPTAS.SCN10N_hcE_tilt
import CritFPTAS.SCN10N_hcVar_lin
import CritFPTAS.SCN10N_logmgf_le
import CritFPTAS.SCN10N_dv_hc
import CritFPTAS.SCN10N_occGap_of_cov
import CritFPTAS.SCN10N_annLaw_mix
import CritFPTAS.SCN10N_dirForm_exp_le

/-!
# SCN10 (obligation `scn10`): assembly (`SCN10Final`)

Restates every frozen declaration of `SCN10Nodes.lean` (46 declarations: 22 proved helpers from
`SCN10Lemmas`, 22 open nodes discharged from `SCN10N_<node>.<node>_proof`, and the 2 assembled
lemmas `resEnt_nonneg`, `resEnt_le`) and every target of `SCN10.lean` (8 declarations: `geom_tail_le`
from `SCN10Lemmas` and the 7 targets with their frozen proofs). Never imports `SCN10Nodes`,
`SCN10Sub`, or `SCN10`. Design report: `reports/SCN10-design.md`.
-/

noncomputable section

set_option linter.unusedSectionVars false

universe uV

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

/-! ## Part (ii): the constant-activity bound (`SCN10Nodes.lean`) -/

section TwoPoint

/-- Helper `xlogx_sub_le` (`SCN10Nodes.lean:48`). -/
theorem xlogx_sub_le {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    x * Real.log x - x * Real.log m ≤ x ^ 2 / m - x :=
  L.xlogx_sub_le hx hm

/-- Two-point inequality `binEnt_le_hellG` (`SCN10Nodes.lean:61`, `proof/levels.md:141`). -/
theorem binEnt_le_hellG {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binEnt p a b ≤ 2 * hellG a b :=
  L.binEnt_le_hellG hp0 hp1 ha hb

/-- Nonnegativity `hellG_nonneg` (`SCN10Nodes.lean:111`). -/
theorem hellG_nonneg (a b : ℝ) : 0 ≤ hellG a b :=
  L.hellG_nonneg a b

/-- Symmetry `hellG_symm` (`SCN10Nodes.lean:113`). -/
theorem hellG_symm (a b : ℝ) : hellG a b = hellG b a :=
  L.hellG_symm a b

/-- Diagonal `hellG_self` (`SCN10Nodes.lean:115`). -/
theorem hellG_self (a : ℝ) : hellG a a = 0 :=
  L.hellG_self a

/-- Joint convexity `hellG_mix` (`SCN10Nodes.lean:120`, `proof/levels.md:141`). -/
theorem hellG_mix {p a₁ a₂ b₁ b₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    hellG (p * a₁ + (1 - p) * a₂) (p * b₁ + (1 - p) * b₂) ≤
      p * hellG a₁ b₁ + (1 - p) * hellG a₂ b₂ :=
  L.hellG_mix hp0 hp1 ha₁ ha₂ hb₁ hb₂

end TwoPoint

section LowAct

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Node `hellG_hcE_le` (`SCN10Nodes.lean:153`, `proof/levels.md:141`). -/
theorem hellG_hcE_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (φ ψ : Finset V → ℝ) :
    hellG (hcE G b T (fun J => φ J ^ 2)) (hcE G b T (fun J => ψ J ^ 2)) ≤
      hcE G b T (fun J => (φ J - ψ J) ^ 2) :=
  hellG_hcE_le_proof hb T φ ψ

/-- One-site split `hcE_split` (`SCN10Nodes.lean:160`, `proof/levels.md:141`). -/
theorem hcE_split {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x : V} (hx : x ∈ T)
    (h : Finset V → ℝ) :
    hcE G b T h = hcOcc G b T x * hcE G b (delN G T x) (fun J => h (insert x J)) +
      (1 - hcOcc G b T x) * hcE G b (T.erase x) h :=
  L.hcE_split hb hx h

/-- Occupation bound `hcOcc_le_act` (`SCN10Nodes.lean:181`, `proof/levels.md:141`). -/
theorem hcOcc_le_act {u : ℝ} (hu : 0 ≤ u) (T : Finset V) (x : V) :
    hcOcc G (fun _ => u) T x ≤ u / (1 + u) :=
  L.hcOcc_le_act hu T x

/-- Partition-function ratio `Z_le_pow_sdiff` (`SCN10Nodes.lean:196`, `proof/levels.md:141`). -/
theorem Z_le_pow_sdiff {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (h : T' ⊆ T) :
    Z G lam T ≤ (1 + lam) ^ (T \ T').card * Z G lam T' :=
  L.Z_le_pow_sdiff hl h

/-- Induced-subgraph domination `hcE_sub_le` (`SCN10Nodes.lean:222`, `proof/levels.md:141`). -/
theorem hcE_sub_le {lam : ℝ} (hl : 0 ≤ lam) {T T' : Finset V} (hTT' : T' ⊆ T) (h : Finset V → ℝ)
    (hh : ∀ J ∈ indepSets G T, 0 ≤ h J) :
    hcE G (fun _ => lam) T' h ≤ (1 + lam) ^ (T \ T').card * hcE G (fun _ => lam) T h :=
  L.hcE_sub_le hl hTT' h hh

/-- Nonnegativity `hEdge_nonneg` (`SCN10Nodes.lean:247`). -/
theorem hEdge_nonneg (u : ℝ) (T : Finset V) (x : V) (f : Finset V → ℝ) : 0 ≤ hEdge G u T x f :=
  L.hEdge_nonneg u T x f

/-- Peeling bound `hellG_peel` (`SCN10Nodes.lean:254`, `proof/levels.md:141`). -/
theorem hellG_peel {u : ℝ} (hu : 0 ≤ u) {T : Finset V} {w : V} (hw : w ∈ T) (f : Finset V → ℝ) :
    hellG (hcE G (fun _ => u) (T.erase w) (fun J => f J ^ 2)) (hcE G (fun _ => u) T (fun J => f J ^ 2)) ≤
      u / (1 + u) * hEdge G u T w f :=
  L.hellG_peel hu hw f

/-- Node `hEdge_bound` (`SCN10Nodes.lean:286`, `proof/levels.md:141-143`). -/
theorem hEdge_bound {d : ℕ} {u : ℝ} (hu : 0 < u) [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (f : Finset V → ℝ) :
    ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 → ∀ x ∈ T,
      hEdge G u T x f ≤ hcE G (fun _ => u) T (fun J =>
        ∑ z ∈ T, flipSq G T f J z * wtRec G (lowC0 d u) (lowTheta d u) L x z) :=
  hEdge_bound_proof hu hdeg f

/-- Entropy chain rule `ent_split` (`SCN10Nodes.lean:296`, `proof/levels.md:141`). -/
theorem ent_split {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {x : V} (hx : x ∈ T)
    (g : Finset V → ℝ) :
    hcEnt G b T g =
      binEnt (hcOcc G b T x) (hcE G b (delN G T x) (fun J => g (insert x J))) (hcE G b (T.erase x) g) +
        hcOcc G b T x * hcEnt G b (delN G T x) (fun J => g (insert x J)) +
        (1 - hcOcc G b T x) * hcEnt G b (T.erase x) g :=
  L.ent_split hb hx g

/-- Node `ent_bound` (`SCN10Nodes.lean:310`, `proof/levels.md:139-143`). -/
theorem ent_bound {d : ℕ} {u : ℝ} (hu : 0 < u) [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1)
    (f : Finset V → ℝ) :
    ∀ (L : ℕ) (T : Finset V), T.card ≤ L + 1 →
      hcEnt G (fun _ => u) T (fun J => f J ^ 2) ≤
        2 * hcE G (fun _ => u) T (fun J =>
          ∑ z ∈ T, flipSq G T f J z * ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) L x z) :=
  ent_bound_proof hu hdeg f

/-- Node `wtRec_colsum_le` (`SCN10Nodes.lean:321`, `proof/levels.md:143`). -/
theorem wtRec_colsum_le [Fintype V] {d : ℕ} {c₀ θ : ℝ} (hc : 0 ≤ c₀) (hθ : 0 ≤ θ)
    (hθd : ((d : ℝ) + 1) * θ ≤ 1 / 2) (hdeg : ∀ v, G.degree v ≤ d + 1) (L : ℕ) (z : V) :
    ∑ x, wtRec G c₀ θ L x z ≤ 2 * c₀ :=
  wtRec_colsum_le_proof hc hθ hθd hdeg L z

end LowAct

/-- Small-activity threshold `lowTheta_le` (`SCN10Nodes.lean:330`, `proof/levels.md:139`). -/
theorem lowTheta_le {d : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ lowU0 d) :
    ((d : ℝ) + 1) * lowTheta d u ≤ 1 / 2 :=
  L.lowTheta_le hu0 hu

/-! ## Part (i): comparison along the announcement process (`SCN10Nodes.lean`) -/

section Clock

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Per-step entropy chain rule `postEnt_split` (`SCN10Nodes.lean:393`, `proof/levels.md:131`). -/
theorem postEnt_split (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (g : Finset V → ℝ) :
    postEnt M A k g =
      ∑ N ∈ M.B.powerset, M.transProb A k N * postEnt M (A ∪ N) (k + 1) g + entStep M A k g :=
  L.postEnt_split hM hA k g

/-- Node `entStep_le_var` (`SCN10Nodes.lean:405`, `proof/levels.md:131`). -/
theorem entStep_le_var (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    entStep M A k g ≤ stepVar M A k g / M.postE A k g :=
  entStep_le_var_proof hM hA k g hg

/-- Thinning transition bound `transProb_le_pow` (`SCN10Nodes.lean:411`). -/
theorem transProb_le_pow (hM : M.Valid) (A : Finset V) (k : ℕ) (N : Finset V) :
    M.transProb A k N ≤ M.ε ^ N.card * M.postE A k (setInd N) :=
  L.transProb_le_pow hM A k N

/-- Node `postE_succ_ratio` (`SCN10Nodes.lean:432`). -/
theorem postE_succ_ratio (hM : M.Valid) (hε1 : M.ε < 1) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) :
    (1 - M.ε) ^ M.S.card * M.postE A k g ≤ M.postE A (k + 1) g ∧
      M.postE A (k + 1) g ≤ ((1 - M.ε) ^ M.S.card)⁻¹ * M.postE A k g :=
  postE_succ_ratio_proof hM hε1 hA k g hg

/-- Node `postE_pin_set` (`SCN10Nodes.lean:440`). -/
theorem postE_pin_set (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {N : Finset V} (hNA : Disjoint N A) (g : Finset V → ℝ) :
    M.postE A k (fun I => setInd N I * g I) = M.postE A k (setInd N) * M.postE (A ∪ N) k g :=
  postE_pin_set_proof hM hA k hNA g

/-- Node `varStep_le` (`SCN10Nodes.lean:449`, `proof/levels.md:131`). -/
theorem varStep_le (hM : M.Valid) (hB : M.B = M.S) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) (g : Finset V → ℝ) (hg : ∀ I, 0 ≤ g I) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hεc : 4 * (M.S.card : ℝ) * M.ε ≤ c)
    (hc : ∀ N ∈ indepSets M.G (M.avail A), c ^ N.card ≤ M.postE A k (setInd N)) :
    stepVar M A k g ≤
      M.ε * ∑ z ∈ M.avail A, M.postMean A k z * (M.postE (insert z A) k g - M.postE A k g) ^ 2 +
        16 * (M.S.card : ℝ) ^ 2 * M.ε ^ 2 * M.postE A k g ^ 2 / c ^ 2 :=
  varStep_le_proof hM hB hA k g hg hc0 hc1 hεc hc

/-- Tower property `tower_postE` (`SCN10Nodes.lean:460`, `proof/adversary.md` §31.3). -/
theorem tower_postE (hM : M.Valid) (k : ℕ) (h : Finset V → ℝ) :
    ∑ r ∈ M.recs k, M.recordProb r * M.postE (annSet r) k h = hcE M.G M.a M.S h :=
  L.tower_postE hM k h

end Clock

section ClockN10

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Node `occ_lower` (`SCN10Nodes.lean:500`, `proof/levels.md:131`). -/
theorem occ_lower {d : ℕ} [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {lam Λ : ℝ} (hl : 0 < lam)
    (hlΛ : lam ≤ Λ) (T : Finset V) {N : Finset V} (hN : N ∈ indepSets G T) :
    (lam / (1 + Λ) ^ (d + 2)) ^ N.card ≤ hcE G (fun _ => lam) T (setInd N) :=
  occ_lower_proof hdeg hl hlΛ T hN

/-- Node `hcEnt_nonneg` (`SCN10Nodes.lean:506`). -/
theorem hcEnt_nonneg {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J ∈ indepSets G T, 0 ≤ g J) : 0 ≤ hcEnt G b T g :=
  hcEnt_nonneg_proof hb T g hg

/-- Initial value `Phi_zero` (`SCN10Nodes.lean:511`). -/
theorem Phi_zero (S : Finset V) {lam ε : ℝ} (hl : 0 ≤ lam) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (g : Finset V → ℝ) :
    Phi (n10Clock G S lam ε) 0 g = hcEnt G (fun _ => lam) S g :=
  L.Phi_zero S hl hε0 hε1 g

/-- Node `Phi_grid` (`SCN10Nodes.lean:531`, `proof/levels.md:133`). -/
theorem Phi_grid (S : Finset V) {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) {j : ℕ} (hj : 0 < j)
    (g : Finset V → ℝ) :
    Phi (n10Clock G S lam (1 - Real.exp (-(τ / j)))) j g = resEnt G lam τ S g :=
  Phi_grid_proof S hl hτ hj g

end ClockN10

/-- Discrete reverse Gronwall `seq_rev_gronwall` (`SCN10Nodes.lean:541`, `proof/levels.md:133`). -/
theorem seq_rev_gronwall : ∀ (K : ℕ) (Φ c e : ℕ → ℝ), (∀ k, 0 ≤ c k) → (∀ k, 0 ≤ e k) →
    (∀ k < K, Φ k ≤ (1 + c k) * (Φ (k + 1) + e k)) →
    Φ 0 ≤ (∏ k ∈ range K, (1 + c k)) * (Φ K + ∑ k ∈ range K, e k) :=
  L.seq_rev_gronwall

section Glue

variable {V : Type uV} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Node `Phi_step` (`SCN10Nodes.lean:575`, `proof/levels.md:131-133`). -/
theorem Phi_step {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) {Cg : ℝ} (hCg : 0 < Cg)
    (hgap : OccGapBound.{uV} d T₀ Cg) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    {t ε : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεS : 4 * (S.card : ℝ) * ε ≤ occLowC d T₀) (hεt : 2 * ε * Cg ≤ t * occLowC d T₀)
    (k : ℕ) (hk : t + gridT ε k ≤ T₀) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) k g ≤
      (1 + (2 * Cg / occLowC d T₀) * ε / (t + gridT ε k)) *
        (Phi (n10Clock G S (lamc d * Real.exp (-t)) ε) (k + 1) g +
          16 * (S.card : ℝ) ^ 2 * ε ^ 2 * hcE G (fun _ => lamc d * Real.exp (-t)) S g /
            occLowC d T₀ ^ 2) :=
  Phi_step_proof hd hT₀ hCg hgap hdeg S ht ht1 hε0 hε1 hεS hεt k hk g hg

/-- Node `ann_eps` (`SCN10Nodes.lean:593`, `proof/levels.md:133`). -/
theorem ann_eps {d : ℕ} (hd : 2 ≤ d) {T₀ : ℝ} (hT₀ : 1 < T₀) {Cg : ℝ} (hCg : 0 < Cg)
    (hgap : OccGapBound.{uV} d T₀ Cg) (hdeg : ∀ v, G.degree v ≤ d + 1) (S : Finset V)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (g : Finset V → ℝ) (hg : ∀ J, 0 ≤ g J) :
    ∃ C'' : ℝ, ∀ᶠ j : ℕ in Filter.atTop,
      hcEnt G (fun _ => lamc d * Real.exp (-t)) S g ≤
        (T₀ / t) ^ (2 * Cg / occLowC d T₀) * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g +
          C'' * (1 - Real.exp (-((T₀ - t) / j))) :=
  ann_eps_proof hd hT₀ hCg hgap hdeg S ht ht1 g hg

end Glue

/-! ## The duality step: covariance row sums and entropy duality (`SCN10Nodes.lean`) -/

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Node `cov_rowsum_le_opMass` (`SCN10Nodes.lean:613`, `proof/levels.md:133`). -/
theorem cov_rowsum_le_opMass [Fintype V] {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {x : V}
    (hx : x ∈ T) :
    ∑ y ∈ T, |hcCov G b T (occ x) (occ y)| ≤
      ∑ l ∈ range (T.card + 1), SCGen.varf G b T x * opMass G b ord T x l :=
  cov_rowsum_le_opMass_proof hb hord hx

/-- Node `var_opMass_le` (`SCN10Nodes.lean:624`, `proof/levels.md:133`). -/
theorem var_opMass_le {d : ℕ} (hd : 2 ≤ d) [Fintype V] (hdeg : ∀ v, G.degree v ≤ d + 1) {s : ℝ}
    (hs : 0 < s) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2)))
    {ord : Finset V → V → List V} (hord : SCGen.IsSlotOrder G ord) {T : Finset V} {x : V}
    (hx : x ∈ T) (l : ℕ) :
    SCGen.varf G b T x * opMass G b ord T x l ≤
      ((d : ℝ) + 1) * Real.exp (-(SCAng.scH d * (s / 2) * ((l - 1 : ℕ) : ℝ))) :=
  var_opMass_le_proof hd hdeg hs hb hord hx l

/-- Schur test `quad_le_rowsum` (`SCN10Nodes.lean:634`, `proof/levels.md:133`). -/
theorem quad_le_rowsum (T : Finset V) (c : V → V → ℝ) (hsym : ∀ x y, c x y = c y x) {R : ℝ}
    (hR : ∀ x ∈ T, ∑ y ∈ T, |c x y| ≤ R) (h : V → ℝ) :
    ∑ x ∈ T, ∑ y ∈ T, h x * h y * c x y ≤ R * ∑ x ∈ T, h x ^ 2 :=
  L.quad_le_rowsum T c hsym hR h

/-- Node `hcE_tilt` (`SCN10Nodes.lean:673`, `proof/levels.md:133`). -/
theorem hcE_tilt {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) (θ : ℝ)
    (F : Finset V → ℝ) :
    hcE G b T (fun J => Real.exp (θ * linStat h J) * F J) =
      hcE G b T (fun J => Real.exp (θ * linStat h J)) * hcE G (tiltAct b h θ) T F :=
  hcE_tilt_proof hb T h θ F

/-- Node `hcVar_lin` (`SCN10Nodes.lean:680`). -/
theorem hcVar_lin {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) :
    hcVar G b T (linStat h) = ∑ x ∈ T, ∑ y ∈ T, h x * h y * hcCov G b T (occ x) (occ y) :=
  hcVar_lin_proof hb T h

/-- Node `logmgf_le` (`SCN10Nodes.lean:687`, `proof/levels.md:133`). -/
theorem logmgf_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (h : V → ℝ) {M : ℝ}
    (hvar : ∀ θ ∈ Set.Icc (0 : ℝ) 1, hcVar G (tiltAct b h θ) T (linStat h) ≤ M) :
    Real.log (hcE G b T (fun J => Real.exp (linStat h J))) ≤ hcE G b T (linStat h) + M / 2 :=
  logmgf_le_proof hb T h hvar

/-- Node `dv_hc` (`SCN10Nodes.lean:695`, `proof/levels.md:133`). -/
theorem dv_hc {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J, 0 ≤ g J) (hm : 0 < hcE G b T g) (F : Finset V → ℝ) :
    hcE G b T (fun J => g J * F J) / hcE G b T g ≤
      hcEnt G b T g / hcE G b T g + Real.log (hcE G b T (fun J => Real.exp (F J))) :=
  dv_hc_proof hb T g hg hm F

end Static

/-- Node `occGap_of_cov` (`SCN10Nodes.lean:708`, `proof/levels.md:133`). -/
theorem occGap_of_cov {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C) (hrow : CovRowBound.{uV} d C)
    {T₀ : ℝ} (hT₀ : 0 < T₀) : OccGapBound.{uV} d T₀ (4 + 2 * C * (T₀ + 1)) :=
  occGap_of_cov_proof hd hC hrow hT₀

/-! ## Averaging back to the start law (`SCN10Nodes.lean`) -/

section Average

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Node `annLaw_mix` (`SCN10Nodes.lean:720`, `proof/adversary.md` §31.3). -/
theorem annLaw_mix {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (S : Finset V) (h : Finset V → ℝ) :
    ∑ A ∈ indepSets G S, annLaw G lam τ S A *
        hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => h (A ∪ J)) =
      hcE G (fun _ => lam) S h :=
  annLaw_mix_proof hl hτ S h

/-- Helper `union_mem_availS` (`SCN10Nodes.lean:728`). -/
theorem union_mem_availS {S A K : Finset V} (hA : A ∈ indepSets G S)
    (hK : K ∈ indepSets G (availS G S A)) : A ∪ K ∈ indepSets G S :=
  L.union_mem_availS hA hK

/-- Flip feasibility on pinned graph `dirTerm_pinned_le` (`SCN10Nodes.lean:746`, `proof/levels.md:145`). -/
theorem dirTerm_pinned_le {S A : Finset V} (hA : A ∈ indepSets G S) {J : Finset V}
    (hJ : J ∈ indepSets G (availS G S A)) (f : Finset V → ℝ) :
    dirTerm G (availS G S A) (fun K => f (A ∪ K)) J ≤ dirTerm G S f (A ∪ J) :=
  L.dirTerm_pinned_le hA hJ f

/-- Nonnegativity of residual entropy `resEnt_nonneg` (`SCN10Nodes.lean:776`). -/
theorem resEnt_nonneg {lam τ : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (S : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J, 0 ≤ g J) : 0 ≤ resEnt G lam τ S g := by
  unfold resEnt
  refine sum_nonneg fun A _ => mul_nonneg (annLaw_nonneg hl hτ S A) ?_
  exact hcEnt_nonneg (fun _ => mul_nonneg hl (Real.exp_pos _).le) _ _ fun J _ => hg _

/-- Node `dirForm_exp_le` (`SCN10Nodes.lean:784`, `proof/lineartrain.md` (165)). -/
theorem dirForm_exp_le {lam : ℝ} (hl : 0 < lam) (S : Finset V) (F : Finset V → ℝ) {s : ℝ}
    (hs : 0 ≤ s) :
    dirForm G (fun _ => lam) S (fun J => Real.exp (s * F J / 2)) ≤
      (1 + max lam lam⁻¹) * (s ^ 2 / 4) *
        hcE G (fun _ => lam) S (fun J => Real.exp (s * F J) * gradPlus G S F J) :=
  dirForm_exp_le_proof hl S F hs

end Average

section AverageGlue

variable {V : Type uV} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Averaging residual entropy `resEnt_le` (`SCN10Nodes.lean:801`, `proof/levels.md:145`). -/
theorem resEnt_le {d : ℕ} {lam τ C : ℝ} (hl : 0 ≤ lam) (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hlow : LowActBound.{uV} d (lam * Real.exp (-τ)) C) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (S : Finset V) (f : Finset V → ℝ) :
    resEnt G lam τ S (fun J => f J ^ 2) ≤ C * dirForm G (fun _ => lam) S f := by
  have hu : 0 ≤ lam * Real.exp (-τ) := mul_nonneg hl (Real.exp_pos _).le
  have hbu : ∀ _ : V, (0 : ℝ) ≤ lam * Real.exp (-τ) := fun _ => hu
  unfold resEnt
  calc ∑ A ∈ indepSets G S, annLaw G lam τ S A *
          hcEnt G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => f (A ∪ J) ^ 2)
      ≤ ∑ A ∈ indepSets G S, annLaw G lam τ S A *
          (C * hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A)
            (fun J => dirTerm G S f (A ∪ J))) := by
        refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (annLaw_nonneg hl hτ S A)
        refine le_trans (hlow G hdeg (availS G S A) (fun K => f (A ∪ K))) ?_
        refine mul_le_mul_of_nonneg_left ?_ hC
        exact hcE_mono hbu fun J hJ => dirTerm_pinned_le hA hJ f
    _ = C * ∑ A ∈ indepSets G S, annLaw G lam τ S A *
          hcE G (fun _ => lam * Real.exp (-τ)) (availS G S A) (fun J => dirTerm G S f (A ∪ J)) := by
        rw [mul_sum]; refine sum_congr rfl fun A _ => by ring
    _ = C * dirForm G (fun _ => lam) S f := by
        rw [annLaw_mix hl hτ S (dirTerm G S f)]; rfl

end AverageGlue

/-! ## Frozen targets (`SCN10.lean`) -/

/-- Geometric tail helper `geom_tail_le` (`SCN10.lean:41`). -/
theorem geom_tail_le {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (n : ℕ) :
    ∑ l ∈ range (n + 1), K * Real.exp (-(a * ((l - 1 : ℕ) : ℝ))) ≤ K * (2 + 1 / a) :=
  L.geom_tail_le ha hK n

/-- Target `cov_rowsum` (`SCN10.lean:77`, `proof/levels.md:133`). -/
theorem cov_rowsum (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (s : ℝ), 0 < s → ∀ b : V → ℝ,
          (∀ v, 0 ≤ b v ∧ b v ≤ lamc d * Real.exp (-(s / 2))) → ∀ x ∈ T,
            ∑ y ∈ T, |hcCov G b T (occ x) (occ y)| ≤ C * (1 + 1 / s) := by
  have hh := SCAng.scH_pos hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hA : 0 < 2 / SCAng.scH d := div_pos two_pos hh
  refine ⟨2 * ((d : ℝ) + 1) * (1 + 2 / SCAng.scH d),
    mul_pos (mul_pos two_pos hd1) (by linarith), ?_⟩
  intro V _ _ G _ hdeg T s hs b hb x hx
  have hord := SCGen.isSlotOrder_canon (G := G)
  refine le_trans (cov_rowsum_le_opMass (fun v => (hb v).1) hord hx) ?_
  refine le_trans (sum_le_sum fun l _ => var_opMass_le hd hdeg hs hb hord hx l) ?_
  have ha : 0 < SCAng.scH d * (s / 2) := by positivity
  refine le_trans (geom_tail_le ha hd1.le T.card) ?_
  have e : 1 / (SCAng.scH d * (s / 2)) = 2 / SCAng.scH d * (1 / s) := by field_simp
  rw [e]
  have hB : 0 < 1 / s := by positivity
  nlinarith [mul_pos hd1 hA, mul_pos hd1 hB, mul_pos (mul_pos hd1 hA) hB]

/-- Target `occGap_le` (`SCN10.lean:103`, `proof/levels.md:133`). -/
theorem occGap_le (d : ℕ) (hd : 2 ≤ d) (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (s : ℝ), 0 < s → s ≤ T₀ →
          ∀ g : Finset V → ℝ, (∀ J, 0 ≤ g J) →
            hcE G (fun _ => lamc d * Real.exp (-s)) T g *
                occGap G (fun _ => lamc d * Real.exp (-s)) T g ≤
              C / s * hcEnt G (fun _ => lamc d * Real.exp (-s)) T g := by
  obtain ⟨C, hC, hrow⟩ := cov_rowsum.{uV} d hd
  have : 0 < 2 * C * (T₀ + 1) := mul_pos (mul_pos two_pos hC) (by linarith)
  exact ⟨4 + 2 * C * (T₀ + 1), by linarith, occGap_of_cov hd hC hrow hT₀⟩

/-- Target `ann_compare` (`SCN10.lean:120`, `proof/levels.md:129-133`). -/
theorem ann_compare (d : ℕ) (hd : 2 ≤ d) (T₀ : ℝ) (hT₀ : 1 < T₀) :
    ∃ B : ℕ, ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (S : Finset V) (t : ℝ), 0 < t → t ≤ 1 →
        ∀ g : Finset V → ℝ, (∀ J, 0 ≤ g J) →
          hcEnt G (fun _ => lamc d * Real.exp (-t)) S g ≤
            (T₀ / t) ^ B * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g := by
  obtain ⟨Cg, hCg, hgap⟩ := occGap_le.{uV} d hd T₀ (by linarith)
  refine ⟨⌈2 * Cg / occLowC d T₀⌉₊, ?_⟩
  intro V _ _ G _ hdeg S t ht ht1 g hg
  obtain ⟨C'', hev⟩ := ann_eps hd hT₀ hCg hgap hdeg S ht ht1 g hg
  have hlim := le_of_gridHit_le_add hev
  have hl : 0 ≤ lamc d * Real.exp (-t) := mul_nonneg (lamc_pos hd).le (Real.exp_pos _).le
  have hres := resEnt_nonneg (G := G) hl (by linarith : (0 : ℝ) ≤ T₀ - t) S g hg
  have hbase : 1 ≤ T₀ / t := by rw [le_div_iff₀ ht]; linarith
  calc hcEnt G (fun _ => lamc d * Real.exp (-t)) S g
      ≤ (T₀ / t) ^ (2 * Cg / occLowC d T₀) * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g :=
        hlim
    _ ≤ (T₀ / t) ^ ((⌈2 * Cg / occLowC d T₀⌉₊ : ℕ) : ℝ) *
          resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil _)) hres
    _ = (T₀ / t) ^ ⌈2 * Cg / occLowC d T₀⌉₊ * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S g := by
        rw [Real.rpow_natCast]

/-- Target `lowact_mlsi` (`SCN10.lean:149`, `proof/levels.md:139-145`). -/
theorem lowact_mlsi (d : ℕ) (hd : 2 ≤ d) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (f : Finset V → ℝ),
          hcEnt G (fun _ => u) T (fun J => f J ^ 2) ≤ C * dirForm G (fun _ => u) T f := by
  refine ⟨lowU0 d, by unfold lowU0; positivity, fun u hu hu0 => ?_⟩
  have hθ := lowTheta_le (d := d) hu.le hu0
  have hc0 : 0 < lowC0 d u := by unfold lowC0; positivity
  have hθ0 : 0 ≤ lowTheta d u := by unfold lowTheta; positivity
  refine ⟨4 * lowC0 d u, by positivity, ?_⟩
  intro V _ _ G _ hdeg T f
  have hb : ∀ _ : V, (0 : ℝ) ≤ u := fun _ => hu.le
  refine le_trans (ent_bound hu hdeg f T.card T (Nat.le_succ _)) ?_
  have hpt : ∀ J ∈ indepSets G T, (∑ z ∈ T, flipSq G T f J z *
      ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) T.card x z) ≤
        (2 * lowC0 d u) * dirTerm G T f J := by
    intro J _
    unfold dirTerm
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    have hw : ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) T.card x z ≤ 2 * lowC0 d u :=
      le_trans (sum_le_univ_sum_of_nonneg fun x => wtRec_nonneg hc0.le hθ0 _ x z)
        (wtRec_colsum_le hc0.le hθ0 hθ hdeg _ z)
    calc flipSq G T f J z * ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) T.card x z
        ≤ flipSq G T f J z * (2 * lowC0 d u) :=
          mul_le_mul_of_nonneg_left hw (flipSq_nonneg _ _ _ _)
      _ = 2 * lowC0 d u * flipSq G T f J z := by ring
  calc 2 * hcE G (fun _ => u) T (fun J => ∑ z ∈ T, flipSq G T f J z *
          ∑ x ∈ T, wtRec G (lowC0 d u) (lowTheta d u) T.card x z)
      ≤ 2 * hcE G (fun _ => u) T (fun J => (2 * lowC0 d u) * dirTerm G T f J) :=
        mul_le_mul_of_nonneg_left (hcE_mono hb hpt) (by norm_num)
    _ = 4 * lowC0 d u * dirForm G (fun _ => u) T f := by
        rw [hcE_const_mul]; unfold dirForm; ring

/-- Target `n10` (`SCN10.lean:189`, `proof/levels.md:122-126`). -/
theorem n10 (d : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (S : Finset V) (t : ℝ), 0 < t → t ≤ 1 → ∀ f : Finset V → ℝ,
          hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => f J ^ 2) ≤
            C * t ^ (-(B : ℤ)) * dirForm G (fun _ => lamc d * Real.exp (-t)) S f := by
  obtain ⟨u₀, hu₀, hlow⟩ := lowact_mlsi.{uV} d hd
  have hlc := lamc_pos hd
  set T₀ : ℝ := max 2 (Real.log (lamc d / u₀)) with hT₀def
  have hT₀ : 1 < T₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hT₀0 : 0 < T₀ := by linarith
  have hu : 0 < lamc d * Real.exp (-T₀) := mul_pos hlc (Real.exp_pos _)
  have huu₀ : lamc d * Real.exp (-T₀) ≤ u₀ := by
    have h1 : Real.log (lamc d / u₀) ≤ T₀ := le_max_right _ _
    have h2 : Real.exp (-T₀) ≤ Real.exp (-Real.log (lamc d / u₀)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log _), Real.exp_log (div_pos hlc hu₀)] at h2
    calc lamc d * Real.exp (-T₀) ≤ lamc d * (lamc d / u₀)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 hlc.le
      _ = u₀ := by field_simp
  obtain ⟨Cu, hCu, hlowu⟩ := hlow _ hu huu₀
  obtain ⟨B, hann⟩ := ann_compare.{uV} d hd T₀ hT₀
  refine ⟨B, Cu * T₀ ^ B, mul_pos hCu (pow_pos hT₀0 B), ?_⟩
  intro V _ _ G _ hdeg S t ht ht1 f
  have hl : 0 ≤ lamc d * Real.exp (-t) := mul_nonneg hlc.le (Real.exp_pos _).le
  have hτ : 0 ≤ T₀ - t := by linarith
  have hact : lamc d * Real.exp (-t) * Real.exp (-(T₀ - t)) = lamc d * Real.exp (-T₀) := by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hlow' : LowActBound.{uV} d (lamc d * Real.exp (-t) * Real.exp (-(T₀ - t))) Cu := by
    rw [hact]; exact hlowu
  have h1 := hann G hdeg S t ht ht1 (fun J => f J ^ 2) (fun J => sq_nonneg _)
  have h2 := resEnt_le hl hτ hCu.le hlow' hdeg S f
  have hpow : (T₀ / t) ^ B = T₀ ^ B * t ^ (-(B : ℤ)) := by
    rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  calc hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => f J ^ 2)
      ≤ (T₀ / t) ^ B * resEnt G (lamc d * Real.exp (-t)) (T₀ - t) S (fun J => f J ^ 2) := h1
    _ ≤ (T₀ / t) ^ B * (Cu * dirForm G (fun _ => lamc d * Real.exp (-t)) S f) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (div_pos hT₀0 ht).le B)
    _ = Cu * T₀ ^ B * t ^ (-(B : ℤ)) * dirForm G (fun _ => lamc d * Real.exp (-t)) S f := by
        rw [hpow]; ring

/-- Target `n10_pinned` (`SCN10.lean:236`, `proof/levels.md:122-124`). -/
theorem n10_pinned (d : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (S A : Finset V) (t : ℝ), 0 < t → t ≤ 1 → ∀ f : Finset V → ℝ,
          hcEnt G (fun _ => lamc d * Real.exp (-t)) (availS G S A) (fun J => f (A ∪ J) ^ 2) ≤
            C * t ^ (-(B : ℤ)) * hcE G (fun _ => lamc d * Real.exp (-t)) (availS G S A)
              (fun J => ∑ z ∈ availS G S A,
                if flipSet J z ∈ indepSets G (availS G S A) then
                  (f (A ∪ J) - f (A ∪ flipSet J z)) ^ 2 else 0) := by
  obtain ⟨B, C, hC, h⟩ := n10.{uV} d hd
  exact ⟨B, C, hC, fun G _ hdeg S A t ht ht1 f =>
    h G hdeg (availS G S A) t ht ht1 (fun J => f (A ∪ J))⟩

/-- Target `n10_exp` (`SCN10.lean:255`, `proof/lineartrain.md` (165)). -/
theorem n10_exp (d : ℕ) (hd : 2 ≤ d) :
    ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type uV} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, G.degree v ≤ d + 1) →
        ∀ (S : Finset V) (t : ℝ), 0 < t → t ≤ 1 → ∀ (F : Finset V → ℝ) (s : ℝ), 0 ≤ s →
          hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => Real.exp (s * F J)) ≤
            C * t ^ (-(B : ℤ)) * s ^ 2 *
              hcE G (fun _ => lamc d * Real.exp (-t)) S
                (fun J => Real.exp (s * F J) * gradPlus G S F J) := by
  obtain ⟨B, C, hC, h⟩ := n10.{uV} d hd
  have hlc := lamc_pos hd
  set R : ℝ := max (lamc d) (Real.exp 1 / lamc d) with hR
  have hR0 : 0 ≤ R := le_trans hlc.le (le_max_left _ _)
  refine ⟨B, C * (1 + R) / 4, by positivity, ?_⟩
  intro V _ _ G _ hdeg S t ht ht1 F s hs
  have hl : 0 < lamc d * Real.exp (-t) := mul_pos hlc (Real.exp_pos _)
  have hsq : (fun J => Real.exp (s * F J / 2) ^ 2) = (fun J => Real.exp (s * F J)) := by
    funext J; rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => Real.exp (s * F J)) ≤
      C * t ^ (-(B : ℤ)) * dirForm G (fun _ => lamc d * Real.exp (-t)) S
        (fun J => Real.exp (s * F J / 2)) := by
    have := h G hdeg S t ht ht1 (fun J => Real.exp (s * F J / 2))
    rwa [← hsq]
  have h2 := dirForm_exp_le (G := G) hl S F hs
  have hmax : max (lamc d * Real.exp (-t)) (lamc d * Real.exp (-t))⁻¹ ≤ R := by
    apply max_le
    · refine le_trans ?_ (le_max_left _ _)
      exact mul_le_of_le_one_right hlc.le (Real.exp_le_one_iff.mpr (by linarith))
    · refine le_trans ?_ (le_max_right _ _)
      have e : (lamc d * Real.exp (-t))⁻¹ = Real.exp t / lamc d := by
        rw [mul_inv, Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
      rw [e]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ht1) hlc.le
  have hE : 0 ≤ hcE G (fun _ => lamc d * Real.exp (-t)) S
      (fun J => Real.exp (s * F J) * gradPlus G S F J) :=
    hcE_nonneg (fun _ => hl.le) fun J _ => mul_nonneg (Real.exp_pos _).le (gradPlus_nonneg _ _ _)
  have ht' : 0 ≤ t ^ (-(B : ℤ)) := zpow_nonneg ht.le _
  have hCt : 0 ≤ C * t ^ (-(B : ℤ)) := mul_nonneg hC.le ht'
  calc hcEnt G (fun _ => lamc d * Real.exp (-t)) S (fun J => Real.exp (s * F J))
      ≤ C * t ^ (-(B : ℤ)) * dirForm G (fun _ => lamc d * Real.exp (-t)) S
          (fun J => Real.exp (s * F J / 2)) := h1
    _ ≤ C * t ^ (-(B : ℤ)) * ((1 + max (lamc d * Real.exp (-t)) (lamc d * Real.exp (-t))⁻¹) *
          (s ^ 2 / 4) * hcE G (fun _ => lamc d * Real.exp (-t)) S
            (fun J => Real.exp (s * F J) * gradPlus G S F J)) :=
        mul_le_mul_of_nonneg_left h2 hCt
    _ ≤ C * t ^ (-(B : ℤ)) * ((1 + R) * (s ^ 2 / 4) * hcE G (fun _ => lamc d * Real.exp (-t)) S
            (fun J => Real.exp (s * F J) * gradPlus G S F J)) := by
        apply mul_le_mul_of_nonneg_left _ hCt
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = C * (1 + R) / 4 * t ^ (-(B : ℤ)) * s ^ 2 * hcE G (fun _ => lamc d * Real.exp (-t)) S
            (fun J => Real.exp (s * F J) * gradPlus G S F J) := by ring

end CritFPTAS.SCN10
