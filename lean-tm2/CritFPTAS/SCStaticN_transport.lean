import CritFPTAS.SCStaticDefs
import CritFPTAS.snangFinal
import CritFPTAS.sngreenFinal
import CritFPTAS.SCForestCharge
import CritFPTAS.SCGenOrdPath
import CritFPTAS.snprobFinal
import CritFPTAS.SCRP
import CritFPTAS.SCRPN_rp_mvt
import CritFPTAS.SCHeatN_psh_angTree
import CritFPTAS.scclkrowsN_costNorm_pot
import CritFPTAS.AHPivotData
import CritFPTAS.ScaleLocal
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# SC-STATIC node [TRANSPORT]: proof (`static.md` §4 (Y7)–(Y12) and §5)

Proves `CritFPTAS.SCStatic.N.transport_proof` with the verbatim frozen type of
`CritFPTAS.SCStatic.N.transport` (`SCStaticNodes.lean`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace Tr

open Finset SimpleGraph

/-! ## §1. Elementary bounds and Gibbs bridges -/

section elem

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

lemma mass_nonneg (d t : ℕ) : 0 ≤ mass d t := by unfold mass; positivity

open Classical in
lemma augLiveSum_rho {m : ℕ} (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (hd : 2 ≤ d)
    (f : Fn d) (t : ℕ) :
    AH.augLiveSum P Qd (fun t w _ => f t w) t =
      ∑ w : Word d t, (if P.live w then mass d t * f t w else 0) := by
  unfold AH.augLiveSum
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, AH.postW_sum Qd hd w, one_mul]
  · rfl

lemma oddsF_pos (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 < oddsF d a := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold oddsF
  exact div_pos (by linarith) (by have := div_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith)

lemma oddsF_le_one (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1) : oddsF d a ≤ 1 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hq : 0 ≤ a / ((d : ℝ) - 1) := div_nonneg ha0 (by linarith)
  unfold oddsF
  rw [div_le_one (by linarith)]
  linarith

lemma oddsF_antitone (hd : 2 ≤ d) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    oddsF d b ≤ oddsF d a := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqa : 0 < 1 + a / ((d : ℝ) - 1) := by
    have := div_nonneg ha0 (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith
  have hqb : 0 < 1 + b / ((d : ℝ) - 1) := by
    have := div_nonneg (ha0.trans hab) (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1); linarith
  unfold oddsF
  rw [div_le_div_iff₀ hqb hqa]
  have hdiv : a / ((d : ℝ) - 1) ≤ b / ((d : ℝ) - 1) := div_le_div_of_nonneg_right hab (by linarith)
  nlinarith

lemma ordFac_pos (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : 0 < ordFac P Qd w ρ z := by
  classical
  unfold ordFac
  refine Finset.prod_pos fun k _ => ?_
  split_ifs
  · exact one_pos
  · refine Finset.prod_pos fun s _ => ?_
    split_ifs
    · exact oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2
    · exact one_pos

lemma ordFac_le_one (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : ordFac P Qd w ρ z ≤ 1 := by
  classical
  unfold ordFac
  refine Finset.prod_le_one₀ (fun k _ => ?_) (fun k _ => ?_)
  · split_ifs
    · exact zero_le_one
    · refine Finset.prod_nonneg fun s _ => ?_
      split_ifs
      · exact (oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2).le
      · exact zero_le_one
  · split_ifs
    · exact le_rfl
    · refine Finset.prod_le_one₀ (fun s _ => ?_) (fun s _ => ?_)
      · split_ifs
        · exact (oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2).le
        · exact zero_le_one
      · split_ifs
        · exact oddsF_le_one hd (Qd.node_mem _).1.le (Qd.node_mem _).2
        · exact le_rfl

lemma actG_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) (z : V) : 0 ≤ actG P z := by
  classical unfold actG; split_ifs; exact (lamc_pos hd).le; exact le_rfl

lemma actG_le (P : DirectedProblem V d) (hd : 2 ≤ d) (z : V) : actG P z ≤ lamc d := by
  classical unfold actG; split_ifs; exact le_rfl; exact (lamc_pos hd).le

lemma actH_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : 0 ≤ actH P Qd w ρ z := by
  classical
  unfold actH
  split_ifs
  · exact mul_nonneg (lamc_pos hd).le (ordFac_pos P hd Qd w ρ z).le
  · exact le_rfl

lemma actH_le (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (z : V) : actH P Qd w ρ z ≤ lamc d := by
  classical
  unfold actH
  split_ifs
  · nlinarith [lamc_pos hd, ordFac_le_one P hd Qd w ρ z]
  · exact (lamc_pos hd).le

lemma gibbsMarg_mem (P : DirectedProblem V d) (hd : 2 ≤ d) (v : V) :
    0 ≤ AH.gibbsMarg P v ∧ AH.gibbsMarg P v ≤ 1 := by
  classical
  unfold AH.gibbsMarg AH.hardcoreProb
  have hZ : 0 < Z P.G (lamc d) P.S := Z_pos (G := P.G) (lamc_pos hd).le P.S
  have hl := (lamc_pos hd).le
  refine ⟨div_nonneg (Finset.sum_nonneg fun I _ => ?_) hZ.le, (div_le_one hZ).2 ?_⟩
  · split_ifs
    · exact pow_nonneg hl _
    · exact le_rfl
  · unfold Z
    refine Finset.sum_le_sum fun I _ => ?_
    split_ifs
    · exact le_rfl
    · exact pow_nonneg hl _

lemma biasAt_abs_le_one (P : DirectedProblem V d) (hd : 2 ≤ d) (v : V) :
    |AH.biasAt P v| ≤ 1 := by
  obtain ⟨h0, h1⟩ := gibbsMarg_mem P hd v
  have hp0 := AH.p0_pos d
  have hp1 := AH.p0_lt_one (by omega : 1 ≤ d)
  unfold AH.biasAt
  rw [abs_le]
  constructor <;> linarith

lemma biasAt_sq_le_one (P : DirectedProblem V d) (hd : 2 ≤ d) (v : V) :
    AH.biasAt P v ^ 2 ≤ 1 := by
  have h := biasAt_abs_le_one P hd v
  rw [← sq_abs]
  nlinarith [abs_nonneg (AH.biasAt P v)]

/-- Independent sets in `P.GS` contained in `T ⊆ P.S` coincide with those in `P.G`. -/
lemma indepSets_GS_eq (P : DirectedProblem V d) {T : Finset V} (hT : T ⊆ P.S) :
    indepSets P.GS T = indepSets P.G T := by
  ext I
  simp only [indepSets, mem_filter, mem_powerset]
  refine and_congr_right fun hIT => ?_
  constructor
  · intro h x hx y hy hadj
    exact h x hx y hy ⟨hadj, hT (hIT hx), hT (hIT hy)⟩
  · intro h x hx y hy hadj
    exact h x hx y hy hadj.1

/-- Bridge: `SCPositive.hcMean G lam z = SCGen.occf G lam T z` when `lam` vanishes off `T`. -/
lemma hcMean_eq_occf (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) (T : Finset V)
    (hT : ∀ z, z ∉ T → lam z = 0) (z : V) :
    SCPositive.hcMean G lam z = SCGen.occf G lam T z := by
  classical
  unfold SCPositive.hcMean SCPositive.expect SCProb.hcMu SCPositive.spinR
  have hnum : ∑ σ : V → Bool, SCProb.hcWeight G lam σ * (if σ z = true then (1 : ℝ) else 0) =
      ∑ I ∈ (indepSets G T).filter (fun I => z ∈ I), ∏ v ∈ I, lam v := by
    have h1 : ∀ σ : V → Bool, (if σ z = true then (1 : ℝ) else 0) =
        if z ∈ SCProb.occSet σ then 1 else 0 := fun σ => by simp [SCProb.occSet]
    simp_rw [h1]
    rw [SCProb.N.hc_transfer G lam T hT (fun I => if z ∈ I then 1 else 0), Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> ring
  have hden : ∑ σ : V → Bool, SCProb.hcWeight G lam σ = SCGen.Zf G lam T := by
    have h1 := SCProb.N.hc_transfer G lam T hT (fun _ => (1 : ℝ))
    simp only [mul_one] at h1
    exact h1
  calc ∑ σ : V → Bool, SCProb.hcWeight G lam σ / (∑ τ, SCProb.hcWeight G lam τ) *
        (if σ z = true then (1 : ℝ) else 0)
      = (∑ σ : V → Bool, SCProb.hcWeight G lam σ * (if σ z = true then (1 : ℝ) else 0)) /
          (∑ τ, SCProb.hcWeight G lam τ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => by ring
    _ = SCGen.occf G lam T z := by rw [hnum, hden]; rfl

lemma occG_eq_occf (P : DirectedProblem V d) (z : V) :
    occG P z = SCGen.occf P.GS (actG P) P.S z := by
  classical
  exact hcMean_eq_occf P.GS (actG P) P.S (fun v hv => by unfold actG; simp [hv]) z

lemma occH_eq_occf (P : DirectedProblem V d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ}
    (w : Word d t) (ρ : Fin t → Fin m) (z : V) :
    occH P Qd w ρ z = SCGen.occf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) z := by
  classical
  refine hcMean_eq_occf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) ?_ z
  intro v hv
  unfold actH
  rw [Finset.mem_sdiff] at hv
  simp [hv]

lemma occG_eq_gibbsMarg (P : DirectedProblem V d) (z : V) :
    occG P z = AH.gibbsMarg P z := by
  classical
  rw [occG_eq_occf]
  unfold SCGen.occf SCGen.Zf AH.gibbsMarg AH.hardcoreProb Z
  rw [indepSets_GS_eq P (subset_refl _)]
  have hprod : ∀ I ∈ indepSets P.G P.S, ∏ v ∈ I, actG P v = lamc d ^ I.card := fun I hI => by
    have hIS : I ⊆ P.S := (SCGen.op_mem_indepSets.1 hI).1
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => by unfold actG; rw [if_pos (hIS hv)]
  have hden : ∑ I ∈ indepSets P.G P.S, ∏ v ∈ I, actG P v =
      ∑ I ∈ indepSets P.G P.S, lamc d ^ I.card := Finset.sum_congr rfl hprod
  have hnum : ∑ I ∈ (indepSets P.G P.S).filter (fun I => z ∈ I), ∏ v ∈ I, actG P v =
      ∑ I ∈ indepSets P.G P.S, if z ∈ I then lamc d ^ I.card else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I hI => ?_
    split_ifs
    · exact hprod I hI
    · rfl
  rw [hnum, hden]
  congr 1
  exact Finset.sum_congr rfl fun I _ => by split_ifs <;> rfl

end elem

/-! ## §2. Bare-walk prefix indexing, ordinary sites, and `EXC-COUNT` -/

section bare

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

lemma wpre_castSucc {t : ℕ} (w : Word d (t + 1)) (k : Fin t) :
    SCGreen.wpre w k.1 (by omega) = SCGreen.wpre (Fin.tail w) k.1 (le_of_lt k.2) := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1; ext; simp only [Fin.val_succ]; omega

lemma wpre_last {t : ℕ} (w : Word d (t + 1)) :
    SCGreen.wpre w t (Nat.le_succ t) = Fin.tail w := by
  funext i
  simp only [SCGreen.wpre, Fin.tail]
  congr 1; ext; simp only [Fin.val_succ]; omega

lemma wpre_self {t : ℕ} (w : Word d t) : SCGreen.wpre w t le_rfl = w := by
  funext i
  simp only [SCGreen.wpre]
  congr 1; ext; dsimp only; omega

lemma bareRun_wpre_congr {t m₁ m₂ : ℕ} (w : Word d t) (h : m₁ = m₂) (h1 : m₁ ≤ t) (h2 : m₂ ≤ t) :
    P.bareRun (SCGreen.wpre w m₁ h1) = P.bareRun (SCGreen.wpre w m₂ h2) := by
  subst h; rfl

lemma wpre_succ {t : ℕ} (w : Word d t) (k : Fin t) :
    SCGreen.wpre w (k.1 + 1) k.2 =
      ext (SCGreen.wpre w k.1 (le_of_lt k.2)) (AH.letterAt w k) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [SCGreen.wpre, ext, Fin.cons_zero, AH.letterAt, Fin.rev]
    congr 1; ext; simp only [Fin.val_zero]; omega
  | succ j =>
    simp only [SCGreen.wpre, ext, Fin.cons_succ]
    congr 1; ext; simp only [Fin.val_succ]; omega

lemma bareAt_eq_wpre : ∀ {t : ℕ} (w : Word d t) (k : Fin t),
    AH.bareAt P w k = P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2))
  | 0, _, k => k.elim0
  | t + 1, w, k => by
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · rw [AH.bareAt_last, bareRun_wpre_congr P w (Fin.val_last t) _ (Nat.le_succ t), wpre_last]
    · rw [AH.bareAt_castSucc, bareRun_wpre_congr P w (Fin.val_castSucc k') _ (by omega),
        wpre_castSucc, bareAt_eq_wpre]

lemma bareRun_wpre_isSome : ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w →
    ∀ (j : ℕ) (hj : j ≤ t), P.bareLiveP j (SCGreen.wpre w j hj)
  | 0, w, hw, j, hj => by
    have : j = 0 := by omega
    subst this; rwa [wpre_self]
  | t + 1, w, hw, j, hj => by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rwa [wpre_self]
    · have htail : P.bareLiveP t (Fin.tail w) := by
        have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
        rw [hw'] at hw
        exact P.bareLive_closed t (Fin.tail w) (w 0) hw
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
      · have heq : SCGreen.wpre w j hj = Fin.tail w := wpre_last w
        rwa [heq]
      · have h1 := bareRun_wpre_isSome (Fin.tail w) htail j (le_of_lt hlt')
        have heq : SCGreen.wpre w j hj = SCGreen.wpre (Fin.tail w) j (le_of_lt hlt') :=
          wpre_castSucc w ⟨j, hlt'⟩
        rwa [heq]

lemma cumSum_bare_eq_sum_fin (a : Fn d) : ∀ {t : ℕ} (w : Word d t), P.bareLiveP t w →
    cumSum P.bareLiveP a t w = ∑ k : Fin t, a k.1 (SCGreen.wpre w k.1 (le_of_lt k.2))
  | 0, _, _ => by simp [cumSum]
  | t + 1, w, hw => by
    have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have htail : P.bareLiveP t (Fin.tail w) := by
      rw [hw'] at hw; exact P.bareLive_closed t (Fin.tail w) (w 0) hw
    rw [Fin.sum_univ_castSucc]
    simp only [cumSum, if_pos htail, Fin.val_castSucc, Fin.val_last, wpre_castSucc, wpre_last]
    rw [cumSum_bare_eq_sum_fin a (Fin.tail w) htail]

lemma live_to_bareLive {t : ℕ} (w : Word d t) (hl : P.live w) : P.bareLiveP t w := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨bs, hbs, -⟩ := P.live_bare w st hst
  simp [DirectedProblem.bareLiveP, hbs]

/-- Bare-state monotonicity of `visited`: `bs_k.visited ⊆ bs_j.visited` for `k ≤ j`. -/
lemma bareRun_wpre_visited_mono : ∀ {t : ℕ} (w : Word d t) {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂)
    (h2 : j₂ ≤ t) {bs₁ bs₂ : BareState V},
    P.bareRun (SCGreen.wpre w j₁ (h12.trans h2)) = some bs₁ →
    P.bareRun (SCGreen.wpre w j₂ h2) = some bs₂ →
    bs₁.visited ⊆ bs₂.visited := by
  intro t w j₁ j₂ h12
  induction j₂ with
  | zero =>
    intro h2 bs₁ bs₂ hb₁ hb₂
    have hj : j₁ = 0 := by omega
    subst hj
    rw [hb₁, Option.some.injEq] at hb₂
    subst hb₂; exact subset_refl _
  | succ j₂ ih =>
    intro h2 bs₁ bs₂ hb₁ hb₂
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · rw [hb₁, Option.some.injEq] at hb₂; subst hb₂; exact subset_refl _
    · have h2' : j₂ < t := by omega
      have hsucc := wpre_succ w ⟨j₂, h2'⟩
      rw [hsucc, P.bareRun_ext] at hb₂
      obtain ⟨bs', hbs', hstep⟩ := Option.bind_eq_some_iff.1 hb₂
      obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
      exact (ih (Nat.lt_succ_iff.1 hlt) (le_of_lt h2') hb₁ hbs').trans (subset_insert _ _)

lemma bareAt_some_of_bareLive {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    ∃ bs, AH.bareAt P w k = some bs ∧ bs.cur = AH.pivAt P w k ∧
      bs.cur ∈ bs.visited ∧ bs.visited ⊆ P.S := by
  have hk := bareRun_wpre_isSome P w hw k.1 (le_of_lt k.2)
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hk
  have hba : AH.bareAt P w k = some bs := by rw [bareAt_eq_wpre, hbs]
  obtain ⟨hcv, hvS⟩ := P.bdc_inv _ bs hbs
  refine ⟨bs, hba, ?_, hcv, hvS⟩
  unfold AH.pivAt; rw [hba]

lemma pivAt_mem_S {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    AH.pivAt P w k ∈ P.S := by
  obtain ⟨bs, -, hcur, hcv, hvS⟩ := bareAt_some_of_bareLive P w hw k
  rw [← hcur]; exact hvS hcv

lemma pivAt_mem_visitedB {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t) :
    AH.pivAt P w k ∈ visitedB P w := by
  obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨bs, hba, hcur, hcv, -⟩ := bareAt_some_of_bareLive P w hw k
  rw [bareAt_eq_wpre] at hba
  have hsub := bareRun_wpre_visited_mono P w (le_of_lt k.2) le_rfl hba (by rwa [wpre_self])
  unfold visitedB; rw [hbsT, ← hcur]; exact hsub hcv

lemma pivAt_notMem_earlier_visited {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {j k : Fin t} (hjk : j < k) {bsj : BareState V}
    (hbj : AH.bareAt P w j = some bsj) : AH.pivAt P w k ∉ bsj.visited := by
  have hjk' : j.1 < k.1 := hjk
  have hk := bareRun_wpre_isSome P w hw k.1 (le_of_lt k.2)
  have hk0 : ∃ m : ℕ, k.1 = m + 1 := ⟨k.1 - 1, by omega⟩
  obtain ⟨m, hm⟩ := hk0
  have hmt : m < t := by omega
  have hsucc := wpre_succ w ⟨m, hmt⟩
  obtain ⟨bsk, hbsk⟩ := Option.isSome_iff_exists.1 hk
  have hbsk' : P.bareRun (SCGreen.wpre w (m + 1) hmt) = some bsk := by
    rw [bareRun_wpre_congr P w hm.symm hmt (le_of_lt k.2), hbsk]
  rw [hsucc, P.bareRun_ext] at hbsk'
  obtain ⟨bsm, hbsm, hstep⟩ := Option.bind_eq_some_iff.1 hbsk'
  obtain ⟨u, -, -, hnu, rfl⟩ := P.bdc_step hstep
  have hcur : AH.pivAt P w k = u := by
    unfold AH.pivAt; rw [bareAt_eq_wpre, hbsk]
  rw [hcur]
  rw [bareAt_eq_wpre] at hbj
  have hsub := bareRun_wpre_visited_mono P w (show j.1 ≤ m by omega)
    (le_of_lt hmt) hbj hbsm
  exact fun h => hnu (hsub h)

lemma pivAt_inj {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) :
    Function.Injective (AH.pivAt P w) := by
  intro j k hjk
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exfalso
    obtain ⟨bsj, hbj, hcur, hcv, -⟩ := bareAt_some_of_bareLive P w hw j
    exact pivAt_notMem_earlier_visited P w hw hlt hbj (by rw [← hjk, ← hcur]; exact hcv)
  · exact heq
  · exfalso
    obtain ⟨bsk, hbk, hcur, hcv, -⟩ := bareAt_some_of_bareLive P w hw k
    exact pivAt_notMem_earlier_visited P w hw hgt hbk (by rw [hjk, ← hcur]; exact hcv)

lemma visitedB_eq_insert_pivSet {t : ℕ} (w : Word d t) {bs : BareState V}
    (hbs : P.bareRun w = some bs) :
    visitedB P w = insert bs.cur (pivSet P w) := by
  have hw : P.bareLiveP t w := by simp [DirectedProblem.bareLiveP, hbs]
  unfold visitedB; rw [hbs]
  induction t generalizing bs with
  | zero =>
    have h0 : P.bareRun w = some ⟨{P.root}, P.root, none⟩ := rfl
    rw [h0, Option.some.injEq] at hbs; subst hbs
    simp [pivSet]
  | succ t ih =>
    have hw' : w = ext (Fin.tail w) (w 0) := (Fin.cons_self_tail w).symm
    have hbs' := hbs
    rw [hw', P.bareRun_ext] at hbs'
    obtain ⟨bs0, hbs0, hstep⟩ := Option.bind_eq_some_iff.1 hbs'
    obtain ⟨u, -, -, -, rfl⟩ := P.bdc_step hstep
    have htail := ih (Fin.tail w) hbs0 (by simp [DirectedProblem.bareLiveP, hbs0])
    have hpiv : pivSet P w = insert bs0.cur (pivSet P (Fin.tail w)) := by
      ext x
      simp only [pivSet, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨k, rfl⟩
        refine Fin.lastCases ?_ (fun k' => ?_) k
        · left; unfold AH.pivAt; rw [AH.bareAt_last, hbs0]
        · right; exact ⟨k', by rw [AH.pivAt_castSucc]⟩
      · rintro (rfl | ⟨k', rfl⟩)
        · exact ⟨Fin.last t, by unfold AH.pivAt; rw [AH.bareAt_last, hbs0]⟩
        · exact ⟨k'.castSucc, by rw [AH.pivAt_castSucc]⟩
    dsimp only at htail ⊢
    rw [htail, hpiv]

/-- At departure `k` of a bare-live word, the next vertex `v_{k+1}` is the content of the chosen
slot `(AH.letterAt w k)`. -/
lemma chosen_slot_eq_next {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t)
    {bs : BareState V} (hba : AH.bareAt P w k = some bs) :
    ∃ (u : V) (bs' : BareState V),
      P.bareRun (SCGreen.wpre w (k.1 + 1) k.2) = some bs' ∧
      P.slots bs.cur bs.pred ((AH.letterAt w k).1 (AH.letterAt w k).2) = some u ∧
      bs' = ⟨insert u bs.visited, u, some bs.cur⟩ := by
  have hk1 := bareRun_wpre_isSome P w hw (k.1 + 1) k.2
  obtain ⟨bs', hbs'⟩ := Option.isSome_iff_exists.1 hk1
  have hsucc := wpre_succ w k
  have hbs'' := hbs'
  rw [hsucc, P.bareRun_ext] at hbs''
  rw [bareAt_eq_wpre] at hba
  rw [hba, Option.bind_some] at hbs''
  obtain ⟨u, hu, -, -, rfl⟩ := P.bdc_step hbs''
  exact ⟨u, _, hbs', hu, rfl⟩

/-- `pivAt k` is never the predecessor of `pivAt (k + 1)`'s side slot, nor does a side slot of `k`
point to `v_{k+1}`. -/
lemma sideSlot_ne_next {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (k : Fin t)
    {s : Fin d} (hs : s ∈ AH.sideSlots (AH.letterAt w k)) {r : V}
    (hr : AH.slotAt P w k s = some r) {bs' : BareState V}
    (hbs' : P.bareRun (SCGreen.wpre w (k.1 + 1) k.2) = some bs') : r ≠ bs'.cur := by
  obtain ⟨bs, hba, -, -, -⟩ := bareAt_some_of_bareLive P w hw k
  obtain ⟨u, bs'', hbs'', hu, rfl⟩ := chosen_slot_eq_next P w hw k hba
  rw [hbs'', Option.some.injEq] at hbs'
  subst hbs'
  intro hru
  unfold AH.slotAt at hr; rw [hba] at hr
  have hsne : s ≠ (AH.letterAt w k).1 (AH.letterAt w k).2 := (mem_filter.1 hs).2
  dsimp only at hr hru
  have hr' : P.slots bs.cur bs.pred s = some u := by rw [← hru]; exact hr
  exact hsne (P.slot_inj bs.cur bs.pred s _ u hr' hu)

/-- For a non-exceptional departure `k`, every side slot `s` gives an ordinary site `r` with
`ordFac r = oddsF d (priAt Qd ρ k)`. -/
lemma ordFac_eq_oddsF_of_not_exc {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) {k : Fin t} (hne : ¬ excDep P w k)
    {s : Fin d} (hs : s ∈ AH.sideSlots (AH.letterAt w k)) {r : V}
    (hr : AH.slotAt P w k s = some r) :
    ordFac P Qd w ρ r = oddsF d (priAt Qd ρ k) := by
  classical
  have hno_other : ∀ j : Fin t, j ≠ k → ¬ sideHit P w j r := by
    intro j hjk hjr
    apply hne
    right; right
    refine ⟨s, hs, ?_⟩
    rw [hr]
    exact Or.inr (Or.inr ⟨j, hjk, hjr⟩)
  unfold ordFac
  rw [Finset.prod_eq_single k]
  · rw [if_neg hne, Finset.prod_eq_single s]
    · rw [if_pos hr]
    · intro s' hs' hne'
      rw [if_neg]
      intro hr'
      unfold AH.slotAt at hr hr'
      cases hba : AH.bareAt P w k with
      | none => rw [hba] at hr; simp at hr
      | some bs =>
        rw [hba] at hr hr'
        exact hne' (P.slot_inj bs.cur bs.pred s' s r hr' hr)
    · intro hns; exact absurd hs hns
  · intro j _ hjk
    split_ifs with hej
    · rfl
    · refine Finset.prod_eq_one fun s' hs' => ?_
      rw [if_neg]
      intro hsr
      exact hno_other j hjk ⟨s', hs', hsr⟩
  · intro hnk; exact absurd (mem_univ k) hnk

/-- Off `visitedB` and its `P.GS`-neighborhood, `actH = λ_c`. -/
lemma actH_eq_lamc_of_not_adj_visitedB {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (ρ : Fin t → Fin m) {z : V} (hzS : z ∈ P.S)
    (hzV : z ∉ visitedB P w) (hnoAdj : ∀ v ∈ visitedB P w, ¬ P.GS.Adj v z) :
    actH P Qd w ρ z = lamc d := by
  classical
  have hzp : z ∉ pivSet P w := by
    intro hp
    obtain ⟨k, -, rfl⟩ := mem_image.1 hp
    exact hzV (pivAt_mem_visitedB P w hw k)
  unfold actH
  rw [if_pos ⟨hzS, hzp⟩]
  have hord : ordFac P Qd w ρ z = 1 := by
    unfold ordFac
    refine Finset.prod_eq_one fun k _ => ?_
    split_ifs with hek
    · rfl
    · refine Finset.prod_eq_one fun s _ => ?_
      rw [if_neg]
      intro hsz
      obtain ⟨bs, hba, hcur, -, -⟩ := bareAt_some_of_bareLive P w hw k
      unfold AH.slotAt at hsz; rw [hba] at hsz
      have hadj : P.GS.Adj (AH.pivAt P w k) z :=
        ⟨hcur ▸ (P.slot_adj _ _ _ _ hsz).1, pivAt_mem_S P w hw k, hzS⟩
      exact hnoAdj (AH.pivAt P w k) (pivAt_mem_visitedB P w hw k) hadj
  rw [hord, mul_one]

/-- Every non-exceptional departure has a chosen ordinary side slot and address `r` (since `d ≥ 2`). -/
lemma exists_ord_side (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {k : Fin t} (hne : ¬ excDep P w k) :
    ∃ (s : Fin d) (r : V), s ∈ AH.sideSlots (AH.letterAt w k) ∧ AH.slotAt P w k s = some r ∧
      r ∈ P.S ∧ r ∉ visitedB P w ∧ P.GS.Adj (AH.pivAt P w k) r ∧
      ∀ j : Fin t, j ≠ k → ¬ sideHit P w j r := by
  have hne_side : (AH.sideSlots (AH.letterAt w k)).Nonempty := by
    have hc : (AH.sideSlots (AH.letterAt w k)).card = d - 1 := by
      unfold AH.sideSlots
      rw [Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact Finset.card_pos.1 (by omega)
  obtain ⟨s, hs⟩ := hne_side
  cases hr : AH.slotAt P w k s with
  | none =>
    exfalso; apply hne; right; right; exact ⟨s, hs, by rw [hr]; trivial⟩
  | some r =>
    have hnot : ¬ (r ∉ P.S ∨ r ∈ visitedB P w ∨ ∃ j : Fin t, j ≠ k ∧ sideHit P w j r) := by
      intro h; apply hne; right; right; exact ⟨s, hs, by rw [hr]; exact h⟩
    push Not at hnot
    obtain ⟨hrS, hrV, hno⟩ := hnot
    obtain ⟨bs, hba, hcur, -, -⟩ := bareAt_some_of_bareLive P w hw k
    have hslot : P.slots bs.cur bs.pred s = some r := by unfold AH.slotAt at hr; rwa [hba] at hr
    have hadj : P.GS.Adj (AH.pivAt P w k) r :=
      ⟨hcur ▸ (P.slot_adj _ _ _ _ hslot).1, pivAt_mem_S P w hw k, hrS⟩
    exact ⟨s, r, hs, hr, hrS, hrV, hadj, hno⟩

/-- A letter with a prescribed slot index `s`. -/
lemma exists_letter_slot (s : Fin d) : ∃ ℓ : Letter d, ℓ.1 ℓ.2 = s :=
  ⟨(Equiv.refl (Fin d), s), rfl⟩

/-- Witnessing `bareClose 1` from a bad slot at a bare-live state. -/
lemma bareClose_one_of_slot {t : ℕ} (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s : Fin d}
    (hbad : match P.slots bs.cur bs.pred s with
      | none => True
      | some u => u ∉ P.S ∨ u ∈ bs.visited) : P.bareClose 1 w := by
  intro hall
  obtain ⟨ℓ, hℓ⟩ := exists_letter_slot s
  have h1 := (hall ℓ).1
  show False
  have hr : P.bareRun (ext w ℓ) = none := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    unfold DirectedProblem.bareStep
    rw [hℓ]
    cases hs : P.slots bs.cur bs.pred s with
    | none => rfl
    | some u =>
      rw [hs] at hbad
      have hcond : ¬ (u ∈ P.S ∧ u ∉ bs.visited) := by tauto
      simp [hcond]
  have : (P.bareRun (ext w ℓ)).isSome = true := h1
  rw [hr] at this; simp at this

/-- Witnessing `bareClose 2` from a good first slot `s₁` to `r` and a bad second slot `s₂` from
`(r, some bs.cur)`. -/
lemma bareClose_two_of_slots {t : ℕ} (w : Word d t) {bs : BareState V}
    (hb : P.bareRun w = some bs) {s₁ s₂ : Fin d} {r u : V}
    (hs₁ : P.slots bs.cur bs.pred s₁ = some r) (hrS : r ∈ P.S) (hrV : r ∉ bs.visited)
    (hs₂ : P.slots r (some bs.cur) s₂ = some u) (huV : u ∈ bs.visited) :
    P.bareClose 2 w := by
  intro hall
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_letter_slot s₁
  obtain ⟨ℓ₂, hℓ₂⟩ := exists_letter_slot s₂
  have h1 := ((hall ℓ₁).2 ℓ₂).1
  have hr1 : P.bareRun (ext w ℓ₁) = some ⟨insert r bs.visited, r, some bs.cur⟩ := by
    rw [P.bareRun_ext, hb, Option.bind_some]
    unfold DirectedProblem.bareStep
    rw [hℓ₁, hs₁]
    dsimp only
    rw [if_pos ⟨hrS, hrV⟩]
  have hr2 : P.bareRun (ext (ext w ℓ₁) ℓ₂) = none := by
    rw [P.bareRun_ext, hr1, Option.bind_some]
    unfold DirectedProblem.bareStep
    rw [hℓ₂, hs₂]
    dsimp only
    have hcond : ¬ (u ∈ P.S ∧ u ∉ insert r bs.visited) := fun h => h.2 (mem_insert_of_mem huV)
    rw [if_neg hcond]
  have : (P.bareRun (ext (ext w ℓ₁) ℓ₂)).isSome = true := h1
  rw [hr2] at this; simp at this

/-- If a side slot of departure `k` points to `pivAt j` with `k < j`, then `pivAt k` is not the
predecessor of `bsj`. -/
lemma bareState_pred_ne_of_sideSlot {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {k j : Fin t} (hgt : k < j) {s : Fin d} (hs : s ∈ AH.sideSlots (AH.letterAt w k))
    (hr : AH.slotAt P w k s = some (AH.pivAt P w j)) {bsj : BareState V}
    (hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj)
    (hcurj : bsj.cur = AH.pivAt P w j) : bsj.pred ≠ some (AH.pivAt P w k) := by
  intro hpeq
  have hinj := pivAt_inj P w hw
  have hgt' : k.1 < j.1 := hgt
  have hj0 : 0 < j.1 := by omega
  let jm : Fin t := ⟨j.1 - 1, by omega⟩
  obtain ⟨bsjm, hbajm, hcurjm, -, -⟩ := bareAt_some_of_bareLive P w hw jm
  obtain ⟨u, bsj', hbsj', -, rfl⟩ := chosen_slot_eq_next P w hw jm hbajm
  have hjeq : jm.1 + 1 = j.1 := by dsimp [jm]; omega
  have hsame : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) =
      some ⟨insert u bsjm.visited, u, some bsjm.cur⟩ := by
    rw [bareRun_wpre_congr P w hjeq.symm (le_of_lt j.2) jm.2, hbsj']
  rw [hsame, Option.some.injEq] at hwj
  have hpred_eq : bsj.pred = some bsjm.cur := by rw [← hwj]
  rw [hpred_eq, Option.some.injEq] at hpeq
  have hkj : k = jm := hinj (by rw [← hpeq, hcurjm])
  rw [hkj] at hs hr
  have hneq := sideSlot_ne_next P w hw jm hs hr hbsj'
  apply hneq
  rw [← hcurj, ← hwj]

open Classical in
/-- **[EXC-COUNT]** (`interpolation.md:91`, `static.md:171`): the number of exceptional departures on
a bare-live word is bounded by a linear combination of `1` and the cumulative 1-step and 2-step
short bare-failure indicators `bareCloseInd 1`, `bareCloseInd 2`. -/
theorem excDep_count_le (_hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) :
    ((univ : Finset (Fin t)).filter (fun k => excDep P w k)).card ≤
      2 + (d + 1) + (d + 2) * ∑ k : Fin t,
          (if P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) +
        (d * (d + 1) + 1) * ∑ k : Fin t,
          (if P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) := by
  classical
  obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
  have hinj := pivAt_inj P w hw
  -- Classify each exceptional `k` into 6 subsets of `Fin t`
  set A0 : Finset (Fin t) := univ.filter (fun k => (k : ℕ) = 0 ∨ (k : ℕ) + 1 = t)
  set Aterm : Finset (Fin t) := univ.filter (fun k => P.GS.Adj bsT.cur (AH.pivAt P w k))
  set Ac1 : Finset (Fin t) :=
    univ.filter (fun k => P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)))
  set Ac2 : Finset (Fin t) :=
    univ.filter (fun k => P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)))
  set A1fwd : Finset (Fin t) :=
    univ.filter (fun k => ∃ j ∈ Ac1, P.GS.Adj (AH.pivAt P w j) (AH.pivAt P w k))
  set A2fwd : Finset (Fin t) :=
    univ.filter (fun k => ∃ j ∈ Ac2, ∃ s : Fin d, ∃ r : V,
      AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k))
  -- Step 1: every exceptional `k` belongs to `A0 ∪ Aterm ∪ Ac1 ∪ A1fwd ∪ Ac2 ∪ A2fwd`
  have hcov : univ.filter (fun k => excDep P w k) ⊆
      A0 ∪ Aterm ∪ Ac1 ∪ A1fwd ∪ Ac2 ∪ A2fwd := by
    intro k hk
    have hexc : excDep P w k := (mem_filter.1 hk).2
    rcases hexc with hk0 | hkt | ⟨s, hs, hmatch⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.2 ⟨mem_univ k, Or.inl hk0⟩)))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_union_left _ (mem_filter.2 ⟨mem_univ k, Or.inr hkt⟩)))))
    · obtain ⟨bsk, hbak, hcurk, hcvk, hvSk⟩ := bareAt_some_of_bareLive P w hw k
      have hwk : P.bareRun (SCGreen.wpre w k.1 (le_of_lt k.2)) = some bsk := by
        rwa [bareAt_eq_wpre] at hbak
      cases hr : AH.slotAt P w k s with
      | none =>
        have hslot : P.slots bsk.cur bsk.pred s = none := by
          unfold AH.slotAt at hr; rwa [hbak] at hr
        have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
          bareClose_one_of_slot P _ hwk (by rw [hslot]; trivial)⟩
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
      | some r =>
        have hslot : P.slots bsk.cur bsk.pred s = some r := by
          unfold AH.slotAt at hr; rwa [hbak] at hr
        rw [hr] at hmatch
        rcases hmatch with hrS | hrV | ⟨j, hjk, s', hs', hr'⟩
        · have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
            bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inl hrS)⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
        · by_cases hrS : r ∉ P.S
          · have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
              bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inl hrS)⟩
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
          push Not at hrS
          have hadj_kr : P.GS.Adj (AH.pivAt P w k) r :=
            ⟨hcurk ▸ (P.slot_adj _ _ _ _ hslot).1, pivAt_mem_S P w hw k, hrS⟩
          rw [visitedB_eq_insert_pivSet P w hbsT] at hrV
          rcases mem_insert.1 hrV with rfl | hrp
          · have htm : k ∈ Aterm := mem_filter.2 ⟨mem_univ k, hadj_kr.symm⟩
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
              (mem_union_right _ htm))))
          · obtain ⟨j, -, rfl⟩ := mem_image.1 hrp
            rcases lt_trichotomy j k with hlt | rfl | hgt
            · -- `j < k`: `pivAt j ∈ bsk.visited`, so `k ∈ Ac1`
              obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
              rw [bareAt_eq_wpre] at hbaj
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt hlt) (le_of_lt k.2) hbaj hwk
              have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
                bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inr (hsub (hcurj ▸ hcvj)))⟩
              exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
            · exfalso; exact P.GS.loopless.irrefl _ hadj_kr
            · -- `k < j`: `pivAt k` is in a slot of `bsj` and in `bsj.visited`, so `j ∈ Ac1`, `k ∈ A1fwd`
              obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
              have hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj := by
                rwa [bareAt_eq_wpre] at hbaj
              obtain ⟨-, -, -, -, hpred0, hpred1⟩ := SCGreen.bare_path_mass_spec P _ bsj hwj
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt hgt) (le_of_lt j.2) hwk hwj
              have hvk_vis : AH.pivAt P w k ∈ bsj.visited := hsub (hcurk ▸ hcvk)
              have hne_pred : bsj.pred ≠ some (AH.pivAt P w k) :=
                bareState_pred_ne_of_sideSlot P w hw hgt hs hr hwj hcurj
              obtain ⟨s_j, hs_j⟩ := P.slot_cover bsj.cur bsj.pred (AH.pivAt P w k)
                (pivAt_mem_S P w hw k) (hcurj ▸ hadj_kr.symm.1) hne_pred hpred0
                (fun x hx => (hpred1 x hx).1)
              have hjc1 : j ∈ Ac1 := mem_filter.2 ⟨mem_univ j,
                bareClose_one_of_slot P _ hwj (by rw [hs_j]; exact Or.inr hvk_vis)⟩
              have hkfwd : k ∈ A1fwd := mem_filter.2 ⟨mem_univ k, ⟨j, hjc1, hadj_kr.symm⟩⟩
              exact mem_union_left _ (mem_union_left _ (mem_union_right _ hkfwd))
        · -- `r` shared with side slot `s'` of `j ≠ k`
          by_cases hrS : r ∉ P.S
          · have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
              bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inl hrS)⟩
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
          push Not at hrS
          by_cases hrV : r ∈ visitedB P w
          · have hadj_kr : P.GS.Adj (AH.pivAt P w k) r :=
              ⟨hcurk ▸ (P.slot_adj _ _ _ _ hslot).1, pivAt_mem_S P w hw k, hrS⟩
            -- same as previous branch! Handle `r ∈ visitedB`: either `r = bsT.cur` or `r = pivAt m`
            rw [visitedB_eq_insert_pivSet P w hbsT] at hrV
            rcases mem_insert.1 hrV with rfl | hrp
            · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
                (mem_union_right _ (mem_filter.2 ⟨mem_univ k, hadj_kr.symm⟩)))))
            · obtain ⟨m, -, rfl⟩ := mem_image.1 hrp
              rcases lt_trichotomy m k with hlt | rfl | hgt
              · obtain ⟨bsm, hbam, hcurm, hcvm, -⟩ := bareAt_some_of_bareLive P w hw m
                rw [bareAt_eq_wpre] at hbam
                have hsub := bareRun_wpre_visited_mono P w (le_of_lt hlt) (le_of_lt k.2) hbam hwk
                have hc1 : k ∈ Ac1 := mem_filter.2 ⟨mem_univ k,
                  bareClose_one_of_slot P _ hwk (by rw [hslot]; exact Or.inr (hsub (hcurm ▸ hcvm)))⟩
                exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hc1)))
              · exfalso; exact P.GS.loopless.irrefl _ hadj_kr
              · obtain ⟨bsm, hbam, hcurm, -, -⟩ := bareAt_some_of_bareLive P w hw m
                have hwm : P.bareRun (SCGreen.wpre w m.1 (le_of_lt m.2)) = some bsm := by
                  rwa [bareAt_eq_wpre] at hbam
                obtain ⟨-, -, -, -, hpred0, hpred1⟩ := SCGreen.bare_path_mass_spec P _ bsm hwm
                have hsub := bareRun_wpre_visited_mono P w (le_of_lt hgt) (le_of_lt m.2) hwk hwm
                have hvk_vis : AH.pivAt P w k ∈ bsm.visited := hsub (hcurk ▸ hcvk)
                have hne_pred : bsm.pred ≠ some (AH.pivAt P w k) :=
                  bareState_pred_ne_of_sideSlot P w hw hgt hs hr hwm hcurm
                obtain ⟨s_m, hs_m⟩ := P.slot_cover bsm.cur bsm.pred (AH.pivAt P w k)
                  (pivAt_mem_S P w hw k) (hcurm ▸ hadj_kr.symm.1) hne_pred hpred0
                  (fun x hx => (hpred1 x hx).1)
                have hmc1 : m ∈ Ac1 := mem_filter.2 ⟨mem_univ m,
                  bareClose_one_of_slot P _ hwm (by rw [hs_m]; exact Or.inr hvk_vis)⟩
                exact mem_union_left _ (mem_union_left _ (mem_union_right _
                  (mem_filter.2 ⟨mem_univ k, ⟨m, hmc1, hadj_kr.symm⟩⟩)))
          · -- `r ∈ P.S \ visitedB P w` and `j ≠ k` has `slotAt j s' = some r`
            obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
            have hwj : P.bareRun (SCGreen.wpre w j.1 (le_of_lt j.2)) = some bsj := by
              rwa [bareAt_eq_wpre] at hbaj
            have hslot' : P.slots bsj.cur bsj.pred s' = some r := by
              unfold AH.slotAt at hr'; rwa [hbaj] at hr'
            have hadj_kr : P.G.Adj bsk.cur r := (P.slot_adj _ _ _ _ hslot).1
            have hadj_jr : P.G.Adj bsj.cur r := (P.slot_adj _ _ _ _ hslot').1
            have hr_not_bsk : r ∉ bsk.visited := by
              intro h
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt k.2) le_rfl hwk (by rwa [wpre_self])
              exact hrV (by unfold visitedB; rw [hbsT]; exact hsub h)
            have hr_not_bsj : r ∉ bsj.visited := by
              intro h
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt j.2) le_rfl hwj (by rwa [wpre_self])
              exact hrV (by unfold visitedB; rw [hbsT]; exact hsub h)
            have hkj_ne : bsk.cur ≠ bsj.cur := fun h => hjk (hinj (by rw [← hcurj, ← hcurk, h])).symm
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · -- `j < k`: `k ∈ Ac2` via `v_k → r → v_j`
              obtain ⟨s2, hs2⟩ := P.slot_cover r (some bsk.cur) bsj.cur (hcurj ▸ pivAt_mem_S P w hw j)
                hadj_jr.symm (fun h => hkj_ne (Option.some.inj h)) (fun h => by cases h)
                (fun x hx => by cases hx; exact hadj_kr.symm)
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt hlt) (le_of_lt k.2) hwj hwk
              have hc2 : k ∈ Ac2 := mem_filter.2 ⟨mem_univ k,
                bareClose_two_of_slots P _ hwk hslot hrS hr_not_bsk hs2 (hsub hcvj)⟩
              exact mem_union_left _ (mem_union_right _ hc2)
            · -- `k < j`: `j ∈ Ac2` via `v_j → r → v_k`, so `k ∈ A2fwd`
              obtain ⟨s2, hs2⟩ := P.slot_cover r (some bsj.cur) bsk.cur (hcurk ▸ pivAt_mem_S P w hw k)
                hadj_kr.symm (fun h => hkj_ne.symm (Option.some.inj h)) (fun h => by cases h)
                (fun x hx => by cases hx; exact hadj_jr.symm)
              have hsub := bareRun_wpre_visited_mono P w (le_of_lt hgt) (le_of_lt j.2) hwk hwj
              have hjc2 : j ∈ Ac2 := mem_filter.2 ⟨mem_univ j,
                bareClose_two_of_slots P _ hwj hslot' hrS hr_not_bsj hs2 (hsub hcvk)⟩
              have hadj_rk : P.GS.Adj r (AH.pivAt P w k) :=
                ⟨hcurk ▸ hadj_kr.symm, hrS, pivAt_mem_S P w hw k⟩
              exact mem_union_right _ (mem_filter.2 ⟨mem_univ k, ⟨j, hjc2, s', r, hr', hadj_rk⟩⟩)
  -- Step 2: cardinality bounds on the 6 sets
  have hA0 : A0.card ≤ 2 := by
    have hsub : A0 ⊆ (univ.filter (fun k : Fin t => (k : ℕ) = 0)) ∪
        (univ.filter (fun k : Fin t => (k : ℕ) + 1 = t)) := by
      intro k hk; rcases (mem_filter.1 hk).2 with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have c1 : (univ.filter (fun k : Fin t => (k : ℕ) = 0)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => Fin.ext (by rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2])
    have c2 : (univ.filter (fun k : Fin t => (k : ℕ) + 1 = t)).card ≤ 1 :=
      card_le_one.2 fun a ha b hb => Fin.ext (by
        have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hAterm : Aterm.card ≤ d + 1 := by
    have hcard : Aterm.card = (Aterm.image (AH.pivAt P w)).card := (card_image_of_injective _ hinj).symm
    rw [hcard]
    have hsub : Aterm.image (AH.pivAt P w) ⊆ P.GS.neighborFinset bsT.cur := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
    exact (card_le_card hsub).trans (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
  have hA1fwd : A1fwd.card ≤ (d + 1) * Ac1.card := by
    have hsub : A1fwd ⊆ Ac1.biUnion (fun j => univ.filter (fun k : Fin t =>
        P.GS.Adj (AH.pivAt P w j) (AH.pivAt P w k))) := by
      intro k hk
      obtain ⟨j, hj, hadj⟩ := (mem_filter.1 hk).2
      exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨mem_univ _, hadj⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ j ∈ Ac1, (univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w j) (AH.pivAt P w k))).card
        ≤ ∑ _j ∈ Ac1, (d + 1) := Finset.sum_le_sum fun j _ => by
          rw [← card_image_of_injective _ hinj]
          have hnb : (univ.filter (fun k : Fin t => P.GS.Adj (AH.pivAt P w j) (AH.pivAt P w k))).image
              (AH.pivAt P w) ⊆ P.GS.neighborFinset (AH.pivAt P w j) := by
            intro x hx
            obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
            exact (P.GS.mem_neighborFinset _ _).2 (mem_filter.1 hk).2
          exact (card_le_card hnb).trans (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
      _ = Ac1.card * (d + 1) := by simp
      _ = (d + 1) * Ac1.card := by ring
  have hA2fwd : A2fwd.card ≤ d * (d + 1) * Ac2.card := by
    have hsub : A2fwd ⊆ Ac2.biUnion (fun j => (univ : Finset (Fin d)).biUnion (fun s =>
        univ.filter (fun k : Fin t => ∃ r, AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k)))) := by
      intro k hk
      obtain ⟨j, hj, s, r, hr, hadj⟩ := (mem_filter.1 hk).2
      exact mem_biUnion.2 ⟨j, hj, mem_biUnion.2 ⟨s, mem_univ _, mem_filter.2 ⟨mem_univ _, ⟨r, hr, hadj⟩⟩⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ j ∈ Ac2, ((univ : Finset (Fin d)).biUnion (fun s =>
            univ.filter (fun k : Fin t => ∃ r, AH.slotAt P w j s = some r ∧ P.GS.Adj r (AH.pivAt P w k)))).card
        ≤ ∑ _j ∈ Ac2, d * (d + 1) := Finset.sum_le_sum fun j _ => by
          refine card_biUnion_le.trans ?_
          calc ∑ s : Fin d, (univ.filter (fun k : Fin t => ∃ r, AH.slotAt P w j s = some r ∧
                P.GS.Adj r (AH.pivAt P w k))).card
              ≤ ∑ _s : Fin d, (d + 1) := Finset.sum_le_sum fun s _ => by
                cases hsr : AH.slotAt P w j s with
                | none =>
                  simp
                | some r =>
                  rw [← card_image_of_injective _ hinj]
                  have hnb : (univ.filter (fun k : Fin t => ∃ r', some r = some r' ∧
                      P.GS.Adj r' (AH.pivAt P w k))).image (AH.pivAt P w) ⊆ P.GS.neighborFinset r := by
                    intro x hx
                    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
                    obtain ⟨r', hr', hadj⟩ := (mem_filter.1 hk).2
                    cases Option.some.inj hr'
                    exact (P.GS.mem_neighborFinset _ _).2 hadj
                  exact (card_le_card hnb).trans
                    (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le _)
            _ = d * (d + 1) := by simp
      _ = Ac2.card * (d * (d + 1)) := by simp
      _ = d * (d + 1) * Ac2.card := by ring
  have hAc1_sum : Ac1.card = ∑ k : Fin t,
      (if P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) := by
    simp [Ac1]
  have hAc2_sum : Ac2.card = ∑ k : Fin t,
      (if P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) := by
    simp [Ac2]
  have hu := (card_le_card hcov).trans (card_union_le _ _)
  have hu1 := card_union_le (A0 ∪ Aterm ∪ Ac1 ∪ A1fwd) Ac2
  have hu2 := card_union_le (A0 ∪ Aterm ∪ Ac1) A1fwd
  have hu3 := card_union_le (A0 ∪ Aterm) Ac1
  have hu4 := card_union_le A0 Aterm
  have h1 : (d + 2) * Ac1.card = Ac1.card + (d + 1) * Ac1.card := by ring
  have h2 : (d * (d + 1) + 1) * Ac2.card = Ac2.card + d * (d + 1) * Ac2.card := by ring
  rw [← hAc1_sum, ← hAc2_sum]
  omega

end bare

/-! ## §3. Charge algebra, lag-shifted `UnifRem`, and finite convex mixtures -/

section charges

variable {d : ℕ}

lemma condE_add (F G : Fn d) : ∀ (q t : ℕ) (w : Word d t),
    condE (fun t' w' => F t' w' + G t' w') q t w = condE F q t w + condE G q t w
  | 0, _, _ => rfl
  | q + 1, t, w => by
    simp only [condE, condE_add F G q (t + 1)]
    exact DeletionTree.am_avgL_add _ _

lemma condE_smul (c : ℝ) (F : Fn d) : ∀ (q t : ℕ) (w : Word d t),
    condE (fun t' w' => c * F t' w') q t w = c * condE F q t w
  | 0, _, _ => rfl
  | q + 1, t, w => by
    simp only [condE, condE_smul c F q (t + 1)]
    exact DeletionTree.am_avgL_smul c _

lemma condE_avgL (F : Fn d) : ∀ (q t : ℕ) (w : Word d t),
    condE (fun t' w' => DeletionTree.avgL (fun ℓ => F (t' + 1) (ext w' ℓ))) q t w =
      DeletionTree.avgL (fun ℓ => condE F q (t + 1) (ext w ℓ))
  | 0, _, _ => rfl
  | q + 1, t, w => by
    simp only [condE]
    congr 1; funext ℓ
    exact condE_avgL F q (t + 1) (ext w ℓ)

lemma condE_nonneg {F : Fn d} (hF : ∀ t w, 0 ≤ F t w) :
    ∀ (q t : ℕ) (w : Word d t), 0 ≤ condE F q t w
  | 0, t, w => hF t w
  | q + 1, t, w => by
    simp only [condE]
    unfold DeletionTree.avgL
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => condE_nonneg hF q (t + 1) _)

lemma condE_mono {F G : Fn d} (hFG : ∀ t w, F t w ≤ G t w) :
    ∀ (q t : ℕ) (w : Word d t), condE F q t w ≤ condE G q t w
  | 0, t, w => hFG t w
  | q + 1, t, w => by
    simp only [condE]
    exact om_avgL_mono fun ℓ => condE_mono hFG q (t + 1) (ext w ℓ)

lemma condE_const (hd : 2 ≤ d) (c : ℝ) : ∀ (q t : ℕ) (w : Word d t),
    condE (fun _ _ => c) q t w = c
  | 0, _, _ => rfl
  | q + 1, t, w => by
    simp only [condE, condE_const hd c q (t + 1)]
    exact DeletionTree.am_avgL_const hd c

open Classical in
/-- **Lag-shift invariance of `UnifRem`** (`static.md:11`: "We also use this for conditional
forecasts of a cost a fixed number of steps in the future, by the tower property. The constants are
then uniform in the number of steps of the shift"). -/
theorem unifRem_shift (hd : 2 ≤ d) {live : LiveP d}
    (hclosed : ∀ t (w : Word d t) ℓ, live (t + 1) (ext w ℓ) → live t w)
    {e : Fn d} (he : ∀ t w, 0 ≤ e t w) {B : ℝ} (hB : UnifRem live e B) (q : ℕ) :
    UnifRem live (fun t w => condE (fun t' w' => if live t' w' then e t' w' else 0) q t w) B := by
  set e' : Fn d := fun t' w' => if live t' w' then e t' w' else 0 with he'
  have he'0 : ∀ t w, 0 ≤ e' t w := fun t w => by unfold e'; split_ifs; exact he t w; exact le_rfl
  have key : ∀ (k t : ℕ) (w : Word d t),
      remSum live (fun t w => condE e' q t w) k t w ≤ condE (remSum live e k) q t w := by
    intro k
    induction k with
    | zero =>
      intro t w
      simp only [remSum]
      exact condE_nonneg (fun _ _ => le_rfl) q t w
    | succ k ih =>
      intro t w
      simp only [remSum]
      split_ifs with hl
      · have h1 := om_avgL_mono fun ℓ => ih (t + 1) (ext w ℓ)
        rw [← condE_avgL] at h1
        have hstep : ∀ t' (w' : Word d t'),
            e' t' w' + DeletionTree.avgL (fun ℓ => remSum live e k (t' + 1) (ext w' ℓ)) =
              if live t' w' then e t' w' +
                DeletionTree.avgL (fun ℓ => remSum live e k (t' + 1) (ext w' ℓ)) else 0 := by
          intro t' w'
          by_cases h' : live t' w'
          · simp [e', h']
          · simp only [e', if_neg h', zero_add]
            have h0 : ∀ ℓ, remSum live e k (t' + 1) (ext w' ℓ) = 0 := fun ℓ =>
              om_remSum_dead live e k (t' + 1) (ext w' ℓ) (fun h'' => h' (hclosed t' w' ℓ h''))
            simp only [h0]
            unfold DeletionTree.avgL; simp
        calc condE e' q t w + DeletionTree.avgL (fun ℓ => remSum live (fun t w => condE e' q t w)
              k (t + 1) (ext w ℓ))
            ≤ condE e' q t w + condE (fun t' w' =>
                DeletionTree.avgL (fun ℓ => remSum live e k (t' + 1) (ext w' ℓ))) q t w := by
              linarith
          _ = condE (fun t' w' => e' t' w' +
                DeletionTree.avgL (fun ℓ => remSum live e k (t' + 1) (ext w' ℓ))) q t w :=
              (condE_add _ _ q t w).symm
          _ = condE (fun t' w' => if live t' w' then e t' w' +
                DeletionTree.avgL (fun ℓ => remSum live e k (t' + 1) (ext w' ℓ)) else 0) q t w := by
              congr 1; funext t' w'; exact hstep t' w'
      · exact condE_nonneg (fun t' w' => om_remSum_nonneg live e he (k + 1) t' w') q t w
  intro k t w
  exact (key k t w).trans
    ((condE_mono (fun t' w' => hB k t' w') q t w).trans (le_of_eq (condE_const hd B q t w)))

lemma remSum_add (live : LiveP d) (a b : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    remSum live (fun t w => a t w + b t w) k t w = remSum live a k t w + remSum live b k t w
  | 0, _, _ => by simp [remSum]
  | k + 1, t, w => by
    simp only [remSum, remSum_add live a b k (t + 1)]
    split_ifs
    · rw [DeletionTree.am_avgL_add]; ring
    · ring

lemma remSum_smul (live : LiveP d) (c : ℝ) (a : Fn d) : ∀ (k t : ℕ) (w : Word d t),
    remSum live (fun t w => c * a t w) k t w = c * remSum live a k t w
  | 0, _, _ => by simp [remSum]
  | k + 1, t, w => by
    simp only [remSum, remSum_smul live c a k (t + 1)]
    split_ifs
    · rw [DeletionTree.am_avgL_smul]; ring
    · ring

lemma remSum_zero (live : LiveP d) : ∀ (k t : ℕ) (w : Word d t),
    remSum live (fun _ _ => (0 : ℝ)) k t w = 0
  | 0, _, _ => rfl
  | k + 1, t, w => by
    simp only [remSum, remSum_zero live k (t + 1)]
    split_ifs
    · unfold DeletionTree.avgL; simp
    · rfl

lemma remSum_sum {ι : Type*} (s : Finset ι) (live : LiveP d) (a : ι → Fn d) :
    ∀ (k t : ℕ) (w : Word d t),
      remSum live (fun t w => ∑ i ∈ s, a i t w) k t w = ∑ i ∈ s, remSum live (a i) k t w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k t w
    simp only [Finset.sum_empty]
    exact remSum_zero live k t w
  | insert i s hi ih =>
    intro k t w
    have e : (fun t w => ∑ j ∈ insert i s, a j t w) =
        (fun t w => a i t w + ∑ j ∈ s, a j t w) := by
      funext t w; exact Finset.sum_insert hi
    rw [e, remSum_add, ih, Finset.sum_insert hi]

lemma unifRem_smul {live : LiveP d} {a : Fn d} {c B : ℝ} (hc : 0 ≤ c) (hB : UnifRem live a B) :
    UnifRem live (fun t w => c * a t w) (c * B) := fun k t w => by
  rw [remSum_smul]; exact mul_le_mul_of_nonneg_left (hB k t w) hc

lemma unifRem_avg_fin {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {live : LiveP d}
    {a : ι → Fn d} {B : ℝ} (hB : ∀ i ∈ s, UnifRem live (a i) B) :
    UnifRem live (fun t w => (s.card : ℝ)⁻¹ * ∑ i ∈ s, a i t w) B := by
  intro k t w
  have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs
  rw [remSum_smul, remSum_sum]
  calc (s.card : ℝ)⁻¹ * ∑ i ∈ s, remSum live (a i) k t w
      ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => hB i hi k t w) (by positivity)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- Finite sub-convex mixture of charges (`static.md:10`: "summable mixtures with common constants
are allowed by Hölder and Jensen"). If `0 ≤ p i`, `∑ p i ≤ 1`, and each `Z i` is a charge with
common `(c, C)` (`C ≥ 0`), then `∑ p i * Z i` has `E exp(c * ∑ p i Z i) ≤ (2n+2)^C`. -/
theorem charge_convex_mix (hd : 2 ≤ d) {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i ≤ 1)
    {N n : ℕ} {c C : ℝ} (_hc : 0 < c) (hC : 0 ≤ C) (Z : ι → Word d N → ℝ)
    (hZ0 : ∀ i ∈ s, ∀ w, 0 ≤ Z i w)
    (hZE : ∀ i ∈ s, ∑ w : Word d N, mass d N * Real.exp (c * Z i w) ≤ (2 * (n : ℝ) + 2) ^ C) :
    (∀ w, 0 ≤ ∑ i ∈ s, p i * Z i w) ∧
      ∑ w : Word d N, mass d N * Real.exp (c * ∑ i ∈ s, p i * Z i w) ≤ (2 * (n : ℝ) + 2) ^ C := by
  classical
  refine ⟨fun w => Finset.sum_nonneg fun i hi => mul_nonneg (hp0 i hi) (hZ0 i hi w), ?_⟩
  set P := ∑ i ∈ s, p i with hP
  have hmass : ∑ w : Word d N, mass d N = 1 := by
    have h1 := condE_const hd (1 : ℝ) N 0 (hroot d)
    rw [← nomE_eq_condE] at h1
    simpa [nomE] using h1
  -- Pointwise Jensen on `s` plus a dummy weight `1 - P` at `0`
  have hpt : ∀ w : Word d N, Real.exp (c * ∑ i ∈ s, p i * Z i w) ≤
      (1 - P) * 1 + ∑ i ∈ s, p i * Real.exp (c * Z i w) := by
    intro w
    let s' : Finset (Option ι) := insert none (s.image some)
    let wt : Option ι → ℝ := Option.elim' (1 - P) p
    let val : Option ι → ℝ := Option.elim' 0 (fun i => c * Z i w)
    have hnone : (none : Option ι) ∉ s.image some := by simp
    have hwt0 : ∀ x ∈ s', 0 ≤ wt x := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · simp [wt, hP]; linarith
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx'; exact hp0 i hi
    have hwt1 : ∑ x ∈ s', wt x = 1 := by
      rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp [wt, hP]
    have hsum_val : ∑ x ∈ s', wt x * val x = c * ∑ i ∈ s, p i * Z i w := by
      rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp only [wt, val, Option.elim', mul_zero, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsum_exp : ∑ x ∈ s', wt x * Real.exp (val x) =
        (1 - P) * 1 + ∑ i ∈ s, p i * Real.exp (c * Z i w) := by
      rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      simp [wt, val, Real.exp_zero]
    have hj := convexOn_exp.map_sum_le hwt0 hwt1 (fun x _ => Set.mem_univ (val x))
    simp only [smul_eq_mul] at hj
    rwa [hsum_val, hsum_exp] at hj
  have hn1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 2) ^ C := by
    have : (1 : ℝ) ≤ 2 * (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact Real.one_le_rpow this hC
  calc ∑ w : Word d N, mass d N * Real.exp (c * ∑ i ∈ s, p i * Z i w)
      ≤ ∑ w : Word d N, mass d N * ((1 - P) * 1 + ∑ i ∈ s, p i * Real.exp (c * Z i w)) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (mass_nonneg d N)
    _ = (1 - P) * (∑ w : Word d N, mass d N) +
          ∑ i ∈ s, p i * ∑ w : Word d N, mass d N * Real.exp (c * Z i w) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun w _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring
    _ ≤ (1 - P) * (2 * (n : ℝ) + 2) ^ C + ∑ i ∈ s, p i * (2 * (n : ℝ) + 2) ^ C := by
        rw [hmass]
        refine add_le_add (mul_le_mul_of_nonneg_left hn1 (by linarith)) ?_
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hZE i hi) (hp0 i hi)
    _ = (2 * (n : ℝ) + 2) ^ C := by
        rw [← Finset.sum_mul, ← hP]; ring

lemma augLiveSum_le_of_nomE {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (hd : 2 ≤ d)
    (Z : Fn d) (c M : ℝ) (t : ℕ)
    (hE : ∑ w : Word d t, mass d t * Real.exp (c * Z t w) ≤ M) :
    AH.augLiveSum P Qd (fun t w _ => Real.exp (c * Z t w)) t ≤ M := by
  rw [augLiveSum_rho P Qd hd]
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) hE
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mass_nonneg d t) (Real.exp_pos _).le

end charges

/-! ## §4. Ordered-deletion trees along `P.slots` -/

section desc

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Vertices in slots `< k` of `P.slots x (some p)`. -/
def slotPrior (x p : V) (k : Fin d) : Finset V :=
  (univ.filter (fun j : Fin d => j < k)).biUnion (fun j => (P.slots x (some p) j).toFinset)

lemma mem_slotPrior {x p : V} {k : Fin d} {u : V} :
    u ∈ slotPrior P x p k ↔ ∃ j : Fin d, j < k ∧ P.slots x (some p) j = some u := by
  simp [slotPrior, Option.mem_toFinset, Option.mem_def]

/-- One step of the ordered-deletion tree along `P.slots`: from `(T, x, p)` take slot `k`. -/
def descStep (T : Finset V) (x p : V) (k : Fin d) : Option (Finset V × V × V) :=
  match P.slots x (some p) k with
  | none => none
  | some u => if u ∈ T then some ((T.erase x) \ slotPrior P x p k, u, x) else none

/-- Ordered-deletion state reached from `(T₀, r₀, p₀)` along slot sequence `γ : List (Fin d)`. -/
def descState (T₀ : Finset V) (r₀ p₀ : V) : List (Fin d) → Option (Finset V × V × V)
  | [] => some (T₀, r₀, p₀)
  | k :: rest =>
    (descStep P T₀ r₀ p₀ k).bind (fun q => descState q.1 q.2.1 q.2.2 rest)

lemma descState_nil (T₀ : Finset V) (r₀ p₀ : V) :
    descState P T₀ r₀ p₀ [] = some (T₀, r₀, p₀) := rfl

lemma descState_cons (T₀ : Finset V) (r₀ p₀ : V) (k : Fin d) (rest : List (Fin d)) :
    descState P T₀ r₀ p₀ (k :: rest) =
      (descStep P T₀ r₀ p₀ k).bind (fun q => descState P q.1 q.2.1 q.2.2 rest) := rfl

lemma descState_append : ∀ (γ₁ γ₂ : List (Fin d)) (T₀ : Finset V) (r₀ p₀ : V),
    descState P T₀ r₀ p₀ (γ₁ ++ γ₂) =
      (descState P T₀ r₀ p₀ γ₁).bind (fun q => descState P q.1 q.2.1 q.2.2 γ₂)
  | [], γ₂, T₀, r₀, p₀ => by simp [descState]
  | k :: rest, γ₂, T₀, r₀, p₀ => by
    simp only [List.cons_append, descState_cons]
    cases descStep P T₀ r₀ p₀ k with
    | none => rfl
    | some q => exact descState_append rest γ₂ q.1 q.2.1 q.2.2

/-- Invariant of `descState`: `T ⊆ T₀ ⊆ P.S`, `x ∈ T`, `p ∉ T`, `P.G.Adj x p`, and
`|T| + |γ| ≤ |T₀|`. -/
theorem descState_inv : ∀ (γ : List (Fin d)) {T₀ : Finset V} {r₀ p₀ : V},
    T₀ ⊆ P.S → r₀ ∈ T₀ → p₀ ∉ T₀ → P.G.Adj r₀ p₀ →
    ∀ {q : Finset V × V × V}, descState P T₀ r₀ p₀ γ = some q →
      q.1 ⊆ T₀ ∧ q.1 ⊆ P.S ∧ q.2.1 ∈ q.1 ∧ q.2.2 ∉ q.1 ∧ P.G.Adj q.2.1 q.2.2 ∧
        q.1.card + γ.length ≤ T₀.card
  | [], T₀, r₀, p₀, hS, hr, hp, hadj, q, hq => by
    simp only [descState, Option.some.injEq] at hq
    subst hq
    exact ⟨subset_refl _, hS, hr, hp, hadj, by simp⟩
  | k :: rest, T₀, r₀, p₀, hS, hr, hp, hadj, q, hq => by
    rw [descState_cons] at hq
    obtain ⟨q1, hstep, hrest⟩ := Option.bind_eq_some_iff.1 hq
    unfold descStep at hstep
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some u =>
      rw [hs] at hstep
      dsimp only at hstep
      split_ifs at hstep with huT
      cases Option.some.inj hstep
      have hadj_u : P.G.Adj r₀ u := (P.slot_adj _ _ _ _ hs).1
      have hne_u : u ≠ r₀ := (P.G.ne_of_adj hadj_u).symm
      have hu_nprior : u ∉ slotPrior P r₀ p₀ k := by
        intro hm
        obtain ⟨j, hjk, hju⟩ := (mem_slotPrior P).1 hm
        have := P.slot_inj r₀ (some p₀) j k u hju hs
        exact absurd hjk (by rw [this]; exact lt_irrefl _)
      have hT1_sub : (T₀.erase r₀) \ slotPrior P r₀ p₀ k ⊆ T₀ :=
        sdiff_subset.trans (erase_subset _ _)
      have hu1 : u ∈ (T₀.erase r₀) \ slotPrior P r₀ p₀ k :=
        mem_sdiff.2 ⟨mem_erase.2 ⟨hne_u, huT⟩, hu_nprior⟩
      have hr1 : r₀ ∉ (T₀.erase r₀) \ slotPrior P r₀ p₀ k := fun h =>
        (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
      have hcard1 : ((T₀.erase r₀) \ slotPrior P r₀ p₀ k).card + 1 ≤ T₀.card := by
        have h1 := card_le_card (sdiff_subset : (T₀.erase r₀) \ slotPrior P r₀ p₀ k ⊆ T₀.erase r₀)
        rw [card_erase_of_mem hr] at h1
        have hpos : 0 < T₀.card := card_pos.2 ⟨r₀, hr⟩
        omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := descState_inv rest (hT1_sub.trans hS) hu1 hr1 hadj_u.symm hrest
      exact ⟨h1.trans hT1_sub, h2, h3, h4, h5, by simp only [List.length_cons]; omega⟩

/-- Every descent path dies before depth `T₀.card + 1` (hence before `Fintype.card V + 1`). -/
lemma descState_none_of_gt {T₀ : Finset V} {r₀ p₀ : V} (hS : T₀ ⊆ P.S) (hr : r₀ ∈ T₀)
    (hp : p₀ ∉ T₀) (hadj : P.G.Adj r₀ p₀) {γ : List (Fin d)} (hγ : T₀.card < γ.length) :
    descState P T₀ r₀ p₀ γ = none := by
  cases h : descState P T₀ r₀ p₀ γ with
  | none => rfl
  | some q =>
    obtain ⟨-, -, hmem, -, -, hcard⟩ := descState_inv P γ hS hr hp hadj h
    have : 0 < q.1.card := card_pos.2 ⟨_, hmem⟩
    omega

/-- Monotonicity under initial set deletion: deleting `D` initially commutes with `descState` as
long as no visited vertex is in `D`. -/
lemma descState_sdiff : ∀ (γ : List (Fin d)) (T₀ D : Finset V) (r₀ p₀ : V),
    ∀ {q₂ : Finset V × V × V}, descState P (T₀ \ D) r₀ p₀ γ = some q₂ →
      ∃ T₁, descState P T₀ r₀ p₀ γ = some (T₁, q₂.2.1, q₂.2.2) ∧ q₂.1 = T₁ \ D
  | [], T₀, D, r₀, p₀, q₂, hq => by
    simp only [descState, Option.some.injEq] at hq
    subst hq; exact ⟨T₀, rfl, rfl⟩
  | k :: rest, T₀, D, r₀, p₀, q₂, hq => by
    rw [descState_cons] at hq
    obtain ⟨q', hstep, hrest⟩ := Option.bind_eq_some_iff.1 hq
    unfold descStep at hstep
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some u =>
      rw [hs] at hstep; dsimp only at hstep
      split_ifs at hstep with huD
      cases Option.some.inj hstep
      have huT : u ∈ T₀ := (mem_sdiff.1 huD).1
      have hset : (((T₀ \ D).erase r₀) \ slotPrior P r₀ p₀ k) =
          (((T₀.erase r₀) \ slotPrior P r₀ p₀ k) \ D) := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [hset] at hrest
      obtain ⟨T₁, hT₁, heq⟩ := descState_sdiff rest _ D u r₀ hrest
      refine ⟨T₁, ?_, heq⟩
      rw [descState_cons]
      have hs' : descStep P T₀ r₀ p₀ k = some ((T₀.erase r₀) \ slotPrior P r₀ p₀ k, u, r₀) := by
        unfold descStep; rw [hs]; dsimp only; rw [if_pos huT]
      rw [hs', Option.bind_some]
      exact hT₁

/-- Converse of `descState_sdiff`: if `descState P T₀ r₀ p₀ γ = some q₁` and no vertex visited
along `γ` (including `r₀` and all `q` along prefixes of `γ`) belongs to `D`, then
`descState P (T₀ \ D) r₀ p₀ γ = some (q₁.1 \ D, q₁.2.1, q₁.2.2)`. -/
lemma descState_sdiff_of_disjoint : ∀ (γ : List (Fin d)) (T₀ D : Finset V) (r₀ p₀ : V),
    (∀ τ : List (Fin d), τ <+: γ → ∀ q, descState P T₀ r₀ p₀ τ = some q → q.2.1 ∉ D) →
    ∀ {q₁ : Finset V × V × V}, descState P T₀ r₀ p₀ γ = some q₁ →
      descState P (T₀ \ D) r₀ p₀ γ = some (q₁.1 \ D, q₁.2.1, q₁.2.2)
  | [], T₀, D, r₀, p₀, _, q₁, hq => by
    simp only [descState, Option.some.injEq] at hq
    subst hq; rfl
  | k :: rest, T₀, D, r₀, p₀, hdisj, q₁, hq => by
    rw [descState_cons] at hq
    obtain ⟨q', hstep, hrest⟩ := Option.bind_eq_some_iff.1 hq
    unfold descStep at hstep
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some u =>
      rw [hs] at hstep; dsimp only at hstep
      split_ifs at hstep with huT
      cases Option.some.inj hstep
      have huD : u ∉ D := hdisj [k] ⟨rest, rfl⟩ _ (by
        rw [descState_cons]
        have hs' : descStep P T₀ r₀ p₀ k = some ((T₀.erase r₀) \ slotPrior P r₀ p₀ k, u, r₀) := by
          unfold descStep; rw [hs]; dsimp only; rw [if_pos huT]
        rw [hs', Option.bind_some]; rfl)
      have huTD : u ∈ T₀ \ D := mem_sdiff.2 ⟨huT, huD⟩
      have hset : (((T₀ \ D).erase r₀) \ slotPrior P r₀ p₀ k) =
          (((T₀.erase r₀) \ slotPrior P r₀ p₀ k) \ D) := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [descState_cons]
      have hsD : descStep P (T₀ \ D) r₀ p₀ k =
          some (((T₀.erase r₀) \ slotPrior P r₀ p₀ k) \ D, u, r₀) := by
        unfold descStep; rw [hs]; dsimp only; rw [if_pos huTD, hset]
      rw [hsD, Option.bind_some]
      refine descState_sdiff_of_disjoint rest _ D u r₀ ?_ hrest
      intro τ hτ q hq'
      refine hdisj (k :: τ) (List.cons_prefix_cons.2 ⟨rfl, hτ⟩) q ?_
      rw [descState_cons]
      have hs' : descStep P T₀ r₀ p₀ k = some ((T₀.erase r₀) \ slotPrior P r₀ p₀ k, u, r₀) := by
        unfold descStep; rw [hs]; dsimp only; rw [if_pos huT]
      rw [hs', Option.bind_some]
      exact hq'

/-- Vacancy of the ordered-deletion tree along `P.slots`. -/
def descVac (b : V → ℝ) (T₀ : Finset V) (r₀ p₀ : V) (γ : List (Fin d)) : ℝ :=
  match descState P T₀ r₀ p₀ γ with
  | some q => SCGen.vacf P.GS b q.1 q.2.1
  | none => 1

/-- Activity of the ordered-deletion tree along `P.slots`. -/
def descAct (b : V → ℝ) (T₀ : Finset V) (r₀ p₀ : V) (γ : List (Fin d)) : ℝ :=
  match descState P T₀ r₀ p₀ γ with
  | some q => b q.2.1
  | none => 0

/-- Angle of the ordered-deletion tree along `P.slots`. -/
def descAng (b : V → ℝ) (T₀ : Finset V) (r₀ p₀ : V) (γ : List (Fin d)) : ℝ :=
  am_ang (descVac P b T₀ r₀ p₀ γ)

/-- Sequential vacancy product along an `Option V` slot array (`vacf` version of `seqVac_filterMap`). -/
lemma vacf_kids_filterMap (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℝ) :
    ∀ {n : ℕ} (T : Finset V) (s : Fin n → Option V),
      ((SCGen.kids T ((List.ofFn s).filterMap id)).map (fun q => SCGen.vacf G b q.1 q.2)).prod =
        ∏ i : Fin n, (s i).elim 1 (fun u => SCGen.vacf G b (T \ DirectedProblem.priorSet s i) u)
  | 0, T, s => by simp [SCGen.kids]
  | n + 1, T, s => by
    rw [List.ofFn_succ, Fin.prod_univ_succ]
    have hshift : ∀ T' : Finset V, T' = T \ (s 0).toFinset →
        ∏ i : Fin n, (s i.succ).elim 1 (fun u =>
            SCGen.vacf G b (T' \ DirectedProblem.priorSet (fun j => s j.succ) i) u) =
          ∏ i : Fin n, (s i.succ).elim 1 (fun u =>
            SCGen.vacf G b (T \ DirectedProblem.priorSet s i.succ) u) := by
      rintro T' rfl
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [DirectedProblem.priorSet_succ,
        show T \ ((s 0).toFinset ∪ DirectedProblem.priorSet (fun j => s j.succ) i) =
          (T \ (s 0).toFinset) \ DirectedProblem.priorSet (fun j => s j.succ) i by
          ext x; simp; tauto]
    cases h0 : s 0 with
    | none =>
      rw [List.filterMap_cons_none (f := id) rfl, vacf_kids_filterMap G b T,
        hshift T (by simp [h0])]
      simp
    | some u =>
      rw [List.filterMap_cons_some (f := id) rfl]
      simp only [SCGen.kids, List.map_cons, List.prod_cons]
      rw [vacf_kids_filterMap G b (T.erase u), hshift (T.erase u) (by ext x; simp [h0]; tauto)]
      simp [DirectedProblem.priorSet_zero]

/-- Exact vacancy recursion at every node of `descVac`. -/
theorem descVac_recur (b : V → ℝ) (hb0 : ∀ v, 0 ≤ b v) {T₀ : Finset V} {r₀ p₀ : V}
    (hS : T₀ ⊆ P.S) (hr : r₀ ∈ T₀) (hp : p₀ ∉ T₀) (hadj : P.G.Adj r₀ p₀) (γ : List (Fin d)) :
    1 / descVac P b T₀ r₀ p₀ γ =
      1 + descAct P b T₀ r₀ p₀ γ * ∏ k : Fin d, descVac P b T₀ r₀ p₀ (γ ++ [k]) := by
  cases hst : descState P T₀ r₀ p₀ γ with
  | none =>
    have hv : descVac P b T₀ r₀ p₀ γ = 1 := by unfold descVac; rw [hst]
    have ha : descAct P b T₀ r₀ p₀ γ = 0 := by unfold descAct; rw [hst]
    rw [hv, ha]; simp
  | some q =>
    obtain ⟨hT_sub, hT_S, hxT, hpT, hadj_q, -⟩ := descState_inv P γ hS hr hp hadj hst
    have hv : descVac P b T₀ r₀ p₀ γ = SCGen.vacf P.GS b q.1 q.2.1 := by unfold descVac; rw [hst]
    have ha : descAct P b T₀ r₀ p₀ γ = b q.2.1 := by unfold descAct; rw [hst]
    set s : Fin d → Option V := P.slots q.2.1 (some q.2.2) with hs
    set l : List V := (List.ofFn s).filterMap id with hl
    have hcov : (q.1.erase q.2.1) \ l.toFinset = delN P.GS q.1 q.2.1 := by
      ext u
      simp only [mem_sdiff, mem_erase, delN, mem_filter, List.mem_toFinset, hl,
        List.mem_filterMap, List.mem_ofFn, id_eq]
      constructor
      · rintro ⟨⟨hux, huT⟩, hnl⟩
        refine ⟨⟨hux, huT⟩, fun hadj' => hnl ?_⟩
        have hup : u ≠ q.2.2 := fun h => hpT (h ▸ huT)
        obtain ⟨k, hk⟩ := P.slot_cover q.2.1 (some q.2.2) u (hT_S huT) hadj'.1
          (fun h => hup (Option.some.inj h).symm) (fun h => by cases h)
          (fun y hy => by cases hy; exact hadj_q)
        exact ⟨some u, ⟨k, hk⟩, rfl⟩
      · rintro ⟨⟨hux, huT⟩, hnadj⟩
        refine ⟨⟨hux, huT⟩, ?_⟩
        rintro ⟨w, ⟨k, hk⟩, hsome⟩
        subst hsome
        exact hnadj ⟨(P.slot_adj _ _ _ _ hk).1, hT_S hxT, hT_S huT⟩
    have hZ : ∀ R ⊆ q.1, SCGen.Zf P.GS b R ≠ 0 := fun R _ =>
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R)).ne'
    have hchild : ∀ k : Fin d, descVac P b T₀ r₀ p₀ (γ ++ [k]) =
        (s k).elim 1 (fun u => SCGen.vacf P.GS b ((q.1.erase q.2.1) \ DirectedProblem.priorSet s k) u) := by
      intro k
      unfold descVac
      rw [descState_append, hst, Option.bind_some, descState_cons]
      have hpr : DirectedProblem.priorSet s k = slotPrior P q.2.1 q.2.2 k := rfl
      unfold descStep
      cases hk : s k with
      | none =>
        have hk' : P.slots q.2.1 (some q.2.2) k = none := hk
        simp [hk']
      | some u =>
        have hk' : P.slots q.2.1 (some q.2.2) k = some u := hk
        rw [hk']
        dsimp only
        by_cases huT : u ∈ q.1
        · rw [if_pos huT, Option.bind_some, descState_nil, hpr]; rfl
        · rw [if_neg huT, Option.bind_none, hpr]
          have hun : u ∉ (q.1.erase q.2.1) \ slotPrior P q.2.1 q.2.2 k :=
            fun h => huT (mem_erase.1 (mem_sdiff.1 h).1).2
          simp only [Option.elim_some]
          unfold SCGen.vacf
          rw [erase_eq_of_notMem hun, div_self (hZ _ (sdiff_subset.trans (erase_subset _ _)))]
    rw [hv, ha, SCGen.op_rec b hxT l hcov hZ, vacf_kids_filterMap P.GS b (q.1.erase q.2.1) s]
    congr 2
    exact Finset.prod_congr rfl fun k _ => (hchild k).symm

/-- Vacancies of `descVac` stay in `[1/(1+λ_c), 1]`, angles in `[0, A₀]`, and `descAng` satisfies
the exact angle recursion `angA`. -/
theorem descAng_props (hd : 2 ≤ d) (b : V → ℝ) (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {T₀ : Finset V} {r₀ p₀ : V} (hS : T₀ ⊆ P.S) (hr : r₀ ∈ T₀) (hp : p₀ ∉ T₀)
    (hadj : P.G.Adj r₀ p₀) (γ : List (Fin d)) :
    (1 / (1 + lamc d) ≤ descVac P b T₀ r₀ p₀ γ ∧ descVac P b T₀ r₀ p₀ γ ≤ 1) ∧
    (0 ≤ descAng P b T₀ r₀ p₀ γ ∧ descAng P b T₀ r₀ p₀ γ ≤ am_A0 d) ∧
    (0 ≤ descAct P b T₀ r₀ p₀ γ ∧ descAct P b T₀ r₀ p₀ γ ≤ lamc d) ∧
    descAng P b T₀ r₀ p₀ γ = SCRP.angA (descAct P b T₀ r₀ p₀ γ) (fun k => descAng P b T₀ r₀ p₀ (γ ++ [k])) := by
  have hl := lamc_pos hd
  have hvac : ∀ δ, 1 / (1 + lamc d) ≤ descVac P b T₀ r₀ p₀ δ ∧ descVac P b T₀ r₀ p₀ δ ≤ 1 := by
    intro δ
    unfold descVac
    cases descState P T₀ r₀ p₀ δ with
    | none => exact ⟨by rw [div_le_one (by linarith)]; linarith, le_rfl⟩
    | some q => exact SCGen.vacf_bounds hb0 hb1 q.1 q.2.1
  have hact : 0 ≤ descAct P b T₀ r₀ p₀ γ ∧ descAct P b T₀ r₀ p₀ γ ≤ lamc d := by
    unfold descAct
    cases descState P T₀ r₀ p₀ γ with
    | none => exact ⟨le_rfl, hl.le⟩
    | some q => exact ⟨hb0 q.2.1, hb1 q.2.1⟩
  refine ⟨hvac γ, ⟨am_ang_nonneg _, am_ang_le hd (hvac γ).1⟩, hact, ?_⟩
  rw [SCRP.angA_eq_angF]
  exact (SCAng.angF_ang hact.1 (fun k => descVac P b T₀ r₀ p₀ (γ ++ [k]))
    (fun k => lt_of_lt_of_le (by positivity) (hvac (γ ++ [k])).1)
    (fun k => (hvac (γ ++ [k])).2) (descVac_recur P b hb0 hS hr hp hadj γ)).symm

/-- Uniform lower bound on occupancy of any vertex with critical activity `λ_c` in a graph of
maximum degree `≤ d + 1`. -/
lemma occf_ge_cmin (hd : 2 ≤ d) (b : V → ℝ) (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ lamc d)
    {T : Finset V} {z : V} (hz : z ∈ T) (hbz : b z = lamc d) :
    lamc d / ((1 + lamc d) ^ (d + 1) + lamc d) ≤ SCGen.occf P.GS b T z := by
  have hl := lamc_pos hd
  have hZ : ∀ R ⊆ T, SCGen.Zf P.GS b R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 R)).ne'
  set l : List V := ((T.erase z).filter (P.GS.Adj z)).toList with hl_def
  have hcov : (T.erase z) \ l.toFinset = delN P.GS T z := by
    ext u; simp [hl_def, delN]; tauto
  have hrec := SCGen.op_rec (G := P.GS) b hz l hcov hZ
  have hlen : l.length ≤ d + 1 := by
    rw [hl_def, Finset.length_toList]
    have hsub : (T.erase z).filter (P.GS.Adj z) ⊆ P.GS.neighborFinset z := by
      intro u hu; rw [P.GS.mem_neighborFinset]; exact (mem_filter.1 hu).2
    exact (card_le_card hsub).trans (by rw [P.GS.card_neighborFinset_eq_degree]; exact P.GS_degree_le z)
  have hprod_ge : ((1 + lamc d)⁻¹) ^ l.length ≤
      ((SCGen.kids (T.erase z) l).map (fun q => SCGen.vacf P.GS b q.1 q.2)).prod := by
    have haux : ∀ (R : Finset V) (xs : List V), ((1 + lamc d)⁻¹) ^ xs.length ≤
        ((SCGen.kids R xs).map (fun q => SCGen.vacf P.GS b q.1 q.2)).prod := by
      intro R xs
      induction xs generalizing R with
      | nil => simp [SCGen.kids]
      | cons a xs ih =>
        simp only [SCGen.kids, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have h1 : (1 + lamc d)⁻¹ ≤ SCGen.vacf P.GS b R a := by
          simpa [one_div] using (SCGen.vacf_bounds (G := P.GS) hb0 hb1 R a).1
        exact mul_le_mul h1 (ih (R.erase a)) (by positivity)
          (le_trans (by positivity) h1)
    exact haux (T.erase z) l
  have hpow_ge : ((1 + lamc d)⁻¹) ^ (d + 1) ≤ ((1 + lamc d)⁻¹) ^ l.length :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) hlen
  have hinv_ge : 1 + lamc d * ((1 + lamc d)⁻¹) ^ (d + 1) ≤ 1 / SCGen.vacf P.GS b T z := by
    rw [hrec, hbz]; nlinarith
  have hvpos : 0 < SCGen.vacf P.GS b T z :=
    lt_of_lt_of_le (by positivity) (SCGen.vacf_bounds (G := P.GS) hb0 hb1 T z).1
  have hocc_eq : SCGen.occf P.GS b T z = 1 - SCGen.vacf P.GS b T z := by
    rw [SCGen.occf_self b hz, SCGen.vacf]
    have hT := hZ T (subset_refl T)
    have hdel := SCGen.Zf_delete (G := P.GS) b hz
    field_simp; linarith
  rw [hocc_eq]
  have hA : 0 < (1 + lamc d) ^ (d + 1) := by positivity
  have hv_le : SCGen.vacf P.GS b T z ≤ (1 + lamc d) ^ (d + 1) / ((1 + lamc d) ^ (d + 1) + lamc d) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (1 + lamc d * ((1 + lamc d)⁻¹) ^ (d + 1)) * SCGen.vacf P.GS b T z ≤ 1 := by
      rwa [le_div_iff₀ hvpos] at hinv_ge
    have h3 : (1 + lamc d * ((1 + lamc d)⁻¹) ^ (d + 1)) * (1 + lamc d) ^ (d + 1) =
        (1 + lamc d) ^ (d + 1) + lamc d := by
      rw [inv_pow]; field_simp
    have := mul_le_mul_of_nonneg_right h2 hA.le
    nlinarith
  have : 1 - (1 + lamc d) ^ (d + 1) / ((1 + lamc d) ^ (d + 1) + lamc d) =
      lamc d / ((1 + lamc d) ^ (d + 1) + lamc d) := by field_simp; ring
  linarith

/-- Angle difference bounded by occupancy difference when both occupancies are bounded below by
`cmin > 0`. -/
lemma ang_sub_le_of_occ_ge (hd : 2 ≤ d) {p₁ p₂ cmin : ℝ} (hc : 0 < cmin)
    (hp1_lo : cmin ≤ p₁) (hp1_hi : p₁ ≤ lamc d / (1 + lamc d))
    (hp2_lo : cmin ≤ p₂) (hp2_hi : p₂ ≤ lamc d / (1 + lamc d)) :
    |am_ang (1 - p₁) - am_ang (1 - p₂)| ≤ ((1 + lamc d) / (2 * Real.sqrt cmin)) * |p₁ - p₂| := by
  have hl := lamc_pos hd
  have hv1_lo : 1 / (1 + lamc d) ≤ 1 - p₁ := by
    have : 1 - lamc d / (1 + lamc d) = 1 / (1 + lamc d) := by field_simp; ring
    linarith
  have hv2_lo : 1 / (1 + lamc d) ≤ 1 - p₂ := by
    have : 1 - lamc d / (1 + lamc d) = 1 / (1 + lamc d) := by field_simp; ring
    linarith
  have hv1_pos : 0 < 1 - p₁ := lt_of_lt_of_le (by positivity) hv1_lo
  have hv2_pos : 0 < 1 - p₂ := lt_of_lt_of_le (by positivity) hv2_lo
  have hv1_le : 1 - p₁ ≤ 1 := by linarith
  have hv2_le : 1 - p₂ ≤ 1 := by linarith
  set a₁ := am_ang (1 - p₁) with ha₁
  set a₂ := am_ang (1 - p₂) with ha₂
  have ha1_mem : 0 ≤ a₁ ∧ a₁ ≤ am_A0 d := ⟨am_ang_nonneg _, am_ang_le hd hv1_lo⟩
  have ha2_mem : 0 ≤ a₂ ∧ a₂ ≤ am_A0 d := ⟨am_ang_nonneg _, am_ang_le hd hv2_lo⟩
  have ht1 : Real.tanh a₁ ^ 2 = p₁ := by linarith [cs_v_eq hv1_pos hv1_le]
  have ht2 : Real.tanh a₂ ^ 2 = p₂ := by linarith [cs_v_eq hv2_pos hv2_le]
  have ht1_nn : 0 ≤ Real.tanh a₁ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 ha1_mem.1) (Real.cosh_pos _).le
  have ht2_nn : 0 ≤ Real.tanh a₂ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 ha2_mem.1) (Real.cosh_pos _).le
  have ht1_ge : Real.sqrt cmin ≤ Real.tanh a₁ := by
    rw [← Real.sqrt_sq ht1_nn, ht1]; exact Real.sqrt_le_sqrt hp1_lo
  have ht2_ge : Real.sqrt cmin ≤ Real.tanh a₂ := by
    rw [← Real.sqrt_sq ht2_nn, ht2]; exact Real.sqrt_le_sqrt hp2_lo
  -- MVT lower bound on `|tanh a₁ - tanh a₂| ≥ |a₁ - a₂| / (1 + λ_c)`
  have hcoshA : Real.cosh (am_A0 d) ^ 2 = 1 + lamc d := by
    unfold am_A0; rw [Real.cosh_arsinh, Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
  have htanh_lb : |a₁ - a₂| / (1 + lamc d) ≤ |Real.tanh a₁ - Real.tanh a₂| := by
    have hlt : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ am_A0 d →
        (y - x) / (1 + lamc d) ≤ Real.tanh y - Real.tanh x := by
      intro x y hx hxy hy
      have hcont : Continuous Real.tanh :=
        continuous_iff_continuousAt.2 fun u => (am_hasDerivAt_tanh u).continuousAt
      obtain ⟨c, ⟨hcx, hcy⟩, hslope⟩ := exists_hasDerivAt_eq_slope Real.tanh
        (fun u => 1 / Real.cosh u ^ 2) hxy hcont.continuousOn (fun u _ => am_hasDerivAt_tanh u)
      have hdiff : Real.tanh y - Real.tanh x = (y - x) / Real.cosh c ^ 2 := by
        have hne : y - x ≠ 0 := by linarith
        have hmul := congrArg (· * (y - x)) hslope
        rw [div_mul_cancel₀ _ hne] at hmul
        rw [← hmul]; ring
      have hcA : Real.cosh c ≤ Real.cosh (am_A0 d) := Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
      have hc2 : Real.cosh c ^ 2 ≤ 1 + lamc d := by
        rw [← hcoshA]; exact pow_le_pow_left₀ (Real.cosh_pos c).le hcA 2
      rw [hdiff]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity) hc2
    rcases lt_trichotomy a₁ a₂ with h | h | h
    · rw [abs_of_neg (by linarith), abs_of_neg (by
        have := hlt a₁ a₂ ha1_mem.1 h ha2_mem.2
        have : 0 < (a₂ - a₁) / (1 + lamc d) := by positivity
        linarith)]
      simpa [neg_sub] using hlt a₁ a₂ ha1_mem.1 h ha2_mem.2
    · rw [h]; simp
    · rw [abs_of_pos (by linarith), abs_of_pos (by
        have := hlt a₂ a₁ ha2_mem.1 h ha1_mem.2
        have : 0 < (a₁ - a₂) / (1 + lamc d) := by positivity
        linarith)]
      exact hlt a₂ a₁ ha2_mem.1 h ha1_mem.2
  have hprod : |p₁ - p₂| = (Real.tanh a₁ + Real.tanh a₂) * |Real.tanh a₁ - Real.tanh a₂| := by
    rw [← ht1, ← ht2, show Real.tanh a₁ ^ 2 - Real.tanh a₂ ^ 2 =
      (Real.tanh a₁ + Real.tanh a₂) * (Real.tanh a₁ - Real.tanh a₂) by ring, abs_mul,
      abs_of_nonneg (by linarith)]
  have hsqc : 0 < Real.sqrt cmin := Real.sqrt_pos.2 hc
  have h1 : 2 * Real.sqrt cmin * (|a₁ - a₂| / (1 + lamc d)) ≤ |p₁ - p₂| := by
    rw [hprod]
    exact mul_le_mul (by linarith) htanh_lb (by positivity) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + lamc d)
  have h3 : 2 * Real.sqrt cmin * (|a₁ - a₂| / (1 + lamc d)) * (1 + lamc d) =
      |a₁ - a₂| * (2 * Real.sqrt cmin) := by field_simp
  linarith

end desc

/-! ## §5. Restoring activity, `Tpow` Lipschitz, and (Y8) -/

section y8

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Changing ONLY the activity of vertex `r ∈ T` from `lamc d * α` to `lamc d` applies the
Möbius map `x ↦ x / (x + α * (1 - x))` to its occupancy. -/
lemma occf_restore_act (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 2 ≤ d)
    (b : V → ℝ) (hb0 : ∀ v, 0 ≤ b v) {T : Finset V} {r : V} (hr : r ∈ T) {α : ℝ} (hα : 0 < α)
    (hbr : b r = lamc d * α) :
    let b' : V → ℝ := fun z => if z = r then lamc d else b z
    SCGen.occf G b' T r =
      SCGen.occf G b T r / (SCGen.occf G b T r + α * (1 - SCGen.occf G b T r)) := by
  intro b'
  have hb'0 : ∀ v, 0 ≤ b' v := fun v => by
    dsimp [b']; split_ifs; exact (lamc_pos hd).le; exact hb0 v
  have hZ1 : SCGen.Zf G b' (T.erase r) = SCGen.Zf G b (T.erase r) := by
    unfold SCGen.Zf
    refine Finset.sum_congr rfl fun I hI => Finset.prod_congr rfl fun v hv => ?_
    have hvr : v ≠ r := (mem_erase.1 ((SCGen.op_mem_indepSets.1 hI).1 hv)).1
    simp [b', hvr]
  have hZ2 : SCGen.Zf G b' (delN G T r) = SCGen.Zf G b (delN G T r) := by
    unfold SCGen.Zf
    refine Finset.sum_congr rfl fun I hI => Finset.prod_congr rfl fun v hv => ?_
    have hvr : v ≠ r := fun h => SCGen.notMem_delN_self (h ▸ (SCGen.op_mem_indepSets.1 hI).1 hv)
    simp [b', hvr]
  have hZe : 0 < SCGen.Zf G b (T.erase r) := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 _)
  have hZd : 0 < SCGen.Zf G b (delN G T r) := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 _)
  have hZT : 0 < SCGen.Zf G b T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb0 _)
  have hZT' : 0 < SCGen.Zf G b' T := lt_of_lt_of_le one_pos (SCGen.one_le_Zf hb'0 _)
  have hdel := SCGen.Zf_delete (G := G) b hr
  have hdel' := SCGen.Zf_delete (G := G) b' hr
  rw [SCGen.occf_self b' hr, SCGen.occf_self b hr, hZ2, hdel', hZ1, hZ2, hdel, hbr]
  have hb'r : b' r = lamc d := by simp [b']
  rw [hb'r]
  set A := SCGen.Zf G b (T.erase r)
  set B := SCGen.Zf G b (delN G T r)
  have hl := lamc_pos hd
  have hden1 : A + lamc d * α * B ≠ 0 := by positivity
  have hden2 : A + lamc d * B ≠ 0 := by positivity
  have hnum : lamc d * α * B / (A + lamc d * α * B) +
      α * (1 - lamc d * α * B / (A + lamc d * α * B)) =
      α * (A + lamc d * B) / (A + lamc d * α * B) := by
    field_simp [hden1]; ring
  rw [hnum]
  field_simp [hden1, hden2, hα.ne']

/-- Restoring activity maps the target occupancy `(1 - a) / d` exactly to `1 / d`. -/
lemma restore_target_eq (hd : 2 ≤ d) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ((1 - a) / (d : ℝ)) /
      (((1 - a) / (d : ℝ)) + oddsF d a * (1 - (1 - a) / (d : ℝ))) = 1 / (d : ℝ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h1a : 1 - a ≠ 0 := by linarith
  have hda : (d : ℝ) - 1 + a ≠ 0 := by linarith
  have hq : 1 + a / ((d : ℝ) - 1) = ((d : ℝ) - 1 + a) / ((d : ℝ) - 1) := by field_simp [hd1]
  have hstep : ((1 - a) / (d : ℝ)) + oddsF d a * (1 - (1 - a) / (d : ℝ)) = 1 - a := by
    unfold oddsF
    rw [hq]
    field_simp [hd0, hd1, hda]
    ring
  rw [hstep]
  field_simp [hd0, h1a]

/-- The restoring map `x ↦ x / (x + α * (1 - x))` is `1/α`-Lipschitz on `[0, 1]`. -/
lemma restore_lip {α x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) (hy0 : 0 ≤ y) (_hy1 : y ≤ 1) :
    |x / (x + α * (1 - x)) - y / (y + α * (1 - y))| ≤ |x - y| / α := by
  have hdx : α ≤ x + α * (1 - x) := by nlinarith
  have hdy : α ≤ y + α * (1 - y) := by nlinarith
  have hdx0 : 0 < x + α * (1 - x) := lt_of_lt_of_le hα0 hdx
  have hdy0 : 0 < y + α * (1 - y) := lt_of_lt_of_le hα0 hdy
  have heq : x / (x + α * (1 - x)) - y / (y + α * (1 - y)) =
      α * (x - y) / ((x + α * (1 - x)) * (y + α * (1 - y))) := by
    field_simp; ring
  rw [heq, abs_div, abs_mul, abs_of_pos hα0, abs_of_pos (mul_pos hdx0 hdy0)]
  rw [div_le_div_iff₀ (mul_pos hdx0 hdy0) hα0]
  have hprod : α ^ 2 ≤ (x + α * (1 - x)) * (y + α * (1 - y)) := by nlinarith
  nlinarith [abs_nonneg (x - y)]

/-- Edge conditioning identity in `G` (`static.md:189`):
`E_{G - v} σ_r - 1/d = (y(r) + (1/d) y(v)) / (1 - E_G σ_v)`. -/
lemma edge_cond_bias (P : DirectedProblem V d) (hd : 2 ≤ d) {v r : V}
    (hvS : v ∈ P.S) (hadj : P.GS.Adj v r) :
    SCGen.occf P.GS (actG P) (P.S.erase v) r - 1 / (d : ℝ) =
      (AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v) / (1 - occG P v) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hZ : ∀ R ⊆ P.S, SCGen.Zf P.GS (actG P) R ≠ 0 := fun R _ =>
    (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actG_nonneg P hd) R)).ne'
  have hrv : r ≠ v := (P.GS.ne_of_adj hadj).symm
  have htot := SCGen.occf_total (G := P.GS) (actG P) hvS hrv hZ
  have hdel_zero : SCGen.occf P.GS (actG P) (delN P.GS P.S v) r = 0 :=
    SCGen.occf_of_notMem (actG P) (fun h => (mem_filter.1 h).2 hadj)
  rw [hdel_zero, mul_zero, zero_add] at htot
  rw [← occG_eq_occf P r, ← occG_eq_occf P v] at htot
  have h1v_pos : 0 < 1 - occG P v := by
    rw [occG_eq_occf]
    have hvac := (SCGen.vacf_bounds (G := P.GS) (actG_nonneg P hd) (actG_le P hd) P.S v).1
    have hocc_eq : SCGen.occf P.GS (actG P) P.S v = 1 - SCGen.vacf P.GS (actG P) P.S v := by
      rw [SCGen.occf_self _ hvS, SCGen.vacf]
      have hT := hZ P.S (subset_refl _)
      have hdel := SCGen.Zf_delete (G := P.GS) (actG P) hvS
      field_simp; linarith
    have hl := lamc_pos hd
    linarith [show 0 < 1 / (1 + lamc d) by positivity]
  have hbr : AH.biasAt P r = occG P r - 1 / ((d : ℝ) + 1) := by
    unfold AH.biasAt AH.p0; rw [occG_eq_gibbsMarg]
  have hbv : AH.biasAt P v = occG P v - 1 / ((d : ℝ) + 1) := by
    unfold AH.biasAt AH.p0; rw [occG_eq_gibbsMarg]
  rw [hbr, hbv, htot]
  have h1v_ne : 1 - occG P v ≠ 0 := h1v_pos.ne'
  field_simp
  ring

/-- `Tpow η` is odd and satisfies `|x + y| ≤ 2 * |Tpow η x + Tpow η y|` on `[-1, 1]`. -/
lemma abs_add_le_two_Tpow {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x + y| ≤ 2 * |Tpow η x + Tpow η y| := by
  set γ : ℝ := 1 - η / 2 with hγ
  have hγ_lo : (1 / 2 : ℝ) < γ := by linarith
  have hγ_hi : γ < 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  set p : ℝ := γ⁻¹ with hp
  have hp_lo : 1 < p := one_lt_inv_iff₀.2 ⟨hγ_pos, hγ_hi⟩
  have hp_hi : p < 2 := by rw [hp, inv_lt_comm₀ hγ_pos (by norm_num)]; linarith
  -- Auxiliary: for `0 ≤ a ≤ b ≤ 1`, `b^p - a^p ≤ 2 * (b - a)`
  have hrpow_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → b ^ p - a ^ p ≤ 2 * (b - a) := by
    intro a b ha hab hb1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero]
      have h1 : b ^ p ≤ b ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' hab hb1 zero_le_one hp_lo.le
      rw [Real.rpow_one] at h1
      linarith
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      · have hder : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t := by
          intro t ht
          exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
        have hcont : ContinuousOn (fun s : ℝ => s ^ p) (Set.Icc a b) :=
          fun t ht => (hder t ht).continuousAt.continuousWithinAt
        obtain ⟨c, ⟨hca, hcb⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => s ^ p)
          (fun t => p * t ^ (p - 1)) hab_lt hcont (fun t ht => hder t ⟨ht.1.le, ht.2.le⟩)
        have hdiff : b ^ p - a ^ p = (p * c ^ (p - 1)) * (b - a) := by
          rw [hslope]; field_simp
        have hc0 : 0 ≤ c ^ (p - 1) := Real.rpow_nonneg (by linarith) _
        have hc1 : c ^ (p - 1) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
        rw [hdiff]
        have hpc : p * c ^ (p - 1) ≤ 2 := by nlinarith
        nlinarith
  have hT_nonneg : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Tpow η z = z ^ γ ∧ 0 ≤ Tpow η z ∧ Tpow η z ≤ 1 ∧
      (Tpow η z) ^ p = z := by
    intro z hz0 hz1
    have h1 : Tpow η z = z ^ γ := by unfold Tpow; rw [if_pos hz0]
    refine ⟨h1, h1 ▸ Real.rpow_nonneg hz0 γ, h1 ▸ Real.rpow_le_one hz0 hz1 hγ_pos.le, ?_⟩
    rw [h1, ← Real.rpow_mul hz0, hp, mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one]
  have hT_neg : ∀ z : ℝ, z < 0 → -1 ≤ z → Tpow η z = -((-z) ^ γ) ∧ -1 ≤ Tpow η z ∧ Tpow η z ≤ 0 ∧
      (-Tpow η z) ^ p = -z := by
    intro z hz0 hz1
    have h1 : Tpow η z = -((-z) ^ γ) := by unfold Tpow; rw [if_neg (not_le.2 hz0)]
    have h2 : (-z) ^ γ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hγ_pos.le
    have h3 : 0 ≤ (-z) ^ γ := Real.rpow_nonneg (by linarith) γ
    refine ⟨h1, by linarith, by linarith, ?_⟩
    rw [h1, neg_neg, ← Real.rpow_mul (by linarith), hp, mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one]
  have hT_le_id : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ p ≤ u := fun u hu0 hu1 => by
    have := Real.rpow_le_rpow_of_exponent_ge' hu0 hu1 zero_le_one hp_lo.le
    rwa [Real.rpow_one] at this
  -- Case split on signs of `x` and `y`
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · -- `x ≥ 0, y ≥ 0`: `T(x) ≥ 0, T(y) ≥ 0`, `x = T(x)^p ≤ T(x)`, `y = T(y)^p ≤ T(y)`
    obtain ⟨-, hTx0, hTx1, hTxp⟩ := hT_nonneg x hx0 (le_of_abs_le hx)
    obtain ⟨-, hTy0, hTy1, hTyp⟩ := hT_nonneg y hy0 (le_of_abs_le hy)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    have := hT_le_id (Tpow η x) hTx0 hTx1
    have := hT_le_id (Tpow η y) hTy0 hTy1
    linarith
  · -- `x ≥ 0, y < 0`: `u = T(x) ≥ 0`, `v = -T(y) ≥ 0`, `x + y = u^p - v^p`
    obtain ⟨-, hTx0, hTx1, hTxp⟩ := hT_nonneg x hx0 (le_of_abs_le hx)
    obtain ⟨-, hTy1, hTy0, hTyp⟩ := hT_neg y hy0 (neg_le_of_abs_le hy)
    set u := Tpow η x; set v := -Tpow η y
    have hv0 : 0 ≤ v := by linarith
    have hv1 : v ≤ 1 := by linarith
    have hxy : x + y = u ^ p - v ^ p := by linarith
    have huv : Tpow η x + Tpow η y = u - v := by ring
    rw [hxy, huv]
    rcases le_total u v with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow hTx0 hle (by linarith))),
          abs_of_nonpos (sub_nonpos.2 hle), neg_sub, neg_sub]
      exact hrpow_lip u v hTx0 hle hv1
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hv0 hle (by linarith))),
          abs_of_nonneg (sub_nonneg.2 hle)]
      exact hrpow_lip v u hv0 hle hTx1
  · -- `x < 0, y ≥ 0`: symmetric to above
    obtain ⟨-, hTx1, hTx0, hTxp⟩ := hT_neg x hx0 (neg_le_of_abs_le hx)
    obtain ⟨-, hTy0, hTy1, hTyp⟩ := hT_nonneg y hy0 (le_of_abs_le hy)
    set u := -Tpow η x; set v := Tpow η y
    have hu0 : 0 ≤ u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hxy : x + y = v ^ p - u ^ p := by linarith
    have huv : Tpow η x + Tpow η y = v - u := by ring
    rw [hxy, huv]
    rcases le_total v u with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.2 (Real.rpow_le_rpow hTy0 hle (by linarith))),
          abs_of_nonpos (sub_nonpos.2 hle), neg_sub, neg_sub]
      exact hrpow_lip v u hTy0 hle hu1
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hu0 hle (by linarith))),
          abs_of_nonneg (sub_nonneg.2 hle)]
      exact hrpow_lip u v hu0 hle hTy1
  · -- `x < 0, y < 0`
    obtain ⟨-, hTx1, hTx0, hTxp⟩ := hT_neg x hx0 (neg_le_of_abs_le hx)
    obtain ⟨-, hTy1, hTy0, hTyp⟩ := hT_neg y hy0 (neg_le_of_abs_le hy)
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)]
    have := hT_le_id (-Tpow η x) (by linarith) (by linarith)
    have := hT_le_id (-Tpow η y) (by linarith) (by linarith)
    linarith

/-- Restored `H` activity at an ordinary site `r`: `λ_c` at `r`, `actH` elsewhere. -/
def actHRest (P : DirectedProblem V d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ}
    (w : Word d t) (ρ : Fin t → Fin m) (r : V) (z : V) : ℝ :=
  if z = r then lamc d else actH P Qd w ρ z

lemma actHRest_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (r z : V) :
    0 ≤ actHRest P Qd w ρ r z := by
  unfold actHRest; split_ifs; exact (lamc_pos hd).le; exact actH_nonneg P hd Qd w ρ z

lemma actHRest_le (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (ρ : Fin t → Fin m) (r z : V) :
    actHRest P Qd w ρ r z ≤ lamc d := by
  unfold actHRest; split_ifs; exact le_rfl; exact actH_le P hd Qd w ρ z

/-- **[Y8] Pointwise bias bound** (`static.md:191`): for a non-exceptional departure `i` with
ordinary side neighbor `r`,
`|y(v_i)| ≤ (4 + 2 / α_min) * (e_i + |y(r) + y(v_i)| + |occH r - (1 - ρ_i) / d|)`
where `e_i` is the root angle difference between `G - v_i` and `H'` (with `r` restored). -/
theorem y8_pointwise (P : DirectedProblem V d) (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m)
    {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (ρ : Fin t → Fin m) {i : Fin t}
    (hne : ¬ excDep P w i) {s : Fin d} (hs : s ∈ AH.sideSlots (AH.letterAt w i)) {r : V}
    (hr : AH.slotAt P w i s = some r) (hrS : r ∈ P.S) (hrV : r ∉ visitedB P w)
    (hadj : P.GS.Adj (AH.pivAt P w i) r) {αmin : ℝ} (hαmin : 0 < αmin)
    (hαle : αmin ≤ oddsF d (priAt Qd ρ i)) :
    let v := AH.pivAt P w i
    let e := |descAng P (actG P) (P.S.erase v) r v [] -
      descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v []|
    let di := |AH.biasAt P r + AH.biasAt P v| + |occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)|
    |AH.biasAt P v| ≤ (4 + 2 / αmin) * (e + di) := by
  intro v e di
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hvS : v ∈ P.S := pivAt_mem_S P w hw i
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    exact hrV (hk ▸ pivAt_mem_visitedB P w hw k)
  have hrT1 : r ∈ P.S.erase v := mem_erase.2 ⟨(P.GS.ne_of_adj hadj).symm, hrS⟩
  have hrT2 : r ∈ P.S \ pivSet P w := mem_sdiff.2 ⟨hrS, hrp⟩
  -- Root occupancies `p₁` in `G - v` and `p₂` in `H'`
  set p₁ := SCGen.occf P.GS (actG P) (P.S.erase v) r with hp₁
  set p₂ := SCGen.occf P.GS (actHRest P Qd w ρ r) (P.S \ pivSet P w) r with hp₂
  have h1m : 1 - p₁ = descVac P (actG P) (P.S.erase v) r v [] := by
    unfold descVac descState
    dsimp only
    rw [hp₁, SCGen.occf_self _ hrT1, SCGen.vacf]
    have hZ : SCGen.Zf P.GS (actG P) (P.S.erase v) ≠ 0 :=
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actG_nonneg P hd) _)).ne'
    have hdel := SCGen.Zf_delete (G := P.GS) (actG P) hrT1
    field_simp; linarith
  have h2m : 1 - p₂ = descVac P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v [] := by
    unfold descVac descState
    dsimp only
    rw [hp₂, SCGen.occf_self _ hrT2, SCGen.vacf]
    have hZ : SCGen.Zf P.GS (actHRest P Qd w ρ r) (P.S \ pivSet P w) ≠ 0 :=
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actHRest_nonneg P hd Qd w ρ r) _)).ne'
    have hdel := SCGen.Zf_delete (G := P.GS) (actHRest P Qd w ρ r) hrT2
    field_simp; linarith
  -- `|p₁ - p₂| ≤ 2 * e` by `cs_tanh_sq_lip`
  have hp12 : |p₁ - p₂| ≤ 2 * e := by
    have hv1 := SCGen.vacf_bounds (G := P.GS) (actG_nonneg P hd) (actG_le P hd) (P.S.erase v) r
    have hv2 := SCGen.vacf_bounds (G := P.GS) (actHRest_nonneg P hd Qd w ρ r)
      (actHRest_le P hd Qd w ρ r) (P.S \ pivSet P w) r
    have hl := lamc_pos hd
    have h1p : 0 < descVac P (actG P) (P.S.erase v) r v [] :=
      lt_of_lt_of_le (by positivity) hv1.1
    have h2p : 0 < descVac P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v [] :=
      lt_of_lt_of_le (by positivity) hv2.1
    have e1 := cs_v_eq h1p hv1.2
    have e2 := cs_v_eq h2p hv2.2
    have hlip := cs_tanh_sq_lip (descAng P (actG P) (P.S.erase v) r v [])
      (descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v [])
    have hdiff : p₁ - p₂ = Real.tanh (descAng P (actG P) (P.S.erase v) r v []) ^ 2 -
        Real.tanh (descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v []) ^ 2 := by
      unfold descAng; linarith
    rw [hdiff]; exact hlip
  -- `|p₂ - 1/d| ≤ |occH r - (1 - ρ_i)/d| / αmin`
  have hp2_d : |p₂ - 1 / (d : ℝ)| ≤ |occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)| / αmin := by
    have hbr : actH P Qd w ρ r = lamc d * oddsF d (priAt Qd ρ i) := by
      classical
      unfold actH
      rw [if_pos ⟨hrS, hrp⟩, ordFac_eq_oddsF_of_not_exc P Qd w ρ hne hs hr]
    have hα_pos : 0 < oddsF d (priAt Qd ρ i) :=
      oddsF_pos hd (Qd.node_mem _).1.le (Qd.node_mem _).2
    have hα_le1 : oddsF d (priAt Qd ρ i) ≤ 1 :=
      oddsF_le_one hd (Qd.node_mem _).1.le (Qd.node_mem _).2
    have hrest := occf_restore_act P.GS hd (actH P Qd w ρ) (actH_nonneg P hd Qd w ρ) hrT2
      hα_pos hbr
    have hrest_eq : p₂ = occH P Qd w ρ r /
        (occH P Qd w ρ r + oddsF d (priAt Qd ρ i) * (1 - occH P Qd w ρ r)) := by
      rw [hp₂, occH_eq_occf]; exact hrest
    have htarg := restore_target_eq hd (Qd.node_mem (ρ (Fin.rev i))).1.le (Qd.node_mem _).2
    have hoccH_mem : 0 ≤ occH P Qd w ρ r ∧ occH P Qd w ρ r ≤ 1 := by
      rw [occH_eq_occf]
      have hv := SCGen.vacf_bounds (G := P.GS) (actH_nonneg P hd Qd w ρ) (actH_le P hd Qd w ρ)
        (P.S \ pivSet P w) r
      have hZ : SCGen.Zf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) ≠ 0 :=
        (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actH_nonneg P hd Qd w ρ) _)).ne'
      have hocc_eq : SCGen.occf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) r =
          1 - SCGen.vacf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) r := by
        rw [SCGen.occf_self _ hrT2, SCGen.vacf]
        have hdel := SCGen.Zf_delete (G := P.GS) (actH P Qd w ρ) hrT2
        field_simp; linarith
      have hl := lamc_pos hd
      rw [hocc_eq]
      exact ⟨by linarith, by linarith [show 0 < 1 / (1 + lamc d) by positivity]⟩
    have ht_mem : 0 ≤ (1 - priAt Qd ρ i) / (d : ℝ) ∧ (1 - priAt Qd ρ i) / (d : ℝ) ≤ 1 := by
      have hm := Qd.node_mem (ρ (Fin.rev i))
      exact ⟨div_nonneg (by unfold priAt; linarith) (by linarith),
        (div_le_one (by linarith)).2 (by unfold priAt; linarith)⟩
    rw [hrest_eq, ← htarg]
    refine (restore_lip hα_pos hα_le1 hoccH_mem.1 hoccH_mem.2 ht_mem.1 ht_mem.2).trans ?_
    exact div_le_div_of_nonneg_left (abs_nonneg _) hαmin hαle
  -- `|y(v)| ≤ 2 * (|y(r) + y(v)| + |p₁ - 1/d|)` via `edge_cond_bias`
  have hedge := edge_cond_bias P hd hvS hadj
  have h1v_mem : 0 ≤ 1 - occG P v ∧ 1 - occG P v ≤ 1 := by
    rw [occG_eq_gibbsMarg]
    have := gibbsMarg_mem P hd v
    exact ⟨by linarith, by linarith⟩
  have hcomb : |AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v| ≤ |p₁ - 1 / (d : ℝ)| := by
    have hmul : (p₁ - 1 / (d : ℝ)) * (1 - occG P v) =
        AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v := by
      rw [hp₁, hedge]
      have hne0 : 1 - occG P v ≠ 0 := by
        rw [occG_eq_occf]
        have hv := (SCGen.vacf_bounds (G := P.GS) (actG_nonneg P hd) (actG_le P hd) P.S v).1
        have hZ : SCGen.Zf P.GS (actG P) P.S ≠ 0 :=
          (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actG_nonneg P hd) _)).ne'
        have hocc_eq : SCGen.occf P.GS (actG P) P.S v = 1 - SCGen.vacf P.GS (actG P) P.S v := by
          rw [SCGen.occf_self _ hvS, SCGen.vacf]
          have hdel := SCGen.Zf_delete (G := P.GS) (actG P) hvS
          field_simp; linarith
        have hl := lamc_pos hd
        linarith [show 0 < 1 / (1 + lamc d) by positivity]
      field_simp
    rw [← hmul, abs_mul, abs_of_nonneg h1v_mem.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h1v_mem.2
  have htri1 : (1 - 1 / (d : ℝ)) * |AH.biasAt P v| ≤
      |AH.biasAt P r + AH.biasAt P v| + |AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v| := by
    have h1 : (1 - 1 / (d : ℝ)) * AH.biasAt P v =
        (AH.biasAt P r + AH.biasAt P v) - (AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v) := by
      ring
    have hpos : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : 1 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith
    calc (1 - 1 / (d : ℝ)) * |AH.biasAt P v|
        = |(1 - 1 / (d : ℝ)) * AH.biasAt P v| := by rw [abs_mul, abs_of_nonneg hpos]
      _ = |(AH.biasAt P r + AH.biasAt P v) - (AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v)| := by
          rw [h1]
      _ ≤ |AH.biasAt P r + AH.biasAt P v| + |AH.biasAt P r + (1 / (d : ℝ)) * AH.biasAt P v| :=
          abs_sub _ _
  have h1d : (1 / 2 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
    have : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hd'
    linarith
  have htri2 : |p₁ - 1 / (d : ℝ)| ≤ |p₁ - p₂| + |p₂ - 1 / (d : ℝ)| := by
    have := abs_add_le (p₁ - p₂) (p₂ - 1 / (d : ℝ))
    simpa [sub_add_sub_cancel] using this
  have h2α : (0 : ℝ) ≤ 2 / αmin := by positivity
  have h2div : 2 * (|occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)| / αmin) =
      (2 / αmin) * |occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)| := by ring
  have hhalf : |AH.biasAt P v| / 2 ≤ (1 - 1 / (d : ℝ)) * |AH.biasAt P v| := by
    nlinarith [abs_nonneg (AH.biasAt P v)]
  have hbound : |AH.biasAt P v| ≤ 4 * e + 2 * |AH.biasAt P r + AH.biasAt P v| +
      (2 / αmin) * |occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)| := by
    dsimp only [e] at hp12 ⊢
    linarith
  have he0 : 0 ≤ e := abs_nonneg _
  have h10 : 0 ≤ |AH.biasAt P r + AH.biasAt P v| := abs_nonneg _
  have h20 : 0 ≤ |occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)| := abs_nonneg _
  dsimp only [di]
  nlinarith

end y8

/-! ## §6. Dyadic scales, good paths, and branch weights `B_i(z)` -/

section branch

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- Dyadic scale `a(k) = (1/2)^(k + 2) ≤ 1/4`. -/
def scaleA (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

lemma scaleA_pos (k : ℕ) : 0 < scaleA k := by unfold scaleA; positivity

lemma scaleA_le_quarter (k : ℕ) : scaleA k ≤ 1 / 4 := by
  unfold scaleA
  calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 4 := by norm_num

/-- Every `x ∈ (0, 1/2)` lies in a unique dyadic bracket `[scaleA k, 2 * scaleA k)`. -/
lemma exists_scaleK {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    ∃ k : ℕ, scaleA k ≤ x ∧ x < 2 * scaleA k := by
  have hex : ∃ k : ℕ, scaleA k ≤ x := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨m, le_trans ?_ hm.le⟩
    unfold scaleA
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  classical
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases hk : k with
  | zero =>
    unfold scaleA; norm_num; exact hx1
  | succ m =>
    have hlt := Nat.find_min hex (show m < k by rw [hk]; omega)
    push Not at hlt
    unfold scaleA at hlt ⊢
    calc x < (1 / 2 : ℝ) ^ (m + 2) := hlt
      _ = 2 * (1 / 2 : ℝ) ^ (m + 1 + 2) := by rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring

open Classical in
/-- The dyadic scale index `k` of `x` (meaningful for `0 < x < 1/2`). -/
def scaleK (x : ℝ) : ℕ :=
  if h : ∃ k : ℕ, scaleA k ≤ x then Nat.find h else 0

lemma scaleK_spec {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    scaleA (scaleK x) ≤ x ∧ x < 2 * scaleA (scaleK x) := by
  classical
  have hex : ∃ k : ℕ, scaleA k ≤ x := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨m, le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hm.le⟩
  simp only [scaleK, dif_pos hex]
  refine ⟨Nat.find_spec hex, ?_⟩
  cases hk : Nat.find hex with
  | zero => unfold scaleA; norm_num; exact hx1
  | succ m =>
    have hlt := Nat.find_min hex (show m < Nat.find hex by rw [hk]; omega)
    push Not at hlt
    unfold scaleA at hlt ⊢
    calc x < (1 / 2 : ℝ) ^ (m + 2) := hlt
      _ = 2 * (1 / 2 : ℝ) ^ (m + 1 + 2) := by rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]; ring

/-- Length scale `s(δ, k) = ⌈a(k)^{-δ}⌉`. -/
def scaleS (δ : ℝ) (k : ℕ) : ℕ := Nat.ceil ((scaleA k) ^ (-δ))

/-- Truncation depth `m(ν, k) = ⌈a(k)^{-2ν}⌉`. -/
def scaleM (ν : ℝ) (k : ℕ) : ℕ := Nat.ceil ((scaleA k) ^ (-2 * ν))

lemma scaleS_bounds {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    1 ≤ scaleS δ k ∧ (scaleA k) ^ (-δ) ≤ (scaleS δ k : ℝ) ∧
      (scaleS δ k : ℝ) ≤ 2 * (scaleA k) ^ (-δ) := by
  have ha0 : 0 < scaleA k := scaleA_pos k
  have ha1 : scaleA k ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
  have hge1 : 1 ≤ (scaleA k) ^ (-δ) := by
    rw [Real.rpow_neg ha0.le, one_le_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos ha0 δ, Real.rpow_le_one ha0.le ha1 hδ.le⟩
  have h1 : 1 ≤ scaleS δ k := by
    unfold scaleS
    exact Nat.one_le_iff_ne_zero.2 (fun h => by
      have := Nat.ceil_eq_zero.1 h; linarith)
  have h2 : (scaleA k) ^ (-δ) ≤ (scaleS δ k : ℝ) := Nat.le_ceil _
  have h3 : (scaleS δ k : ℝ) ≤ 2 * (scaleA k) ^ (-δ) := by
    unfold scaleS
    have := Nat.ceil_lt_add_one (show 0 ≤ (scaleA k) ^ (-δ) by linarith)
    linarith
  exact ⟨h1, h2, h3⟩

lemma scaleM_bounds {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    1 ≤ scaleM ν k ∧ (scaleA k) ^ (-2 * ν) ≤ (scaleM ν k : ℝ) ∧
      (scaleM ν k : ℝ) ≤ 2 * (scaleA k) ^ (-2 * ν) := by
  have ha0 : 0 < scaleA k := scaleA_pos k
  have ha1 : scaleA k ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
  have hge1 : 1 ≤ (scaleA k) ^ (-2 * ν) := by
    rw [show (-2 * ν : ℝ) = -(2 * ν) by ring, Real.rpow_neg ha0.le, one_le_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos ha0 _, Real.rpow_le_one ha0.le ha1 (by linarith)⟩
  have h1 : 1 ≤ scaleM ν k := by
    unfold scaleM
    exact Nat.one_le_iff_ne_zero.2 (fun h => by
      have := Nat.ceil_eq_zero.1 h; linarith)
  have h2 : (scaleA k) ^ (-2 * ν) ≤ (scaleM ν k : ℝ) := Nat.le_ceil _
  have h3 : (scaleM ν k : ℝ) ≤ 2 * (scaleA k) ^ (-2 * ν) := by
    unfold scaleM
    have := Nat.ceil_lt_add_one (show 0 ≤ (scaleA k) ^ (-2 * ν) by linarith)
    linarith
  exact ⟨h1, h2, h3⟩

/-- The bias band `E_a = {z : a/4 ≤ |y(z)| ≤ 4a}`. -/
def inEa (P : DirectedProblem V d) (a : ℝ) (z : V) : Prop :=
  a / 4 ≤ |AH.biasAt P z| ∧ |AH.biasAt P z| ≤ 4 * a

/-- Follow `P.slots` inside `P.S` from `(r₀, some p₀)` along `γ`, returning the vertex list
`[W_0 = r₀, W_1, ..., W_{|γ|}]` (oldest first), or `none` if any slot is empty or leaves `P.S`. -/
def slotWalk (P : DirectedProblem V d) (r₀ p₀ : V) : List (Fin d) → Option (List V)
  | [] => some [r₀]
  | k :: rest =>
    match P.slots r₀ (some p₀) k with
    | none => none
    | some u =>
      if u ∈ P.S then (slotWalk P u r₀ rest).map (fun vs => r₀ :: vs) else none

lemma slotWalk_len (P : DirectedProblem V d) : ∀ (γ : List (Fin d)) (r₀ p₀ : V) (vs : List V),
    slotWalk P r₀ p₀ γ = some vs → vs.length = γ.length + 1
  | [], r₀, p₀, vs, h => by simp only [slotWalk, Option.some.injEq] at h; subst h; rfl
  | k :: rest, r₀, p₀, vs, h => by
    simp only [slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      obtain ⟨vs', hvs', rfl⟩ := Option.map_eq_some_iff.1 h
      simp [slotWalk_len P rest u r₀ vs' hvs']

lemma slotWalk_head (P : DirectedProblem V d) : ∀ (γ : List (Fin d)) (r₀ p₀ : V) (vs : List V),
    slotWalk P r₀ p₀ γ = some vs → vs.head? = some r₀
  | [], r₀, p₀, vs, h => by simp only [slotWalk, Option.some.injEq] at h; subst h; rfl
  | k :: rest, r₀, p₀, vs, h => by
    simp only [slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      obtain ⟨vs', -, rfl⟩ := Option.map_eq_some_iff.1 h
      rfl

lemma slotWalk_mem_S (P : DirectedProblem V d) : ∀ (γ : List (Fin d)) (r₀ p₀ : V) (vs : List V),
    r₀ ∈ P.S → slotWalk P r₀ p₀ γ = some vs → ∀ x ∈ vs, x ∈ P.S
  | [], r₀, p₀, vs, hrS, h => by
    simp only [slotWalk, Option.some.injEq] at h; subst h
    intro x hx; rw [List.mem_singleton.1 hx]; exact hrS
  | k :: rest, r₀, p₀, vs, hrS, h => by
    simp only [slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      obtain ⟨vs', hvs', rfl⟩ := Option.map_eq_some_iff.1 h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hrS
      · exact slotWalk_mem_S P rest u r₀ vs' huS hvs' x hx'

/-- If `descState P T₀ r₀ p₀ γ = some q` with `T₀ ⊆ P.S`, then `slotWalk P r₀ p₀ γ = some vs`
whose last two vertices are `(q.2.2, q.2.1)` (for `γ ≠ []`, or `vs = [r₀]` for `γ = []`). -/
lemma slotWalk_of_descState (P : DirectedProblem V d) :
    ∀ (γ : List (Fin d)) {T₀ : Finset V} {r₀ p₀ : V} {q : Finset V × V × V},
      T₀ ⊆ P.S → r₀ ∈ T₀ → p₀ ∉ T₀ → P.G.Adj r₀ p₀ →
      descState P T₀ r₀ p₀ γ = some q →
      ∃ vs : List V, slotWalk P r₀ p₀ γ = some vs ∧ vs.Nodup ∧
        vs.getLast? = some q.2.1 ∧
        (∀ x ∈ vs, x ∈ T₀) ∧
        (γ ≠ [] → vs[vs.length - 2]? = some q.2.2)
  | [], T₀, r₀, p₀, q, _, hr, _, _, hq => by
    simp only [descState, Option.some.injEq] at hq; subst hq
    exact ⟨[r₀], rfl, List.nodup_singleton _, rfl, fun x hx => by
      rw [List.mem_singleton.1 hx]; exact hr, fun h => absurd rfl h⟩
  | k :: rest, T₀, r₀, p₀, q, hS, hr, hp, hadj, hq => by
    rw [descState_cons] at hq
    obtain ⟨q1, hstep, hrest⟩ := Option.bind_eq_some_iff.1 hq
    unfold descStep at hstep
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some u =>
      rw [hs] at hstep; dsimp only at hstep
      split_ifs at hstep with huT
      cases Option.some.inj hstep
      have hadj_u : P.G.Adj r₀ u := (P.slot_adj _ _ _ _ hs).1
      have hne_u : u ≠ r₀ := (P.G.ne_of_adj hadj_u).symm
      have hu_nprior : u ∉ slotPrior P r₀ p₀ k := by
        intro hm; obtain ⟨j, hjk, hju⟩ := (mem_slotPrior P).1 hm
        exact absurd hjk (by rw [P.slot_inj r₀ (some p₀) j k u hju hs]; exact lt_irrefl _)
      set T1 := (T₀.erase r₀) \ slotPrior P r₀ p₀ k with hT1
      have hT1_sub : T1 ⊆ T₀ := sdiff_subset.trans (erase_subset _ _)
      have hu1 : u ∈ T1 := mem_sdiff.2 ⟨mem_erase.2 ⟨hne_u, huT⟩, hu_nprior⟩
      have hr1 : r₀ ∉ T1 := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
      obtain ⟨vs', hsw', hnd', hlast', hmem', hprev'⟩ :=
        slotWalk_of_descState P rest (hT1_sub.trans hS) hu1 hr1 hadj_u.symm hrest
      refine ⟨r₀ :: vs', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [slotWalk, hs, hS huT, ↓reduceIte, hsw', Option.map_some]
      · exact List.nodup_cons.2 ⟨fun hm => hr1 (hmem' r₀ hm), hnd'⟩
      · have hne : vs' ≠ [] := by
          intro he; rw [he] at hsw'; have := slotWalk_len P rest u r₀ [] hsw'; simp at this
        rw [List.getLast?_cons_of_ne_nil hne]; exact hlast'
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hr
        · exact hT1_sub (hmem' x hx')
      · intro _
        cases rest with
        | nil =>
          simp only [descState, Option.some.injEq] at hrest
          subst hrest
          simp only [slotWalk, Option.some.injEq] at hsw'
          subst hsw'
          rfl
        | cons k' rest' =>
          have hlen' := slotWalk_len P (k' :: rest') u r₀ vs' hsw'
          have hge2 : 2 ≤ vs'.length := by simp at hlen'; omega
          have heq : (r₀ :: vs').length - 2 = (vs'.length - 2) + 1 := by
            simp only [List.length_cons]; omega
          rw [heq, List.getElem?_cons_succ]
          exact hprev' (List.cons_ne_nil _ _)

/-- A pivot `i` is **retained** at threshold `a₀` if it is non-exceptional and `0 < |y(v_i)| < a₀`. -/
def isRetained (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (a₀ : ℝ) (i : Fin t) : Prop :=
  ¬ excDep P w i ∧ 0 < |AH.biasAt P (AH.pivAt P w i)| ∧ |AH.biasAt P (AH.pivAt P w i)| < a₀

open Classical in
/-- Chosen ordinary side slot and neighbor `r_i` for a retained (non-exceptional) pivot `i`. -/
def ordSideSlot (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) : Fin d :=
  if h : P.bareLiveP t w ∧ ¬ excDep P w i then
    (exists_ord_side P hd w h.1 h.2).choose
  else ⟨0, by omega⟩

open Classical in
/-- Chosen ordinary side neighbor `r_i` for a non-exceptional pivot `i`. -/
def ordNbr (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) : V :=
  if h : P.bareLiveP t w ∧ ¬ excDep P w i then
    (exists_ord_side P hd w h.1 h.2).choose_spec.choose
  else P.root

lemma ordNbr_spec (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) {i : Fin t} (hne : ¬ excDep P w i) :
    let s := ordSideSlot P hd w i
    let r := ordNbr P hd w i
    s ∈ AH.sideSlots (AH.letterAt w i) ∧ AH.slotAt P w i s = some r ∧
      r ∈ P.S ∧ r ∉ visitedB P w ∧ P.GS.Adj (AH.pivAt P w i) r ∧
      ∀ j : Fin t, j ≠ i → ¬ sideHit P w j r := by
  classical
  have h : P.bareLiveP t w ∧ ¬ excDep P w i := ⟨hw, hne⟩
  dsimp only [ordSideSlot, ordNbr]
  rw [dif_pos h, dif_pos h]
  exact (exists_ord_side P hd w hw hne).choose_spec.choose_spec

/-- Good branch path of length `l` from `(v_i, r_i)` at scale `a`: simple in `P.S`, avoids
`visitedB P w`, and stays in `E_a`. -/
def GoodPath (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t)
    (a : ℝ) (γ : List (Fin d)) : Prop :=
  ∃ vs : List V, slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ = some vs ∧
    vs.Nodup ∧ ∀ x ∈ vs, x ∉ visitedB P w ∧ inEa P a x

open Classical in
/-- Branch weight `B_i(z)` (`static.md:175–176`): for retained `i` at scale `k_i`, averaged over
`l ∈ [s_i, 2 s_i)`, the sum of the subprobabilities of `W_{l-1} = z` and `W_l = z` over good paths
`γ : Fin l → Fin d`. Zero for non-retained `i`. -/
def branchW (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t)
    (a₀ δ : ℝ) (i : Fin t) (z : V) : ℝ :=
  if isRetained P w a₀ i then
    let k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    let a := scaleA k
    let s := scaleS δ k
    (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
      ∑ γ : Fin l → Fin d,
        if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
               (if vs.getLast? = some z then (1 : ℝ) else 0))
          | none => 0
        else 0
  else 0

lemma branchW_nonneg (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t)
    (a₀ δ : ℝ) (i : Fin t) (z : V) : 0 ≤ branchW P hd w a₀ δ i z := by
  classical
  unfold branchW
  split_ifs
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun γ _ => ?_)
    split_ifs
    · cases slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
      | none => exact le_rfl
      | some vs => refine mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    · exact le_rfl
  · exact le_rfl

lemma branchW_sum_le_two (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t)
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin t) :
    ∑ z : V, branchW P hd w a₀ δ i z ≤ 2 := by
  classical
  unfold branchW
  split_ifs with hret
  · set k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    set a := scaleA k
    set s := scaleS δ k
    have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.Ico s (2 * s),
        ∑ z : V, ∑ γ : Fin l → Fin d,
          (if GoodPath P hd w i a (List.ofFn γ) then
            match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
            | some vs => ((d : ℝ)⁻¹) ^ l *
                ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
                 (if vs.getLast? = some z then (1 : ℝ) else 0))
            | none => 0
          else 0) ≤ 2 := by
      intro l _
      rw [Finset.sum_comm]
      have hterm : ∀ γ : Fin l → Fin d,
          ∑ z : V, (if GoodPath P hd w i a (List.ofFn γ) then
            match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
            | some vs => ((d : ℝ)⁻¹) ^ l *
                ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
                 (if vs.getLast? = some z then (1 : ℝ) else 0))
            | none => 0
          else 0) ≤ 2 * ((d : ℝ)⁻¹) ^ l := by
        intro γ
        split_ifs with hg
        · cases hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | none => simp
          | some vs =>
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            have hsum_opt : ∀ o : Option V, ∑ z : V, (if o = some z then (1 : ℝ) else 0) ≤ 1 := by
              intro o; cases o with
              | none => simp
              | some u =>
                have : ∀ z : V, (some u = some z) ↔ (z = u) := fun z => by
                  simp [eq_comm]
                simp_rw [this]
                simp
            have h1 := hsum_opt vs[vs.length - 2]?
            have h2 := hsum_opt vs.getLast?
            have hp0 : 0 ≤ ((d : ℝ)⁻¹) ^ l := by positivity
            nlinarith
        · simp
      calc _ ≤ ∑ _γ : Fin l → Fin d, 2 * ((d : ℝ)⁻¹) ^ l := Finset.sum_le_sum fun γ _ => hterm γ
        _ = (d : ℝ) ^ l * (2 * ((d : ℝ)⁻¹) ^ l) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
        _ = 2 := by
            have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            rw [inv_pow]; field_simp
    calc (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), _
        ≤ (s : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico s (2 * s), (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
      _ = 2 := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul]
          field_simp
  · simp

lemma branchW_support (P : DirectedProblem V d) (hd : 2 ≤ d) {t : ℕ} (w : Word d t)
    {a₀ δ : ℝ} (ha₀ : a₀ ≤ 1 / 2) {i : Fin t} {z : V}
    (hpos : 0 < branchW P hd w a₀ δ i z) :
    |AH.biasAt P (AH.pivAt P w i)| ≤ 8 * |AH.biasAt P z| := by
  classical
  unfold branchW at hpos
  split_ifs at hpos with hret
  · set k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    set a := scaleA k
    have hspec := scaleK_spec hret.2.1 (lt_of_lt_of_le hret.2.2 ha₀)
    -- Some term in the sum must be strictly positive, witnessing `z ∈ vs` and hence `inEa P a z`
    have hex : ∃ l ∈ Finset.Ico (scaleS δ k) (2 * scaleS δ k), ∃ γ : Fin l → Fin d,
        GoodPath P hd w i a (List.ofFn γ) ∧
        match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
        | some vs => vs[vs.length - 2]? = some z ∨ vs.getLast? = some z
        | none => False := by
      by_contra hall
      push Not at hall
      have hzero : ∑ l ∈ Finset.Ico (scaleS δ k) (2 * scaleS δ k), ∑ γ : Fin l → Fin d,
          (if GoodPath P hd w i a (List.ofFn γ) then
            match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
            | some vs => ((d : ℝ)⁻¹) ^ l *
                ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
                 (if vs.getLast? = some z then (1 : ℝ) else 0))
            | none => 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => Finset.sum_eq_zero fun γ _ => ?_
        split_ifs with hg
        · cases hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | none => rfl
          | some vs =>
            have h := hall l hl γ hg
            rw [hsw] at h
            push Not at h
            simp [h.1, h.2]
        · rfl
      dsimp only at hpos
      rw [hzero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨l, _, γ, ⟨vs, hsw, _, hvs⟩, hmem⟩ := hex
    rw [hsw] at hmem
    have hz_mem : z ∈ vs := by
      rcases hmem with h1 | h2
      · exact List.mem_of_getElem? h1
      · exact List.mem_of_getLast? h2
    have hEa : a / 4 ≤ |AH.biasAt P z| := (hvs z hz_mem).2.1
    linarith [hspec.2]
  · exact absurd hpos (lt_irrefl 0)

end branch

/-! ## §7. Proof of (Y7): branch-weight square sum -/

section y7

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- `slotWalk` produces a chain of `P.GS`-adjacent vertices in `P.S` when `r₀ ∈ P.S`. -/
lemma slotWalk_chain : ∀ (γ : List (Fin d)) (r₀ p₀ : V) (vs : List V),
    r₀ ∈ P.S → slotWalk P r₀ p₀ γ = some vs → vs.IsChain P.GS.Adj
  | [], r₀, p₀, vs, _, h => by
    simp only [slotWalk, Option.some.injEq] at h; subst h; exact List.isChain_singleton _
  | k :: rest, r₀, p₀, vs, hrS, h => by
    simp only [slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      obtain ⟨vs', hvs', rfl⟩ := Option.map_eq_some_iff.1 h
      have hhd := slotWalk_head P rest u r₀ vs' hvs'
      have hch := slotWalk_chain rest u r₀ vs' huS hvs'
      cases vs' with
      | nil => simp at hhd
      | cons v tail =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact List.isChain_cons_cons.2 ⟨⟨(P.slot_adj _ _ _ _ hs).1, hrS, huS⟩, hch⟩

/-- Injectivity of `slotWalk`: distinct slot sequences of the same length produce distinct vertex
lists (by `P.slot_inj`). -/
lemma slotWalk_inj : ∀ {l : ℕ} (γ₁ γ₂ : List (Fin d)) (r₀ p₀ : V) (vs : List V),
    γ₁.length = l → γ₂.length = l →
    slotWalk P r₀ p₀ γ₁ = some vs → slotWalk P r₀ p₀ γ₂ = some vs → γ₁ = γ₂
  | 0, γ₁, γ₂, _, _, _, h1, h2, _, _ => by
    rw [List.length_eq_zero_iff.1 h1, List.length_eq_zero_iff.1 h2]
  | l + 1, γ₁, γ₂, r₀, p₀, vs, h1, h2, hw1, hw2 => by
    rcases γ₁ with _ | ⟨k₁, rest₁⟩; · simp at h1
    rcases γ₂ with _ | ⟨k₂, rest₂⟩; · simp at h2
    simp only [slotWalk] at hw1 hw2
    cases hs1 : P.slots r₀ (some p₀) k₁ with
    | none => rw [hs1] at hw1; simp at hw1
    | some u₁ =>
      cases hs2 : P.slots r₀ (some p₀) k₂ with
      | none => rw [hs2] at hw2; simp at hw2
      | some u₂ =>
        rw [hs1] at hw1; rw [hs2] at hw2; dsimp only at hw1 hw2
        split_ifs at hw1 with hu1; split_ifs at hw2 with hu2
        obtain ⟨vs₁, hvs₁, heq1⟩ := Option.map_eq_some_iff.1 hw1
        obtain ⟨vs₂, hvs₂, heq2⟩ := Option.map_eq_some_iff.1 hw2
        have hv : vs₁ = vs₂ := List.cons.inj (heq1.trans heq2.symm) |>.2
        subst hv
        have hh1 := slotWalk_head P rest₁ u₁ r₀ vs₁ hvs₁
        have hh2 := slotWalk_head P rest₂ u₂ r₀ vs₁ hvs₂
        have hu : u₁ = u₂ := Option.some.inj (hh1.symm.trans hh2)
        subst hu
        have hk : k₁ = k₂ := P.slot_inj r₀ (some p₀) k₁ k₂ u₁ hs1 hs2
        subst hk
        congr 1
        exact slotWalk_inj rest₁ rest₂ u₁ r₀ vs₁ (by simpa using h1) (by simpa using h2) hvs₁ hvs₂

/-- Prefix of `slotWalk`: dropping the last slot drops the last vertex. -/
lemma slotWalk_dropLast : ∀ (γ : List (Fin d)) (k : Fin d) (r₀ p₀ : V) (vs : List V),
    slotWalk P r₀ p₀ (γ ++ [k]) = some vs →
    ∃ vs', slotWalk P r₀ p₀ γ = some vs' ∧ vs' = vs.dropLast ∧
      vs'.getLast? = vs[vs.length - 2]?
  | [], k, r₀, p₀, vs, h => by
    simp only [List.nil_append, slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨[r₀], rfl, rfl, rfl⟩
  | k0 :: rest, k, r₀, p₀, vs, h => by
    simp only [List.cons_append, slotWalk] at h
    cases hs : P.slots r₀ (some p₀) k0 with
    | none => rw [hs] at h; simp at h
    | some u =>
      rw [hs] at h; dsimp only at h
      split_ifs at h with huS
      obtain ⟨vs₁, hvs₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vs₁', hsw', hdl', hlast'⟩ := slotWalk_dropLast rest k u r₀ vs₁ hvs₁
      have hlen1 := slotWalk_len P (rest ++ [k]) u r₀ vs₁ hvs₁
      have hge2 : 2 ≤ vs₁.length := by simp at hlen1; omega
      have hne1 : vs₁ ≠ [] := by intro he; rw [he] at hge2; simp at hge2
      have hne1' : vs₁' ≠ [] := by
        intro he; rw [he] at hsw'; have := slotWalk_len P rest u r₀ [] hsw'; simp at this
      refine ⟨r₀ :: vs₁', ?_, ?_, ?_⟩
      · simp only [slotWalk, hs, huS, ↓reduceIte, hsw', Option.map_some]
      · rw [List.dropLast_cons_of_ne_nil hne1, hdl']
      · rw [List.getLast?_cons_of_ne_nil hne1', hlast']
        have heq : (r₀ :: vs₁).length - 2 = (vs₁.length - 2) + 1 := by simp; omega
        rw [heq, List.getElem?_cons_succ]

open Classical in
/-- Simple vertex lists of length in `[s, 2 s]` starting at `r₀`, avoiding `V_B`, staying in `E_a`.
Stored oldest-first (`head? = some r₀`); `vs.reverse ∈ Walks.liveSet P.GS r₀`. -/
def branchPathSet (r₀ : V) (VB : Finset V) (a : ℝ) (s : ℕ) : Finset (List V) :=
  ((Walks.liveSet P.GS r₀).image List.reverse).filter (fun vs =>
    s ≤ vs.length ∧ vs.length ≤ 2 * s ∧ ∀ x ∈ vs, x ∉ VB ∧ inEa P a x)

lemma mem_branchPathSet {r₀ : V} {VB : Finset V} {a : ℝ} {s : ℕ} {vs : List V} :
    vs ∈ branchPathSet P r₀ VB a s ↔
      Walks.IsLive P.GS r₀ vs.reverse ∧ s ≤ vs.length ∧ vs.length ≤ 2 * s ∧
        ∀ x ∈ vs, x ∉ VB ∧ inEa P a x := by
  classical
  unfold branchPathSet
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, h1, h2, h3⟩
    rw [List.reverse_reverse]
    exact ⟨(Walks.mem_liveSet P.GS).1 hl, h1, h2, h3⟩
  · rintro ⟨hl, h1, h2, h3⟩
    exact ⟨⟨vs.reverse, (Walks.mem_liveSet P.GS).2 hl, List.reverse_reverse vs⟩, h1, h2, h3⟩

lemma isLive_reverse_of_slotWalk {γ : List (Fin d)} {r₀ p₀ : V} {vs : List V}
    (hrS : r₀ ∈ P.S) (hsw : slotWalk P r₀ p₀ γ = some vs) (hnd : vs.Nodup) :
    Walks.IsLive P.GS r₀ vs.reverse := by
  have hhd := slotWalk_head P γ r₀ p₀ vs hsw
  have hch := slotWalk_chain P γ r₀ p₀ vs hrS hsw
  refine ⟨by rw [List.getLast?_reverse]; exact hhd, List.nodup_reverse.2 hnd, ?_⟩
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => h.symm)

open Classical in
/-- Path-sum majorant `W_i(z)` for `B_i(z)`. -/
def branchPathW (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (a₀ δ : ℝ) (i : Fin t) (z : V) : ℝ :=
  if isRetained P w a₀ i then
    let k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    let a := scaleA k
    let s := scaleS δ k
    (s : ℝ)⁻¹ * ∑ vs ∈ branchPathSet P (ordNbr P hd w i) (visitedB P w) a s,
      if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0
  else 0

lemma branchPathW_nonneg (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (a₀ δ : ℝ) (i : Fin t) (z : V) :
    0 ≤ branchPathW P hd w a₀ δ i z := by
  classical
  unfold branchPathW
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  · exact le_rfl

/-- `B_i(z) ≤ 2 * W_i(z)`. -/
theorem branchW_le_two_pathW (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (a₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (i : Fin t) (z : V) :
    branchW P hd w a₀ δ i z ≤ 2 * branchPathW P hd w a₀ δ i z := by
  classical
  unfold branchW branchPathW
  split_ifs with hret
  · set k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    set a := scaleA k
    set s := scaleS δ k
    have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
    have hrS : ordNbr P hd w i ∈ P.S := (ordNbr_spec P hd w hw hret.1).2.2.1
    set R := branchPathSet P (ordNbr P hd w i) (visitedB P w) a s
    -- Split `branchW` into the `W_{l-1}` sum and the `W_l` sum
    have hsplit : ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        (if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
               (if vs.getLast? = some z then (1 : ℝ) else 0))
          | none => 0
        else 0) =
      (∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ l else 0
          | none => 0
        else 0) +
      (∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ l else 0
          | none => 0
        else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      split_ifs with hg
      · cases slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
        | none => simp
        | some vs => dsimp only; split_ifs <;> ring
      · ring
    -- Bound 1: the `W_l` sum is at most `∑ vs ∈ R, [vs.getLast? = some z] d^{-(|vs|-1)}`
    have hWl : ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        (if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ l else 0
          | none => 0
        else 0) ≤
        ∑ vs ∈ R, if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
      -- Partition `R` by `vs.length = l + 1`
      have hlen : ∀ l ∈ Finset.Ico s (2 * s),
          ∑ γ : Fin l → Fin d,
            (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
              | some vs => if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ l else 0
              | none => 0
            else 0) ≤
          ∑ vs ∈ R.filter (fun vs => vs.length = l + 1),
            if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
        intro l hl
        rw [Finset.mem_Ico] at hl
        let S : Finset (Fin l → Fin d) := univ.filter (fun γ =>
          GoodPath P hd w i a (List.ofFn γ) ∧
            match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
            | some vs => vs.getLast? = some z
            | none => False)
        let φ : (Fin l → Fin d) → List V := fun γ =>
          (slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ)).getD []
        have hLHS : ∑ γ : Fin l → Fin d,
            (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
              | some vs => if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ l else 0
              | none => 0
            else 0) = ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ l := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun γ _ => ?_
          by_cases hg : GoodPath P hd w i a (List.ofFn γ)
          · cases hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
            | none => simp [hg]
            | some vs => by_cases hz : vs.getLast? = some z <;> simp [hg, hz]
          · simp [hg]
        have hinj : Set.InjOn φ S := by
          intro γ₁ h1 γ₂ h2 heq
          obtain ⟨⟨vs₁, hsw₁, -, -⟩, -⟩ := (mem_filter.1 h1).2
          obtain ⟨⟨vs₂, hsw₂, -, -⟩, -⟩ := (mem_filter.1 h2).2
          simp only [φ, hsw₁, hsw₂, Option.getD_some] at heq
          subst heq
          have hlist := slotWalk_inj P (l := l) (List.ofFn γ₁) (List.ofFn γ₂) (ordNbr P hd w i)
            (AH.pivAt P w i) vs₁ (List.length_ofFn) (List.length_ofFn) hsw₁ hsw₂
          exact List.ofFn_injective hlist
        have himg : S.image φ ⊆ (R.filter (fun vs => vs.length = l + 1)).filter
            (fun vs => vs.getLast? = some z) := by
          intro vs hvs
          obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hvs
          obtain ⟨⟨vs', hsw, hnd, hmem⟩, hz⟩ := (mem_filter.1 hγ).2
          simp only [φ, hsw, Option.getD_some]
          rw [hsw] at hz
          have hlen' : vs'.length = l + 1 := by
            have := slotWalk_len P (List.ofFn γ) _ _ vs' hsw; simpa using this
          refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_branchPathSet P).2
            ⟨isLive_reverse_of_slotWalk P hrS hsw hnd, by omega, by omega, hmem⟩, hlen'⟩, hz⟩
        rw [hLHS, ← Finset.sum_filter]
        calc ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ l
            = ∑ γ ∈ S, ((d : ℝ)⁻¹) ^ ((φ γ).length - 1) := by
              refine Finset.sum_congr rfl fun γ hγ => ?_
              obtain ⟨⟨vs', hsw, -, -⟩, -⟩ := (mem_filter.1 hγ).2
              simp only [φ, hsw, Option.getD_some]
              have hlen' := slotWalk_len P (List.ofFn γ) _ _ vs' hsw
              simp only [List.length_ofFn] at hlen'
              rw [hlen']; simp
          _ = ∑ vs ∈ S.image φ, ((d : ℝ)⁻¹) ^ (vs.length - 1) :=
              (Finset.sum_image (f := fun vs : List V => ((d : ℝ)⁻¹) ^ (vs.length - 1)) hinj).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
      calc _ ≤ ∑ l ∈ Finset.Ico s (2 * s), ∑ vs ∈ R.filter (fun vs => vs.length = l + 1),
              if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 :=
            Finset.sum_le_sum hlen
        _ = ∑ vs ∈ (Finset.Ico s (2 * s)).biUnion (fun l => R.filter (fun vs => vs.length = l + 1)),
              if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
            rw [Finset.sum_biUnion]
            intro l₁ _ l₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro vs h1 h2
            have e1 := (mem_filter.1 h1).2
            have e2 := (mem_filter.1 h2).2
            omega
        _ ≤ ∑ vs ∈ R, if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> positivity
            intro vs hvs
            obtain ⟨l, _, hmem⟩ := mem_biUnion.1 hvs
            exact (mem_filter.1 hmem).1
    -- Bound 2: the `W_{l-1}` sum is also at most `∑ vs ∈ R, [vs.getLast? = some z] d^{-(|vs|-1)}`
    have hWprev : ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        (if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
          | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ l else 0
          | none => 0
        else 0) ≤
        ∑ vs ∈ R, if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
      have hlen : ∀ l ∈ Finset.Ico s (2 * s),
          ∑ γ : Fin l → Fin d,
            (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
              | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ l else 0
              | none => 0
            else 0) ≤
          ∑ vs ∈ R.filter (fun vs => vs.length = l),
            if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
        intro l hl
        rw [Finset.mem_Ico] at hl
        obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        -- Split `γ : Fin (m + 1) → Fin d` into `(γ' : Fin m → Fin d, last : Fin d)`
        let e : (Fin (m + 1) → Fin d) ≃ (Fin m → Fin d) × Fin d :=
          ⟨fun γ => (fun j => γ j.castSucc, γ (Fin.last m)),
           fun p => Fin.snoc p.1 p.2,
           fun γ => by ext j; exact Fin.lastCases (by simp) (fun j' => by simp) j,
           fun ⟨γ', c⟩ => by ext j; simp; simp⟩
        have heq_e : ∑ γ : Fin (m + 1) → Fin d,
            (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ) with
              | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ (m + 1) else 0
              | none => 0
            else 0) =
            ∑ p : (Fin m → Fin d) × Fin d,
              if GoodPath P hd w i a (List.ofFn (Fin.snoc p.1 p.2)) then
                match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn (Fin.snoc p.1 p.2)) with
                | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ (m + 1) else 0
                | none => 0
              else 0 :=
          Fintype.sum_equiv e _ _ (fun γ => by
            have hinv : Fin.snoc (e γ).1 (e γ).2 = γ := e.left_inv γ
            rw [hinv])
        rw [heq_e, Fintype.sum_prod_type, Finset.sum_comm]
        -- For each `c : Fin d`, the sum over `γ'` is at most `d⁻¹ * ∑ vs ∈ R_m, ...`
        have hstep : ∀ c : Fin d,
            ∑ γ' : Fin m → Fin d,
              (if GoodPath P hd w i a (List.ofFn (Fin.snoc γ' c)) then
                match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn (Fin.snoc γ' c)) with
                | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ (m + 1) else 0
                | none => 0
              else 0) ≤
            (d : ℝ)⁻¹ * ∑ vs ∈ R.filter (fun vs => vs.length = m + 1),
              if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
          intro c
          let S : Finset (Fin m → Fin d) := univ.filter (fun γ' =>
            GoodPath P hd w i a (List.ofFn (Fin.snoc γ' c)) ∧
              match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn (Fin.snoc γ' c)) with
              | some vs => vs[vs.length - 2]? = some z
              | none => False)
          let φ : (Fin m → Fin d) → List V := fun γ' =>
            (slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ')).getD []
          have hsnoc : ∀ γ' : Fin m → Fin d,
              List.ofFn (Fin.snoc γ' c) = List.ofFn γ' ++ [c] := fun γ' => by
            rw [List.ofFn_succ']
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          have hLHS : ∑ γ' : Fin m → Fin d,
              (if GoodPath P hd w i a (List.ofFn (Fin.snoc γ' c)) then
                match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn (Fin.snoc γ' c)) with
                | some vs => if vs[vs.length - 2]? = some z then ((d : ℝ)⁻¹) ^ (m + 1) else 0
                | none => 0
              else 0) = ∑ γ' ∈ S, ((d : ℝ)⁻¹) ^ (m + 1) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun γ' _ => ?_
            by_cases hg : GoodPath P hd w i a (List.ofFn (Fin.snoc γ' c))
            · rw [if_pos hg]
              cases hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn (Fin.snoc γ' c)) with
              | none => dsimp only; rw [if_neg (fun h => h.2)]
              | some vs =>
                dsimp only
                by_cases hz : vs[vs.length - 2]? = some z
                · rw [if_pos hz, if_pos ⟨hg, hz⟩]
                · rw [if_neg hz, if_neg (fun h => hz h.2)]
            · rw [if_neg hg, if_neg (fun h => hg h.1)]
          have hinj : Set.InjOn φ S := by
            intro γ₁ h1 γ₂ h2 heq
            obtain ⟨⟨vs₁, hsw₁, -, -⟩, -⟩ := (mem_filter.1 h1).2
            obtain ⟨⟨vs₂, hsw₂, -, -⟩, -⟩ := (mem_filter.1 h2).2
            rw [hsnoc] at hsw₁ hsw₂
            obtain ⟨vs₁', hsw₁', -, -⟩ := slotWalk_dropLast P _ c _ _ vs₁ hsw₁
            obtain ⟨vs₂', hsw₂', -, -⟩ := slotWalk_dropLast P _ c _ _ vs₂ hsw₂
            simp only [φ, hsw₁', hsw₂', Option.getD_some] at heq
            subst heq
            exact List.ofFn_injective (slotWalk_inj P (l := m) (List.ofFn γ₁) (List.ofFn γ₂)
              (ordNbr P hd w i) (AH.pivAt P w i) vs₁' List.length_ofFn List.length_ofFn hsw₁' hsw₂')
          have himg : S.image φ ⊆ (R.filter (fun vs => vs.length = m + 1)).filter
              (fun vs => vs.getLast? = some z) := by
            intro vs hvs
            obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hvs
            obtain ⟨⟨vs₁, hsw₁, hnd₁, hmem₁⟩, hz⟩ := (mem_filter.1 hγ').2
            rw [hsw₁] at hz
            rw [hsnoc] at hsw₁
            obtain ⟨vs', hsw', hdl', hlast'⟩ := slotWalk_dropLast P _ c _ _ vs₁ hsw₁
            simp only [φ, hsw', Option.getD_some]
            have hsub : vs' <+: vs₁ := hdl' ▸ List.dropLast_prefix vs₁
            have hnd' : vs'.Nodup := hnd₁.sublist hsub.sublist
            have hmem' : ∀ x ∈ vs', x ∉ visitedB P w ∧ inEa P a x :=
              fun x hx => hmem₁ x (hsub.subset hx)
            have hlen' : vs'.length = m + 1 := by
              have := slotWalk_len P (List.ofFn γ') _ _ vs' hsw'; simpa using this
            refine mem_filter.2 ⟨mem_filter.2 ⟨(mem_branchPathSet P).2
              ⟨isLive_reverse_of_slotWalk P hrS hsw' hnd', by omega, by omega, hmem'⟩, hlen'⟩,
              hlast'.trans hz⟩
          rw [hLHS, ← Finset.sum_filter, Finset.mul_sum]
          calc ∑ γ' ∈ S, ((d : ℝ)⁻¹) ^ (m + 1)
              = ∑ γ' ∈ S, (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ ((φ γ').length - 1) := by
                refine Finset.sum_congr rfl fun γ' hγ' => ?_
                obtain ⟨⟨vs₁, hsw₁, -, -⟩, -⟩ := (mem_filter.1 hγ').2
                rw [hsnoc] at hsw₁
                obtain ⟨vs', hsw', -, -⟩ := slotWalk_dropLast P _ c _ _ vs₁ hsw₁
                simp only [φ, hsw', Option.getD_some]
                have hlen' := slotWalk_len P (List.ofFn γ') _ _ vs' hsw'
                simp only [List.length_ofFn] at hlen'
                rw [hlen', pow_succ']; simp
            _ = ∑ vs ∈ S.image φ, (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (vs.length - 1) :=
                (Finset.sum_image (f := fun vs : List V => (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (vs.length - 1)) hinj).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        calc ∑ c : Fin d, _ ≤ ∑ _c : Fin d, ((d : ℝ)⁻¹ * ∑ vs ∈ R.filter (fun vs => vs.length = m + 1),
                if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0) :=
              Finset.sum_le_sum fun c _ => hstep c
          _ = _ := by
              rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
              have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
              rw [mul_inv_cancel₀ hd0, one_mul]
      calc _ ≤ ∑ l ∈ Finset.Ico s (2 * s), ∑ vs ∈ R.filter (fun vs => vs.length = l),
              if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 :=
            Finset.sum_le_sum hlen
        _ = ∑ vs ∈ (Finset.Ico s (2 * s)).biUnion (fun l => R.filter (fun vs => vs.length = l)),
              if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
            rw [Finset.sum_biUnion]
            intro l₁ _ l₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro vs h1 h2
            exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
        _ ≤ ∑ vs ∈ R, if vs.getLast? = some z then ((d : ℝ)⁻¹) ^ (vs.length - 1) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> positivity
            intro vs hvs
            obtain ⟨l, _, hmem⟩ := mem_biUnion.1 hvs
            exact (mem_filter.1 hmem).1
    dsimp only
    rw [hsplit]
    have hs0 : 0 ≤ (s : ℝ)⁻¹ := by positivity
    nlinarith
  · simp

/-- Convert a nodup chain `vs` (`head? = some x`, `getLast? = some y`) into a `SimpleGraph.Path`. -/
lemma path_of_chain (G : SimpleGraph V) : ∀ (vs : List V) (x y : V),
    vs.Nodup → vs.IsChain G.Adj → vs.head? = some x → vs.getLast? = some y →
    ∃ p : G.Path x y, p.1.support = vs ∧ p.1.length + 1 = vs.length
  | [], _, _, _, _, hh, _ => by simp at hh
  | [a], x, y, _, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl
    exact ⟨SimpleGraph.Path.nil, rfl, rfl⟩
  | a :: b :: rest, x, y, hnd, hch, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨p', hsupp', hlen'⟩ := path_of_chain G (b :: rest) b y hnd' hch' rfl hl
    refine ⟨⟨SimpleGraph.Walk.cons hadj p'.1, SimpleGraph.Walk.IsPath.cons p'.2 (by rwa [hsupp'])⟩,
      ?_, ?_⟩
    · simp [hsupp']
    · simp [hlen']

/-- The `Path` constructed from a list has its support uniquely determining the path. -/
lemma path_eq_of_support_eq {G : SimpleGraph V} {x y : V} {p₁ p₂ : G.Path x y}
    (h : p₁.1.support = p₂.1.support) : p₁ = p₂ :=
  Subtype.ext (SimpleGraph.Walk.ext_support h)

/-- Helper: count of `IsLive G r₀` lists of length `m + 1` is at most `(d + 1) * d ^ m` (for `d ≥ 1`). -/
lemma card_liveSet_length_le (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 1 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d + 1) (r₀ : V) : ∀ m : ℕ,
    ((Walks.liveSet G r₀).filter (fun l => l.length = m + 1)).card ≤ (d + 1) * d ^ m
  | 0 => by
    have hsub : (Walks.liveSet G r₀).filter (fun l => l.length = 1) ⊆ {[r₀]} := by
      intro l hl
      obtain ⟨hL, hlen⟩ := mem_filter.1 hl
      have hlast := ((Walks.mem_liveSet G).1 hL).1
      rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hlen
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast; simp
      · simp at hlen
    exact (card_le_card hsub).trans (by simp)
  | m + 1 => by
    have ih := card_liveSet_length_le G hd hdeg r₀ m
    set S_m := (Walks.liveSet G r₀).filter (fun l => l.length = m + 1)
    have hsub : (Walks.liveSet G r₀).filter (fun l => l.length = m + 2) ⊆
        S_m.biUnion (fun l =>
          match l with
          | [] => ∅
          | [a] => (G.neighborFinset a).image (fun u => u :: [a])
          | a :: b :: rest => ((G.neighborFinset a).erase b).image (fun u => u :: a :: b :: rest)) := by
      intro l' hl'
      obtain ⟨hL', hlen'⟩ := mem_filter.1 hl'
      have hlive' := (Walks.mem_liveSet G).1 hL'
      rcases l' with _ | ⟨u, l⟩
      · simp at hlen'
      · rcases l with _ | ⟨a, rest⟩
        · simp at hlen'
        · have hLm : a :: rest ∈ S_m := by
            refine mem_filter.2 ⟨(Walks.mem_liveSet G).2 ?_, by
              simp only [List.length_cons] at hlen' ⊢; omega⟩
            refine ⟨by rw [← List.getLast?_cons_cons]; exact hlive'.1,
              (List.nodup_cons.1 hlive'.2.1).2, (List.isChain_cons_cons.1 hlive'.2.2).2⟩
          have hadj : G.Adj a u := (List.isChain_cons_cons.1 hlive'.2.2).1.symm
          refine mem_biUnion.2 ⟨a :: rest, hLm, ?_⟩
          rcases rest with _ | ⟨b, rest'⟩
          · exact mem_image.2 ⟨u, (G.mem_neighborFinset _ _).2 hadj, rfl⟩
          · have hub : u ≠ b := fun h => by
              subst h
              exact (List.nodup_cons.1 hlive'.2.1).1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            exact mem_image.2 ⟨u, mem_erase.2 ⟨hub, (G.mem_neighborFinset _ _).2 hadj⟩, rfl⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rcases m with _ | m'
    · have hS0 : S_m.card ≤ 1 := by
        have hs0 : S_m ⊆ {[r₀]} := by
          intro l hl
          obtain ⟨hL, hlen⟩ := mem_filter.1 hl
          have hlast := ((Walks.mem_liveSet G).1 hL).1
          rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · simp at hlen
          · simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast; simp
          · simp at hlen
        exact (card_le_card hs0).trans (by simp)
      calc ∑ l ∈ S_m, _ ≤ ∑ _l ∈ S_m, (d + 1) := Finset.sum_le_sum fun l _ => by
              rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp
              · exact card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]; exact hdeg a)
              · exact card_image_le.trans ((card_erase_le).trans
                  (by rw [G.card_neighborFinset_eq_degree]; exact hdeg a))
        _ = S_m.card * (d + 1) := by simp
        _ ≤ 1 * (d + 1) := Nat.mul_le_mul_right _ hS0
        _ ≤ (d + 1) * d ^ 1 := by nlinarith
    · calc ∑ l ∈ S_m, _ ≤ ∑ _l ∈ S_m, d := Finset.sum_le_sum fun l hl => by
              obtain ⟨hL, hlen⟩ := mem_filter.1 hl
              have hlive := (Walks.mem_liveSet G).1 hL
              rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩
              · simp at hlen
              · simp at hlen
              · have hab : b ∈ G.neighborFinset a :=
                  (G.mem_neighborFinset _ _).2 (List.isChain_cons_cons.1 hlive.2.2).1
                refine card_image_le.trans ?_
                rw [card_erase_of_mem hab, G.card_neighborFinset_eq_degree]
                have := hdeg a; omega
        _ = S_m.card * d := by simp
        _ ≤ ((d + 1) * d ^ (m' + 1)) * d := Nat.mul_le_mul_right d ih
        _ = (d + 1) * d ^ (m' + 2) := by ring

/-- Deterministic vertex function `g_cyc(v) = Σ_{j ≤ |V|} d^{-j} Σ_x G_j(v, x) D(x)` used to
charge same-row distinct-path intersections in (Y7). -/
def gCyc (v : V) : ℝ :=
  ∑ j ∈ Finset.range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ j *
    ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x

lemma gCyc_nonneg (v : V) : 0 ≤ gCyc P v := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => ?_)
  refine mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) ?_
  unfold cycleSum
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    mul_nonneg (by positivity) (Walks.greenTail_nonneg P.GS d 2 u x))

/-- `PotLe` bound for `gCyc`: `‖gCyc‖_G ≤ 4 * C_ga ^ 2` via splice and cycle bounds. -/
theorem potLe_gCyc (hd : 2 ≤ d) {Cga : ℝ} (hCga0 : 0 ≤ Cga)
    (hcyc : ∀ a : V, ∑ x, Walks.greenFn P.GS d a x * cycleSum P.GS d x ≤ Cga)
    (hsplice : ∀ (w h : ℕ) (x y : V),
      ∑ v, SCGreen.greenLe P.GS d w x v * SCGreen.greenLe P.GS d h v y ≤
        Cga * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe P.GS d (w + h) x y) :
    SCClkRows.PotLe P.GS d (gCyc P) (4 * Cga ^ 2) := by
  intro a
  unfold gCyc
  have hmul_comm : ∑ v : V, Walks.greenFn P.GS d a v *
        (∑ j ∈ Finset.range (Fintype.card V + 1), ((d : ℝ)⁻¹) ^ j *
          ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x) =
      ∑ j ∈ Finset.range (Fintype.card V + 1), ∑ v : V, Walks.greenFn P.GS d a v *
        (((d : ℝ)⁻¹) ^ j * ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x) := by
    trans (∑ v : V, ∑ j ∈ Finset.range (Fintype.card V + 1), Walks.greenFn P.GS d a v *
      (((d : ℝ)⁻¹) ^ j * ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x))
    · exact Finset.sum_congr rfl fun v _ => Finset.mul_sum ..
    · exact Finset.sum_comm
  rw [hmul_comm]
  have hterm : ∀ j ∈ Finset.range (Fintype.card V + 1),
      ∑ v : V, Walks.greenFn P.GS d a v *
          (((d : ℝ)⁻¹) ^ j * ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x) ≤
        ((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j * Cga ^ 2 := by
    intro j _
    have hrearr : ∑ v : V, Walks.greenFn P.GS d a v *
          (((d : ℝ)⁻¹) ^ j * ∑ x : V, Walks.greenLen P.GS d j v x * cycleSum P.GS d x) =
        ((d : ℝ)⁻¹) ^ j * ∑ x : V,
          (∑ v : V, Walks.greenFn P.GS d a v * Walks.greenLen P.GS d j v x) * cycleSum P.GS d x := by
      rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hrearr]
    have hinner : ∑ x : V, (∑ v : V, Walks.greenFn P.GS d a v * Walks.greenLen P.GS d j v x) *
          cycleSum P.GS d x ≤ Cga * ((j : ℝ) + 1) * Cga := by
      have hsp : ∀ x : V, ∑ v : V, Walks.greenFn P.GS d a v * Walks.greenLen P.GS d j v x ≤
          Cga * ((j : ℝ) + 1) * Walks.greenFn P.GS d a x := by
        intro x
        have h1 : ∑ v : V, Walks.greenFn P.GS d a v * Walks.greenLen P.GS d j v x ≤
            ∑ v : V, SCGreen.greenLe P.GS d (Fintype.card V) a v * SCGreen.greenLe P.GS d j v x := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [SCGreen.greenLe_of_card_le P.GS d le_rfl]
          refine mul_le_mul_of_nonneg_left ?_ (Walks.greenFn_nonneg P.GS d a v)
          unfold Walks.greenLen SCGreen.greenLe
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.monotone_filter_right _ fun _ _ hp => le_of_eq hp)
            fun _ _ _ => by positivity
        refine h1.trans ((hsplice (Fintype.card V) j a x).trans ?_)
        have hmin : ((min (Fintype.card V) j : ℕ) : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast min_le_right _ _
        have hle := SCGreen.greenLe_le_greenFn P.GS d (Fintype.card V + j) a x
        have hg0 := Walks.greenFn_nonneg P.GS d a x
        have hgl0 := SCGreen.greenLe_nonneg P.GS d (Fintype.card V + j) a x
        have h2 : Cga * (((min (Fintype.card V) j : ℕ) : ℝ) + 1) ≤ Cga * ((j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hCga0
        exact (mul_le_mul_of_nonneg_right h2 hgl0).trans (mul_le_mul_of_nonneg_left hle (by positivity))
      calc _ ≤ ∑ x : V, (Cga * ((j : ℝ) + 1) * Walks.greenFn P.GS d a x) * cycleSum P.GS d x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hsp x) (by
              unfold cycleSum; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
                mul_nonneg (by positivity) (Walks.greenTail_nonneg P.GS d 2 u x)))
        _ = Cga * ((j : ℝ) + 1) * ∑ x : V, Walks.greenFn P.GS d a x * cycleSum P.GS d x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ Cga * ((j : ℝ) + 1) * Cga := mul_le_mul_of_nonneg_left (hcyc a) (by positivity)
    calc ((d : ℝ)⁻¹) ^ j * _ ≤ ((d : ℝ)⁻¹) ^ j * (Cga * ((j : ℝ) + 1) * Cga) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j * Cga ^ 2 := by ring
  -- Geometric series bound: `∑_{j < M} (j + 1) * (1/2)^j ≤ 4`
  have hgeom : ∀ M : ℕ, ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * ((1 / 2 : ℝ)) ^ j ≤ 4 := by
    intro M
    have hclosed : ∑ j ∈ Finset.range M, ((j : ℝ) + 1) * ((1 / 2 : ℝ)) ^ j =
        4 - 2 * ((M : ℝ) + 2) * ((1 / 2 : ℝ)) ^ M := by
      induction M with
      | zero => simp; norm_num
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
        ring
    rw [hclosed]
    have : 0 ≤ 2 * ((M : ℝ) + 2) * ((1 / 2 : ℝ)) ^ M := by positivity
    linarith
  have hd2 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [one_div]; exact inv_anti₀ (by norm_num) this
  calc _ ≤ ∑ j ∈ Finset.range (Fintype.card V + 1), ((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j * Cga ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (Fintype.card V + 1), ((j : ℝ) + 1) * ((d : ℝ)⁻¹) ^ j) * Cga ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range (Fintype.card V + 1), ((j : ℝ) + 1) * ((1 / 2 : ℝ)) ^ j) * Cga ^ 2 := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd2 j) (by positivity)
    _ ≤ 4 * Cga ^ 2 := mul_le_mul_of_nonneg_right (hgeom _) (sq_nonneg _)

/-- Transport a `Fn d` evaluation across an equality of word lengths. -/
lemma fn_congr {m₁ m₂ : ℕ} (F : Fn d) (h : m₁ = m₂) (w₁ : Word d m₁) (w₂ : Word d m₂)
    (hw : ∀ i : Fin m₁, w₁ i = w₂ ⟨i.1, h ▸ i.2⟩) : F m₁ w₁ = F m₂ w₂ := by
  subst h
  congr 1
  funext i
  exact hw i

/-- Explicit finset of all nonempty slot sequences of length at most `Lmax`. -/
def slotWordsUpTo (Lmax : ℕ) : Finset (List (Fin d)) :=
  (Finset.Icc 1 Lmax).biUnion (fun L => (univ : Finset (Fin L → Fin d)).image List.ofFn)

lemma mem_slotWordsUpTo {Lmax : ℕ} {γ : List (Fin d)} :
    γ ∈ slotWordsUpTo (d := d) Lmax ↔ 1 ≤ γ.length ∧ γ.length ≤ Lmax := by
  unfold slotWordsUpTo
  simp only [mem_biUnion, Finset.mem_Icc, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨L, ⟨h1, h2⟩, f, rfl⟩
    simp [h1, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨γ.length, ⟨h1, h2⟩, fun k : Fin γ.length => γ[k], ?_⟩
    exact List.ofFn_getElem

/-- **Master bare-walk forecast lemma** (`condE_slot_prefixFree`): given a prefix-free set `U` of
slot sequences of length `≤ K`, if for every `γ ∈ U` and every `K`-step extension `w'` of `w₀`
whose first `|γ|` moves use the slots `γ`, we have `c γ ≤ F (t₀ + K) w'`, then
`∑ γ ∈ U, d^{-|γ|} * c γ ≤ condE F K t₀ w₀`. -/
def extHasSlots {t₀ K : ℕ} (w₀ : Word d t₀) (w' : Word d (t₀ + K)) (γ : List (Fin d)) : Prop :=
  SCGreen.wpre w' t₀ (Nat.le_add_right t₀ K) = w₀ ∧
    ∀ (r : ℕ) (hr : r < γ.length) (hrK : r < K),
      (AH.letterAt w' ⟨t₀ + r, by omega⟩).1 (AH.letterAt w' ⟨t₀ + r, by omega⟩).2 = γ[r]

lemma wpre_ext_base {t₀ K : ℕ} (w₀ : Word d t₀) (ℓ : Letter d) (w' : Word d (t₀ + 1 + K))
    (h : SCGreen.wpre w' (t₀ + 1) (Nat.le_add_right (t₀ + 1) K) = ext w₀ ℓ) :
    SCGreen.wpre w' t₀ (by omega) = w₀ := by
  funext i
  have h1 := congrFun h i.succ
  simp only [SCGreen.wpre, ext, Fin.cons_succ] at h1 ⊢
  convert h1 using 2
  ext; simp only [Fin.val_succ]; omega

lemma letterAt_ext_base {t₀ K : ℕ} (w₀ : Word d t₀) (ℓ : Letter d) (w' : Word d (t₀ + 1 + K))
    (h : SCGreen.wpre w' (t₀ + 1) (Nat.le_add_right (t₀ + 1) K) = ext w₀ ℓ) :
    AH.letterAt w' ⟨t₀, by omega⟩ = ℓ := by
  have h0 := congrFun h 0
  simp only [SCGreen.wpre, ext, Fin.cons_zero] at h0
  unfold AH.letterAt
  convert h0 using 2
  ext; simp only [Fin.val_zero, Fin.rev]; omega

lemma condE_slot_prefixFree (hd : 2 ≤ d) : ∀ (K : ℕ) {t₀ : ℕ} (w₀ : Word d t₀)
    (U : Finset (List (Fin d))) (F : Fn d) (c : List (Fin d) → ℝ),
    SCAng.PrefixFree U → (∀ γ ∈ U, γ.length ≤ K) →
    (∀ t w, 0 ≤ F t w) → (∀ γ ∈ U, 0 ≤ c γ) →
    (∀ γ ∈ U, ∀ w' : Word d (t₀ + K), extHasSlots w₀ w' γ → c γ ≤ F (t₀ + K) w') →
      ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length * c γ ≤ condE F K t₀ w₀
  | 0, t₀, w₀, U, F, c, _, hlen, hF0, _, hbound => by
    classical
    by_cases hnil : ([] : List (Fin d)) ∈ U
    · have hU : U = {[]} := by
        ext γ; simp only [mem_singleton]
        exact ⟨fun hγ => List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero (hlen γ hγ)),
          fun hγ => hγ ▸ hnil⟩
      rw [hU, Finset.sum_singleton]
      simp only [List.length_nil, pow_zero, one_mul, condE]
      exact hbound [] hnil w₀ ⟨wpre_self w₀, fun _ hr _ => by simp at hr⟩
    · have hU : U = ∅ := by
        ext γ; simp only [notMem_empty, iff_false]
        intro hγ
        exact hnil (List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero (hlen γ hγ)) ▸ hγ)
      rw [hU, Finset.sum_empty]
      exact hF0 t₀ w₀
  | K + 1, t₀, w₀, U, F, c, hpf, hlen, hF0, hc0, hbound => by
    classical
    by_cases hnil : ([] : List (Fin d)) ∈ U
    · have hU : U = {[]} := by
        ext γ; simp only [mem_singleton]
        exact ⟨fun hγ => (hpf [] hnil γ hγ (List.nil_prefix)).symm, fun hγ => hγ ▸ hnil⟩
      rw [hU, Finset.sum_singleton]
      simp only [List.length_nil, pow_zero, one_mul]
      -- Every `(K+1)`-step extension `w'` of `w₀` satisfies `c [] ≤ F (t₀ + K + 1) w'`
      have hge : ∀ (m : ℕ) {t : ℕ} (u : Word d t),
          (∀ w' : Word d (t + m), SCGreen.wpre w' t (Nat.le_add_right t m) = u →
            c [] ≤ F (t + m) w') →
          c [] ≤ condE F m t u := by
        intro m
        induction m with
        | zero =>
          intro t u hu; exact hu u (wpre_self u)
        | succ m ih =>
          intro t u hu
          simp only [condE]
          have h1 : ∀ ℓ : Letter d, c [] ≤ condE F m (t + 1) (ext u ℓ) := fun ℓ =>
            ih (ext u ℓ) fun w' hw' => by
              have hcast : t + (m + 1) = t + 1 + m := by omega
              let w'' : Word d (t + (m + 1)) := fun i => w' ⟨i.1, by omega⟩
              have hpre : SCGreen.wpre w'' t (Nat.le_add_right t (m + 1)) = u := by
                have hb := wpre_ext_base u ℓ w' hw'
                funext i
                rw [← congrFun hb i]
                simp only [SCGreen.wpre, w'']
                congr 1; ext; dsimp only; omega
              have hFw : F (t + (m + 1)) w'' = F (t + 1 + m) w' :=
                fn_congr F hcast w'' w' (fun _ => rfl)
              rw [← hFw]; exact hu w'' hpre
          calc c [] = DeletionTree.avgL (fun _ : Letter d => c []) :=
                (DeletionTree.am_avgL_const hd (c [])).symm
            _ ≤ _ := om_avgL_mono h1
      exact hge (K + 1) w₀ fun w' hw' => hbound [] hnil w' ⟨hw', fun _ hr _ => by simp at hr⟩
    · -- `[] ∉ U`: split `U` by the first slot `s : Fin d`
      let Us : Fin d → Finset (List (Fin d)) := fun s =>
        (U.filter (fun γ => γ.head? = some s)).image List.tail
      have hmem_Us : ∀ s γ', γ' ∈ Us s ↔ s :: γ' ∈ U := by
        intro s γ'
        simp only [Us, mem_image, mem_filter]
        constructor
        · rintro ⟨γ, ⟨hγU, hhd⟩, rfl⟩
          cases γ with
          | nil => simp at hhd
          | cons s' rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd; exact hγU
        · intro h
          exact ⟨s :: γ', ⟨h, rfl⟩, rfl⟩
      have hU_eq : ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length * c γ =
          ∑ s : Fin d, (1 / (d : ℝ)) * ∑ γ' ∈ Us s, ((d : ℝ)⁻¹) ^ γ'.length * c (s :: γ') := by
        have hpart : U = (univ : Finset (Fin d)).biUnion (fun s => U.filter (fun γ => γ.head? = some s)) := by
          ext γ
          simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          constructor
          · intro hγ
            cases γ with
            | nil => exact absurd hγ hnil
            | cons s rest => exact ⟨s, hγ, rfl⟩
          · rintro ⟨_, hγ, _⟩; exact hγ
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_bij' (fun γ _ => γ.tail) (fun γ' _ => s :: γ') ?_ ?_ ?_ ?_ ?_
          · intro γ hγ; exact mem_image.2 ⟨γ, hγ, rfl⟩
          · intro γ' hγ'; exact mem_filter.2 ⟨(hmem_Us s γ').1 hγ', rfl⟩
          · intro γ hγ
            have hhd := (mem_filter.1 hγ).2
            cases γ with
            | nil => simp at hhd
            | cons s' rest => simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd; rfl
          · intro _ _; rfl
          · intro γ hγ
            have hhd := (mem_filter.1 hγ).2
            cases γ with
            | nil => simp at hhd
            | cons s' rest =>
              simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
              simp only [List.tail_cons, List.length_cons, pow_succ', one_div]
              ring
        · intro s₁ _ s₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro γ h1 h2
          exact hne (Option.some.inj ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))
      have hrow : ∀ ℓ : Letter d,
          ∑ γ' ∈ Us (ℓ.1 ℓ.2), ((d : ℝ)⁻¹) ^ γ'.length * c ((ℓ.1 ℓ.2) :: γ') ≤
            condE F K (t₀ + 1) (ext w₀ ℓ) := by
        intro ℓ
        set s := ℓ.1 ℓ.2
        have hpf_s : SCAng.PrefixFree (Us s) := by
          intro a ha b hb hab
          have := hpf (s :: a) ((hmem_Us s a).1 ha) (s :: b) ((hmem_Us s b).1 hb)
            (List.cons_prefix_cons.2 ⟨rfl, hab⟩)
          exact (List.cons.inj this).2
        have hlen_s : ∀ γ' ∈ Us s, γ'.length ≤ K := fun γ' hγ' => by
          have := hlen (s :: γ') ((hmem_Us s γ').1 hγ'); simp at this; omega
        refine condE_slot_prefixFree hd K (ext w₀ ℓ) (Us s) F (fun γ' => c (s :: γ'))
          hpf_s hlen_s hF0 (fun γ' hγ' => hc0 (s :: γ') ((hmem_Us s γ').1 hγ')) ?_
        intro γ' hγ' w' ⟨hw'_pre, hw'_sl⟩
        have hcast : t₀ + (K + 1) = t₀ + 1 + K := by omega
        let w'' : Word d (t₀ + (K + 1)) := fun i => w' ⟨i.1, by omega⟩
        have hFw : F (t₀ + (K + 1)) w'' = F (t₀ + 1 + K) w' :=
          fn_congr F hcast w'' w' (fun _ => rfl)
        rw [← hFw]
        refine hbound (s :: γ') ((hmem_Us s γ').1 hγ') w'' ⟨?_, ?_⟩
        · have hb := wpre_ext_base w₀ ℓ w' hw'_pre
          funext i
          rw [← congrFun hb i]
          simp only [SCGreen.wpre, w'']
          congr 1; ext; dsimp only; omega
        · intro r hr hrK
          cases r with
          | zero =>
            have hlat := letterAt_ext_base w₀ ℓ w' hw'_pre
            have heq : AH.letterAt w'' ⟨t₀ + 0, by omega⟩ = AH.letterAt w' ⟨t₀, by omega⟩ := by
              unfold AH.letterAt; simp only [w'', Fin.rev]; congr 1; ext; dsimp only; omega
            rw [heq, hlat]; rfl
          | succ r' =>
            have hr' : r' < γ'.length := by simp at hr; omega
            have hrK' : r' < K := by omega
            have hs' := hw'_sl r' hr' hrK'
            have heq : AH.letterAt w'' ⟨t₀ + (r' + 1), by omega⟩ =
                AH.letterAt w' ⟨t₀ + 1 + r', by omega⟩ := by
              unfold AH.letterAt; simp only [w'', Fin.rev]; congr 1; ext; dsimp only; omega
            rw [heq, hs']; rfl
      have havg : DeletionTree.avgL (fun ℓ : Letter d =>
            ∑ γ' ∈ Us (ℓ.1 ℓ.2), ((d : ℝ)⁻¹) ^ γ'.length * c ((ℓ.1 ℓ.2) :: γ')) =
          ∑ s : Fin d, (1 / (d : ℝ)) * ∑ γ' ∈ Us s, ((d : ℝ)⁻¹) ^ γ'.length * c (s :: γ') := by
        have hpt : ∀ ℓ : Letter d,
            ∑ γ' ∈ Us (ℓ.1 ℓ.2), ((d : ℝ)⁻¹) ^ γ'.length * c ((ℓ.1 ℓ.2) :: γ') =
            ∑ s : Fin d, (if ℓ.1 ℓ.2 = s then (1 : ℝ) else 0) *
              ∑ γ' ∈ Us s, ((d : ℝ)⁻¹) ^ γ'.length * c (s :: γ') := fun ℓ => by
          rw [Finset.sum_eq_single (ℓ.1 ℓ.2)]
          · simp
          · intro s _ hne; simp [hne.symm]
          · intro h; exact absurd (mem_univ _) h
        simp_rw [hpt]
        unfold DeletionTree.avgL
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hslot := DirectedProblem.avgL_slot_ind hd s
        unfold DeletionTree.avgL at hslot
        rw [← Finset.sum_mul, ← mul_assoc, hslot]
      rw [hU_eq, ← havg]
      exact om_avgL_mono hrow

/-- Gluing two overlapping chains `l₁ ++ [u]` and `u :: l₂` into `l₁ ++ u :: l₂`. -/
lemma isChain_append_overlap {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ : List α) (u : α) (l₂ : List α),
      (l₁ ++ [u]).IsChain R → (u :: l₂).IsChain R → (l₁ ++ u :: l₂).IsChain R
  | [], _, _, _, h2 => h2
  | [_], _, _, h1, h2 => List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 h1).1, h2⟩
  | _ :: b :: rest, u, l₂, h1, h2 =>
    List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 h1).1,
      isChain_append_overlap (b :: rest) u l₂ (List.isChain_cons_cons.1 h1).2 h2⟩

/-- Finding the longest common prefix and first subsequent meeting point of two distinct nodup
chains starting at the same vertex `r₀` and ending at the same vertex `z`. -/
lemma list_pair_lcp_meet (G : SimpleGraph V) {r₀ z : V} {p q : List V}
    (hp_nd : p.Nodup) (hq_nd : q.Nodup) (hp_ch : p.IsChain G.Adj) (hq_ch : q.IsChain G.Adj)
    (hp_hd : p.head? = some r₀) (hq_hd : q.head? = some r₀)
    (hp_last : p.getLast? = some z) (hq_last : q.getLast? = some z) (hne : p ≠ q) :
    ∃ (x w₁ u : V) (pre : List V) (cpath : G.Path w₁ x) (cut : ℕ)
      (t₁ t₂ : G.Path u z),
      pre <+: p ∧ pre.head? = some r₀ ∧ pre.getLast? = some x ∧
      G.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧ cut < cpath.1.length ∧
      cpath.1.length ≤ p.length + q.length ∧
      cpath.1.support[cut]? = some u ∧
      p = pre ++ cpath.1.support.take cut ++ t₁.1.support ∧
      q = pre ++ (cpath.1.support.drop (cut + 1)).reverse.tail ++ t₂.1.support ∧
      (p.length - 1) + (q.length - 1) =
        2 * (pre.length - 1) + (cpath.1.length + 1) + t₁.1.length + t₂.1.length := by
  classical
  suffices ∀ (n : ℕ) (r₀ : V) (p q : List V), p.length + q.length ≤ n →
      p.Nodup → q.Nodup → p.IsChain G.Adj → q.IsChain G.Adj →
      p.head? = some r₀ → q.head? = some r₀ →
      p.getLast? = some z → q.getLast? = some z → p ≠ q →
      ∃ (x w₁ u : V) (pre : List V) (cpath : G.Path w₁ x) (cut : ℕ)
        (t₁ t₂ : G.Path u z),
        pre <+: p ∧ pre.head? = some r₀ ∧ pre.getLast? = some x ∧
        G.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧ cut < cpath.1.length ∧
        cpath.1.length ≤ p.length + q.length ∧
        cpath.1.support[cut]? = some u ∧
        p = pre ++ cpath.1.support.take cut ++ t₁.1.support ∧
        q = pre ++ (cpath.1.support.drop (cut + 1)).reverse.tail ++ t₂.1.support ∧
        (p.length - 1) + (q.length - 1) =
          2 * (pre.length - 1) + (cpath.1.length + 1) + t₁.1.length + t₂.1.length from
    this (p.length + q.length) r₀ p q le_rfl hp_nd hq_nd hp_ch hq_ch hp_hd hq_hd hp_last hq_last hne
  intro n
  induction n with
  | zero => intro _ p _ hlen _ _ _ _ hhd; cases p <;> simp at hlen hhd
  | succ n ih =>
    intro r₀ p q hlen hp_nd hq_nd hp_ch hq_ch hp_hd hq_hd hp_last hq_last hne
    rcases p with _ | ⟨a, pt⟩; · simp at hp_hd
    rcases q with _ | ⟨a', qt⟩; · simp at hq_hd
    simp only [List.head?_cons, Option.some.injEq] at hp_hd hq_hd
    subst a; subst a'
    rcases pt with _ | ⟨w₁, pt'⟩
    · simp only [List.getLast?_singleton, Option.some.injEq] at hp_last
      subst hp_last
      rcases qt with _ | ⟨w₂, qt'⟩
      · exact absurd rfl hne
      · exfalso
        rw [List.getLast?_cons_cons] at hq_last
        exact (List.nodup_cons.1 hq_nd).1 (List.mem_of_getLast? hq_last)
    · rcases qt with _ | ⟨w₂, qt'⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hq_last
        subst hq_last
        exfalso
        rw [List.getLast?_cons_cons] at hp_last
        exact (List.nodup_cons.1 hp_nd).1 (List.mem_of_getLast? hp_last)
      · by_cases hw : w₁ = w₂
        · subst hw
          have hpt_nd := (List.nodup_cons.1 hp_nd).2
          have hqt_nd := (List.nodup_cons.1 hq_nd).2
          have hpt_ch := (List.isChain_cons_cons.1 hp_ch).2
          have hqt_ch := (List.isChain_cons_cons.1 hq_ch).2
          rw [List.getLast?_cons_cons] at hp_last hq_last
          have hne' : w₁ :: pt' ≠ w₁ :: qt' := fun h => hne (congrArg (r₀ :: ·) h)
          have hlen' : (w₁ :: pt').length + (w₁ :: qt').length ≤ n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨x, w₁', u, pre, cpath, cut, t₁, t₂, hpre, hpre_hd, hpre_last, hadj, hc2, hcut,
            hclen, hcu, hp_eq, hq_eq, hlen_eq⟩ :=
            ih w₁ (w₁ :: pt') (w₁ :: qt') hlen' hpt_nd hqt_nd hpt_ch hqt_ch
              rfl rfl hp_last hq_last hne'
          have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_hd; simp at hpre_hd
          refine ⟨x, w₁', u, r₀ :: pre, cpath, cut, t₁, t₂,
            List.cons_prefix_cons.2 ⟨rfl, hpre⟩, rfl,
            by rw [List.getLast?_cons_of_ne_nil hpre_ne]; exact hpre_last,
            hadj, hc2, hcut, by simp only [List.length_cons] at hclen ⊢; omega, hcu,
            by simp [hp_eq], by simp [hq_eq], ?_⟩
          have hpre_pos : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre_ne
          simp only [List.length_cons] at hlen_eq ⊢
          omega
        · rw [List.getLast?_cons_cons] at hp_last hq_last
          have hz_in_p : z ∈ w₁ :: pt' := List.mem_of_getLast? hp_last
          have hz_in_q : z ∈ w₂ :: qt' := List.mem_of_getLast? hq_last
          have hex : ∃ k : ℕ, ∃ hk : k < (w₁ :: pt').length, (w₁ :: pt')[k] ∈ w₂ :: qt' := by
            obtain ⟨k, hk, hkz⟩ := List.getElem_of_mem hz_in_p
            exact ⟨k, hk, hkz ▸ hz_in_q⟩
          let cut := Nat.find hex
          obtain ⟨hcut_lt, hcut_mem⟩ := Nat.find_spec hex
          set u := (w₁ :: pt')[cut] with hu_def
          have hmin : ∀ j < cut, ∀ y, (w₁ :: pt')[j]? = some y → y ∉ w₂ :: qt' := by
            intro j hj y hy
            have hjlt : j < (w₁ :: pt').length := by omega
            have : (w₁ :: pt')[j] = y := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt]; exact hy)
            rw [← this]
            intro hm
            exact Nat.find_min hex hj ⟨hjlt, hm⟩
          obtain ⟨b, hb_lt, hbu⟩ := List.getElem_of_mem hcut_mem
          let L₁ := (w₁ :: pt').take cut
          let R₁ := (w₁ :: pt').drop cut
          let L₂ := (w₂ :: qt').take b
          let R₂ := (w₂ :: qt').drop b
          have hL1_len : L₁.length = cut := List.length_take_of_le (le_of_lt hcut_lt)
          have hL2_len : L₂.length = b := List.length_take_of_le (le_of_lt hb_lt)
          have hR1_hd : R₁.head? = some u := by
            rw [List.head?_drop, List.getElem?_eq_getElem hcut_lt]
          have hR2_hd : R₂.head? = some u := by
            rw [List.head?_drop, List.getElem?_eq_getElem hb_lt, hbu]
          have hR1_last : R₁.getLast? = some z := by
            have hneR1 : R₁ ≠ [] := by intro h; rw [h] at hR1_hd; simp at hR1_hd
            have heq : L₁ ++ R₁ = w₁ :: pt' := List.take_append_drop cut (w₁ :: pt')
            rw [← hp_last, ← heq, List.getLast?_append_of_ne_nil _ hneR1]
          have hR2_last : R₂.getLast? = some z := by
            have hneR2 : R₂ ≠ [] := by intro h; rw [h] at hR2_hd; simp at hR2_hd
            have heq : L₂ ++ R₂ = w₂ :: qt' := List.take_append_drop b (w₂ :: qt')
            rw [← hq_last, ← heq, List.getLast?_append_of_ne_nil _ hneR2]
          have hpt_nd := (List.nodup_cons.1 hp_nd).2
          have hqt_nd := (List.nodup_cons.1 hq_nd).2
          have hpt_ch := (List.isChain_cons_cons.1 hp_ch).2
          have hqt_ch := (List.isChain_cons_cons.1 hq_ch).2
          have hR1_nd : R₁.Nodup := hpt_nd.sublist (List.drop_sublist cut _)
          have hR2_nd : R₂.Nodup := hqt_nd.sublist (List.drop_sublist b _)
          have hR1_ch : R₁.IsChain G.Adj := hpt_ch.drop cut
          have hR2_ch : R₂.IsChain G.Adj := hqt_ch.drop b
          obtain ⟨t₁, ht1_supp, ht1_len⟩ := path_of_chain G R₁ u z hR1_nd hR1_ch hR1_hd hR1_last
          obtain ⟨t₂, ht2_supp, ht2_len⟩ := path_of_chain G R₂ u z hR2_nd hR2_ch hR2_hd hR2_last
          let C := L₁ ++ u :: (L₂.reverse ++ [r₀])
          have hL1u : L₁ ++ [u] = (w₁ :: pt').take (cut + 1) := by
            rw [List.take_add_one, List.getElem?_eq_getElem hcut_lt]; rfl
          have hL2u : L₂ ++ [u] = (w₂ :: qt').take (b + 1) := by
            rw [List.take_add_one, List.getElem?_eq_getElem hb_lt, hbu]; rfl
          have hC_eq : C = (L₁ ++ [u]) ++ (L₂.reverse ++ [r₀]) := by simp [C, List.append_assoc]
          have hC_hd : C.head? = some w₁ := by
            rw [hC_eq, List.head?_append, hL1u]; simp
          have hC_last : C.getLast? = some r₀ := by
            rw [hC_eq, List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_append_of_ne_nil _ (by simp)]; rfl
          have hr0_not_L1u : r₀ ∉ L₁ ++ [u] := fun hm => by
            rw [hL1u] at hm
            exact (List.nodup_cons.1 hp_nd).1 (List.mem_of_mem_take hm)
          have hr0_not_L2 : r₀ ∉ L₂ := fun hm =>
            (List.nodup_cons.1 hq_nd).1 (List.mem_of_mem_take hm)
          have hdisj_L1_q : ∀ y ∈ L₁, y ∉ w₂ :: qt' := by
            intro y hy
            obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
            have hj_cut : j < cut := by omega
            have hget : (w₁ :: pt')[j]? = some y := by
              rw [List.getElem?_eq_getElem (by omega), ← hjy]
              exact congrArg some (List.getElem_take.symm)
            exact hmin j hj_cut y hget
          have hu_not_L2 : u ∉ L₂ := by
            intro hm
            have hnd2 : (L₂ ++ [u]).Nodup := hL2u ▸ hqt_nd.sublist (List.take_sublist _ _)
            rw [List.nodup_append] at hnd2
            exact hnd2.2.2 u hm u (List.mem_singleton_self _) rfl
          have hC_nd : C.Nodup := by
            have hC_eq' : C = (L₁ ++ [u] ++ L₂.reverse) ++ [r₀] := by simp [C, List.append_assoc]
            rw [hC_eq']
            have h1 : (L₁ ++ [u]).Nodup := hL1u ▸ hpt_nd.sublist (List.take_sublist _ _)
            have h2 : L₂.reverse.Nodup := List.nodup_reverse.2 (hqt_nd.sublist (List.take_sublist _ _))
            have h12 : (L₁ ++ [u] ++ L₂.reverse).Nodup := by
              rw [List.nodup_append]
              refine ⟨h1, h2, fun y hy1 y' hy2 heq => ?_⟩
              subst heq
              rw [List.mem_reverse] at hy2
              rcases List.mem_append.1 hy1 with hL1 | hu'
              · exact hdisj_L1_q y hL1 (List.mem_of_mem_take hy2)
              · rw [List.mem_singleton.1 hu'] at hy2
                exact hu_not_L2 hy2
            rw [List.nodup_append]
            refine ⟨h12, List.nodup_singleton _, fun y hy1 y' hy2 heq => ?_⟩
            subst heq
            rw [List.mem_singleton.1 hy2] at hy1
            rcases List.mem_append.1 hy1 with h1' | h2'
            · exact hr0_not_L1u h1'
            · exact hr0_not_L2 (List.mem_reverse.1 h2')
          have hC_ch : C.IsChain G.Adj := by
            have hch1 : (L₁ ++ [u]).IsChain G.Adj := hL1u ▸ hpt_ch.take (cut + 1)
            have hch2_pre : (r₀ :: (L₂ ++ [u])).IsChain G.Adj := by
              have hpre2 : r₀ :: (L₂ ++ [u]) = (r₀ :: w₂ :: qt').take (b + 2) := by
                rw [List.take_succ_cons, hL2u]
              rw [hpre2]; exact hq_ch.take (b + 2)
            have hch2 : (u :: (L₂.reverse ++ [r₀])).IsChain G.Adj := by
              have hrev : (r₀ :: (L₂ ++ [u])).reverse = u :: (L₂.reverse ++ [r₀]) := by simp
              rw [← hrev, List.isChain_reverse]
              exact hch2_pre.imp (fun _ _ h => h.symm)
            exact isChain_append_overlap L₁ u (L₂.reverse ++ [r₀]) hch1 hch2
          obtain ⟨cpath, hc_supp, hc_len⟩ := path_of_chain G C w₁ r₀ hC_nd hC_ch hC_hd hC_last
          have hC_len : C.length = cut + b + 2 := by
            simp [C, hL1_len, hL2_len]; omega
          have hcb_pos : 1 ≤ cut + b := by
            by_contra h0
            have hcut0 : cut = 0 := by omega
            have hb0 : b = 0 := by omega
            have hu1 : u = w₁ := by simp [hu_def, hcut0]
            have hu2 : u = w₂ := by rw [← hbu]; simp [hb0]
            exact hw (hu1.symm.trans hu2)
          have htake : cpath.1.support.take cut = L₁ := by
            rw [hc_supp]; simp [C, hL1_len]
          have hdrop : (cpath.1.support.drop (cut + 1)).reverse.tail = L₂ := by
            rw [hc_supp]
            have h1 : C.drop (cut + 1) = L₂.reverse ++ [r₀] := by
              rw [hC_eq]
              have hlen1 : (L₁ ++ [u]).length = cut + 1 := by simp [hL1_len]
              rw [List.drop_left' hlen1]
            rw [h1]; simp
          have hget_cut : cpath.1.support[cut]? = some u := by
            rw [hc_supp]; simp [C, hL1_len]
          refine ⟨r₀, w₁, u, [r₀], cpath, cut, t₁, t₂,
            ⟨w₁ :: pt', rfl⟩, rfl, rfl, (List.isChain_cons_cons.1 hp_ch).1,
            by omega, by omega, by
              have := hcut_lt; have := hb_lt
              simp only [List.length_cons] at this hcut_lt hb_lt ⊢; omega, hget_cut, ?_, ?_, ?_⟩
          · rw [htake, ht1_supp]
            have := List.take_append_drop cut (w₁ :: pt')
            simp [L₁, R₁, this]
          · rw [hdrop, ht2_supp]
            have := List.take_append_drop b (w₂ :: qt')
            simp [L₂, R₂, this]
          · have hlen_p : (w₁ :: pt').length = cut + R₁.length := by
              have := congrArg List.length (List.take_append_drop cut (w₁ :: pt'))
              rw [List.length_append, hL1_len] at this; exact this.symm
            have hlen_q : (w₂ :: qt').length = b + R₂.length := by
              have := congrArg List.length (List.take_append_drop b (w₂ :: qt'))
              rw [List.length_append, hL2_len] at this; exact this.symm
            simp only [List.length_cons, List.length_nil] at hlen_p hlen_q ht1_len ht2_len hc_len ⊢
            omega

/-- Swap a double sum and bound the inner sum pointwise. -/
lemma sum_comm_le {α β : Type*} {s : Finset α} {t : Finset β} {f : α → β → ℝ} {g : β → ℝ}
    (h : ∀ b ∈ t, ∑ a ∈ s, f a b ≤ g b) :
    ∑ a ∈ s, ∑ b ∈ t, f a b ≤ ∑ b ∈ t, g b := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum h

/-- Every vertex in a `P.GS`-chain starting in `P.S` lies in `P.S`. -/
lemma mem_S_of_chain : ∀ (l : List V) (r : V), l.head? = some r → r ∈ P.S →
    l.IsChain P.GS.Adj → ∀ x ∈ l, x ∈ P.S
  | [], _, hh, _, _, _, hx => by simp at hx
  | [a], r, hh, hr, _, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    rw [List.mem_singleton.1 hx, hh]; exact hr
  | a :: b :: rest, r, hh, hr, hch, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
    rcases List.mem_cons.1 hx with rfl | hx'
    · rw [hh]; exact hr
    · exact mem_S_of_chain (b :: rest) b rfl hadj.2.2 hch' x hx'

/-- Standalone evaluation bound for the off-diagonal nested sum in `y7_same_row`. -/
lemma y7_same_row_valid_bd (hd : 2 ≤ d) (v₀ : V) (s : ℕ) {Bga : ℝ}
    (hBga : ∀ x : V, ∑ y, Walks.greenFn P.GS d x y ^ 2 ≤ Bga) :
    ∑ x : V, ∑ π₀ : P.GS.Path v₀ x, ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x,
      ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
        ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
          (if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
              cpath.1.support[cut.1]? = some u then
            ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
              t₁.1.length + t₂.1.length)
          else 0) ≤
    8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga * gCyc P v₀ := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hBga0 : 0 ≤ Bga := (Finset.sum_nonneg fun y _ => sq_nonneg _).trans (hBga P.root)
  have hinner_u : ∀ (u : V), ∑ z : V, ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
      ((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length ≤ Bga := by
    intro u
    have h1 : ∀ z : V, ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
        ((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length =
        Walks.greenFn P.GS d u z ^ 2 := fun z => by
      unfold Walks.greenFn; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => by rw [Finset.mul_sum]
    simp_rw [h1]; exact hBga u
  have hstep_x : ∀ (x : V),
      ∑ π₀ : P.GS.Path v₀ x, ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x,
        ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
          ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
            (if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
                cpath.1.support[cut.1]? = some u then
              ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
                t₁.1.length + t₂.1.length)
            else 0) ≤
        8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga *
          (∑ j ∈ Finset.range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ j * Walks.greenLen P.GS d j v₀ x) * cycleSum P.GS d x := by
    intro x
    have hstep_π : ∀ π₀ : P.GS.Path v₀ x,
        ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x, ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
          ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
            (if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
                cpath.1.support[cut.1]? = some u then
              ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
                t₁.1.length + t₂.1.length)
            else 0) ≤
          (if 1 ≤ π₀.1.length then
            ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) * (4 * (s : ℝ) * Bga * (2 * cycleSum P.GS d x))
          else 0) := by
      intro π₀
      by_cases hπ1 : 1 ≤ π₀.1.length
      · rw [if_pos hπ1]
        have hcyc_eq : 2 * cycleSum P.GS d x =
            ∑ w₁ ∈ univ.filter (P.GS.Adj x), (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 w₁ x := by
          unfold cycleSum; ring
        rw [hcyc_eq, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun w₁ _ => ?_
        by_cases hadj : P.GS.Adj x w₁
        · rw [if_pos hadj]
          unfold Walks.greenTail
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_le_sum fun cpath _ => ?_
          by_cases hc2 : 2 ≤ cpath.1.length
          · rw [if_pos hc2]
            have hcut_le : ∀ cut : Fin (4 * s),
                ∑ u : V, ∑ z : V, ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
                  (if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
                      cpath.1.support[cut.1]? = some u then
                    ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
                      t₁.1.length + t₂.1.length)
                  else 0) ≤
                ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length) * Bga := by
              intro cut
              cases hcu : cpath.1.support[cut.1]? with
              | none =>
                refine le_of_eq_of_le (Finset.sum_eq_zero fun u _ =>
                  Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t₁ _ =>
                    Finset.sum_eq_zero fun t₂ _ => by simp) (by positivity)
              | some u₀ =>
                rw [Finset.sum_eq_single u₀]
                · have hpull : ∑ z : V, ∑ t₁ : P.GS.Path u₀ z, ∑ t₂ : P.GS.Path u₀ z,
                      (if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
                          some u₀ = some u₀ then
                        ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
                          t₁.1.length + t₂.1.length)
                      else 0) =
                      (((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length)) *
                        ∑ z : V, ∑ t₁ : P.GS.Path u₀ z, ∑ t₂ : P.GS.Path u₀ z,
                          ((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => ?_
                    rw [if_pos ⟨hπ1, hadj, hc2, rfl⟩]
                    simp only [pow_add, pow_one]; ring
                  rw [hpull]
                  exact mul_le_mul_of_nonneg_left (hinner_u u₀) (by positivity)
                · intro u _ hne
                  exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t₁ _ =>
                    Finset.sum_eq_zero fun t₂ _ => by simp [hne.symm]
                · intro h; exact absurd (mem_univ u₀) h
            calc ∑ cut : Fin (4 * s), _ ≤ ∑ _cut : Fin (4 * s),
                    (((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) *
                      ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length) * Bga) :=
                  Finset.sum_le_sum fun cut _ => hcut_le cut
              _ = _ := by
                  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
                  push_cast; ring
          · rw [if_neg hc2]
            exact le_of_eq (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                Finset.sum_eq_zero fun _ _ => by simp [hc2])
        · rw [if_neg hadj]
          exact le_of_eq (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hadj])
      · rw [if_neg hπ1]
        exact le_of_eq (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hπ1])
    have hπ_sum : ∑ π₀ : P.GS.Path v₀ x, (if 1 ≤ π₀.1.length then
          ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) else 0) ≤
        (d : ℝ) ^ 2 * ∑ j ∈ Finset.range (Fintype.card V + 1),
          ((d : ℝ)⁻¹) ^ j * Walks.greenLen P.GS d j v₀ x := by
      have hpart : (univ : Finset (P.GS.Path v₀ x)) ⊆
          (Finset.range (Fintype.card V + 1)).biUnion
            (fun j => univ.filter (fun π₀ : P.GS.Path v₀ x => π₀.1.length = j)) := by
        intro π₀ _
        have hlen : π₀.1.length ≤ Fintype.card V := by
          have hnd := π₀.2.support_nodup
          have hcard := hnd.length_le_card
          rw [SimpleGraph.Walk.length_support] at hcard
          omega
        exact mem_biUnion.2 ⟨π₀.1.length, Finset.mem_range.2 (by omega),
          mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => by split_ifs <;> positivity).trans ?_
      rw [Finset.sum_biUnion, Finset.mul_sum]
      · refine Finset.sum_le_sum fun j _ => ?_
        unfold Walks.greenLen
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun π₀ hπ₀ => ?_
        have hj : π₀.1.length = j := (mem_filter.1 hπ₀).2
        rw [hj]
        split_ifs with hj1
        · cases j with
          | zero => omega
          | succ j' =>
            simp only [Nat.add_sub_cancel]
            have hpow : ((d : ℝ)⁻¹) ^ (2 * j') =
                (d : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ (j' + 1) * ((d : ℝ)⁻¹) ^ (j' + 1)) := by
              rw [show 2 * j' = j' + j' by omega, pow_add, pow_succ, pow_succ]
              calc ((d : ℝ)⁻¹) ^ j' * ((d : ℝ)⁻¹) ^ j'
                  = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) *
                      (((d : ℝ)⁻¹) ^ j' * ((d : ℝ)⁻¹) ^ j') := by
                    rw [mul_inv_cancel₀ hd0.ne', one_mul, one_mul]
                _ = _ := by ring
            rw [hpow]
        · positivity
      · intro j₁ _ j₂ _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro π₀ h1 h2
        exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    calc ∑ π₀ : P.GS.Path v₀ x, _
        ≤ ∑ π₀ : P.GS.Path v₀ x, (if 1 ≤ π₀.1.length then
            ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) * (4 * (s : ℝ) * Bga * (2 * cycleSum P.GS d x))
          else 0) := Finset.sum_le_sum fun π₀ _ => hstep_π π₀
      _ = (∑ π₀ : P.GS.Path v₀ x, if 1 ≤ π₀.1.length then
            ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1)) else 0) *
          (4 * (s : ℝ) * Bga * (2 * cycleSum P.GS d x)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun π₀ _ => by split_ifs <;> ring
      _ ≤ ((d : ℝ) ^ 2 * ∑ j ∈ Finset.range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ j * Walks.greenLen P.GS d j v₀ x) *
          (4 * (s : ℝ) * Bga * (2 * cycleSum P.GS d x)) := by
          refine mul_le_mul_of_nonneg_right hπ_sum ?_
          have hc0 : 0 ≤ cycleSum P.GS d x := by
            unfold cycleSum; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
              mul_nonneg (by positivity) (Walks.greenTail_nonneg P.GS d 2 u x))
          positivity
      _ = _ := by ring
  calc ∑ x : V, _
      ≤ ∑ x : V, 8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga *
          (∑ j ∈ Finset.range (Fintype.card V + 1),
            ((d : ℝ)⁻¹) ^ j * Walks.greenLen P.GS d j v₀ x) * cycleSum P.GS d x :=
        Finset.sum_le_sum fun x _ => hstep_x x
    _ = 8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga * gCyc P v₀ := by
        unfold gCyc
        trans (∑ x : V, ∑ j ∈ Finset.range (Fintype.card V + 1),
          8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga *
            (((d : ℝ)⁻¹) ^ j * (Walks.greenLen P.GS d j v₀ x * cycleSum P.GS d x)))
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]

open Classical in
/-- **Same-row square sum of `W_i`** (`static.md:178–180`): for any retained pivot `i`,
`∑_z W_i(z)² ≤ 2 * d * (d + 1) * d^{-s_i} / s_i + 8 * d^2 * B_ga * gCyc P v_i`. -/
theorem y7_same_row (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {a₀ δ : ℝ} (hδ : 0 < δ) {Bga : ℝ} (hBga : ∀ x : V, ∑ y, Walks.greenFn P.GS d x y ^ 2 ≤ Bga)
    (i : Fin t) :
    ∑ z : V, branchPathW P hd w a₀ δ i z ^ 2 ≤
      (if isRetained P w a₀ i then
        2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) /
            (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ) +
          8 * (d : ℝ) ^ 2 * Bga * gCyc P (AH.pivAt P w i)
      else 0) := by
  classical
  have hBga0 : 0 ≤ Bga := (Finset.sum_nonneg fun y _ => sq_nonneg _).trans (hBga P.root)
  unfold branchPathW
  split_ifs with hret
  · set k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    set a := scaleA k
    set s := scaleS δ k
    set r₀ := ordNbr P hd w i
    set v₀ := AH.pivAt P w i
    have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hord := ordNbr_spec P hd w hw hret.1
    have hv0_vis : v₀ ∈ visitedB P w := pivAt_mem_visitedB P w hw i
    set R := branchPathSet P r₀ (visitedB P w) a s
    have hexpand : ∑ z : V, ((s : ℝ)⁻¹ * ∑ p ∈ R,
          if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0) ^ 2 =
        ((s : ℝ)⁻¹) ^ 2 * (∑ p ∈ R, (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2 +
          ∑ p ∈ R, ∑ q ∈ R.erase p,
            if p.getLast? = q.getLast? then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0) := by
      have h1 : ∀ z : V, ((s : ℝ)⁻¹ * ∑ p ∈ R,
            if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0) ^ 2 =
          ((s : ℝ)⁻¹) ^ 2 * ∑ p ∈ R, ∑ q ∈ R,
            if p.getLast? = some z ∧ q.getLast? = some z then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0 := by
        intro z
        rw [mul_pow]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hp : p.getLast? = some z <;> by_cases hq : q.getLast? = some z <;> simp [hp, hq]
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hswap : ∑ p ∈ R, ∑ z : V, ∑ q ∈ R,
            (if p.getLast? = some z ∧ q.getLast? = some z then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0) =
          ∑ p ∈ R, ∑ q ∈ R,
            if p.getLast? = q.getLast? then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hne : p ≠ [] := by
          have := ((mem_branchPathSet P).1 hp).2.1
          intro he; rw [he] at this; simp at this; omega
        obtain ⟨z₀, hz₀⟩ : ∃ z₀, p.getLast? = some z₀ := Option.ne_none_iff_exists'.1
          (by simp [List.getLast?_eq_none_iff, hne])
        rw [hz₀]
        by_cases hq : q.getLast? = some z₀
        · rw [hq, if_pos rfl, Finset.sum_eq_single z₀]
          · simp
          · intro z _ hzz; simp [hzz.symm]
          · intro h; exact absurd (mem_univ z₀) h
        · rw [if_neg (fun heq => hq heq.symm)]
          exact Finset.sum_eq_zero fun z _ => by
            by_cases hzz : z₀ = z
            · subst hzz; simp [hq]
            · simp [hzz]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.add_sum_erase R _ hp]
      simp [sq]
    rw [hexpand, mul_add]
    -- Part 1: diagonal `((s : ℝ)⁻¹)^2 * ∑ p ∈ R, d^{-2(|p|-1)} ≤ 2 * d * (d + 1) * d^{-s} / s`
    have hdiag : ((s : ℝ)⁻¹) ^ 2 * ∑ p ∈ R, (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2 ≤
        2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s / (s : ℝ) := by
      have hsum_R : ∑ p ∈ R, (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2 ≤
          ∑ m ∈ Finset.Ico (s - 1) (2 * s), ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by
        have hpart : R ⊆ (Finset.Ico (s - 1) (2 * s)).biUnion
            (fun m => R.filter (fun p => p.length = m + 1)) := by
          intro p hp
          obtain ⟨-, h1, h2, -⟩ := (mem_branchPathSet P).1 hp
          exact mem_biUnion.2 ⟨p.length - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
            mem_filter.2 ⟨hp, by omega⟩⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => sq_nonneg _).trans ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_le_sum fun m _ => ?_
          have hcard : (R.filter (fun p => p.length = m + 1)).card ≤ (d + 1) * d ^ m := by
            have himg : (R.filter (fun p => p.length = m + 1)).image List.reverse ⊆
                (Walks.liveSet P.GS r₀).filter (fun l => l.length = m + 1) := by
              intro l hl
              obtain ⟨p, hp, rfl⟩ := mem_image.1 hl
              obtain ⟨hpR, hlen⟩ := mem_filter.1 hp
              exact mem_filter.2 ⟨(Walks.mem_liveSet P.GS).2 ((mem_branchPathSet P).1 hpR).1,
                by simp [hlen]⟩
            rw [← card_image_of_injective _ List.reverse_injective]
            exact (card_le_card himg).trans
              (card_liveSet_length_le P.GS (by omega) (fun v => P.GS_degree_le v) r₀ m)
          calc ∑ p ∈ R.filter (fun p => p.length = m + 1), (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2
              = ∑ _p ∈ R.filter (fun p => p.length = m + 1), (((d : ℝ)⁻¹) ^ m) ^ 2 := by
                refine Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]; simp
            _ = ((R.filter (fun p => p.length = m + 1)).card : ℝ) * (((d : ℝ)⁻¹) ^ m) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((d + 1) * d ^ m : ℕ) : ℝ) * (((d : ℝ)⁻¹) ^ m) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
            _ = ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ m := by
                push_cast; rw [sq, inv_pow]; field_simp
        · intro m₁ _ m₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          have e1 := (mem_filter.1 h1).2
          have e2 := (mem_filter.1 h2).2
          omega
      have hgeom : ∑ m ∈ Finset.Ico (s - 1) (2 * s), ((d : ℝ)⁻¹) ^ m ≤ 2 * ((d : ℝ)⁻¹) ^ (s - 1) := by
        have h1 : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((d : ℝ)⁻¹) ^ j ≤ 2 := by
          intro N
          have hd2 : (d : ℝ)⁻¹ ≤ 1 / 2 := by
            have : (2 : ℝ) ≤ d := by exact_mod_cast hd
            rw [one_div]; exact inv_anti₀ (by norm_num) this
          calc ∑ j ∈ Finset.range N, ((d : ℝ)⁻¹) ^ j
              ≤ ∑ j ∈ Finset.range N, ((1 / 2 : ℝ)) ^ j :=
                Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hd2 j
            _ ≤ 2 := by
                rw [geom_sum_eq (by norm_num),
                  show ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N by ring]
                have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
                linarith
        have hshift : ∑ m ∈ Finset.Ico (s - 1) (2 * s), ((d : ℝ)⁻¹) ^ m =
            ((d : ℝ)⁻¹) ^ (s - 1) * ∑ j ∈ Finset.range (2 * s - (s - 1)), ((d : ℝ)⁻¹) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
        rw [hshift]
        have := h1 (2 * s - (s - 1))
        nlinarith [show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (s - 1) by positivity]
      have hds : ((d : ℝ)⁻¹) ^ (s - 1) = (d : ℝ) * ((d : ℝ)⁻¹) ^ s := by
        cases hs' : s with
        | zero => omega
        | succ s' => simp [pow_succ', hd0.ne']
      have hs_inv : ((s : ℝ)⁻¹) ^ 2 ≤ (s : ℝ)⁻¹ := by
        rw [sq]
        have : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs1)
        nlinarith [show (0 : ℝ) ≤ (s : ℝ)⁻¹ by positivity]
      have hsum_bd : ∑ p ∈ R, (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2 ≤
          2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s := by
        refine hsum_R.trans ?_
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
        rw [hds] at this; linarith
      calc ((s : ℝ)⁻¹) ^ 2 * ∑ p ∈ R, (((d : ℝ)⁻¹) ^ (p.length - 1)) ^ 2
          ≤ (s : ℝ)⁻¹ * (2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s) :=
            mul_le_mul hs_inv hsum_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s / (s : ℝ) := by ring
    -- Part 2: off-diagonal `((s : ℝ)⁻¹)^2 * ∑_{p ≠ q ∈ R, last p = last q} ≤ 8 * d^2 * Bga * gCyc P v₀`
    have hoff : ((s : ℝ)⁻¹) ^ 2 * ∑ p ∈ R, ∑ q ∈ R.erase p,
          (if p.getLast? = q.getLast? then
            ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
          else 0) ≤ 8 * (d : ℝ) ^ 2 * Bga * gCyc P v₀ := by
      let Pairs : Finset (List V × List V) :=
        (R ×ˢ R).filter (fun pq => pq.1 ≠ pq.2 ∧ pq.1.getLast? = pq.2.getLast?)
      have hPairs_eq : ∑ p ∈ R, ∑ q ∈ R.erase p,
            (if p.getLast? = q.getLast? then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0) =
          ∑ pq ∈ Pairs, ((d : ℝ)⁻¹) ^ (pq.1.length - 1) * ((d : ℝ)⁻¹) ^ (pq.2.length - 1) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]
        have hflt : R.filter (fun q => p ≠ q ∧ p.getLast? = q.getLast?) =
            (R.erase p).filter (fun q => p.getLast? = q.getLast?) := by
          ext q; simp [ne_comm]; tauto
        rw [← hflt, Finset.sum_filter]
      rw [hPairs_eq]
      -- Non-dependent decomposition indicator (no sigma `Fintype`!)
      let g : ∀ (x : V) (π₀ : P.GS.Path v₀ x) (w₁ : V) (cpath : P.GS.Path w₁ x)
          (cut : Fin (4 * s)) (u z : V) (t₁ t₂ : P.GS.Path u z), List V × List V → ℝ :=
        fun x π₀ w₁ cpath cut u z t₁ t₂ pq =>
          if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
              cpath.1.support[cut.1]? = some u ∧
              pq = (π₀.1.support.tail ++ cpath.1.support.take cut.1 ++ t₁.1.support,
                    π₀.1.support.tail ++ (cpath.1.support.drop (cut.1 + 1)).reverse.tail ++ t₂.1.support)
          then ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
            t₁.1.length + t₂.1.length)
          else 0
      have hg_nn : ∀ x π₀ w₁ cpath cut u z t₁ t₂ pq, 0 ≤ g x π₀ w₁ cpath cut u z t₁ t₂ pq :=
        fun _ _ _ _ _ _ _ _ _ _ => by dsimp only [g]; split_ifs <;> positivity
      -- Each `pq ∈ Pairs` is bounded by the nested sum of `g ... pq` (via a witness)
      have hpq_le : ∀ pq ∈ Pairs,
          ((d : ℝ)⁻¹) ^ (pq.1.length - 1) * ((d : ℝ)⁻¹) ^ (pq.2.length - 1) ≤
          ∑ x : V, ∑ π₀ : P.GS.Path v₀ x, ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x,
            ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
              ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
                g x π₀ w₁ cpath cut u z t₁ t₂ pq := by
        intro pq hpq
        obtain ⟨hpqR, hne, hlast⟩ := mem_filter.1 hpq
        obtain ⟨hpR, hqR⟩ := mem_product.1 hpqR
        obtain ⟨hpL, hps1, hps2, hpV⟩ := (mem_branchPathSet P).1 hpR
        obtain ⟨hqL, hqs1, hqs2, hqV⟩ := (mem_branchPathSet P).1 hqR
        have hp_nd : pq.1.Nodup := List.nodup_reverse.1 hpL.2.1
        have hq_nd : pq.2.Nodup := List.nodup_reverse.1 hqL.2.1
        have hp_ch : pq.1.IsChain P.GS.Adj := by
          simpa using (List.isChain_reverse.1 hpL.2.2).imp (fun _ _ h => h.symm)
        have hq_ch : pq.2.IsChain P.GS.Adj := by
          simpa using (List.isChain_reverse.1 hqL.2.2).imp (fun _ _ h => h.symm)
        have hp_hd : pq.1.head? = some r₀ := by rw [← List.getLast?_reverse]; exact hpL.1
        have hq_hd : pq.2.head? = some r₀ := by rw [← List.getLast?_reverse]; exact hqL.1
        have hp_ne : pq.1 ≠ [] := by intro h; rw [h] at hp_hd; simp at hp_hd
        obtain ⟨z, hz⟩ : ∃ z, pq.1.getLast? = some z := Option.ne_none_iff_exists'.1
          (by simp [List.getLast?_eq_none_iff, hp_ne])
        obtain ⟨x, w₁, u, pre, cpath, cut, t₁, t₂, hpre, hpre_hd, hpre_last, hadj_xw, hc2, hcut,
          hclen, hcu, hp_eq, hq_eq, hlen_eq⟩ :=
          list_pair_lcp_meet P.GS hp_nd hq_nd hp_ch hq_ch hp_hd hq_hd hz (hlast.symm.trans hz) hne
        have hv0_not_pre : v₀ ∉ pre := fun hm => (hpV v₀ (hpre.subset hm)).1 hv0_vis
        have hpre_nd : pre.Nodup := hp_nd.sublist hpre.sublist
        have hpre_ch : pre.IsChain P.GS.Adj := hp_ch.prefix hpre
        have hpre_ne : pre ≠ [] := by intro h; rw [h] at hpre_hd; simp at hpre_hd
        have hv0pre_ch : (v₀ :: pre).IsChain P.GS.Adj := by
          rcases pre with _ | ⟨a₁, pre'⟩
          · exact absurd rfl hpre_ne
          · simp only [List.head?_cons, Option.some.injEq] at hpre_hd
            subst a₁
            exact List.isChain_cons_cons.2 ⟨hord.2.2.2.2.1, hpre_ch⟩
        obtain ⟨π₀, hπ_supp, hπ_len⟩ := path_of_chain P.GS (v₀ :: pre) v₀ x
          (List.nodup_cons.2 ⟨hv0_not_pre, hpre_nd⟩) hv0pre_ch rfl
          (by rw [List.getLast?_cons_of_ne_nil hpre_ne]; exact hpre_last)
        have hcut_4s : cut < 4 * s := by omega
        have hπ1 : 1 ≤ π₀.1.length := by
          have := List.length_pos_of_ne_nil hpre_ne
          simp only [List.length_cons] at hπ_len; omega
        have hpre_eq : π₀.1.length - 1 = pre.length - 1 := by
          simp only [List.length_cons] at hπ_len; omega
        have hpq_rec : pq = (π₀.1.support.tail ++ cpath.1.support.take cut ++ t₁.1.support,
            π₀.1.support.tail ++ (cpath.1.support.drop (cut + 1)).reverse.tail ++ t₂.1.support) := by
          rw [hπ_supp, List.tail_cons]; exact Prod.ext hp_eq hq_eq
        have hval : ((d : ℝ)⁻¹) ^ (pq.1.length - 1) * ((d : ℝ)⁻¹) ^ (pq.2.length - 1) =
            g x π₀ w₁ cpath ⟨cut, hcut_4s⟩ u z t₁ t₂ pq := by
          dsimp only [g]
          rw [if_pos ⟨hπ1, hadj_xw, hc2, hcu, hpq_rec⟩, ← pow_add, hlen_eq, hpre_eq]
        rw [hval]
        refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ π₀ : P.GS.Path v₀ x,
          ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x, ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
            ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z, g x π₀ w₁ cpath cut u z t₁ t₂ pq)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ x))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ π₀))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ w₁))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ cpath))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ ⟨cut, hcut_4s⟩))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ z))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
          Finset.sum_nonneg fun _ _ => hg_nn ..) (mem_univ t₁))
        exact Finset.single_le_sum (f := fun t₂ => g x π₀ w₁ cpath ⟨cut, hcut_4s⟩ u z t₁ t₂ pq)
          (fun _ _ => hg_nn ..) (mem_univ t₂)
      -- Swap `∑ pq ∈ Pairs` all the way inside and collapse it (at most one matching `pq`!)
      have hle_nested : ∑ pq ∈ Pairs,
            ((d : ℝ)⁻¹) ^ (pq.1.length - 1) * ((d : ℝ)⁻¹) ^ (pq.2.length - 1) ≤
          ∑ x : V, ∑ π₀ : P.GS.Path v₀ x, ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ x,
            ∑ cut : Fin (4 * s), ∑ u : V, ∑ z : V,
              ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
                if 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
                    cpath.1.support[cut.1]? = some u then
                  ((d : ℝ)⁻¹) ^ (2 * (π₀.1.length - 1) + (cpath.1.length + 1) +
                    t₁.1.length + t₂.1.length)
                else 0 := by
        refine (Finset.sum_le_sum hpq_le).trans ?_
        refine sum_comm_le fun x _ => sum_comm_le fun π₀ _ => sum_comm_le fun w₁ _ =>
          sum_comm_le fun cpath _ => sum_comm_le fun cut _ => sum_comm_le fun u _ =>
            sum_comm_le fun z _ => sum_comm_le fun t₁ _ => sum_comm_le fun t₂ _ => ?_
        set target : List V × List V :=
          (π₀.1.support.tail ++ cpath.1.support.take cut.1 ++ t₁.1.support,
           π₀.1.support.tail ++ (cpath.1.support.drop (cut.1 + 1)).reverse.tail ++ t₂.1.support)
        by_cases hcond : 1 ≤ π₀.1.length ∧ P.GS.Adj x w₁ ∧ 2 ≤ cpath.1.length ∧
            cpath.1.support[cut.1]? = some u
        · rw [if_pos hcond]
          by_cases ht : target ∈ Pairs
          · rw [Finset.sum_eq_single target]
            · dsimp only [g]; rw [if_pos ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, rfl⟩]
            · intro pq _ hne; dsimp only [g]; rw [if_neg (fun hc => hne hc.2.2.2.2)]
            · intro h; exact absurd ht h
          · refine le_of_eq_of_le (Finset.sum_eq_zero fun pq hpq => ?_) (by positivity)
            dsimp only [g]
            rw [if_neg]; intro hc
            have hteq : pq = target := hc.2.2.2.2
            exact ht (hteq ▸ hpq)
        · rw [if_neg hcond]
          exact le_of_eq (Finset.sum_eq_zero fun pq _ => by
            dsimp only [g]
            rw [if_neg]; intro hc; exact hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩)
      -- Evaluate the nested sum via `y7_same_row_valid_bd`
      have hcomb := hle_nested.trans (y7_same_row_valid_bd P hd v₀ s hBga)
      have hs_inv2 : ((s : ℝ)⁻¹) ^ 2 * (8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga * gCyc P v₀) =
          (s : ℝ)⁻¹ * (8 * (d : ℝ) ^ 2 * Bga * gCyc P v₀) := by
        rw [sq]; field_simp [hs0.ne']
      have hs_le1 : (s : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hs1)
      calc ((s : ℝ)⁻¹) ^ 2 * _
          ≤ ((s : ℝ)⁻¹) ^ 2 * (8 * (s : ℝ) * (d : ℝ) ^ 2 * Bga * gCyc P v₀) :=
            mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
        _ = (s : ℝ)⁻¹ * (8 * (d : ℝ) ^ 2 * Bga * gCyc P v₀) := hs_inv2
        _ ≤ 1 * (8 * (d : ℝ) ^ 2 * Bga * gCyc P v₀) :=
            mul_le_mul_of_nonneg_right hs_le1 (mul_nonneg (by positivity) (gCyc_nonneg P v₀))
        _ = 8 * (d : ℝ) ^ 2 * Bga * gCyc P v₀ := one_mul _
    linarith
  · simp

/-! ### Bare-walk slot execution & distinct-row bound of (Y7) -/

/-- Run the bare walk from `bs` along a deterministic slot sequence `γ : List (Fin d)`. -/
def bareRunSlots (bs : BareState V) : List (Fin d) → Option (BareState V)
  | [] => some bs
  | s :: rest =>
    match P.slots bs.cur bs.pred s with
    | none => none
    | some u =>
      if u ∈ P.S ∧ u ∉ bs.visited then bareRunSlots ⟨insert u bs.visited, u, some bs.cur⟩ rest
      else none

lemma bareRunSlots_append : ∀ (γ₁ γ₂ : List (Fin d)) (bs : BareState V),
    bareRunSlots P bs (γ₁ ++ γ₂) = (bareRunSlots P bs γ₁).bind (fun bs' => bareRunSlots P bs' γ₂)
  | [], _, _ => rfl
  | s :: rest, γ₂, bs => by
    simp only [List.cons_append, bareRunSlots]
    cases P.slots bs.cur bs.pred s with
    | none => rfl
    | some u =>
      dsimp only
      split_ifs
      · exact bareRunSlots_append rest γ₂ _
      · rfl

/-- If `w'` extends `w₀` with slots `γ`, then `P.bareRun (wpre w' (t₀ + |γ|)) = bareRunSlots bs₀ γ`. -/
lemma bareRun_wpre_eq_bareRunSlots : ∀ {t₀ K : ℕ} (w₀ : Word d t₀) (w' : Word d (t₀ + K))
    (γ : List (Fin d)) (hγ : γ.length ≤ K) {bs₀ : BareState V},
    P.bareRun w₀ = some bs₀ → extHasSlots w₀ w' γ →
    P.bareRun (SCGreen.wpre w' (t₀ + γ.length) (by omega)) = bareRunSlots P bs₀ γ := by
  intro t₀ K w₀ w' γ
  induction γ using List.reverseRecOn with
  | nil =>
    intro hγ bs₀ hb₀ ⟨hpre, _⟩
    simp only [List.length_nil, Nat.add_zero, bareRunSlots]
    rw [bareRun_wpre_congr P w' rfl _ (Nat.le_add_right t₀ K), hpre, hb₀]
  | append_singleton γ' s ih =>
    intro hγ bs₀ hb₀ ⟨hpre, hsl⟩
    have hγ' : γ'.length ≤ K := by simp at hγ; omega
    have hsl' : extHasSlots w₀ w' γ' := ⟨hpre, fun r hr hrK => by
      have h1 := hsl r (by simp; omega) hrK
      simpa [List.getElem_append_left hr] using h1⟩
    have hprev := ih hγ' hb₀ hsl'
    have hlt : t₀ + γ'.length < t₀ + K := by simp at hγ; omega
    have hsucc := wpre_succ w' ⟨t₀ + γ'.length, hlt⟩
    have hlen_eq : t₀ + (γ' ++ [s]).length = (t₀ + γ'.length) + 1 := by simp; omega
    rw [bareRun_wpre_congr P w' hlen_eq (by omega) hlt, hsucc, P.bareRun_ext, hprev,
      bareRunSlots_append]
    have hs_eq : (AH.letterAt w' ⟨t₀ + γ'.length, hlt⟩).1 (AH.letterAt w' ⟨t₀ + γ'.length, hlt⟩).2 = s := by
      have h1 := hsl γ'.length (by simp) (by simp at hγ; omega)
      simpa using h1
    cases hbr : bareRunSlots P bs₀ γ' with
    | none => rfl
    | some bs' =>
      simp only [Option.bind_some, bareRunSlots, DirectedProblem.bareStep, hs_eq]
      rfl

lemma bareLast_eq_barePath_of_isSome {m : ℕ} (u : Word d m) {bs : BareState V}
    (hu : P.bareRun u = some bs) : SCGreen.bareLast P u = SCGreen.barePath P u := by
  cases m with
  | zero => rfl
  | succ m' => simp [SCGreen.bareLast, hu]

/-- If `w'` is bare-live at `T - 1` (`some bs`) and bare-dead at `T` (`1 ≤ T ≤ N`), then
`SCGreen.bareFail P w' = some (T, _)` and `(SCGreen.bareLast P w').head? = some bs.cur`. -/
lemma bareFail_and_last_of_first_dead : ∀ {N : ℕ} (w' : Word d N) {T : ℕ} (hT1 : 1 ≤ T)
    (hTN : T ≤ N) {bs : BareState V},
    P.bareRun (SCGreen.wpre w' (T - 1) (by omega)) = some bs →
    P.bareRun (SCGreen.wpre w' T hTN) = none →
    (∃ I, SCGreen.bareFail P w' = some (T, I)) ∧ (SCGreen.bareLast P w').head? = some bs.cur
  | 0, _, T, hT1, hTN, _, _, _ => by omega
  | N + 1, w', T, hT1, hTN, bs, hlive, hdead => by
    rcases Nat.eq_or_lt_of_le hTN with rfl | hlt
    · -- `T = N + 1`: `Fin.tail w'` is bare-live (`some bs`), `w'` is bare-dead
      have htail : P.bareRun (Fin.tail w') = some bs := by
        rw [← wpre_last w', bareRun_wpre_congr P w' (show N = N + 1 - 1 by omega) (Nat.le_succ N) (by omega)]
        exact hlive
      have hw_none : P.bareRun w' = none := by rwa [wpre_self] at hdead
      have hbf_none : ∀ {m : ℕ} (u : Word d m), (P.bareRun u).isSome = true →
          SCGreen.bareFail P u = none := by
        intro m
        induction m with
        | zero => intro u _; rfl
        | succ m ih =>
          intro u hu
          have htu : (P.bareRun (Fin.tail u)).isSome = true := by
            have := (Fin.cons_self_tail u).symm
            rw [this] at hu; exact P.bareLive_closed m (Fin.tail u) (u 0) hu
          obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.1 htu
          obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.1 hu
          have hstep : P.bareStep bs0 (u 0) = some bs1 := by
            have h1 : P.bareRun u = (P.bareRun (Fin.tail u)).bind (fun b => P.bareStep b (u 0)) := rfl
            rw [hbs0, Option.bind_some] at h1; exact h1.symm.trans hbs1
          simp [SCGreen.bareFail, ih (Fin.tail u) htu, hbs0, hstep]
      have hft_bf : SCGreen.bareFail P (Fin.tail w') = none := hbf_none _ (by simp [htail])
      have hstep_none : P.bareStep bs (w' 0) = none := by
        have h1 : P.bareRun w' = (P.bareRun (Fin.tail w')).bind (fun b => P.bareStep b (w' 0)) := rfl
        rw [htail, Option.bind_some] at h1; exact h1.symm.trans hw_none
      refine ⟨⟨SCGreen.repIdx P bs (SCGreen.barePath P (Fin.tail w')) (w' 0), ?_⟩, ?_⟩
      · simp [SCGreen.bareFail, hft_bf, htail, hstep_none]
      · simp only [SCGreen.bareLast, hw_none, bareLast_eq_barePath_of_isSome P (Fin.tail w') htail]
        exact (SCGreen.bare_path_mass_spec P (Fin.tail w') bs htail).2.2.1
    · -- `T ≤ N`: apply IH to `Fin.tail w'`
      have hTN' : T ≤ N := Nat.lt_succ_iff.1 hlt
      have hlive' : P.bareRun (SCGreen.wpre (Fin.tail w') (T - 1) (by omega)) = some bs := by
        rw [← wpre_castSucc w' ⟨T - 1, by omega⟩]
        exact hlive
      have hdead' : P.bareRun (SCGreen.wpre (Fin.tail w') T hTN') = none := by
        rcases Nat.eq_or_lt_of_le hTN' with rfl | hTlt
        · rw [wpre_self, ← wpre_last w']; exact hdead
        · rw [← wpre_castSucc w' ⟨T, hTlt⟩]; exact hdead
      obtain ⟨⟨I, hbf⟩, hbl⟩ := bareFail_and_last_of_first_dead (Fin.tail w') hT1 hTN' hlive' hdead'
      have htail_dead : P.bareRun (Fin.tail w') = none := by
        by_contra hne
        obtain ⟨bsN, hbsN⟩ := Option.ne_none_iff_exists'.1 hne
        have hTlive := bareRun_wpre_isSome P (Fin.tail w') (by simp [DirectedProblem.bareLiveP, hbsN]) T hTN'
        have : (P.bareRun (SCGreen.wpre (Fin.tail w') T hTN')).isSome = true := hTlive
        rw [hdead'] at this; simp at this
      have hw_dead : P.bareRun w' = none := by
        show (P.bareRun (Fin.tail w')).bind (fun b => P.bareStep b (w' 0)) = none
        rw [htail_dead]; rfl
      refine ⟨⟨I, ?_⟩, ?_⟩
      · simp [SCGreen.bareFail, hbf]
      · simp [SCGreen.bareLast, hw_dead, hbl]

/-- Vertex trace of `bareRunSlots` along a slot list `γ` (recording each newly entered vertex). -/
def bareRunTrace (bs : BareState V) : List (Fin d) → List V
  | [] => []
  | s :: rest =>
    match P.slots bs.cur bs.pred s with
    | none => []
    | some u =>
      if u ∈ P.S ∧ u ∉ bs.visited then
        u :: bareRunTrace ⟨insert u bs.visited, u, some bs.cur⟩ rest
      else []

/-- Target vertex attempted at the last slot of a nonempty `γ` (after running `γ.dropLast`). -/
def bareFailTarget (bs : BareState V) (γ : List (Fin d)) : Option V :=
  match γ.getLast? with
  | none => none
  | some s =>
    match bareRunSlots P bs γ.dropLast with
    | none => none
    | some bs' => P.slots bs'.cur bs'.pred s

/-- Converting a bare-live simple vertex list `mid` starting from slot `s₀` of `bs₀` plus a
terminal bad vertex `v_bad ∈ bs₀.visited` into a slot sequence `γ` of length `mid.length + 1`
that stays live through `mid` (tracing `mid`), fails at step `mid.length + 1` (targeting `v_bad`),
and satisfies `bs_end.cur = v_last`. -/
lemma exists_slot_path_from_mid {bs₀ : BareState V} (hcv₀ : bs₀.cur ∈ bs₀.visited)
    {mid : List V} (hmid_len : 2 ≤ mid.length) (hmid_nd : mid.Nodup)
    (hmid_ch : mid.IsChain P.GS.Adj)
    (hmid_S : ∀ x ∈ mid, x ∈ P.S ∧ x ∉ bs₀.visited)
    {r₀ : V} (hr₀ : mid.head? = some r₀) {s₀ : Fin d} (hs₀ : P.slots bs₀.cur bs₀.pred s₀ = some r₀)
    {v_last v_bad : V} (hlast : mid.getLast? = some v_last)
    (hadj_bad : P.G.Adj v_last v_bad) (hv_bad_S : v_bad ∈ P.S) (hv_bad_vis : v_bad ∈ bs₀.visited) :
    ∃ (γ : List (Fin d)) (bs_end : BareState V),
      γ.length = mid.length + 1 ∧
      bareRunSlots P bs₀ γ.dropLast = some bs_end ∧
      bareRunTrace P bs₀ γ.dropLast = mid ∧
      bareFailTarget P bs₀ γ = some v_bad ∧
      bs_end.cur = v_last ∧
      bareRunSlots P bs₀ γ = none := by
  -- Helper: trace any simple tail `rest` starting from a state `bs`
  have htrace : ∀ (rest : List V) (bs : BareState V),
      (bs.pred = none → bs.cur = P.root) →
      (∀ x, bs.pred = some x → P.G.Adj bs.cur x ∧ x ∈ bs.visited) →
      bs.cur ∈ bs.visited →
      rest.Nodup → (bs.cur :: rest).IsChain P.GS.Adj →
      (∀ x ∈ rest, x ∈ P.S ∧ x ∉ bs.visited) →
      ∃ (γ : List (Fin d)) (bs_end : BareState V),
        γ.length = rest.length ∧
        bareRunSlots P bs γ = some bs_end ∧
        bareRunTrace P bs γ = rest ∧
        bs_end.cur = (bs.cur :: rest).getLast (List.cons_ne_nil _ _) ∧
        (∀ x, bs_end.pred = some x → P.G.Adj bs_end.cur x ∧ (rest ≠ [] → x ∈ bs.cur :: rest)) ∧
        (rest ≠ [] → bs_end.pred ≠ none) ∧
        bs.visited ⊆ bs_end.visited := by
    intro rest
    induction rest with
    | nil =>
      intro bs hp0 hp1 hcv _ _ _
      exact ⟨[], bs, rfl, rfl, rfl, rfl, fun x hx => ⟨(hp1 x hx).1, fun h => absurd rfl h⟩,
        fun h => absurd rfl h, subset_refl _⟩
    | cons u rest' ih =>
      intro bs hp0 hp1 hcv hnd hch hS
      obtain ⟨hadj, hch'⟩ := List.isChain_cons_cons.1 hch
      obtain ⟨huS, huV⟩ := hS u (List.mem_cons_self ..)
      have hupred : bs.pred ≠ some u := fun hp => huV (hp1 u hp).2
      obtain ⟨s, hs⟩ := P.slot_cover bs.cur bs.pred u huS hadj.1 hupred hp0 (fun x hx => (hp1 x hx).1)
      let bs₁ : BareState V := ⟨insert u bs.visited, u, some bs.cur⟩
      have hstep : bareRunSlots P bs [s] = some bs₁ := by
        simp [bareRunSlots, hs, huS, huV, bs₁]
      obtain ⟨hnu, hnd'⟩ := List.nodup_cons.1 hnd
      obtain ⟨γ', bs_end, hlen', hrun', htr', hcur', hpr', hpn', hsub'⟩ :=
        ih bs₁ (fun h => by cases h)
          (fun x hx => by cases Option.some.inj hx; exact ⟨hadj.1.symm, mem_insert_of_mem hcv⟩)
          (mem_insert_self _ _) hnd' hch' (fun x hx =>
            ⟨(hS x (List.mem_cons_of_mem _ hx)).1,
              fun hm => by
                rcases mem_insert.1 hm with rfl | hm'
                · exact hnu hx
                · exact (hS x (List.mem_cons_of_mem _ hx)).2 hm'⟩)
      refine ⟨s :: γ', bs_end, by simp [hlen'], ?_, ?_, ?_, ?_, ?_,
        (subset_insert u bs.visited).trans hsub'⟩
      · have : s :: γ' = [s] ++ γ' := rfl
        rw [this, bareRunSlots_append, hstep, Option.bind_some]; exact hrun'
      · simp [bareRunTrace, hs, huS, huV, bs₁, htr']
      · rw [List.getLast_cons (List.cons_ne_nil u rest')]; exact hcur'
      · intro x hx
        cases rest' with
        | nil =>
          have hγ0 : γ' = [] := List.length_eq_zero_iff.1 hlen'
          subst hγ0
          simp only [bareRunSlots, Option.some.injEq] at hrun'
          subst hrun'
          cases Option.some.inj hx
          exact ⟨hadj.1.symm, fun _ => List.mem_cons_self ..⟩
        | cons u' rest'' =>
          have hne' : u' :: rest'' ≠ [] := List.cons_ne_nil _ _
          obtain ⟨h1, h2⟩ := hpr' x hx
          exact ⟨h1, fun _ => List.mem_cons_of_mem _ (h2 hne')⟩
      · intro _
        cases rest' with
        | nil =>
          have hγ0 : γ' = [] := List.length_eq_zero_iff.1 hlen'
          subst hγ0
          simp only [bareRunSlots, Option.some.injEq] at hrun'
          subst hrun'
          simp [bs₁]
        | cons u' rest'' => exact hpn' (List.cons_ne_nil _ _)
  rcases mid with _ | ⟨a, rest⟩; · simp at hr₀
  simp only [List.head?_cons, Option.some.injEq] at hr₀
  subst a
  have hrest_ne : rest ≠ [] := by intro h; rw [h] at hmid_len; simp at hmid_len
  obtain ⟨hrS, hrV⟩ := hmid_S r₀ (List.mem_cons_self ..)
  let bs₁ : BareState V := ⟨insert r₀ bs₀.visited, r₀, some bs₀.cur⟩
  have hstep₀ : bareRunSlots P bs₀ [s₀] = some bs₁ := by
    simp [bareRunSlots, hs₀, hrS, hrV, bs₁]
  have hadj₀ : P.G.Adj bs₀.cur r₀ := (P.slot_adj _ _ _ _ hs₀).1
  obtain ⟨hr_not_rest, hrest_nd⟩ := List.nodup_cons.1 hmid_nd
  obtain ⟨γ', bs_end, hlen', hrun', htr', hcur', hpr', hpn', hsub'⟩ :=
    htrace rest bs₁ (fun h => by cases h)
      (fun x hx => by cases Option.some.inj hx; exact ⟨hadj₀.symm, mem_insert_of_mem hcv₀⟩)
      (mem_insert_self _ _) hrest_nd hmid_ch (fun x hx =>
        ⟨(hmid_S x (List.mem_cons_of_mem _ hx)).1,
          fun hm => by
            rcases mem_insert.1 hm with rfl | hm'
            · exact hr_not_rest hx
            · exact (hmid_S x (List.mem_cons_of_mem _ hx)).2 hm'⟩)
  have hcur_eq : bs_end.cur = v_last := by
    rw [hcur']
    have h1 : (r₀ :: rest).getLast? = some ((r₀ :: rest).getLast (List.cons_ne_nil _ _)) :=
      List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
    exact Option.some.inj (h1.symm.trans hlast)
  -- Since `rest ≠ []`, `bs_end.pred = some prev` with `prev ∈ r₀ :: rest`, so `prev ∉ bs₀.visited`,
  -- hence `bs_end.pred ≠ some v_bad`!
  have hne_pred : bs_end.pred ≠ some v_bad := by
    intro hp
    have hmem := (hpr' v_bad hp).2 hrest_ne
    exact (hmid_S v_bad hmem).2 hv_bad_vis
  obtain ⟨s_bad, hs_bad⟩ := P.slot_cover bs_end.cur bs_end.pred v_bad hv_bad_S
    (hcur_eq ▸ hadj_bad) hne_pred (fun h => absurd h (hpn' hrest_ne))
    (fun x hx => (hpr' x hx).1)
  let γ_live : List (Fin d) := s₀ :: γ'
  let γ : List (Fin d) := γ_live ++ [s_bad]
  have hlive_run : bareRunSlots P bs₀ γ_live = some bs_end := by
    have : γ_live = [s₀] ++ γ' := rfl
    rw [this, bareRunSlots_append, hstep₀, Option.bind_some]; exact hrun'
  have hlive_tr : bareRunTrace P bs₀ γ_live = r₀ :: rest := by
    simp [γ_live, bareRunTrace, hs₀, hrS, hrV, bs₁, htr']
  have hv_bad_end : v_bad ∈ bs_end.visited := hsub' (mem_insert_of_mem hv_bad_vis)
  refine ⟨γ, bs_end, by simp [γ, γ_live, hlen'], ?_, ?_, ?_, hcur_eq, ?_⟩
  · simpa [γ] using hlive_run
  · simpa [γ] using hlive_tr
  · simp [bareFailTarget, γ, hlive_run, hs_bad]
  · rw [show γ = γ_live ++ [s_bad] from rfl, bareRunSlots_append, hlive_run, Option.bind_some]
    simp [bareRunSlots, hs_bad, hv_bad_end]

/-- Finding the first meeting point of two nodup chains `p, q` ending at the same vertex `z`. -/
lemma list_pair_first_meet (G : SimpleGraph V) {r₁ r₂ z : V} {p q : List V}
    (hp_nd : p.Nodup) (hq_nd : q.Nodup) (hp_ch : p.IsChain G.Adj) (hq_ch : q.IsChain G.Adj)
    (hp_hd : p.head? = some r₁) (hq_hd : q.head? = some r₂)
    (hp_last : p.getLast? = some z) (hq_last : q.getLast? = some z) :
    ∃ (a b : ℕ) (u : V) (mid : List V) (t₁ t₂ : G.Path u z),
      a < p.length ∧ b < q.length ∧ mid = p.take a ++ u :: (q.take b).reverse ∧
      mid.length = a + b + 1 ∧ mid.Nodup ∧ mid.IsChain G.Adj ∧
      mid.head? = some r₁ ∧ mid.getLast? = some r₂ ∧
      (∀ x ∈ mid, x ∈ p ∨ x ∈ q) ∧
      mid[a]? = some u ∧
      p = mid.take a ++ t₁.1.support ∧
      q = (mid.drop (a + 1)).reverse ++ t₂.1.support ∧
      (p.length - 1) + (q.length - 1) = (mid.length - 1) + t₁.1.length + t₂.1.length := by
  classical
  have hz_p : z ∈ p := List.mem_of_getLast? hp_last
  have hz_q : z ∈ q := List.mem_of_getLast? hq_last
  have hex : ∃ a : ℕ, ∃ ha : a < p.length, p[a] ∈ q := by
    obtain ⟨a, ha, haz⟩ := List.getElem_of_mem hz_p
    exact ⟨a, ha, haz ▸ hz_q⟩
  let a := Nat.find hex
  obtain ⟨ha_lt, ha_mem⟩ := Nat.find_spec hex
  set u := p[a] with hu_def
  have hmin : ∀ j < a, ∀ y, p[j]? = some y → y ∉ q := by
    intro j hj y hy
    have hjlt : j < p.length := by omega
    have : p[j] = y := Option.some.inj (by rw [← List.getElem?_eq_getElem hjlt]; exact hy)
    rw [← this]
    intro hm; exact Nat.find_min hex hj ⟨hjlt, hm⟩
  obtain ⟨b, hb_lt, hbu⟩ := List.getElem_of_mem ha_mem
  let L₁ := p.take a
  let R₁ := p.drop a
  let L₂ := q.take b
  let R₂ := q.drop b
  have hL1_len : L₁.length = a := List.length_take_of_le (le_of_lt ha_lt)
  have hL2_len : L₂.length = b := List.length_take_of_le (le_of_lt hb_lt)
  have hR1_hd : R₁.head? = some u := by rw [List.head?_drop, List.getElem?_eq_getElem ha_lt]
  have hR2_hd : R₂.head? = some u := by rw [List.head?_drop, List.getElem?_eq_getElem hb_lt, hbu]
  have hR1_last : R₁.getLast? = some z := by
    have hne : R₁ ≠ [] := by intro h; rw [h] at hR1_hd; simp at hR1_hd
    rw [← hp_last, ← List.take_append_drop a p, List.getLast?_append_of_ne_nil _ hne]
  have hR2_last : R₂.getLast? = some z := by
    have hne : R₂ ≠ [] := by intro h; rw [h] at hR2_hd; simp at hR2_hd
    rw [← hq_last, ← List.take_append_drop b q, List.getLast?_append_of_ne_nil _ hne]
  obtain ⟨t₁, ht1_supp, ht1_len⟩ := path_of_chain G R₁ u z
    (hp_nd.sublist (List.drop_sublist a p)) (hp_ch.drop a) hR1_hd hR1_last
  obtain ⟨t₂, ht2_supp, ht2_len⟩ := path_of_chain G R₂ u z
    (hq_nd.sublist (List.drop_sublist b q)) (hq_ch.drop b) hR2_hd hR2_last
  let mid := L₁ ++ u :: L₂.reverse
  have hL1u : L₁ ++ [u] = p.take (a + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem ha_lt]; rfl
  have hL2u : L₂ ++ [u] = q.take (b + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hb_lt, hbu]; rfl
  have hmid_eq : mid = (L₁ ++ [u]) ++ L₂.reverse := by simp [mid, List.append_assoc]
  have hdisj : ∀ y ∈ L₁, y ∉ q := by
    intro y hy
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hja : j < a := by omega
    have hget : p[j]? = some y := by
      rw [List.getElem?_eq_getElem (by omega), ← hjy]; exact congrArg some List.getElem_take.symm
    exact hmin j hja y hget
  have hu_not_L2 : u ∉ L₂ := by
    intro hm
    have hnd2 : (L₂ ++ [u]).Nodup := hL2u ▸ hq_nd.sublist (List.take_sublist _ _)
    rw [List.nodup_append] at hnd2
    exact hnd2.2.2 u hm u (List.mem_singleton_self _) rfl
  have hmid_nd : mid.Nodup := by
    rw [hmid_eq, List.nodup_append]
    refine ⟨hL1u ▸ hp_nd.sublist (List.take_sublist _ _),
      List.nodup_reverse.2 (hq_nd.sublist (List.take_sublist _ _)), fun y hy1 y' hy2 heq => ?_⟩
    subst heq
    rw [List.mem_reverse] at hy2
    rcases List.mem_append.1 hy1 with h1 | h2
    · exact hdisj y h1 (List.mem_of_mem_take hy2)
    · rw [List.mem_singleton.1 h2] at hy2; exact hu_not_L2 hy2
  have hmid_ch : mid.IsChain G.Adj := by
    have hch1 : (L₁ ++ [u]).IsChain G.Adj := hL1u ▸ hp_ch.take (a + 1)
    have hch2 : (u :: L₂.reverse).IsChain G.Adj := by
      have hrev : (L₂ ++ [u]).reverse = u :: L₂.reverse := by simp
      rw [← hrev, List.isChain_reverse]
      have h2 : (L₂ ++ [u]).IsChain G.Adj := hL2u ▸ hq_ch.take (b + 1)
      exact h2.imp (fun _ _ h => h.symm)
    exact isChain_append_overlap L₁ u L₂.reverse hch1 hch2
  have hmid_hd : mid.head? = some r₁ := by
    rw [hmid_eq, List.head?_append, hL1u]
    cases p with
    | nil => simp at hp_hd
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hp_hd
      subst hp_hd; simp
  have hmid_last : mid.getLast? = some r₂ := by
    have hne : u :: L₂.reverse ≠ [] := List.cons_ne_nil _ _
    rw [show mid = L₁ ++ (u :: L₂.reverse) from rfl, List.getLast?_append_of_ne_nil _ hne]
    have hrev : (L₂ ++ [u]).reverse = u :: L₂.reverse := by simp
    rw [← hrev, List.getLast?_reverse, hL2u]
    cases q with
    | nil => simp at hq_hd
    | cons x xs => simpa using hq_hd
  have hmid_mem : ∀ x ∈ mid, x ∈ p ∨ x ∈ q := by
    intro x hx
    rw [hmid_eq] at hx
    rcases List.mem_append.1 hx with h1 | h2
    · exact Or.inl (List.mem_of_mem_take (hL1u ▸ h1))
    · exact Or.inr (List.mem_of_mem_take (List.mem_reverse.1 h2))
  have hmid_take : mid.take a = L₁ := by simp [mid, hL1_len]
  have hmid_drop : (mid.drop (a + 1)).reverse = L₂ := by
    rw [hmid_eq, List.drop_left' (by simp [hL1_len]), List.reverse_reverse]
  have hmid_get : mid[a]? = some u := by simp [mid, hL1_len]
  have hlen_p : p.length = a + R₁.length := by
    have := congrArg List.length (List.take_append_drop a p)
    rw [List.length_append, hL1_len] at this; exact this.symm
  have hlen_q : q.length = b + R₂.length := by
    have := congrArg List.length (List.take_append_drop b q)
    rw [List.length_append, hL2_len] at this; exact this.symm
  refine ⟨a, b, u, mid, t₁, t₂, ha_lt, hb_lt, rfl, by simp [mid, hL1_len, hL2_len]; omega,
    hmid_nd, hmid_ch, hmid_hd, hmid_last, hmid_mem, hmid_get,
    by rw [hmid_take, ht1_supp]; exact (List.take_append_drop a p).symm,
    by rw [hmid_drop, ht2_supp]; exact (List.take_append_drop b q).symm, ?_⟩
  have hmid_len : mid.length = a + b + 1 := by simp [mid, hL1_len, hL2_len]; omega
  omega

/-- Comparable scales: if `a₁ / M ≤ a₂` and `a₂ ≤ M * a₁` with `M ^ δ ≤ 2` (`0 < δ`, `M ≥ 1`),
then `scaleS δ k₂ ≤ 4 * scaleS δ k₁`. -/
lemma scaleS_comparable {δ : ℝ} (hδ : 0 < δ) {k₁ k₂ : ℕ} {M : ℝ} (hM1 : 1 ≤ M)
    (hMδ : M ^ δ ≤ 2) (h12 : scaleA k₁ / M ≤ scaleA k₂) :
    scaleS δ k₂ ≤ 4 * scaleS δ k₁ := by
  have ha1 : 0 < scaleA k₁ := scaleA_pos k₁
  have ha2 : 0 < scaleA k₂ := scaleA_pos k₂
  have hb1 := scaleS_bounds hδ k₁
  have hb2 := scaleS_bounds hδ k₂
  have hpow : (scaleA k₂) ^ (-δ) ≤ 2 * (scaleA k₁) ^ (-δ) := by
    rw [Real.rpow_neg ha2.le, Real.rpow_neg ha1.le]
    have hdiv : (scaleA k₁ / M) ^ δ ≤ (scaleA k₂) ^ δ :=
      Real.rpow_le_rpow (by positivity) h12 hδ.le
    rw [Real.div_rpow ha1.le (by linarith)] at hdiv
    have hinv : ((scaleA k₂) ^ δ)⁻¹ ≤ ((scaleA k₁) ^ δ / M ^ δ)⁻¹ :=
      inv_anti₀ (by positivity) hdiv
    rw [inv_div, div_eq_mul_inv] at hinv
    exact hinv.trans (mul_le_mul_of_nonneg_right hMδ (by positivity))
  have hreal : (scaleS δ k₂ : ℝ) ≤ 4 * (scaleS δ k₁ : ℝ) := by linarith
  exact_mod_cast hreal

open Classical in
/-- The (Y7) distinct-row failure reward at departure `i` read at horizon `N = P.S.card`
(`static.md:182–183`): `(s_i)⁻¹` if the bare walk is bare-live at `i` with `0 < |y(v_i)| < a₀`,
fails at time `T` with `i < T ≤ i + 10 * s_i`, and the last bare-live vertex `x_*` has
`a_i / 64 ≤ |y(x_*)| ≤ 64 * a_i`. -/
def goodFailInd (a₀ δ : ℝ) : ℕ → Fn d := fun i N w_full =>
  if h : i ≤ N then
    match P.bareRun (SCGreen.wpre w_full i h) with
    | none => 0
    | some bs =>
      let yv := |AH.biasAt P bs.cur|
      if 0 < yv ∧ yv < a₀ then
        let k := scaleK yv
        let a := scaleA k
        let s := scaleS δ k
        match SCGreen.bareFail P w_full, (SCGreen.bareLast P w_full).head? with
        | some (T, _), some xlast =>
          if i < T ∧ T ≤ i + 10 * s ∧ a / 64 ≤ |AH.biasAt P xlast| ∧ |AH.biasAt P xlast| ≤ 64 * a
          then (s : ℝ)⁻¹ else 0
        | _, _ => 0
      else 0
  else 0

lemma goodFailInd_nonneg (a₀ δ : ℝ) (i N : ℕ) (w : Word d N) :
    0 ≤ goodFailInd P a₀ δ i N w := by
  classical
  unfold goodFailInd
  split_ifs
  · cases P.bareRun _ with
    | none => exact le_rfl
    | some bs =>
      dsimp only
      split_ifs
      · cases SCGreen.bareFail P w <;> cases (SCGreen.bareLast P w).head? <;> dsimp only
        all_goals try exact le_rfl
        split_ifs <;> positivity
      · exact le_rfl
  · exact le_rfl

/-- Pointwise trajectory bound for `goodFailInd`: on every word `w_full : Word d N`,
`∑_{i < N} goodFailInd i N w_full ≤ 40` (for `0 < δ ≤ 1/12`, so `4096^δ ≤ 2`). -/
theorem goodFailInd_sum_le {a₀ δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 12) (N : ℕ) (w : Word d N) :
    ∑ i ∈ Finset.range N, goodFailInd P a₀ δ i N w ≤ 40 := by
  classical
  -- Active indices `A = {i < N | goodFailInd i N w > 0}`
  let A : Finset ℕ := (Finset.range N).filter (fun i => 0 < goodFailInd P a₀ δ i N w)
  have hsum_A : ∑ i ∈ Finset.range N, goodFailInd P a₀ δ i N w =
      ∑ i ∈ A, goodFailInd P a₀ δ i N w := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (goodFailInd_nonneg P a₀ δ i N w).lt_or_eq with hpos | h0
    · rw [if_pos hpos]
    · rw [← h0, if_neg (lt_irrefl 0)]
  rw [hsum_A]
  rcases A.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Finset.sum_empty]; norm_num
  -- Every `i ∈ A` shares the same `(T, xlast)` from `w`!
  have h4096 : (4096 : ℝ) ^ δ ≤ 2 := by
    have h1 : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((12 : ℝ) * δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  -- Extract `(T, xlast)` and scale `k_i` for each `i ∈ A`
  have hA_info : ∀ i ∈ A, ∃ (T : ℕ) (xlast : V) (k : ℕ),
      (∃ I, SCGreen.bareFail P w = some (T, I)) ∧
      (SCGreen.bareLast P w).head? = some xlast ∧
      goodFailInd P a₀ δ i N w = (scaleS δ k : ℝ)⁻¹ ∧
      i < T ∧ T ≤ i + 10 * scaleS δ k ∧
      scaleA k / 64 ≤ |AH.biasAt P xlast| ∧ |AH.biasAt P xlast| ≤ 64 * scaleA k := by
    intro i hi
    have hpos := (mem_filter.1 hi).2
    unfold goodFailInd at hpos
    split_ifs at hpos with hle
    · cases hbr : P.bareRun (SCGreen.wpre w i hle) with
      | none => rw [hbr] at hpos; exact absurd hpos (lt_irrefl 0)
      | some bs =>
        rw [hbr] at hpos; dsimp only at hpos
        split_ifs at hpos with hyv
        · rcases hbf : SCGreen.bareFail P w with _ | ⟨T, I⟩
          · rw [hbf] at hpos; exact absurd hpos (lt_irrefl 0)
          · rcases hbl : (SCGreen.bareLast P w).head? with _ | xlast
            · rw [hbf, hbl] at hpos; exact absurd hpos (lt_irrefl 0)
            · rw [hbf, hbl] at hpos; dsimp only at hpos
              split_ifs at hpos with hcond
              · refine ⟨T, xlast, scaleK |AH.biasAt P bs.cur|, ⟨I, rfl⟩, rfl, ?_,
                  hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
                unfold goodFailInd; rw [dif_pos hle, hbr]; dsimp only
                rw [if_pos hyv, hbf, hbl]; dsimp only; rw [if_pos hcond]
              · exact absurd hpos (lt_irrefl 0)
        · exact absurd hpos (lt_irrefl 0)
    · exact absurd hpos (lt_irrefl 0)
  have ⟨i₀, hi₀⟩ := hNE
  obtain ⟨T, xlast, k₀, ⟨I₀, hbf₀⟩, hbl₀, -, -, -, -, -⟩ := hA_info i₀ hi₀
  obtain ⟨imax, himax, hmax_ge⟩ := Finset.exists_max_image A (fun i => (goodFailInd P a₀ δ i N w)⁻¹) hNE
  obtain ⟨Tm, xm, km, ⟨Im, hbfm⟩, hblm, hvalm, -, -, hlo_m, hhi_m⟩ := hA_info imax himax
  have hTm : Tm = T := by rw [hbf₀, Option.some.injEq] at hbfm; exact (Prod.mk.inj hbfm).1.symm
  have hxm : xm = xlast := Option.some.inj (hblm.symm.trans hbl₀)
  subst Tm; subst xm
  set smax := scaleS δ km
  have hsmax1 : 1 ≤ smax := (scaleS_bounds hδ0 km).1
  have hsmax0 : (0 : ℝ) < smax := by exact_mod_cast hsmax1
  -- Every `i ∈ A` satisfies `s_i ≤ smax`, `smax ≤ 4 * s_i`, and `T - 10 * smax ≤ i < T`!
  have hA_sub : A ⊆ Finset.Ico (T - 10 * smax) T := by
    intro i hi
    obtain ⟨Ti, xi, ki, ⟨Ii, hbfi⟩, hbli, hvali, hiT, hTi, hlo_i, hhi_i⟩ := hA_info i hi
    have hTi_eq : Ti = T := by rw [hbf₀, Option.some.injEq] at hbfi; exact (Prod.mk.inj hbfi).1.symm
    subst hTi_eq
    have hsi_le : scaleS δ ki ≤ smax := by
      have h1 := hmax_ge i hi
      rw [hvali, hvalm, inv_inv, inv_inv] at h1
      exact_mod_cast h1
    rw [Finset.mem_Ico]
    omega
  have hA_term : ∀ i ∈ A, goodFailInd P a₀ δ i N w ≤ 4 / (smax : ℝ) := by
    intro i hi
    obtain ⟨Ti, xi, ki, ⟨Ii, hbfi⟩, hbli, hvali, -, -, hlo_i, hhi_i⟩ := hA_info i hi
    have hxi_eq : xi = xlast := Option.some.inj (hbli.symm.trans hbl₀)
    subst hxi_eq
    have ha_cmp : scaleA ki / 4096 ≤ scaleA km := by linarith
    have hs_cmp : smax ≤ 4 * scaleS δ ki :=
      scaleS_comparable hδ0 (by norm_num) h4096 ha_cmp
    have hsi0 : (0 : ℝ) < scaleS δ ki := by exact_mod_cast (scaleS_bounds hδ0 ki).1
    rw [hvali, inv_eq_one_div, div_le_div_iff₀ hsi0 hsmax0]
    have hs_real : (smax : ℝ) ≤ 4 * (scaleS δ ki : ℝ) := by exact_mod_cast hs_cmp
    linarith
  calc ∑ i ∈ A, goodFailInd P a₀ δ i N w
      ≤ ∑ _i ∈ A, (4 / (smax : ℝ)) := Finset.sum_le_sum hA_term
    _ = (A.card : ℝ) * (4 / (smax : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Finset.Ico (T - 10 * smax) T).card : ℝ) * (4 / (smax : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hA_sub) (by positivity)
    _ ≤ (10 * (smax : ℝ)) * (4 / (smax : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Ico]
        exact_mod_cast (show T - (T - 10 * smax) ≤ 10 * smax by omega)
    _ = 40 := by field_simp [hsmax0.ne']; ring

/-- `UnifRem` for the (Y7) distinct-row forecast (`M = 40`, independent of `a₀`). -/
theorem goodFail_unifRem (hd : 2 ≤ d) {a₀ δ : ℝ} (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 12) :
    UnifRem P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) 40 :=
  SCGreen.fcast_unifRem hd P.bareLiveP P.S.card (goodFailInd P a₀ δ)
    (goodFailInd_nonneg P a₀ δ) (by norm_num) (goodFailInd_sum_le P hδ0 hδ12 P.S.card)

/-- **Distinct-row bound of (Y7)** (`static.md:181–183`): for any live word `w : Word d t` (so
`t < P.S.card`),
`∑_{i, j : j < i} ∑_z W_i(z) W_j(z) ≤ 40 * d^2 * B_ga * cumSum (fcast P.S.card (goodFailInd)) t w`. -/
theorem y7_diff_rows (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hl : P.live w)
    {a₀ δ : ℝ} (_ha₀ : a₀ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 12)
    {Bga : ℝ} (hBga : ∀ x : V, ∑ y, Walks.greenFn P.GS d x y ^ 2 ≤ Bga) :
    ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => j < i),
        ∑ z : V, branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z ≤
      40 * (d : ℝ) ^ 2 * Bga *
        cumSum P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) t w := by
  classical
  have hw := live_to_bareLive P w hl
  have hBga0 : 0 ≤ Bga := (Finset.sum_nonneg fun y _ => sq_nonneg _).trans (hBga P.root)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have ht_lt : t < P.S.card := by
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.1 hl
    have I := P.run_inv w st hst
    have hpos : 0 < st.R.card := card_pos.2 ⟨_, I.cur_mem⟩
    have := I.card; omega
  have h16 : (16 : ℝ) ^ δ ≤ 2 := by
    have h1 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h1, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) ^ ((4 : ℝ) * δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hreti : isRetained P w a₀ i
  · set ki := scaleK |AH.biasAt P (AH.pivAt P w i)|
    set ai := scaleA ki
    set si := scaleS δ ki
    set ri := ordNbr P hd w i
    set vi := AH.pivAt P w i
    have hsi1 : 1 ≤ si := (scaleS_bounds hδ0 ki).1
    have hsi0 : (0 : ℝ) < si := by exact_mod_cast hsi1
    have hordi := ordNbr_spec P hd w hw hreti.1
    obtain ⟨bsi, hbai, hcuri, hcvi, -⟩ := bareAt_some_of_bareLive P w hw i
    have hwi : P.bareRun (SCGreen.wpre w i.1 (le_of_lt i.2)) = some bsi := by
      rwa [bareAt_eq_wpre] at hbai
    have hsi_slot : P.slots bsi.cur bsi.pred (ordSideSlot P hd w i) = some ri := by
      have := hordi.2.1; unfold AH.slotAt at this; rwa [hbai] at this
    have hi_card : i.1 < P.S.card := by omega
    set Ri := branchPathSet P ri (visitedB P w) ai si
    let Jret : Finset (Fin t) := univ.filter (fun j : Fin t => j < i ∧ isRetained P w a₀ j)
    let RjOf : Fin t → Finset (List V) := fun j =>
      let kj := scaleK |AH.biasAt P (AH.pivAt P w j)|
      branchPathSet P (ordNbr P hd w j) (visitedB P w) (scaleA kj) (scaleS δ kj)
    -- Rewrite the LHS sum for this `i` as a triple sum over `(j ∈ Jret, p ∈ Ri, q ∈ RjOf j)`
    have hLHS_le : ∑ j ∈ univ.filter (fun j : Fin t => j < i),
          ∑ z : V, branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z ≤
        (4 / (si : ℝ) ^ 2) * ∑ j ∈ Jret, ∑ p ∈ Ri, ∑ q ∈ RjOf j,
          if p.getLast? = q.getLast? then
            ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
          else 0 := by
      have h1 : ∀ j ∈ univ.filter (fun j : Fin t => j < i),
          ∑ z : V, branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z ≤
          if isRetained P w a₀ j then
            (4 / (si : ℝ) ^ 2) * ∑ p ∈ Ri, ∑ q ∈ RjOf j,
              if p.getLast? = q.getLast? then
                ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
              else 0
          else 0 := by
        intro j _
        by_cases hretj : isRetained P w a₀ j
        · rw [if_pos hretj]
          set kj := scaleK |AH.biasAt P (AH.pivAt P w j)|
          set aj := scaleA kj
          set sj := scaleS δ kj
          set rj := ordNbr P hd w j
          have hRj_eq : RjOf j = branchPathSet P rj (visitedB P w) aj sj := rfl
          set Rj := branchPathSet P rj (visitedB P w) aj sj
          rw [hRj_eq]
          have hsj1 : 1 ≤ sj := (scaleS_bounds hδ0 kj).1
          have hsj0 : (0 : ℝ) < sj := by exact_mod_cast hsj1
          have hWi : ∀ z, branchPathW P hd w a₀ δ i z =
              (si : ℝ)⁻¹ * ∑ p ∈ Ri, if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0 :=
            fun z => by unfold branchPathW; rw [if_pos hreti]
          have hWj : ∀ z, branchPathW P hd w a₀ δ j z =
              (sj : ℝ)⁻¹ * ∑ q ∈ Rj, if q.getLast? = some z then ((d : ℝ)⁻¹) ^ (q.length - 1) else 0 :=
            fun z => by unfold branchPathW; rw [if_pos hretj]
          simp_rw [hWi, hWj]
          have hexp : ∑ z : V, ((si : ℝ)⁻¹ * ∑ p ∈ Ri,
                if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0) *
              ((sj : ℝ)⁻¹ * ∑ q ∈ Rj,
                if q.getLast? = some z then ((d : ℝ)⁻¹) ^ (q.length - 1) else 0) =
              ((si : ℝ)⁻¹ * (sj : ℝ)⁻¹) * ∑ p ∈ Ri, ∑ q ∈ Rj,
                if p.getLast? = q.getLast? then
                  ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
                else 0 := by
            have hpt : ∀ z : V, ((si : ℝ)⁻¹ * ∑ p ∈ Ri,
                  if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0) *
                ((sj : ℝ)⁻¹ * ∑ q ∈ Rj,
                  if q.getLast? = some z then ((d : ℝ)⁻¹) ^ (q.length - 1) else 0) =
                ((si : ℝ)⁻¹ * (sj : ℝ)⁻¹) * ∑ p ∈ Ri, ∑ q ∈ Rj,
                  if p.getLast? = some z ∧ q.getLast? = some z then
                    ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
                  else 0 := by
              intro z
              have hmul : (∑ p ∈ Ri, if p.getLast? = some z then ((d : ℝ)⁻¹) ^ (p.length - 1) else 0) *
                  (∑ q ∈ Rj, if q.getLast? = some z then ((d : ℝ)⁻¹) ^ (q.length - 1) else 0) =
                  ∑ p ∈ Ri, ∑ q ∈ Rj, if p.getLast? = some z ∧ q.getLast? = some z then
                    ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1) else 0 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => by
                  by_cases hp : p.getLast? = some z <;> by_cases hq : q.getLast? = some z <;> simp [hp, hq]
              rw [← hmul]; ring
            simp_rw [hpt]
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hne : p ≠ [] := by
              have := ((mem_branchPathSet P).1 hp).2.1
              intro he; rw [he] at this; simp at this; omega
            obtain ⟨z₀, hz₀⟩ : ∃ z₀, p.getLast? = some z₀ := Option.ne_none_iff_exists'.1
              (by simp [List.getLast?_eq_none_iff, hne])
            rw [hz₀]
            by_cases hq : q.getLast? = some z₀
            · rw [hq, if_pos rfl, Finset.sum_eq_single z₀]
              · simp
              · intro z _ hzz; simp [hzz.symm]
              · intro h; exact absurd (mem_univ z₀) h
            · rw [if_neg (fun heq => hq heq.symm)]
              exact Finset.sum_eq_zero fun z _ => by
                by_cases hzz : z₀ = z
                · subst hzz; simp [hq]
                · simp [hzz]
          rw [hexp]
          by_cases hne_pair : ∃ p ∈ Ri, ∃ q ∈ Rj, p.getLast? = q.getLast?
          · obtain ⟨p, hpR, q, hqR, hlast⟩ := hne_pair
            have hpne : p ≠ [] := by
              have := ((mem_branchPathSet P).1 hpR).2.1
              intro he; rw [he] at this; simp at this; omega
            obtain ⟨z₀, hz₀⟩ : ∃ z₀, p.getLast? = some z₀ := Option.ne_none_iff_exists'.1
              (by simp [List.getLast?_eq_none_iff, hpne])
            have hz_p : z₀ ∈ p := List.mem_of_getLast? hz₀
            have hz_q : z₀ ∈ q := List.mem_of_getLast? (hlast.symm.trans hz₀)
            have hEi := ((mem_branchPathSet P).1 hpR).2.2.2 z₀ hz_p |>.2
            have hEj := ((mem_branchPathSet P).1 hqR).2.2.2 z₀ hz_q |>.2
            unfold inEa at hEi hEj
            have ha_cmp : aj / 16 ≤ ai := by linarith
            have hs_cmp : si ≤ 4 * sj := scaleS_comparable hδ0 (by norm_num) h16 ha_cmp
            have hinv_le : (si : ℝ)⁻¹ * (sj : ℝ)⁻¹ ≤ 4 / (si : ℝ) ^ 2 := by
              have hs_real : (si : ℝ) ≤ 4 * (sj : ℝ) := by exact_mod_cast hs_cmp
              rw [div_eq_mul_inv, sq, mul_inv]
              have h1' : (sj : ℝ)⁻¹ ≤ 4 * (si : ℝ)⁻¹ := by
                rw [inv_le_comm₀ hsj0 (by positivity)]
                have : (4 * (si : ℝ)⁻¹)⁻¹ = (si : ℝ) / 4 := by field_simp
                rw [this]; linarith
              nlinarith [show (0 : ℝ) ≤ (si : ℝ)⁻¹ by positivity]
            exact mul_le_mul_of_nonneg_right hinv_le
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          · push Not at hne_pair
            have h0 : ∑ p ∈ Ri, ∑ q ∈ Rj, (if p.getLast? = q.getLast? then
                ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1) else 0) = 0 :=
              Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by
                rw [if_neg (hne_pair p hp q hq)]
            rw [h0, mul_zero, mul_zero]
        · rw [if_neg hretj]
          exact le_of_eq (Finset.sum_eq_zero fun z _ => by unfold branchPathW; rw [if_neg hretj, mul_zero])
      refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
      have hJflt : Jret = (univ.filter (fun j : Fin t => j < i)).filter (fun j => isRetained P w a₀ j) := by
        ext j; simp [Jret]
      conv_rhs => rw [hJflt, Finset.mul_sum, Finset.sum_filter]
    -- Explicit canonical prefix-free finset `U` of failing bare-walk slot paths from `bsi`
    let U : Finset (List (Fin d)) :=
      (slotWordsUpTo (d := d) (min (10 * si) (P.S.card - i.1))).filter (fun γ =>
        bareRunSlots P bsi γ = none ∧
        match bareRunSlots P bsi γ.dropLast with
        | none => False
        | some bs_end => ai / 64 ≤ |AH.biasAt P bs_end.cur| ∧ |AH.biasAt P bs_end.cur| ≤ 64 * ai)
    have hU_pf : SCAng.PrefixFree U := by
      intro γ₁ h1 γ₂ h2 hpre
      have h1' := (mem_filter.1 h1).2
      have h2' := (mem_filter.1 h2).2
      rcases hdl2 : bareRunSlots P bsi γ₂.dropLast with _ | bs₂
      · rw [hdl2] at h2'; exact absurd h2'.2 id
      · by_contra hne
        obtain ⟨suf, hsuf⟩ := hpre
        have hsuf_ne : suf ≠ [] := by intro h; rw [h, List.append_nil] at hsuf; exact hne hsuf
        have hdl_eq : γ₁ ++ suf.dropLast = γ₂.dropLast := by
          rw [← hsuf, List.dropLast_append_of_ne_nil hsuf_ne]
        rw [← hdl_eq, bareRunSlots_append, h1'.1] at hdl2
        simp at hdl2
    -- Apply `condE_slot_prefixFree` to `U` with `K = P.S.card - i.1` and `F = goodFailInd P a₀ δ i.1`
    have hU_condE : ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length * (si : ℝ)⁻¹ ≤
        SCGreen.fcast P.S.card (goodFailInd P a₀ δ) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
      unfold SCGreen.fcast
      rw [if_pos hi_card]
      refine condE_slot_prefixFree hd (P.S.card - i.1) (SCGreen.wpre w i.1 (le_of_lt i.2)) U
        (goodFailInd P a₀ δ i.1) (fun _ => (si : ℝ)⁻¹) hU_pf ?_ (goodFailInd_nonneg P a₀ δ i.1)
        (fun _ _ => by positivity) ?_
      · intro γ hγ
        have hlen := (mem_slotWordsUpTo.1 (mem_filter.1 hγ).1).2
        omega
      · intro γ hγ w' hw'
        have hlen := mem_slotWordsUpTo.1 (mem_filter.1 hγ).1
        obtain ⟨hdead, hdl_cond⟩ := (mem_filter.1 hγ).2
        rcases hlive : bareRunSlots P bsi γ.dropLast with _ | bs_end
        · rw [hlive] at hdl_cond; exact absurd hdl_cond id
        · rw [hlive] at hdl_cond
          obtain ⟨hlo, hhi⟩ := hdl_cond
          have hdl_len : γ.dropLast.length = γ.length - 1 := List.length_dropLast
          have hw'_dl : extHasSlots (SCGreen.wpre w i.1 (le_of_lt i.2)) w' γ.dropLast :=
            ⟨hw'.1, fun r hr hrK => by
              have h1 := hw'.2 r (by omega) hrK
              have hget : γ.dropLast[r] = γ[r] := List.getElem_dropLast hr
              rwa [hget]⟩
          have hrun_dl := bareRun_wpre_eq_bareRunSlots P _ w' γ.dropLast (by omega) hwi hw'_dl
          rw [hlive] at hrun_dl
          have hrun_dead := bareRun_wpre_eq_bareRunSlots P _ w' γ (by omega) hwi hw'
          rw [hdead] at hrun_dead
          have hT1 : 1 ≤ i.1 + γ.length := by omega
          have hTN : i.1 + γ.length ≤ i.1 + (P.S.card - i.1) := by omega
          have hrun_dl' : P.bareRun (SCGreen.wpre w' (i.1 + γ.length - 1) (by omega)) = some bs_end := by
            rw [bareRun_wpre_congr P w' (show i.1 + γ.length - 1 = i.1 + γ.dropLast.length by omega)
              (by omega) (by omega)]
            exact hrun_dl
          obtain ⟨⟨I, hbf⟩, hbl⟩ := bareFail_and_last_of_first_dead P w' hT1 hTN hrun_dl' hrun_dead
          unfold goodFailInd
          rw [dif_pos (Nat.le_add_right i.1 (P.S.card - i.1)), hw'.1, hwi]
          dsimp only
          have hyv_eq : |AH.biasAt P bsi.cur| = |AH.biasAt P vi| := by rw [hcuri]
          rw [hyv_eq, if_pos ⟨hreti.2.1, hreti.2.2⟩, hbf, hbl]
          dsimp only
          have hsi_eq : scaleS δ (scaleK |AH.biasAt P vi|) = si := rfl
          have hai_eq : scaleA (scaleK |AH.biasAt P vi|) = ai := rfl
          rw [hsi_eq, hai_eq, if_pos ⟨by omega, by omega, hlo, hhi⟩]
    -- Non-dependent decomposition indicator (zero `DTup` / `Fintype (Σ ...)`!)
    let dg : ∀ (γ : List (Fin d)) (a : Fin (10 * si)) (u z : V)
        (t₁ t₂ : P.GS.Path u z), Fin t → List V → List V → ℝ :=
      fun γ a u z t₁ t₂ j p q =>
        if (bareRunTrace P bsi γ.dropLast)[a.1]? = some u ∧
            bareFailTarget P bsi γ = some (AH.pivAt P w j) ∧
            p = (bareRunTrace P bsi γ.dropLast).take a.1 ++ t₁.1.support ∧
            q = ((bareRunTrace P bsi γ.dropLast).drop (a.1 + 1)).reverse ++ t₂.1.support
        then (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length *
          (((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length)
        else 0
    have hdg_nn : ∀ γ a u z t₁ t₂ j p q, 0 ≤ dg γ a u z t₁ t₂ j p q :=
      fun _ _ _ _ _ _ _ _ _ => by dsimp only [dg]; split_ifs <;> positivity
    -- Pointwise witness bound for each `(j ∈ Jret, p ∈ Ri, q ∈ RjOf j)` with `p.getLast? = q.getLast?`
    have hjpq_le : ∀ j ∈ Jret, ∀ p ∈ Ri, ∀ q ∈ RjOf j,
        (if p.getLast? = q.getLast? then
          ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
        else 0) ≤
        ∑ γ ∈ U, ∑ a : Fin (10 * si), ∑ u : V, ∑ z : V,
          ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z, dg γ a u z t₁ t₂ j p q := by
      intro j hj p hpR q hqR
      by_cases hlast : p.getLast? = q.getLast?
      · rw [if_pos hlast]
        obtain ⟨hji, hretj⟩ := (mem_filter.1 hj).2
        set kj := scaleK |AH.biasAt P (AH.pivAt P w j)|
        set aj := scaleA kj
        set sj := scaleS δ kj
        set rj := ordNbr P hd w j
        have hordj := ordNbr_spec P hd w hw hretj.1
        obtain ⟨hpL, hps1, hps2, hpV⟩ := (mem_branchPathSet P).1 hpR
        obtain ⟨hqL, hqs1, hqs2, hqV⟩ := (mem_branchPathSet P).1 hqR
        have hp_nd : p.Nodup := List.nodup_reverse.1 hpL.2.1
        have hq_nd : q.Nodup := List.nodup_reverse.1 hqL.2.1
        have hp_ch : p.IsChain P.GS.Adj := by
          simpa using (List.isChain_reverse.1 hpL.2.2).imp (fun _ _ h => h.symm)
        have hq_ch : q.IsChain P.GS.Adj := by
          simpa using (List.isChain_reverse.1 hqL.2.2).imp (fun _ _ h => h.symm)
        have hp_hd : p.head? = some ri := by rw [← List.getLast?_reverse]; exact hpL.1
        have hq_hd : q.head? = some rj := by rw [← List.getLast?_reverse]; exact hqL.1
        have hp_ne : p ≠ [] := by intro h; rw [h] at hp_hd; simp at hp_hd
        obtain ⟨z, hz⟩ : ∃ z, p.getLast? = some z := Option.ne_none_iff_exists'.1
          (by simp [List.getLast?_eq_none_iff, hp_ne])
        have hEi_z := (hpV z (List.mem_of_getLast? hz)).2
        have hEj_z := (hqV z (List.mem_of_getLast? (hlast.symm.trans hz))).2
        unfold inEa at hEi_z hEj_z
        have ha_ij1 : ai / 16 ≤ aj := by linarith
        have ha_ij2 : aj ≤ 16 * ai := by linarith
        have hsj_le : sj ≤ 4 * si := scaleS_comparable hδ0 (by norm_num) h16 ha_ij1
        obtain ⟨a, b, u, mid, t₁, t₂, ha_lt, hb_lt, -, hmid_len, hmid_nd, hmid_ch,
          hmid_hd, hmid_last, hmid_mem, hmid_get, hp_eq, hq_eq, hlen_eq⟩ :=
          list_pair_first_meet P.GS hp_nd hq_nd hp_ch hq_ch hp_hd hq_hd hz (hlast.symm.trans hz)
        have hrirj : ri ≠ rj := by
          intro heq
          have hhit : sideHit P w j ri := ⟨ordSideSlot P hd w j, hordj.1, by rw [heq]; exact hordj.2.1⟩
          exact hordi.2.2.2.2.2 j (ne_of_lt hji) hhit
        have hmid_ge2 : 2 ≤ mid.length := by
          rcases mid with _ | ⟨x, _ | ⟨y, rest⟩⟩
          · simp at hmid_hd
          · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hmid_hd hmid_last
            exact absurd (hmid_hd.symm.trans hmid_last) hrirj
          · simp
        have hmid_S : ∀ x ∈ mid, x ∈ P.S ∧ x ∉ bsi.visited := by
          intro x hx
          have hnotV : x ∉ visitedB P w := by
            rcases hmid_mem x hx with h1 | h2
            · exact (hpV x h1).1
            · exact (hqV x h2).1
          have hxS : x ∈ P.S := by
            rcases hmid_mem x hx with h1 | h2
            · exact mem_S_of_chain P p ri hp_hd hordi.2.2.1 hp_ch x h1
            · exact mem_S_of_chain P q rj hq_hd hordj.2.2.1 hq_ch x h2
          have hnot_bsi : x ∉ bsi.visited := by
            intro h
            obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
            have hsub := bareRun_wpre_visited_mono P w (le_of_lt i.2) le_rfl hwi (by rwa [wpre_self])
            exact hnotV (by unfold visitedB; rw [hbsT]; exact hsub h)
          exact ⟨hxS, hnot_bsi⟩
        obtain ⟨bsj, hbaj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
        rw [bareAt_eq_wpre] at hbaj
        have hvj_bsi : AH.pivAt P w j ∈ bsi.visited :=
          bareRun_wpre_visited_mono P w (le_of_lt hji) (le_of_lt i.2) hbaj hwi (hcurj ▸ hcvj)
        obtain ⟨γ, bs_end, hγ_len, hγ_live, hγ_tr, hγ_targ, hγ_cur, hγ_dead⟩ :=
          exists_slot_path_from_mid P hcvi hmid_ge2 hmid_nd hmid_ch hmid_S hmid_hd hsi_slot
            hmid_last hordj.2.2.2.2.1.symm.1 (pivAt_mem_S P w hw j) hvj_bsi
        have hcard_bsi : bsi.visited.card = i.1 + 1 := by
          obtain ⟨hlive, hlen, -, hvis, -, -⟩ := SCGreen.bare_path_mass_spec P _ bsi hwi
          have heq : bsi.visited = (SCGreen.barePath P (SCGreen.wpre w i.1 (le_of_lt i.2))).toFinset := by
            ext x; simp [hvis]
          rw [heq, List.toFinset_card_of_nodup hlive.2.1, hlen]
        have hcard_le : i.1 + γ.length ≤ P.S.card := by
          have hdisj_f : Disjoint bsi.visited mid.toFinset := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (hmid_S x (List.mem_toFinset.1 hx2)).2 hx1
          have hsub_S : bsi.visited ∪ mid.toFinset ⊆ P.S := by
            intro x hx
            rcases mem_union.1 hx with h1 | h2
            · exact (P.bdc_inv _ bsi hwi).2 h1
            · exact (hmid_S x (List.mem_toFinset.1 h2)).1
          have hcu := card_le_card hsub_S
          rw [card_union_of_disjoint hdisj_f, hcard_bsi, List.toFinset_card_of_nodup hmid_nd] at hcu
          omega
        have hrj_Ea := (hqV rj (List.mem_of_head? hq_hd)).2
        unfold inEa at hrj_Ea
        have hqs2' : q.length ≤ 2 * sj := hqs2
        have hγU : γ ∈ U := by
          refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by omega, by omega⟩, hγ_dead, ?_⟩
          rw [hγ_live]; dsimp only; rw [hγ_cur]; constructor <;> linarith
        have ha10 : a < 10 * si := by omega
        have hval : ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1) =
            dg γ ⟨a, ha10⟩ u z t₁ t₂ j p q := by
          dsimp only [dg]
          rw [if_pos ⟨by rw [hγ_tr]; exact hmid_get, hγ_targ, by rw [hγ_tr]; exact hp_eq,
            by rw [hγ_tr]; exact hq_eq⟩]
          have hpow : ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1) =
              (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ ((p.length - 1) + (q.length - 1) + 2) := by
            rw [pow_add, pow_add]; field_simp [hd0.ne']
          have hsum_len : (p.length - 1) + (q.length - 1) + 2 = γ.length + t₁.1.length + t₂.1.length := by
            omega
          rw [hpow, hsum_len, pow_add, pow_add]; ring
        rw [hval]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hdg_nn ..) hγU)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hdg_nn ..) (mem_univ ⟨a, ha10⟩))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hdg_nn ..) (mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => hdg_nn ..) (mem_univ z))
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
          Finset.sum_nonneg fun _ _ => hdg_nn ..) (mem_univ t₁))
        exact Finset.single_le_sum (f := fun t₂ => dg γ ⟨a, ha10⟩ u z t₁ t₂ j p q)
          (fun _ _ => hdg_nn ..) (mem_univ t₂)
      · rw [if_neg hlast]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => hdg_nn ..
    -- Swap `∑ j, ∑ p, ∑ q` inside and collapse (at most one `(j, p, q)` per `(γ, a, u, z, t₁, t₂)`)
    have hTriples_le : ∑ j ∈ Jret, ∑ p ∈ Ri, ∑ q ∈ RjOf j,
          (if p.getLast? = q.getLast? then
            ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
          else 0) ≤
        10 * (si : ℝ) * (d : ℝ) ^ 2 * Bga * ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length := by
      have h1 : ∑ j ∈ Jret, ∑ p ∈ Ri, ∑ q ∈ RjOf j,
            (if p.getLast? = q.getLast? then
              ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
            else 0) ≤
          ∑ γ ∈ U, ∑ a : Fin (10 * si), ∑ u : V, ∑ z : V,
            ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
              if (bareRunTrace P bsi γ.dropLast)[a.1]? = some u then
                (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length *
                  (((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length)
              else 0 := by
        have hstep1 : ∑ j ∈ Jret, ∑ p ∈ Ri, ∑ q ∈ RjOf j,
              (if p.getLast? = q.getLast? then
                ((d : ℝ)⁻¹) ^ (p.length - 1) * ((d : ℝ)⁻¹) ^ (q.length - 1)
              else 0) ≤
            ∑ j ∈ Jret, ∑ γ ∈ U, ∑ a : Fin (10 * si), ∑ u : V, ∑ z : V,
              ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
                ∑ p ∈ Ri, ∑ q ∈ RjOf j, dg γ a u z t₁ t₂ j p q := by
          refine Finset.sum_le_sum fun j hj => ?_
          refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hjpq_le j hj p hp q hq).trans ?_
          have hswap_pq : ∀ p ∈ Ri,
              ∑ q ∈ RjOf j, ∑ γ ∈ U, ∑ a : Fin (10 * si), ∑ u : V, ∑ z : V,
                ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z, dg γ a u z t₁ t₂ j p q =
              ∑ γ ∈ U, ∑ a : Fin (10 * si), ∑ u : V, ∑ z : V,
                ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z, ∑ q ∈ RjOf j, dg γ a u z t₁ t₂ j p q := by
            intro p _
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hswap_pq]
          refine le_of_eq ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm
        refine hstep1.trans ?_
        refine sum_comm_le fun γ _ => sum_comm_le fun a _ => sum_comm_le fun u _ =>
          sum_comm_le fun z _ => sum_comm_le fun t₁ _ => sum_comm_le fun t₂ _ => ?_
        set p₀ := (bareRunTrace P bsi γ.dropLast).take a.1 ++ t₁.1.support
        set q₀ := ((bareRunTrace P bsi γ.dropLast).drop (a.1 + 1)).reverse ++ t₂.1.support
        set wval := (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length *
          (((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length)
        by_cases hgetu : (bareRunTrace P bsi γ.dropLast)[a.1]? = some u
        · rw [if_pos hgetu]
          have hpq_collapse : ∀ j : Fin t, ∑ p ∈ Ri, ∑ q ∈ RjOf j, dg γ a u z t₁ t₂ j p q ≤
              if bareFailTarget P bsi γ = some (AH.pivAt P w j) then wval else 0 := by
            intro j
            by_cases hjmatch : bareFailTarget P bsi γ = some (AH.pivAt P w j)
            · rw [if_pos hjmatch]
              have hp_le : ∑ p ∈ Ri, ∑ q ∈ RjOf j, dg γ a u z t₁ t₂ j p q ≤
                  ∑ q ∈ RjOf j, dg γ a u z t₁ t₂ j p₀ q := by
                by_cases hp0 : p₀ ∈ Ri
                · rw [Finset.sum_eq_single p₀]
                  · intro p _ hne; exact Finset.sum_eq_zero fun q _ => by
                      dsimp only [dg]; rw [if_neg (fun hc => hne hc.2.2.1)]
                  · intro h; exact absurd hp0 h
                · refine le_of_eq_of_le (Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => ?_)
                    (Finset.sum_nonneg fun q _ => hdg_nn ..)
                  dsimp only [dg]; rw [if_neg]; intro hc
                  have hpeq : p = p₀ := hc.2.2.1
                  exact hp0 (hpeq ▸ hp)
              refine hp_le.trans ?_
              by_cases hq0 : q₀ ∈ RjOf j
              · rw [Finset.sum_eq_single q₀]
                · dsimp only [dg]; rw [if_pos ⟨hgetu, hjmatch, rfl, rfl⟩]
                · intro q _ hne; dsimp only [dg]; rw [if_neg (fun hc => hne hc.2.2.2)]
                · intro h; exact absurd hq0 h
              · refine le_of_eq_of_le (Finset.sum_eq_zero fun q hq => ?_) (by positivity)
                dsimp only [dg]; rw [if_neg]; intro hc
                have hqeq : q = q₀ := hc.2.2.2
                exact hq0 (hqeq ▸ hq)
            · rw [if_neg hjmatch]
              exact le_of_eq (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
                dsimp only [dg]; rw [if_neg (fun hc => hjmatch hc.2.1)])
          refine (Finset.sum_le_sum fun j _ => hpq_collapse j).trans ?_
          by_cases hexj : ∃ j₀ ∈ Jret, bareFailTarget P bsi γ = some (AH.pivAt P w j₀)
          · obtain ⟨j₀, hj₀, hmatch₀⟩ := hexj
            rw [Finset.sum_eq_single j₀]
            · rw [if_pos hmatch₀]
            · intro j _ hne
              rw [if_neg fun hmatch => hne (pivAt_inj P w hw (Option.some.inj (hmatch.symm.trans hmatch₀)))]
            · intro h; exact absurd hj₀ h
          · push Not at hexj
            refine le_of_eq_of_le (Finset.sum_eq_zero fun j hj => by rw [if_neg (hexj j hj)]) (by positivity)
        · rw [if_neg hgetu]
          exact le_of_eq (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun p _ =>
            Finset.sum_eq_zero fun q _ => by dsimp only [dg]; rw [if_neg (fun hc => hgetu hc.1)])
      refine h1.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun γ _ => ?_
      have hinner : ∀ a : Fin (10 * si),
          ∑ u : V, ∑ z : V, ∑ t₁ : P.GS.Path u z, ∑ t₂ : P.GS.Path u z,
            (if (bareRunTrace P bsi γ.dropLast)[a.1]? = some u then
              (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length *
                (((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length)
            else 0) ≤
          (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length * Bga := by
        intro a
        cases hgu : (bareRunTrace P bsi γ.dropLast)[a.1]? with
        | none =>
          refine le_of_eq_of_le (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun z _ =>
            Finset.sum_eq_zero fun t₁ _ => Finset.sum_eq_zero fun t₂ _ => by simp) (by positivity)
        | some u₀ =>
          rw [Finset.sum_eq_single u₀]
          · have hpull : ∑ z : V, ∑ t₁ : P.GS.Path u₀ z, ∑ t₂ : P.GS.Path u₀ z,
                (if some u₀ = some u₀ then
                  (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length *
                    (((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length)
                else 0) =
                ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length) *
                  ∑ z : V, ∑ t₁ : P.GS.Path u₀ z, ∑ t₂ : P.GS.Path u₀ z,
                    ((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₁ _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t₂ _ => by rw [if_pos rfl]
            rw [hpull]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsq : ∀ z : V, ∑ t₁ : P.GS.Path u₀ z, ∑ t₂ : P.GS.Path u₀ z,
                ((d : ℝ)⁻¹) ^ t₁.1.length * ((d : ℝ)⁻¹) ^ t₂.1.length =
                Walks.greenFn P.GS d u₀ z ^ 2 := fun z => by
              unfold Walks.greenFn; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t₁ _ => by rw [Finset.mul_sum]
            simp_rw [hsq]; exact hBga u₀
          · intro u _ hne
            exact Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun t₁ _ =>
              Finset.sum_eq_zero fun t₂ _ => by simp [hne.symm]
          · intro h; exact absurd (mem_univ u₀) h
      calc ∑ a : Fin (10 * si), _
          ≤ ∑ _a : Fin (10 * si), ((d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ γ.length * Bga) :=
            Finset.sum_le_sum fun a _ => hinner a
        _ = _ := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    -- Combine `hLHS_le`, `hTriples_le`, and `hU_condE`!
    have hfinal : (4 / (si : ℝ) ^ 2) * (10 * (si : ℝ) * (d : ℝ) ^ 2 * Bga * ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length) =
        40 * (d : ℝ) ^ 2 * Bga * ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length * (si : ℝ)⁻¹ := by
      rw [← Finset.sum_mul]; field_simp [hsi0.ne']; ring
    calc _ ≤ (4 / (si : ℝ) ^ 2) * (10 * (si : ℝ) * (d : ℝ) ^ 2 * Bga * ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length) :=
          hLHS_le.trans (mul_le_mul_of_nonneg_left hTriples_le (by positivity))
      _ = 40 * (d : ℝ) ^ 2 * Bga * ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length * (si : ℝ)⁻¹ := hfinal
      _ ≤ _ := mul_le_mul_of_nonneg_left hU_condE (by positivity)
  · -- Non-retained `i`: `branchPathW i = 0`, RHS ≥ 0
    have h0 : ∑ j ∈ univ.filter (fun j : Fin t => j < i),
        ∑ z : V, branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun z _ => by
        unfold branchPathW; rw [if_neg hreti, zero_mul]
    rw [h0]
    refine mul_nonneg (by positivity) ?_
    unfold SCGreen.fcast
    split_ifs
    · exact condE_nonneg (goodFailInd_nonneg P a₀ δ i.1) _ _ _
    · exact le_rfl

open Classical in
/-- **[Y7]** (`static.md:177`): complete bound on `∑_z (∑_i B_i(z))²` in terms of `gCyc`,
`goodFailInd`, and `∑_{i retained} d^{-s_i} / s_i`. -/
theorem y7_bound (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hl : P.live w)
    {a₀ δ : ℝ} (ha₀ : a₀ ≤ 1 / 2) (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 12)
    {Bga : ℝ} (hBga : ∀ x : V, ∑ y, Walks.greenFn P.GS d x y ^ 2 ≤ Bga) :
    ∑ z : V, (∑ i : Fin t, branchW P hd w a₀ δ i z) ^ 2 ≤
      32 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCClkRows.curVal P (gCyc P)) t w +
      320 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) t w +
      8 * (d : ℝ) * ((d : ℝ) + 1) * ∑ i : Fin t,
        if isRetained P w a₀ i then
          ((d : ℝ)⁻¹) ^ (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) /
            (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ)
        else 0 := by
  classical
  have hw := live_to_bareLive P w hl
  have hBga0 : 0 ≤ Bga := (Finset.sum_nonneg fun y _ => sq_nonneg _).trans (hBga P.root)
  -- `∑_z (∑_i B_i)^2 ≤ 4 ∑_z (∑_i W_i)^2 = 4 ∑_i ∑_z W_i^2 + 8 ∑_{j < i} ∑_z W_i W_j`
  have hBW : ∑ z : V, (∑ i : Fin t, branchW P hd w a₀ δ i z) ^ 2 ≤
      4 * ∑ z : V, (∑ i : Fin t, branchPathW P hd w a₀ δ i z) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hsum : ∑ i : Fin t, branchW P hd w a₀ δ i z ≤
        2 * ∑ i : Fin t, branchPathW P hd w a₀ δ i z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => branchW_le_two_pathW P hd w hw a₀ hδ0 i z
    have hnn : 0 ≤ ∑ i : Fin t, branchW P hd w a₀ δ i z :=
      Finset.sum_nonneg fun i _ => branchW_nonneg P hd w a₀ δ i z
    have hsq := pow_le_pow_left₀ hnn hsum 2
    linarith [show (2 * ∑ i : Fin t, branchPathW P hd w a₀ δ i z) ^ 2 =
      4 * (∑ i : Fin t, branchPathW P hd w a₀ δ i z) ^ 2 by ring]
  have hsplit : ∑ z : V, (∑ i : Fin t, branchPathW P hd w a₀ δ i z) ^ 2 =
      ∑ i : Fin t, ∑ z : V, branchPathW P hd w a₀ δ i z ^ 2 +
      2 * ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => j < i),
        ∑ z : V, branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z := by
    have hpt : ∀ z : V, (∑ i : Fin t, branchPathW P hd w a₀ δ i z) ^ 2 =
        ∑ i : Fin t, branchPathW P hd w a₀ δ i z ^ 2 +
        2 * ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => j < i),
          branchPathW P hd w a₀ δ i z * branchPathW P hd w a₀ δ j z := by
      intro z
      let f : Fin t → ℝ := fun i => branchPathW P hd w a₀ δ i z
      have hsq : (∑ i : Fin t, f i) ^ 2 = ∑ i : Fin t, ∑ j : Fin t, f i * f j := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have htri : ∑ i : Fin t, ∑ j : Fin t, f i * f j =
          ∑ i : Fin t, f i ^ 2 +
          ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => j < i), f i * f j +
          ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => i < j), f i * f j := by
        have hpart : ∀ i : Fin t, ∑ j : Fin t, f i * f j =
            f i ^ 2 + (∑ j ∈ univ.filter (fun j : Fin t => j < i), f i * f j) +
            (∑ j ∈ univ.filter (fun j : Fin t => i < j), f i * f j) := by
          intro i
          rw [← Finset.add_sum_erase univ _ (mem_univ i), sq]
          have hdisj : Disjoint (univ.filter (fun j : Fin t => j < i))
              (univ.filter (fun j : Fin t => i < j)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; exact absurd this (not_lt.2 (le_of_lt ‹_›))
          have hun : univ.erase i = univ.filter (fun j : Fin t => j < i) ∪
              univ.filter (fun j : Fin t => i < j) := by
            ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
            exact ne_iff_lt_or_gt
          rw [hun, Finset.sum_union hdisj, add_assoc]
        simp_rw [hpart, Finset.sum_add_distrib]
      have hsymm : ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => i < j), f i * f j =
          ∑ i : Fin t, ∑ j ∈ univ.filter (fun j : Fin t => j < i), f i * f j := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          split_ifs <;> ring
      rw [hsq, htri, hsymm]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · exact Finset.sum_comm
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hsame : ∑ i : Fin t, ∑ z : V, branchPathW P hd w a₀ δ i z ^ 2 ≤
      2 * (d : ℝ) * ((d : ℝ) + 1) * (∑ i : Fin t,
        if isRetained P w a₀ i then
          ((d : ℝ)⁻¹) ^ (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) /
            (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ)
        else 0) +
      8 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCClkRows.curVal P (gCyc P)) t w := by
    refine (Finset.sum_le_sum fun i _ => y7_same_row P hd w hw hδ0 hBga i).trans ?_
    rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨bsi, hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
    rw [bareAt_eq_wpre] at hbai
    have hcur : SCClkRows.curVal P (gCyc P) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) =
        gCyc P (AH.pivAt P w i) := by
      unfold SCClkRows.curVal; rw [hbai]; dsimp only; rw [hcuri]
    rw [hcur]
    split_ifs
    · ring_nf; exact le_rfl
    · rw [mul_zero, zero_add]
      exact mul_nonneg (mul_nonneg (by positivity) hBga0) (gCyc_nonneg P _)
  have hdiff := y7_diff_rows P hd w hl ha₀ hδ0 hδ12 hBga
  linarith

end y7

/-! ## §8. Obstructions, exit mass, and extra-removal mass: (Y9), (Y10), (Y11) -/

section y9_y10_y11

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Any prefix-free set of slot sequences has total `d^{-|γ|}` mass at most `1`. -/
lemma prefixFree_mass_le_one (hd : 2 ≤ d) (U : Finset (List (Fin d))) (hpf : SCAng.PrefixFree U) :
    ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length ≤ 1 := by
  let K : ℕ := U.sup List.length
  have h1 := condE_slot_prefixFree hd K (Fin.elim0 : Word d 0) U (fun _ _ => (1 : ℝ))
    (fun _ => 1) hpf (fun γ hγ => Finset.le_sup (f := List.length) hγ)
    (fun _ _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
  rw [condE_const hd 1] at h1
  simpa only [mul_one] using h1

/-- `SCGreen.bareWindow P r t w = condE (1 - P.bareInd) r t w`. -/
lemma bareWindow_eq_condE (hd : 2 ≤ d) (r t : ℕ) (w : Word d t) :
    SCGreen.bareWindow P r t w = condE (fun t' w' => 1 - P.bareInd t' w') r t w := by
  have hadd : condE (fun t' w' => 1 - P.bareInd t' w') r t w + condE P.bareInd r t w = 1 := by
    rw [← condE_add]
    have hfun : (fun t' (w' : Word d t') => (1 - P.bareInd t' w') + P.bareInd t' w') =
        fun _ _ => (1 : ℝ) := by funext _ _; ring
    rw [hfun, condE_const hd 1]
  unfold SCGreen.bareWindow
  change 1 - condE P.bareInd r t w = _
  linarith

/-- Any prefix-free set `U` of slot sequences of length `≤ K` that all fail `bareRunSlots P bs₀`
has mass at most `SCGreen.bareWindow P K t₀ w₀`. -/
lemma dead_slot_mass_le_bareWindow (hd : 2 ≤ d) {t₀ K : ℕ} (w₀ : Word d t₀) {bs₀ : BareState V}
    (hb₀ : P.bareRun w₀ = some bs₀) (U : Finset (List (Fin d)))
    (hpf : SCAng.PrefixFree U) (hlen : ∀ γ ∈ U, γ.length ≤ K)
    (hdead : ∀ γ ∈ U, bareRunSlots P bs₀ γ = none) :
    ∑ γ ∈ U, ((d : ℝ)⁻¹) ^ γ.length ≤ SCGreen.bareWindow P K t₀ w₀ := by
  rw [bareWindow_eq_condE P hd K t₀ w₀]
  have h1 := condE_slot_prefixFree hd K w₀ U (fun t' w' => 1 - P.bareInd t' w') (fun _ => 1)
    hpf hlen
    (fun t' w' => by unfold DirectedProblem.bareInd; split_ifs <;> norm_num)
    (fun _ _ => zero_le_one)
    (fun γ hγ w' hw' => by
      have hrun := bareRun_wpre_eq_bareRunSlots P w₀ w' γ (hlen γ hγ) hb₀ hw'
      rw [hdead γ hγ] at hrun
      have hnotlive : ¬ P.bareLiveP (t₀ + K) w' := by
        intro hl
        have his := bareRun_wpre_isSome P w' hl (t₀ + γ.length) (by have := hlen γ hγ; omega)
        unfold DirectedProblem.bareLiveP at his
        rw [hrun] at his; simp at his
      unfold DirectedProblem.bareInd
      rw [if_neg hnotlive]; norm_num)
  simpa only [mul_one] using h1

/-- Exact characterization of which vertices of `T₀` have been removed when `descState` reaches `γ`. -/
lemma descState_not_mem_iff :
    ∀ (γ : List (Fin d)) {T₀ : Finset V} {r₀ p₀ : V} {q : Finset V × V × V} {vs : List V},
      T₀ ⊆ P.S → r₀ ∈ T₀ → p₀ ∉ T₀ → P.G.Adj r₀ p₀ →
      descState P T₀ r₀ p₀ γ = some q → slotWalk P r₀ p₀ γ = some vs →
      ∀ u ∈ T₀, u ∉ q.1 ↔
        ∃ (r : ℕ) (hr : r < γ.length),
          vs[r]? = some u ∨
          ∃ a b : V, vs[r]? = some a ∧ (if r = 0 then some p₀ else vs[r - 1]?) = some b ∧
            u ∈ slotPrior P a b γ[r]
  | [], T₀, r₀, p₀, q, vs, _, _, _, _, hq, _, u, hu => by
    simp only [descState, Option.some.injEq] at hq; subst hq
    simp [hu]
  | k :: rest, T₀, r₀, p₀, q, vs, hS, hr, hp, hadj, hq, hsw, u, hu => by
    rw [descState_cons] at hq
    obtain ⟨q1, hstep, hrest⟩ := Option.bind_eq_some_iff.1 hq
    unfold descStep at hstep
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some v₁ =>
      rw [hs] at hstep; dsimp only at hstep
      split_ifs at hstep with hv₁T
      cases Option.some.inj hstep
      simp only [slotWalk, hs, hS hv₁T, ↓reduceIte] at hsw
      obtain ⟨vs', hsw', rfl⟩ := Option.map_eq_some_iff.1 hsw
      have hadj1 : P.G.Adj r₀ v₁ := (P.slot_adj _ _ _ _ hs).1
      have hne1 : v₁ ≠ r₀ := (P.G.ne_of_adj hadj1).symm
      have hv1_np : v₁ ∉ slotPrior P r₀ p₀ k := fun hm => by
        obtain ⟨j, hjk, hju⟩ := (mem_slotPrior P).1 hm
        exact absurd hjk (by rw [P.slot_inj r₀ (some p₀) j k v₁ hju hs]; exact lt_irrefl _)
      set T1 := (T₀.erase r₀) \ slotPrior P r₀ p₀ k with hT1
      have hT1_sub : T1 ⊆ T₀ := sdiff_subset.trans (erase_subset _ _)
      have hv1_T1 : v₁ ∈ T1 := mem_sdiff.2 ⟨mem_erase.2 ⟨hne1, hv₁T⟩, hv1_np⟩
      have hr0_nT1 : r₀ ∉ T1 := fun h => (mem_erase.1 (mem_sdiff.1 h).1).1 rfl
      have hq_sub : q.1 ⊆ T1 := (descState_inv P rest (hT1_sub.trans hS) hv1_T1 hr0_nT1 hadj1.symm hrest).1
      constructor
      · intro huq
        by_cases hu1 : u ∈ T1
        · obtain ⟨r', hr', hor⟩ := (descState_not_mem_iff rest (hT1_sub.trans hS) hv1_T1 hr0_nT1
            hadj1.symm hrest hsw' u hu1).1 huq
          refine ⟨r' + 1, by simp; omega, ?_⟩
          rcases hor with hv | ⟨a, b, ha, hb, hpr⟩
          · exact Or.inl (by simpa using hv)
          · refine Or.inr ⟨a, b, by simpa using ha, ?_, by simpa using hpr⟩
            cases r' with
            | zero => simpa using hb
            | succ r'' => simpa using hb
        · refine ⟨0, by simp, ?_⟩
          by_cases hur : u = r₀
          · exact Or.inl (by simp [hur])
          · refine Or.inr ⟨r₀, p₀, rfl, rfl, ?_⟩
            by_contra hnp
            exact hu1 (mem_sdiff.2 ⟨mem_erase.2 ⟨hur, hu⟩, hnp⟩)
      · rintro ⟨r, hr_lt, hor⟩
        cases r with
        | zero =>
          rcases hor with hv | ⟨a, b, ha, hb, hpr⟩
          · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
            subst hv; exact fun h => hr0_nT1 (hq_sub h)
          · simp only [List.getElem?_cons_zero, ↓reduceIte, Option.some.injEq] at ha hb
            subst ha; subst hb
            exact fun h => (mem_sdiff.1 (hq_sub h)).2 hpr
        | succ r' =>
          have hr'_lt : r' < rest.length := by simp at hr_lt; omega
          by_cases hu1 : u ∈ T1
          · refine (descState_not_mem_iff rest (hT1_sub.trans hS) hv1_T1 hr0_nT1
              hadj1.symm hrest hsw' u hu1).2 ⟨r', hr'_lt, ?_⟩
            rcases hor with hv | ⟨a, b, ha, hb, hpr⟩
            · exact Or.inl (by simpa using hv)
            · refine Or.inr ⟨a, b, by simpa using ha, ?_, by simpa using hpr⟩
              cases r' with
              | zero => simpa using hb
              | succ r'' => simpa using hb
          · exact fun h => hu1 (hq_sub h)

/-- Helper: trace a nonempty simple vertex list `mid` (`1 ≤ mid.length`) from `bs₀` to a terminal
visited vertex `v_bad ∈ bs₀.visited`, generalizing `exists_slot_path_from_mid` to `length ≥ 1`. -/
lemma exists_slot_path_to_vis {bs₀ : BareState V} (hcv₀ : bs₀.cur ∈ bs₀.visited)
    (hp₀ : bs₀.pred = none → bs₀.cur = P.root)
    (hp₁ : ∀ x, bs₀.pred = some x → P.G.Adj bs₀.cur x ∧ x ∈ bs₀.visited)
    {mid : List V} (hmid_len : 1 ≤ mid.length) (hmid_nd : mid.Nodup)
    (hmid_ch : mid.IsChain P.GS.Adj)
    (hmid_S : ∀ x ∈ mid, x ∈ P.S ∧ x ∉ bs₀.visited)
    {r₀ : V} (hr₀ : mid.head? = some r₀) (hadj₀ : P.G.Adj bs₀.cur r₀)
    {v_last v_bad : V} (hlast : mid.getLast? = some v_last)
    (hadj_bad : P.G.Adj v_last v_bad) (hv_bad_S : v_bad ∈ P.S) (hv_bad_vis : v_bad ∈ bs₀.visited)
    (hbad_ne : mid.length = 1 → bs₀.cur ≠ v_bad) :
    ∃ (γ : List (Fin d)) (bs_end : BareState V),
      γ.length = mid.length + 1 ∧
      bareRunSlots P bs₀ γ.dropLast = some bs_end ∧
      bareRunTrace P bs₀ γ.dropLast = mid ∧
      bareFailTarget P bs₀ γ = some v_bad ∧
      bs_end.cur = v_last ∧
      bareRunSlots P bs₀ γ = none := by
  have hr₀_mem : r₀ ∈ mid := List.mem_of_head? hr₀
  have hr₀_S := hmid_S r₀ hr₀_mem
  have hr₀_pred : bs₀.pred ≠ some r₀ := fun hp => hr₀_S.2 (hp₁ r₀ hp).2
  obtain ⟨s₀, hs₀⟩ := P.slot_cover bs₀.cur bs₀.pred r₀ hr₀_S.1 hadj₀ hr₀_pred hp₀
    (fun x hx => (hp₁ x hx).1)
  rcases Nat.eq_or_lt_of_le hmid_len with h1 | h2
  · -- `mid.length = 1`, so `mid = [r₀]` and `v_last = r₀`
    rcases mid with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at h1
    · simp only [List.head?_cons, Option.some.injEq] at hr₀
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst a; subst v_last
      let bs₁ : BareState V := ⟨insert r₀ bs₀.visited, r₀, some bs₀.cur⟩
      have hstep₀ : bareRunSlots P bs₀ [s₀] = some bs₁ := by
        simp [bareRunSlots, hs₀, hr₀_S.1, hr₀_S.2, bs₁]
      have hne_pred : bs₁.pred ≠ some v_bad := fun hp => hbad_ne rfl (Option.some.inj hp)
      obtain ⟨s_bad, hs_bad⟩ := P.slot_cover bs₁.cur bs₁.pred v_bad hv_bad_S hadj_bad hne_pred
        (fun h => by cases h) (fun x hx => by cases Option.some.inj hx; exact hadj₀.symm)
      refine ⟨[s₀, s_bad], bs₁, rfl, hstep₀, ?_, ?_, rfl, ?_⟩
      · simp [bareRunTrace, hs₀, hr₀_S.1, hr₀_S.2]
      · simp [bareFailTarget, hstep₀, hs_bad]
      · rw [show [s₀, s_bad] = [s₀] ++ [s_bad] from rfl, bareRunSlots_append, hstep₀,
          Option.bind_some]
        simp [bareRunSlots, hs_bad, bs₁, mem_insert_of_mem hv_bad_vis]
    · simp at h1
  · exact exists_slot_path_from_mid P hcv₀ h2 hmid_nd hmid_ch hmid_S hr₀ hs₀ hlast
      hadj_bad hv_bad_S hv_bad_vis

/-- Bare-state predecessor invariant on a bare-live word: `pred = none → cur = root` and
`pred = some x → G.Adj cur x ∧ x ∈ visited`. -/
lemma bareRun_pred_inv : ∀ {m : ℕ} (u : Word d m) {bs : BareState V},
    P.bareRun u = some bs →
    (bs.pred = none → bs.cur = P.root) ∧
    (∀ x, bs.pred = some x → P.G.Adj bs.cur x ∧ x ∈ bs.visited)
  | 0, _, bs, h => by
    simp only [DirectedProblem.bareRun, Option.some.injEq] at h; subst h
    exact ⟨fun _ => rfl, fun _ hx => by cases hx⟩
  | m + 1, u, bs, h => by
    have hrun : (P.bareRun (Fin.tail u)).bind (fun b => P.bareStep b (u 0)) = some bs := h
    obtain ⟨bs₀, hbs₀, hstep⟩ := Option.bind_eq_some_iff.1 hrun
    unfold DirectedProblem.bareStep at hstep
    cases hs : P.slots bs₀.cur bs₀.pred ((u 0).1 (u 0).2) with
    | none => rw [hs] at hstep; simp at hstep
    | some v =>
      rw [hs] at hstep; dsimp only at hstep
      split_ifs at hstep with hv
      cases Option.some.inj hstep
      have hcv₀ := (P.bdc_inv _ bs₀ hbs₀).1
      have hadj : P.G.Adj bs₀.cur v := (P.slot_adj _ _ _ _ hs).1
      exact ⟨(fun h => by cases h), fun x hx => by
        cases Option.some.inj hx; exact ⟨hadj.symm, mem_insert_of_mem hcv₀⟩⟩

/-! ### §8.1 Obstructions `IsObs`, `FirstObs`, `Fih`, and **(Y9)** -/

/-- An obstruction at nonempty `γ` in the ordered-deletion tree from `(r_i, v_i)`: either
unavailable in `H'`, or reaches `visitedB P w`, or reaches a `P.GS`-neighbor of `visitedB P w`. -/
def IsObs (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (γ : List (Fin d)) : Prop :=
  γ ≠ [] ∧
    match descState P (P.S \ pivSet P w) (ordNbr P hd w i) (AH.pivAt P w i) γ with
    | none => True
    | some (_, u, _) => u ∈ visitedB P w ∨ ∃ v ∈ visitedB P w, P.GS.Adj v u

open Classical in
/-- Minimal (prefix-free) obstructions of length `1 ≤ |γ| ≤ h`. -/
def FirstObs (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (h : ℕ) : Finset (List (Fin d)) :=
  (slotWordsUpTo (d := d) h).filter (fun γ =>
    IsObs P hd w i γ ∧ ∀ γ' : List (Fin d), γ' <+: γ → γ' ≠ γ → ¬ IsObs P hd w i γ')

lemma firstObs_prefixFree (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (h : ℕ) :
    SCAng.PrefixFree (FirstObs P hd w i h) := by
  classical
  intro γ₁ h1 γ₂ h2 hpre
  by_contra hne
  exact (mem_filter.1 h2).2.2 γ₁ hpre hne (mem_filter.1 h1).2.1

/-- Total obstruction probability mass `F_{i, h} = ∑_{γ ∈ FirstObs} d^{-|γ|}` (`static.md:195`). -/
def Fih (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (h : ℕ) : ℝ :=
  ∑ γ ∈ FirstObs P hd w i h, ((d : ℝ)⁻¹) ^ γ.length

lemma Fih_nonneg (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (h : ℕ) :
    0 ≤ Fih P hd w i h :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma Fih_mono (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    Fih P hd w i h₁ ≤ Fih P hd w i h₂ := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro γ hγ
  obtain ⟨hsw, ho, hmin⟩ := mem_filter.1 hγ
  have hl := mem_slotWordsUpTo.1 hsw
  exact mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨hl.1, hl.2.trans hle⟩, ho, hmin⟩

/-- Properties of an unstopped node `γ` (no prefix satisfies `IsObs`): both `descState`s exist
with the same `(u, p)`, `slotWalk` is nodup in `P.S \ visitedB`, activities are `λ_c`, and
`bareRunSlots` from `bs_i` along `s_i :: γ` is bare-live. -/
lemma unstopped_props (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) {i : Fin t}
    (hne : ¬ excDep P w i) {γ : List (Fin d)}
    (hun : ∀ σ : List (Fin d), σ <+: γ → ¬ IsObs P hd w i σ) :
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let T10 := P.S.erase v
    let T20 := P.S \ pivSet P w
    ∃ (T₁ T₂ : Finset V) (u p : V) (vs : List V),
      descState P T10 r v γ = some (T₁, u, p) ∧
      descState P T20 r v γ = some (T₂, u, p) ∧
      T₂ = T₁ \ (pivSet P w).erase v ∧
      slotWalk P r v γ = some vs ∧ vs.Nodup ∧
      vs.head? = some r ∧ vs.getLast? = some u ∧
      (∀ x ∈ vs, x ∈ P.S ∧ x ∉ visitedB P w) ∧
      (γ ≠ [] → vs[vs.length - 2]? = some p) ∧
      (γ = [] → u = r ∧ p = v) ∧
      (γ ≠ [] → ¬ ∃ x ∈ visitedB P w, P.GS.Adj x u) ∧
      (∀ {m : ℕ} (Qd : AH.Quadrature d m) (ρ : Fin t → Fin m),
        descAct P (actG P) T10 r v γ = lamc d ∧
        descAct P (actHRest P Qd w ρ r) T20 r v γ = lamc d) := by
  intro r v T10 T20
  have hord := ordNbr_spec P hd w hw hne
  have hrS : r ∈ P.S := hord.2.2.1
  have hrV : r ∉ visitedB P w := hord.2.2.2.1
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    exact hrV (hk ▸ pivAt_mem_visitedB P w hw k)
  have hvS : v ∈ P.S := pivAt_mem_S P w hw i
  have hadj_vr : P.GS.Adj v r := hord.2.2.2.2.1
  have hT2_eq : T20 = T10 \ (pivSet P w).erase v := by
    ext x; simp only [T20, T10, mem_sdiff, mem_erase]
    have hvp : v ∈ pivSet P w := mem_image.2 ⟨i, mem_univ _, rfl⟩
    by_cases hxv : x = v <;> simp [hxv, hvp]
  have hds2_some : (descState P T20 r v γ).isSome = true := by
    cases γ with
    | nil => simp [descState]
    | cons k rest =>
      have hno := hun (k :: rest) (List.prefix_refl _)
      unfold IsObs at hno
      cases h : descState P T20 r v (k :: rest) with
      | none => exact absurd ⟨List.cons_ne_nil _ _, by rw [h]; trivial⟩ hno
      | some _ => rfl
  obtain ⟨⟨T₂, u, p⟩, hds2⟩ := Option.isSome_iff_exists.1 hds2_some
  have hds1 : ∃ T₁, descState P T10 r v γ = some (T₁, u, p) ∧ T₂ = T₁ \ (pivSet P w).erase v := by
    rw [hT2_eq] at hds2
    exact descState_sdiff P γ T10 ((pivSet P w).erase v) r v hds2
  obtain ⟨T₁, hds1, hT12⟩ := hds1
  have hrT2 : r ∈ T20 := mem_sdiff.2 ⟨hrS, hrp⟩
  have hvT2 : v ∉ T20 := fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩)
  obtain ⟨vs, hsw, hnd, hlast, hmemT2, hprev⟩ :=
    slotWalk_of_descState P γ sdiff_subset hrT2 hvT2 hadj_vr.symm.1 hds2
  have hvs_notV : ∀ x ∈ vs, x ∈ P.S ∧ x ∉ visitedB P w := by
    intro x hx
    refine ⟨sdiff_subset (hmemT2 x hx), ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hlen_vs := slotWalk_len P γ r v vs hsw
    cases idx with
    | zero =>
      have h0 : vs[0] = r := Option.some.inj (by
        rw [← List.getElem?_eq_getElem hidx, ← List.head?_eq_getElem?]; exact slotWalk_head P γ r v vs hsw)
      rwa [h0]
    | succ idx' =>
      have hlen_pre : idx' + 1 ≤ γ.length := by omega
      have hpre_un := hun (γ.take (idx' + 1)) (List.take_prefix _ γ)
      have hpre_ne : γ.take (idx' + 1) ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_take_of_le hlen_pre] at this; simp at this
      have hds_pre : ∃ q', descState P T20 r v (γ.take (idx' + 1)) = some q' := by
        have hcat : γ.take (idx' + 1) ++ γ.drop (idx' + 1) = γ := List.take_append_drop _ _
        rw [← hcat, descState_append] at hds2
        obtain ⟨q', hq', _⟩ := Option.bind_eq_some_iff.1 hds2
        exact ⟨q', hq'⟩
      obtain ⟨⟨Tp, up, pp⟩, hds_pre⟩ := hds_pre
      obtain ⟨vsp, hswp, -, hlastp, -, -⟩ :=
        slotWalk_of_descState P (γ.take (idx' + 1)) sdiff_subset hrT2 hvT2 hadj_vr.symm.1 hds_pre
      -- `vsp = vs.take (idx' + 2)` so `up = vs[idx' + 1]`
      have hsw_pre : ∀ (α β : List (Fin d)) (r₀ p₀ : V) (l₁ l₂ : List V),
          slotWalk P r₀ p₀ α = some l₁ → slotWalk P r₀ p₀ (α ++ β) = some l₂ →
          l₁ <+: l₂ := by
        intro α
        induction α with
        | nil =>
          intro β r₀ p₀ l₁ l₂ h1 h2
          simp only [slotWalk, Option.some.injEq] at h1; subst h1
          have hh := slotWalk_head P ([] ++ β) r₀ p₀ l₂ h2
          cases l₂ with
          | nil => simp at hh
          | cons a rest =>
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            exact ⟨rest, rfl⟩
        | cons k rest ih =>
          intro β r₀ p₀ l₁ l₂ h1 h2
          simp only [List.cons_append, slotWalk] at h1 h2
          cases hs : P.slots r₀ (some p₀) k with
          | none => rw [hs] at h1; simp at h1
          | some u0 =>
            rw [hs] at h1 h2; dsimp only at h1 h2
            split_ifs at h1 with hu0
            rw [if_pos hu0] at h2
            obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
            obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
            exact List.cons_prefix_cons.2 ⟨rfl, ih β u0 r₀ l₁' l₂' hl₁' hl₂'⟩
      have hcat : γ.take (idx' + 1) ++ γ.drop (idx' + 1) = γ := List.take_append_drop _ _
      have hvsp_pre : vsp <+: vs := hsw_pre _ _ _ _ _ _ hswp (hcat.symm ▸ hsw)
      have hvsp_len : vsp.length = idx' + 2 := by
        have := slotWalk_len P (γ.take (idx' + 1)) r v vsp hswp
        rw [List.length_take_of_le hlen_pre] at this; exact this
      have hup_eq : up = vs[idx' + 1] := by
        have hl1 : vsp[idx' + 1]? = some up := by
          rw [← hlastp, List.getLast?_eq_getElem?, hvsp_len]; simp
        have hl2 : vsp[idx' + 1]? = vs[idx' + 1]? := by
          obtain ⟨suf, hsuf⟩ := hvsp_pre
          rw [← hsuf, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eq_getElem hidx] at hl2
        exact Option.some.inj (hl1.symm.trans hl2)
      intro hvis
      apply hpre_un
      refine ⟨hpre_ne, ?_⟩
      rw [hds_pre]
      exact Or.inl (hup_eq.symm ▸ hvis)
  have hnot_adj : γ ≠ [] → ¬ ∃ x ∈ visitedB P w, P.GS.Adj x u := by
    intro hγne hex
    apply hun γ (List.prefix_refl γ)
    refine ⟨hγne, ?_⟩
    rw [hds2]
    exact Or.inr hex
  have hnil_eq : γ = [] → u = r ∧ p = v := by
    intro h0; subst h0; simp only [descState, Option.some.injEq] at hds2
    have := Prod.mk.inj hds2
    exact ⟨(Prod.mk.inj this.2).1.symm, (Prod.mk.inj this.2).2.symm⟩
  refine ⟨T₁, T₂, u, p, vs, hds1, hds2, hT12, hsw, hnd, slotWalk_head P γ r v vs hsw, hlast,
    hvs_notV, hprev, hnil_eq, hnot_adj, fun {m} Qd ρ => ⟨?_, ?_⟩⟩
  · unfold descAct; rw [hds1]; dsimp only
    unfold actG; rw [if_pos (hvs_notV u (List.mem_of_getLast? hlast)).1]
  · unfold descAct; rw [hds2]; dsimp only
    unfold actHRest
    split_ifs with hur
    · rfl
    · have hγne : γ ≠ [] := fun h0 => hur (hnil_eq h0).1
      have huV := hvs_notV u (List.mem_of_getLast? hlast)
      exact actH_eq_lamc_of_not_adj_visitedB P Qd w hw ρ huV.1 huV.2 (fun x hx hadj => hnot_adj hγne ⟨x, hx, hadj⟩)

/-- If `slotWalk P r v γ = some vs` is nodup with `vs ⊆ P.S \ visitedB` and `P.slots bsi.cur bsi.pred s_i = some r`,
then `bareRunSlots P bsi (s_i :: γ)` succeeds with trace `vs` and state `(bsi.visited ∪ vs.toFinset, last vs, prev)`. -/
lemma bareRunSlots_of_slotWalk (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {i : Fin t} (hne : ¬ excDep P w i) {bsi : BareState V}
    (hwi : P.bareRun (SCGreen.wpre w i.1 (le_of_lt i.2)) = some bsi)
    {γ : List (Fin d)} {vs : List V}
    (hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ = some vs) (hnd : vs.Nodup)
    (hvs : ∀ x ∈ vs, x ∈ P.S ∧ x ∉ visitedB P w) :
    ∃ bs' : BareState V,
      bareRunSlots P bsi (ordSideSlot P hd w i :: γ) = some bs' ∧
      bareRunTrace P bsi (ordSideSlot P hd w i :: γ) = vs ∧
      bs'.visited = bsi.visited ∪ vs.toFinset ∧
      vs.getLast? = some bs'.cur ∧
      (γ = [] → bs'.pred = some (AH.pivAt P w i)) ∧
      (γ ≠ [] → vs[vs.length - 2]? = bs'.pred) := by
  have hord := ordNbr_spec P hd w hw hne
  obtain ⟨bsi', hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
  rw [bareAt_eq_wpre] at hbai
  have hbsi_eq : bsi' = bsi := Option.some.inj (hbai.symm.trans hwi)
  subst hbsi_eq
  have hsi_slot : P.slots bsi'.cur bsi'.pred (ordSideSlot P hd w i) = some (ordNbr P hd w i) := by
    have := hord.2.1; unfold AH.slotAt at this; rwa [bareAt_eq_wpre, hwi] at this
  have hbsi_sub : bsi'.visited ⊆ visitedB P w := by
    obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
    have hsub := bareRun_wpre_visited_mono P w (le_of_lt i.2) le_rfl hwi (by rwa [wpre_self])
    intro x hx; unfold visitedB; rw [hbsT]; exact hsub hx
  have hr_not_bsi : ordNbr P hd w i ∉ bsi'.visited := fun h => hord.2.2.2.1 (hbsi_sub h)
  -- Helper induction on `γ` starting from any bare state `bs` with `cur = r₀`, `pred = some p₀`, `r₀ ∈ bs.visited`
  have hstep : ∀ (δ : List (Fin d)) (r₀ p₀ : V) (bs : BareState V) (l : List V),
      bs.cur = r₀ → bs.pred = some p₀ → r₀ ∈ bs.visited →
      slotWalk P r₀ p₀ δ = some l → l.Nodup →
      (∀ x ∈ l.tail, x ∈ P.S ∧ x ∉ bs.visited) →
      ∃ bs' : BareState V,
        bareRunSlots P bs δ = some bs' ∧
        bareRunTrace P bs δ = l.tail ∧
        bs'.visited = bs.visited ∪ l.tail.toFinset ∧
        l.getLast? = some bs'.cur ∧
        (δ = [] → bs'.pred = some p₀) ∧
        (δ ≠ [] → l[l.length - 2]? = bs'.pred) := by
    intro δ
    induction δ with
    | nil =>
      intro r₀ p₀ bs l hcur hpred _ hsw' _ _
      simp only [slotWalk, Option.some.injEq] at hsw'; subst hsw'
      refine ⟨bs, rfl, rfl, by simp, by simp [hcur], fun _ => hpred, fun h => absurd rfl h⟩
    | cons k rest ih =>
      intro r₀ p₀ bs l hcur hpred hrv hsw' hnd' hlS
      simp only [slotWalk] at hsw'
      cases hs : P.slots r₀ (some p₀) k with
      | none => rw [hs] at hsw'; simp at hsw'
      | some u =>
        rw [hs] at hsw'; dsimp only at hsw'
        split_ifs at hsw' with huS
        obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hsw'
        have hu_mem_l' : u ∈ l' := List.mem_of_head? (slotWalk_head P rest u r₀ l' hl')
        have hu_prop := hlS u hu_mem_l'
        let bs₁ : BareState V := ⟨insert u bs.visited, u, some r₀⟩
        have hnd_l' : l'.Nodup := (List.nodup_cons.1 hnd').2
        have hl'_tail : ∀ x ∈ l'.tail, x ∈ P.S ∧ x ∉ bs₁.visited := by
          intro x hx
          have hxl' : x ∈ l' := List.mem_of_mem_tail hx
          have hne_u : x ≠ u := by
            rcases l' with _ | ⟨a, rest'⟩
            · simp at hx
            · have ha := slotWalk_head P rest u r₀ (a :: rest') hl'
              simp only [List.head?_cons, Option.some.injEq] at ha; subst a
              exact fun heq => (List.nodup_cons.1 hnd_l').1 (heq ▸ hx)
          exact ⟨(hlS x hxl').1, fun hm => by
            rcases mem_insert.1 hm with rfl | hm'
            · exact hne_u rfl
            · exact (hlS x hxl').2 hm'⟩
        obtain ⟨bs', hrun', htr', hvis', hlast', hnil', hne'⟩ :=
          ih u r₀ bs₁ l' rfl rfl (mem_insert_self _ _) hl' hnd_l' hl'_tail
        have hne_l' : l' ≠ [] := by
          intro he; rw [he] at hl'; have := slotWalk_len P rest u r₀ [] hl'; simp at this
        have hhead_l' : l' = u :: l'.tail := by
          rcases l' with _ | ⟨a, rest'⟩
          · exact absurd rfl hne_l'
          · have ha := slotWalk_head P rest u r₀ (a :: rest') hl'
            simp only [List.head?_cons, Option.some.injEq] at ha; subst a; rfl
        refine ⟨bs', ?_, ?_, ?_, ?_, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ?_⟩
        · simp only [bareRunSlots, hcur, hpred, hs, hu_prop.1, hu_prop.2, not_false_eq_true, and_self, ↓reduceIte]
          exact hrun'
        · simp only [bareRunTrace, hcur, hpred, hs, hu_prop.1, hu_prop.2, not_false_eq_true, and_self, ↓reduceIte,
            List.tail_cons]
          rw [htr']; exact hhead_l'.symm
        · rw [hvis', List.tail_cons, hhead_l']
          ext x; simp [bs₁]
        · rw [List.getLast?_cons_of_ne_nil hne_l']; exact hlast'
        · cases rest with
          | nil =>
            simp only [slotWalk, Option.some.injEq] at hl'; subst hl'
            simp [hnil' rfl]
          | cons k' rest' =>
            have hlen' := slotWalk_len P (k' :: rest') u r₀ l' hl'
            have hge2 : 2 ≤ l'.length := by simp at hlen'; omega
            have heq : (r₀ :: l').length - 2 = (l'.length - 2) + 1 := by simp; omega
            rw [heq, List.getElem?_cons_succ]
            exact hne' (List.cons_ne_nil _ _)
  let bs₁ : BareState V := ⟨insert (ordNbr P hd w i) bsi'.visited, ordNbr P hd w i, some bsi'.cur⟩
  have hvs_head : vs = ordNbr P hd w i :: vs.tail := by
    rcases vs with _ | ⟨a, rest⟩
    · have := slotWalk_head P γ _ _ [] hsw; simp at this
    · have ha := slotWalk_head P γ _ _ (a :: rest) hsw
      simp only [List.head?_cons, Option.some.injEq] at ha; subst a; rfl
  have hvs_tail : ∀ x ∈ vs.tail, x ∈ P.S ∧ x ∉ bs₁.visited := by
    intro x hx
    have hxm : x ∈ vs := List.mem_of_mem_tail hx
    have hne_r : x ≠ ordNbr P hd w i := by
      rw [hvs_head] at hnd
      exact fun heq => (List.nodup_cons.1 hnd).1 (heq ▸ hx)
    exact ⟨(hvs x hxm).1, fun hm => by
      rcases mem_insert.1 hm with rfl | hm'
      · exact hne_r rfl
      · exact (hvs x hxm).2 (hbsi_sub hm')⟩
  obtain ⟨bs', hrun', htr', hvis', hlast', hnil', hne'⟩ :=
    hstep γ (ordNbr P hd w i) (AH.pivAt P w i) bs₁ vs rfl (by simp [bs₁, hcuri])
      (mem_insert_self _ _) hsw hnd hvs_tail
  refine ⟨bs', ?_, ?_, ?_, hlast', hnil', hne'⟩
  · simp only [bareRunSlots, hsi_slot, hord.2.2.1, hr_not_bsi, not_false_eq_true, and_self, ↓reduceIte]
    exact hrun'
  · simp only [bareRunTrace, hsi_slot, hord.2.2.1, hr_not_bsi, not_false_eq_true, and_self, ↓reduceIte]
    rw [htr']; exact hvs_head.symm
  · rw [hvis', hvs_head]
    ext x; simp [bs₁]

open Classical in
/-- **[Y9]** (`static.md:196–198`): sum of obstruction probabilities up to depth `h` across all
non-exceptional departures is bounded by `(d + d²) + 2(d + d²) · cumSum (bareWindow (h + 2))`. -/
theorem y9_bound (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w) (h : ℕ) :
    ∑ i : Fin t, (if ¬ excDep P w i then Fih P hd w i h else 0) ≤
      ((d : ℝ) + (d : ℝ) ^ 2) +
      2 * ((d : ℝ) + (d : ℝ) ^ 2) * cumSum P.bareLiveP (SCGreen.bareWindow P (h + 2)) t w := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨bsT, hbsT⟩ := Option.isSome_iff_exists.1 hw
  have hvisT : visitedB P w = bsT.visited := by unfold visitedB; rw [hbsT]
  -- Canonical prefix-free set of failing bare slot paths of length `≤ h + 2` from any `bs`
  let Ufail : BareState V → Finset (List (Fin d)) := fun bs =>
    (slotWordsUpTo (d := d) (h + 2)).filter (fun η =>
      bareRunSlots P bs η = none ∧ (bareRunSlots P bs η.dropLast).isSome = true)
  have hUfail_pf : ∀ bs, SCAng.PrefixFree (Ufail bs) := by
    intro bs η₁ h1 η₂ h2 hpre
    have h1' := (mem_filter.1 h1).2
    have h2' := (mem_filter.1 h2).2
    by_contra hne
    obtain ⟨suf, hsuf⟩ := hpre
    have hsuf_ne : suf ≠ [] := by intro he; rw [he, List.append_nil] at hsuf; exact hne hsuf
    have hdl : η₁ ++ suf.dropLast = η₂.dropLast := by
      rw [← hsuf, List.dropLast_append_of_ne_nil hsuf_ne]
    rw [← hdl, bareRunSlots_append, h1'.1] at h2'
    simp at h2'
  have hUfail_bd : ∀ {m : ℕ} (u : Word d m) {bs : BareState V},
      P.bareRun u = some bs →
      ∑ η ∈ Ufail bs, ((d : ℝ)⁻¹) ^ η.length ≤ SCGreen.bareWindow P (h + 2) m u :=
    fun {_} u {_} hb => dead_slot_mass_le_bareWindow P hd u hb (Ufail _) (hUfail_pf _)
      (fun _ hη => (mem_slotWordsUpTo.1 (mem_filter.1 hη).1).2)
      (fun _ hη => (mem_filter.1 hη).2.1)
  have hwinT_le1 : SCGreen.bareWindow P (h + 2) t w ≤ 1 := by
    unfold SCGreen.bareWindow
    linarith [(P.bareSurv_bounds hd (h + 2) t w).1]
  let wOf : Fin (t + 1) → Σ m : ℕ, Word d m := fun j =>
    if hj : j.1 < t then ⟨j.1, SCGreen.wpre w j.1 (le_of_lt hj)⟩ else ⟨t, w⟩
  have hbsOf_ex : ∀ j : Fin (t + 1), ∃ bs : BareState V, P.bareRun (wOf j).2 = some bs := by
    intro j
    by_cases hj : j.1 < t
    · dsimp only [wOf]; rw [dif_pos hj]
      obtain ⟨bs, hb, -, -, -⟩ := bareAt_some_of_bareLive P w hw ⟨j.1, hj⟩
      rw [bareAt_eq_wpre] at hb; exact ⟨bs, hb⟩
    · dsimp only [wOf]; rw [dif_neg hj]; exact ⟨bsT, hbsT⟩
  let bsOf : Fin (t + 1) → BareState V := fun j => (hbsOf_ex j).choose
  have hbsOf_run : ∀ j : Fin (t + 1), P.bareRun (wOf j).2 = some (bsOf j) :=
    fun j => (hbsOf_ex j).choose_spec
  have hbsOf_lt : ∀ (i : Fin t), P.bareRun (SCGreen.wpre w i.1 (le_of_lt i.2)) = some (bsOf i.castSucc) := by
    intro i
    have h := hbsOf_run i.castSucc
    dsimp only [wOf, Fin.val_castSucc] at h
    rwa [dif_pos i.2] at h
  have hbsOf_last : bsOf (Fin.last t) = bsT := by
    have h := hbsOf_run (Fin.last t)
    dsimp only [wOf, Fin.val_last] at h
    rw [dif_neg (lt_irrefl t)] at h
    exact Option.some.inj (h.symm.trans hbsT)
  -- Key classification lemma for any non-exceptional `i` and `γ ∈ FirstObs i h`:
  have hclass : ∀ (i : Fin t), ¬ excDep P w i → ∀ γ ∈ FirstObs P hd w i h,
      (ordSideSlot P hd w i :: γ ∈ Ufail (bsOf i.castSucc)) ∨
      (∃ sc : Fin d, (ordSideSlot P hd w i :: γ) ++ [sc] ∈ Ufail (bsOf i.castSucc)) ∨
      (∃ (j : Fin (t + 1)) (η : List (Fin d)), η ∈ Ufail (bsOf j) ∧ η.length = γ.length + 1 ∧
        bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
        slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ.dropLast =
          some (bareRunTrace P (bsOf j) η.dropLast).reverse ∧
        match (bareRunTrace P (bsOf j) η.dropLast).head?,
            (if γ.dropLast = [] then some (AH.pivAt P w i)
             else (bareRunTrace P (bsOf j) η.dropLast)[1]?), γ.getLast? with
        | some u', some p', some k => P.slots u' (some p') k = some (bsOf j).cur
        | _, _, _ => False) ∨
      (∃ (j : Fin (t + 1)) (η : List (Fin d)), η ∈ Ufail (bsOf j) ∧ η.length = γ.length + 2 ∧
        bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
        slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ =
          some (bareRunTrace P (bsOf j) η.dropLast).reverse) := by
    intro i hne γ hγ
    obtain ⟨hsw_u, hobs, hmin⟩ := mem_filter.1 hγ
    have hγ_len := mem_slotWordsUpTo.1 hsw_u
    have hγ_ne : γ ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨γ', k, hγ_eq⟩ : ∃ γ' k, γ = γ' ++ [k] :=
      ⟨γ.dropLast, γ.getLast hγ_ne, (List.dropLast_append_getLast hγ_ne).symm⟩
    have hγ'_un : ∀ σ : List (Fin d), σ <+: γ' → ¬ IsObs P hd w i σ := by
      intro σ hpre
      refine hmin σ (hpre.trans (hγ_eq ▸ List.prefix_append γ' [k])) ?_
      intro heq
      have := hpre.length_le
      rw [heq, hγ_eq] at this; simp at this
    obtain ⟨T₁', T₂', u', p', vs', -, hds2', -, hsw', hnd', hhd', hlast', hvs', hprev', hnil', -, -⟩ :=
      unstopped_props P hd w hw hne hγ'_un
    have hwi := hbsOf_lt i
    obtain ⟨bs', hbr', htr', hvis', hcur', hpr_nil', hpr_ne'⟩ :=
      bareRunSlots_of_slotWalk P hd w hw hne hwi hsw' hnd' hvs'
    have hcur_eq : bs'.cur = u' := Option.some.inj (hcur'.symm.trans hlast')
    have hpred_eq : bs'.pred = some p' := by
      by_cases h0 : γ' = []
      · rw [hpr_nil' h0, (hnil' h0).2]
      · rw [← hpr_ne' h0, hprev' h0]
    have hord := ordNbr_spec P hd w hw hne
    have hsi_ne : (ordSideSlot P hd w i :: γ).dropLast = ordSideSlot P hd w i :: γ' := by
      rw [hγ_eq, ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil k [])]
      simp
    -- Case split on `P.slots u' (some p') k`
    cases hsl : P.slots u' (some p') k with
    | none =>
      left
      refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, ?_, ?_⟩
      · rw [hγ_eq, ← List.cons_append, bareRunSlots_append, hbr', Option.bind_some]
        simp [bareRunSlots, hcur_eq, hpred_eq, hsl]
      · rw [hsi_ne, hbr']; rfl
    | some u =>
      by_cases huS : u ∈ P.S
      · by_cases hu_bs' : u ∈ bs'.visited
        · -- Forward 1-step fail at `bs_i`
          left
          refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, ?_, ?_⟩
          · rw [hγ_eq, ← List.cons_append, bareRunSlots_append, hbr', Option.bind_some]
            simp [bareRunSlots, hcur_eq, hpred_eq, hsl, hu_bs']
          · rw [hsi_ne, hbr']; rfl
        · -- `u ∈ P.S \ bs'.visited`: `s_i :: γ` is bare-live, reaching `bs''` with `cur = u, pred = some u'`!
          let bs'' : BareState V := ⟨insert u bs'.visited, u, some u'⟩
          have hbr'' : bareRunSlots P (bsOf i.castSucc) (ordSideSlot P hd w i :: γ) = some bs'' := by
            rw [hγ_eq, ← List.cons_append, bareRunSlots_append, hbr', Option.bind_some]
            simp [bareRunSlots, hcur_eq, hpred_eq, hsl, huS, hu_bs', bs'']
          have hadj_u'u : P.G.Adj u' u := (P.slot_adj _ _ _ _ hsl).1
          have hsw_γ : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ = some (vs' ++ [u]) := by
            -- Prove `slotWalk (γ' ++ [k]) = some (vs' ++ [u])`
            have hstep_sw : ∀ (δ : List (Fin d)) (r₀ p₀ : V) (l : List V),
                slotWalk P r₀ p₀ δ = some l →
                ∀ (u0 p0 : V), l.getLast? = some u0 →
                (δ = [] → p0 = p₀) → (δ ≠ [] → l[l.length - 2]? = some p0) →
                P.slots u0 (some p0) k = some u →
                slotWalk P r₀ p₀ (δ ++ [k]) = some (l ++ [u]) := by
              intro δ
              induction δ with
              | nil =>
                intro r₀ p₀ l hl u0 p0 hlu hp0 _ hsl0
                simp only [slotWalk, Option.some.injEq] at hl; subst hl
                simp only [List.getLast?_singleton, Option.some.injEq] at hlu; subst u0
                have := hp0 rfl; subst p0
                simp [slotWalk, hsl0, huS]
              | cons k0 rest ih =>
                intro r₀ p₀ l hl u0 p0 hlu _ hpne hsl0
                simp only [slotWalk] at hl
                cases hs0 : P.slots r₀ (some p₀) k0 with
                | none => rw [hs0] at hl; simp at hl
                | some v0 =>
                  rw [hs0] at hl; dsimp only at hl
                  split_ifs at hl with hv0
                  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hl
                  have hnel' : l' ≠ [] := by
                    intro he; rw [he] at hl'; have := slotWalk_len P rest v0 r₀ [] hl'; simp at this
                  have hlu' : l'.getLast? = some u0 := by
                    rwa [List.getLast?_cons_of_ne_nil hnel'] at hlu
                  have hrec : slotWalk P v0 r₀ (rest ++ [k]) = some (l' ++ [u]) := by
                    refine ih v0 r₀ l' hl' u0 p0 hlu' ?_ ?_ hsl0
                    · intro hr0; subst hr0
                      simp only [slotWalk, Option.some.injEq] at hl'; subst hl'
                      have := hpne (List.cons_ne_nil _ _); simp at this; exact this.symm
                    · intro hrne
                      have hlen' := slotWalk_len P rest v0 r₀ l' hl'
                      have hge2 : 2 ≤ l'.length := by cases rest <;> simp at hlen' hrne ⊢; omega
                      have heq : (r₀ :: l').length - 2 = (l'.length - 2) + 1 := by simp; omega
                      have := hpne (List.cons_ne_nil _ _)
                      rwa [heq, List.getElem?_cons_succ] at this
                  simp [List.cons_append, slotWalk, hs0, hv0, hrec]
            rw [hγ_eq]
            exact hstep_sw γ' _ _ vs' hsw' u' p' hlast' (fun h0 => (hnil' h0).2) hprev' hsl
          -- Helper: locate any vertex `v ∈ visitedB P w \ (bsOf i.castSucc).visited` at some `j > i`
          have hlocate_vis : ∀ v ∈ visitedB P w, v ∉ (bsOf i.castSucc).visited →
              ∃ j : Fin (t + 1), (bsOf j).cur = v ∧ AH.pivAt P w i ∈ (bsOf j).visited ∧
                AH.pivAt P w i ≠ (bsOf j).cur := by
            intro v hvV hv_not_i
            rw [hvisT] at hvV
            have hmem_path := (SCGreen.bare_path_mass_spec P w bsT hbsT).2.2.2.1 v |>.1 hvV
            -- `v` is either `bsT.cur` (`j = last t`) or `AH.pivAt P w k` for some `k : Fin t`
            have hvt_eq : visitedB P w = insert bsT.cur (pivSet P w) := visitedB_eq_insert_pivSet P w hbsT
            rw [← hvisT, hvt_eq, mem_insert] at hvV
            rcases hvV with rfl | hv_piv
            · refine ⟨Fin.last t, by rw [hbsOf_last], ?_, ?_⟩
              · rw [hbsOf_last]
                have := pivAt_mem_visitedB P w hw i
                rwa [hvisT] at this
              · rw [hbsOf_last]
                intro heq
                -- `bsT.cur` is newly inserted at step `t` (`t ≥ 1`), so `bsT.cur ∉ (bs_{t-1}).visited`,
                -- whereas `AH.pivAt P w i ∈ (bs_{t-1}).visited` (since `i.1 ≤ t - 1`)!
                have ht1 : 1 ≤ t := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
                obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
                have hrun_t : (P.bareRun (Fin.tail w)).bind (fun b => P.bareStep b (w 0)) = some bsT := hbsT
                obtain ⟨bs_prev, hbs_prev, hstep_t⟩ := Option.bind_eq_some_iff.1 hrun_t
                unfold DirectedProblem.bareStep at hstep_t
                cases hs : P.slots bs_prev.cur bs_prev.pred ((w 0).1 (w 0).2) with
                | none => rw [hs] at hstep_t; simp at hstep_t
                | some u_t =>
                  rw [hs] at hstep_t; dsimp only at hstep_t
                  split_ifs at hstep_t with hut
                  cases Option.some.inj hstep_t
                  have hpre_last : P.bareRun (SCGreen.wpre w t' (Nat.le_succ t')) = some bs_prev := by
                    rw [wpre_last]; exact hbs_prev
                  have hsub := bareRun_wpre_visited_mono P w (show i.1 ≤ t' by omega) (Nat.le_succ t') hwi hpre_last
                  have hcur_i : (bsOf i.castSucc).cur = AH.pivAt P w i := by
                    obtain ⟨bi, hbi, hci, -, -⟩ := bareAt_some_of_bareLive P w hw i
                    rw [bareAt_eq_wpre] at hbi
                    rw [Option.some.inj (hwi.symm.trans hbi)]; exact hci
                  have hvi_prev : AH.pivAt P w i ∈ bs_prev.visited :=
                    hsub (hcur_i ▸ (P.bdc_inv _ _ hwi).1)
                  dsimp only at heq
                  exact hut.2 (heq ▸ hvi_prev)
            · obtain ⟨j, -, rfl⟩ := mem_image.1 hv_piv
              have hj_gt : i < j := by
                by_contra hle
                have hjle : j.1 ≤ i.1 := by omega
                obtain ⟨bsj, hbj, hcurj, hcvj, -⟩ := bareAt_some_of_bareLive P w hw j
                rw [bareAt_eq_wpre] at hbj
                have hsub := bareRun_wpre_visited_mono P w hjle (le_of_lt i.2) hbj hwi
                exact hv_not_i (hsub (hcurj ▸ hcvj))
              obtain ⟨bsj, hbj, hcurj, -, -⟩ := bareAt_some_of_bareLive P w hw j
              rw [bareAt_eq_wpre] at hbj
              have hbsj_eq : bsOf j.castSucc = bsj := Option.some.inj ((hbsOf_lt j).symm.trans hbj)
              have hvi_in_j : AH.pivAt P w i ∈ (bsOf j.castSucc).visited := by
                have hsub := bareRun_wpre_visited_mono P w (le_of_lt hj_gt) (le_of_lt j.2) hwi (hbsOf_lt j)
                have hcv_i := (P.bdc_inv _ _ hwi).1
                have hcur_i : (bsOf i.castSucc).cur = AH.pivAt P w i := by
                  obtain ⟨bi, hbi, hci, -, -⟩ := bareAt_some_of_bareLive P w hw i
                  rw [bareAt_eq_wpre] at hbi
                  rw [Option.some.inj (hwi.symm.trans hbi)]; exact hci
                exact hsub (hcur_i ▸ hcv_i)
              exact ⟨j.castSucc, by rw [hbsj_eq, hcurj], hvi_in_j, by
                rw [hbsj_eq, hcurj]; exact fun heq => (ne_of_lt hj_gt) (pivAt_inj P w hw heq)⟩
          -- Subcase split on why `γ` is obstructed!
          by_cases hu_vis : u ∈ visitedB P w
          · -- Case 4: `u ∈ visitedB P w \ bs'.visited ⊆ visitedB \ bsi.visited`
            have hu_not_i : u ∉ (bsOf i.castSucc).visited := fun hm =>
              hu_bs' (hvis'.symm ▸ mem_union_left _ hm)
            obtain ⟨j, hj_cur, hvi_j, hvi_ne⟩ := hlocate_vis u hu_vis hu_not_i
            -- Reversed path `vs'.reverse` from `bsOf j` (`cur = u`) to `v_i`!
            have hmid_len : 1 ≤ vs'.reverse.length := by
              rw [List.length_reverse, slotWalk_len P γ' _ _ vs' hsw']; omega
            have hmid_nd : vs'.reverse.Nodup := List.nodup_reverse.2 hnd'
            have hmid_ch : vs'.reverse.IsChain P.GS.Adj := by
              rw [List.isChain_reverse]
              exact (slotWalk_chain P γ' _ _ vs' hord.2.2.1 hsw').imp (fun _ _ h => h.symm)
            have hbsj_sub : (bsOf j).visited ⊆ visitedB P w := by
              have hrunj := hbsOf_run j
              by_cases hjlt : j.1 < t
              · dsimp only [wOf] at hrunj; rw [dif_pos hjlt] at hrunj
                have hsub := bareRun_wpre_visited_mono P w (le_of_lt hjlt) le_rfl hrunj (by rwa [wpre_self])
                intro x hx; rw [hvisT]; exact hsub hx
              · have hj_eq : j = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
                subst hj_eq; rw [hbsOf_last, hvisT]
            have hmid_S : ∀ x ∈ vs'.reverse, x ∈ P.S ∧ x ∉ (bsOf j).visited := fun x hx =>
              let hx' := hvs' x (List.mem_reverse.1 hx)
              ⟨hx'.1, fun hm => hx'.2 (hbsj_sub hm)⟩
            have hmid_hd : vs'.reverse.head? = some u' := by rw [List.head?_reverse]; exact hlast'
            have hmid_last : vs'.reverse.getLast? = some (ordNbr P hd w i) := by
              rw [List.getLast?_reverse]; exact hhd'
            have hpinv := bareRun_pred_inv P (wOf j).2 (hbsOf_run j)
            have hcvj := (P.bdc_inv _ _ (hbsOf_run j)).1
            obtain ⟨η, bs_end, hη_len, hη_live, hη_tr, hη_targ, -, hη_dead⟩ :=
              exists_slot_path_to_vis P hcvj hpinv.1 hpinv.2 hmid_len hmid_nd hmid_ch hmid_S
                hmid_hd (hj_cur.symm ▸ hadj_u'u.symm) hmid_last hord.2.2.2.2.1.symm.1
                (pivAt_mem_S P w hw i) hvi_j (fun _ => hvi_ne.symm)
            have hη_in : η ∈ Ufail (bsOf j) := mem_filter.2 ⟨mem_slotWordsUpTo.2
              ⟨by omega, by rw [hη_len, List.length_reverse, slotWalk_len P γ' _ _ vs' hsw']; simp [hγ_eq] at hγ_len; omega⟩,
              hη_dead, by simp [hη_live]⟩
            right; right; left
            refine ⟨j, η, hη_in, ?_, hη_targ, ?_, ?_⟩
            · rw [hη_len, List.length_reverse, slotWalk_len P γ' _ _ vs' hsw', hγ_eq]; simp
            · rw [hγ_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil k []), List.dropLast_singleton,
                List.append_nil, hη_tr, List.reverse_reverse]; exact hsw'
            · rw [hγ_eq, List.dropLast_append_of_ne_nil (List.cons_ne_nil k []), List.dropLast_singleton,
                List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil k []),
                List.getLast?_singleton, hη_tr, hmid_hd]
              by_cases h0 : γ' = []
              · rw [if_pos h0]; dsimp only; rw [← (hnil' h0).2, hj_cur]; exact hsl
              · rw [if_neg h0]
                have hget1 : vs'.reverse[1]? = some p' := by
                  have hlen' := slotWalk_len P γ' _ _ vs' hsw'
                  have hge2 : 2 ≤ vs'.length := by
                    cases γ' with | nil => exact absurd rfl h0 | cons _ _ => simp at hlen'; omega
                  rw [List.getElem?_reverse (by omega), show vs'.length - 1 - 1 = vs'.length - 2 by omega, hprev' h0]
                rw [hget1]; dsimp only; rw [hj_cur]; exact hsl
          · -- `u ∈ P.S \ visitedB P w` and `u ∉ bs'.visited`:
            -- Check whether `u ∈ T₂'` (Case 5: adjacent to `visitedB`) or `u ∉ T₂'` (Case 3: prior sibling!)
            by_cases hu_T2' : u ∈ T₂'
            · -- Then `descState P (P.S \ pivSet) r_i v_i γ = some (_, u, u')`, so by `IsObs`, `∃ v ∈ visitedB, P.GS.Adj v u`!
              have hds2_γ : ∃ T₂'', descState P (P.S \ pivSet P w) (ordNbr P hd w i) (AH.pivAt P w i) γ =
                  some (T₂'', u, u') := by
                rw [hγ_eq, descState_append, hds2', Option.bind_some]
                simp [descState, descStep, hsl, hu_T2']
              obtain ⟨T₂'', hds2_γ⟩ := hds2_γ
              have hadj_vis : ∃ v ∈ visitedB P w, P.GS.Adj v u := by
                have ho := hobs.2
                rw [hds2_γ] at ho
                exact ho.resolve_left hu_vis
              obtain ⟨v, hvV, hvu⟩ := hadj_vis
              by_cases hv_i : v ∈ (bsOf i.castSucc).visited
              · -- Case 5a: `v ∈ bsi.visited ⊆ bs''.visited`, `v ≠ u'` (since `v ∈ visitedB, u' ∉ visitedB`)
                have hvu' : v ≠ u' := fun h => (hvs' u' (List.mem_of_getLast? hlast')).2 (h ▸ hvV)
                obtain ⟨sc, hsc⟩ := P.slot_cover u (some u') v hvu.2.1 hvu.1.symm
                  (fun hp => hvu' (Option.some.inj hp).symm) (fun h => by cases h)
                  (fun x hx => by cases Option.some.inj hx; exact hadj_u'u.symm)
                right; left
                refine ⟨sc, mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, ?_, ?_⟩⟩
                · rw [bareRunSlots_append, hbr'', Option.bind_some]
                  simp [bareRunSlots, bs'', hsc, mem_insert_of_mem (hvis'.symm ▸ mem_union_left _ hv_i)]
                · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil sc []), List.dropLast_singleton,
                    List.append_nil, hbr'']; rfl
              · -- Case 5b: `v ∈ visitedB \ bsi.visited`, reverse `vs' ++ [u]` from `bsOf j` (`cur = v`)!
                obtain ⟨j, hj_cur, hvi_j, hvi_ne⟩ := hlocate_vis v hvV hv_i
                set mid := (vs' ++ [u]).reverse
                have hmid_len : 1 ≤ mid.length := by simp [mid]
                have hu_not_vs' : u ∉ vs' := fun hm => hu_bs' (hvis'.symm ▸ mem_union_right _ (List.mem_toFinset.2 hm))
                have hmid_nd : mid.Nodup := List.nodup_reverse.2
                  (List.nodup_append.2 ⟨hnd', List.nodup_singleton u, fun a ha b hb heq => by
                    rw [List.mem_singleton.1 hb] at heq; exact hu_not_vs' (heq ▸ ha)⟩)
                have hmid_ch : mid.IsChain P.GS.Adj := by
                  rw [List.isChain_reverse]
                  exact (slotWalk_chain P γ _ _ (vs' ++ [u]) hord.2.2.1 hsw_γ).imp (fun _ _ h => h.symm)
                have hbsj_sub : (bsOf j).visited ⊆ visitedB P w := by
                  have hrunj := hbsOf_run j
                  by_cases hjlt : j.1 < t
                  · dsimp only [wOf] at hrunj; rw [dif_pos hjlt] at hrunj
                    have hsub := bareRun_wpre_visited_mono P w (le_of_lt hjlt) le_rfl hrunj (by rwa [wpre_self])
                    intro x hx; rw [hvisT]; exact hsub hx
                  · have hj_eq : j = Fin.last t := Fin.ext (by simp [Fin.val_last]; omega)
                    subst hj_eq; rw [hbsOf_last, hvisT]
                have hmid_S : ∀ x ∈ mid, x ∈ P.S ∧ x ∉ (bsOf j).visited := by
                  intro x hx
                  rcases List.mem_append.1 (List.mem_reverse.1 hx) with h1 | h2
                  · exact ⟨(hvs' x h1).1, fun hm => (hvs' x h1).2 (hbsj_sub hm)⟩
                  · rw [List.mem_singleton.1 h2]; exact ⟨huS, fun hm => hu_vis (hbsj_sub hm)⟩
                have hmid_hd : mid.head? = some u := by simp [mid]
                have hmid_last : mid.getLast? = some (ordNbr P hd w i) := by
                  rw [List.getLast?_reverse, List.head?_append, hhd']; rfl
                have hpinv := bareRun_pred_inv P (wOf j).2 (hbsOf_run j)
                have hcvj := (P.bdc_inv _ _ (hbsOf_run j)).1
                obtain ⟨η, bs_end, hη_len, hη_live, hη_tr, hη_targ, -, hη_dead⟩ :=
                  exists_slot_path_to_vis P hcvj hpinv.1 hpinv.2 hmid_len hmid_nd hmid_ch hmid_S
                    hmid_hd (hj_cur.symm ▸ hvu.1) hmid_last hord.2.2.2.2.1.symm.1
                    (pivAt_mem_S P w hw i) hvi_j (fun _ => hvi_ne.symm)
                have hη_in : η ∈ Ufail (bsOf j) := mem_filter.2 ⟨mem_slotWordsUpTo.2
                  ⟨by omega, by rw [hη_len]; simp [mid, slotWalk_len P γ' _ _ vs' hsw']; simp [hγ_eq] at hγ_len; omega⟩,
                  hη_dead, by simp [hη_live]⟩
                right; right; right
                refine ⟨j, η, hη_in, ?_, hη_targ, ?_⟩
                · rw [hη_len]; simp [mid, slotWalk_len P γ' _ _ vs' hsw', hγ_eq]
                · rw [hη_tr, List.reverse_reverse]; exact hsw_γ
            · -- Case 3: `u ∈ P.S \ visitedB` (so `u ∈ T₂₀`), `u ∉ bs'.visited` (so `u ∉ vs'`), `u ∉ T₂'`:
              -- By `descState_not_mem_iff`, `u` is a prior sibling of some `a = vs'[r]` (`r < γ'.length`)!
              have hu_T20 : u ∈ P.S \ pivSet P w := mem_sdiff.2 ⟨huS, fun h => by
                obtain ⟨m, -, rfl⟩ := mem_image.1 h; exact hu_vis (pivAt_mem_visitedB P w hw m)⟩
              have hrT20 : ordNbr P hd w i ∈ P.S \ pivSet P w := mem_sdiff.2 ⟨hord.2.2.1, fun h => by
                obtain ⟨m, -, hm⟩ := mem_image.1 h; exact hord.2.2.2.1 (hm ▸ pivAt_mem_visitedB P w hw m)⟩
              have hvT20 : AH.pivAt P w i ∉ P.S \ pivSet P w := fun h =>
                (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩)
              obtain ⟨r, hr_lt, hor⟩ := (descState_not_mem_iff P γ' sdiff_subset hrT20 hvT20
                hord.2.2.2.2.1.symm.1 hds2' hsw' u hu_T20).1 hu_T2'
              have hu_not_vs' : u ∉ vs' := fun hm => hu_bs' (hvis'.symm ▸ mem_union_right _ (List.mem_toFinset.2 hm))
              rcases hor with hvr | ⟨a, b, ha, -, hpr⟩
              · exact absurd (List.mem_of_getElem? hvr) hu_not_vs'
              · obtain ⟨j0, -, hju⟩ := (mem_slotPrior P).1 hpr
                have hau : P.G.Adj a u := (P.slot_adj _ _ _ _ hju).1
                have ha_vs' : a ∈ vs' := List.mem_of_getElem? ha
                have ha_ne_u' : a ≠ u' := by
                  have hlen' := slotWalk_len P γ' _ _ vs' hsw'
                  have hu'_get : vs'[γ'.length]? = some u' := by
                    rw [← hlast', List.getLast?_eq_getElem?, hlen']; simp
                  intro heq; subst heq
                  have h1 : vs'[r] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact ha)
                  have h2 : vs'[γ'.length] = a := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact hu'_get)
                  have hinj := (List.nodup_iff_injective_getElem.1 hnd') (a₁ := ⟨r, by omega⟩) (a₂ := ⟨γ'.length, by omega⟩) (h1.trans h2.symm)
                  have := congrArg Fin.val hinj; simp at this; omega
                have ha_S : a ∈ P.S := (hvs' a ha_vs').1
                obtain ⟨sc, hsc⟩ := P.slot_cover u (some u') a ha_S hau.symm
                  (fun hp => ha_ne_u' (Option.some.inj hp).symm) (fun h => by cases h)
                  (fun x hx => by cases Option.some.inj hx; exact hadj_u'u.symm)
                right; left
                refine ⟨sc, mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, ?_, ?_⟩⟩
                · rw [bareRunSlots_append, hbr'', Option.bind_some]
                  simp [bareRunSlots, bs'', hsc, mem_insert_of_mem (hvis'.symm ▸ mem_union_right _ (List.mem_toFinset.2 ha_vs'))]
                · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil sc []), List.dropLast_singleton,
                    List.append_nil, hbr'']; rfl
      · -- `u ∉ P.S`: forward 1-step fail at `bs_i`
        left
        refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, ?_, ?_⟩
        · rw [hγ_eq, ← List.cons_append, bareRunSlots_append, hbr', Option.bind_some]
          simp [bareRunSlots, hcur_eq, hpred_eq, hsl, huS]
        · rw [hsi_ne, hbr']; rfl
  -- Now sum over all non-exceptional `i` and `γ ∈ FirstObs i h` using the 4-way classification!
  -- Define 4 non-negative indicators over `(j : Fin (t + 1), η ∈ Ufail (bsOf j))` and apply `sum_comm_le`:
  have hpart_i : ∀ (i : Fin t),
      (if ¬ excDep P w i then Fih P hd w i h else 0) ≤
      (if ¬ excDep P w i then
        ((d : ℝ) + (d : ℝ) ^ 2) * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length +
        ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
          ((if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length else 0))
      else 0) := by
    intro i
    by_cases hne : ¬ excDep P w i
    · rw [if_pos hne, if_pos hne]
      unfold Fih
      -- Split `FirstObs` into forward (A1 ∨ A2) and backward (B1 ∨ B2)
      let F_A1 := (FirstObs P hd w i h).filter (fun γ => ordSideSlot P hd w i :: γ ∈ Ufail (bsOf i.castSucc))
      let F_A2 := (FirstObs P hd w i h).filter (fun γ =>
        ∃ sc : Fin d, (ordSideSlot P hd w i :: γ) ++ [sc] ∈ Ufail (bsOf i.castSucc))
      let F_B1 := (FirstObs P hd w i h).filter (fun γ =>
        ∃ (j : Fin (t + 1)) (η : List (Fin d)), η ∈ Ufail (bsOf j) ∧ η.length = γ.length + 1 ∧
          bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
          slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ.dropLast =
            some (bareRunTrace P (bsOf j) η.dropLast).reverse ∧
          match (bareRunTrace P (bsOf j) η.dropLast).head?,
              (if γ.dropLast = [] then some (AH.pivAt P w i)
               else (bareRunTrace P (bsOf j) η.dropLast)[1]?), γ.getLast? with
          | some u', some p', some k => P.slots u' (some p') k = some (bsOf j).cur
          | _, _, _ => False)
      let F_B2 := (FirstObs P hd w i h).filter (fun γ =>
        ∃ (j : Fin (t + 1)) (η : List (Fin d)), η ∈ Ufail (bsOf j) ∧ η.length = γ.length + 2 ∧
          bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
          slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ =
            some (bareRunTrace P (bsOf j) η.dropLast).reverse)
      have hcov : ∑ γ ∈ FirstObs P hd w i h, ((d : ℝ)⁻¹) ^ γ.length ≤
          ∑ γ ∈ F_A1, ((d : ℝ)⁻¹) ^ γ.length + ∑ γ ∈ F_A2, ((d : ℝ)⁻¹) ^ γ.length +
          ∑ γ ∈ F_B1, ((d : ℝ)⁻¹) ^ γ.length + ∑ γ ∈ F_B2, ((d : ℝ)⁻¹) ^ γ.length := by
        simp only [F_A1, F_A2, F_B1, F_B2, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun γ hγ => ?_
        rcases hclass i hne γ hγ with h1 | h2 | h3 | h4
        · rw [if_pos h1]
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
            (by split_ifs <;> positivity)) (by split_ifs <;> positivity)) (by split_ifs <;> positivity)
        · rw [if_pos h2]
          exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
            (by split_ifs <;> positivity) le_rfl) (by split_ifs <;> positivity)) (by split_ifs <;> positivity)
        · rw [if_pos h3]
          exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (add_nonneg
            (by split_ifs <;> positivity) (by split_ifs <;> positivity)) le_rfl) (by split_ifs <;> positivity)
        · rw [if_pos h4]
          exact le_add_of_nonneg_of_le (add_nonneg (add_nonneg
            (by split_ifs <;> positivity) (by split_ifs <;> positivity)) (by split_ifs <;> positivity)) le_rfl
      -- Bound A1: `∑ γ ∈ F_A1, d^{-|γ|} ≤ d * ∑ η ∈ Ufail (bsOf i.castSucc), d^{-|η|}`
      have hA1 : ∑ γ ∈ F_A1, ((d : ℝ)⁻¹) ^ γ.length ≤
          (d : ℝ) * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length := by
        rw [Finset.mul_sum]
        have h1 : ∀ γ ∈ F_A1, ((d : ℝ)⁻¹) ^ γ.length ≤
            ∑ η ∈ Ufail (bsOf i.castSucc),
              if η = ordSideSlot P hd w i :: γ then (d : ℝ) * ((d : ℝ)⁻¹) ^ η.length else 0 := by
          intro γ hγ
          have hmem := (mem_filter.1 hγ).2
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) hmem)
          rw [if_pos rfl, List.length_cons, pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
        refine (Finset.sum_le_sum h1).trans (sum_comm_le fun η _ => ?_)
        by_cases hex : ∃ γ₀ ∈ F_A1, η = ordSideSlot P hd w i :: γ₀
        · obtain ⟨γ₀, hγ₀, rfl⟩ := hex
          rw [Finset.sum_eq_single γ₀]
          · rw [if_pos rfl]
          · intro γ _ hne'; rw [if_neg (fun h => hne' (List.cons.inj h).2.symm)]
          · intro h; exact absurd hγ₀ h
        · push Not at hex
          refine le_of_eq_of_le (Finset.sum_eq_zero fun γ hγ => by rw [if_neg (hex γ hγ)]) (by positivity)
      -- Bound A2: `∑ γ ∈ F_A2, d^{-|γ|} ≤ d^2 * ∑ η ∈ Ufail (bsOf i.castSucc), d^{-|η|}`
      have hA2 : ∑ γ ∈ F_A2, ((d : ℝ)⁻¹) ^ γ.length ≤
          (d : ℝ) ^ 2 * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length := by
        rw [Finset.mul_sum]
        have h1 : ∀ γ ∈ F_A2, ((d : ℝ)⁻¹) ^ γ.length ≤
            ∑ η ∈ Ufail (bsOf i.castSucc),
              if η.tail.dropLast = γ ∧ η.length = γ.length + 2 then
                (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ η.length
              else 0 := by
          intro γ hγ
          obtain ⟨sc, hmem⟩ := (mem_filter.1 hγ).2
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) hmem)
          have htd : ((ordSideSlot P hd w i :: γ) ++ [sc]).tail.dropLast = γ := by
            simp [List.dropLast_append_of_ne_nil (List.cons_ne_nil sc [])]
          have hlen : ((ordSideSlot P hd w i :: γ) ++ [sc]).length = γ.length + 2 := by simp
          rw [if_pos ⟨htd, hlen⟩, hlen, pow_add, pow_two]
          refine le_of_eq ?_
          calc ((d : ℝ)⁻¹) ^ γ.length
              = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ γ.length := by
                rw [mul_inv_cancel₀ hd0.ne', one_mul, one_mul]
            _ = _ := by ring
        refine (Finset.sum_le_sum h1).trans (sum_comm_le fun η _ => ?_)
        by_cases hmem : η.tail.dropLast ∈ F_A2
        · rw [Finset.sum_eq_single η.tail.dropLast]
          · split_ifs
            · exact le_rfl
            · positivity
          · intro γ _ hne'; rw [if_neg (fun hc => hne' hc.1.symm)]
          · intro h; exact absurd hmem h
        · refine le_of_eq_of_le (Finset.sum_eq_zero fun γ hγ => ?_) (by positivity)
          rw [if_neg]; intro hc; exact hmem (hc.1 ▸ hγ)
      -- Bound B1: `∑ γ ∈ F_B1, d^{-|γ|} ≤ ∑ j, ∑ η ∈ Ufail (bsOf j), [targ = v_i] d * d^{-|η|}`
      have hB1 : ∑ γ ∈ F_B1, ((d : ℝ)⁻¹) ^ γ.length ≤
          ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              (d : ℝ) * ((d : ℝ)⁻¹) ^ η.length else 0 := by
        let cond1 : Fin (t + 1) → List (Fin d) → List (Fin d) → Prop := fun j η γ =>
          η.length = γ.length + 1 ∧
          bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
          slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ.dropLast =
            some (bareRunTrace P (bsOf j) η.dropLast).reverse ∧
          match (bareRunTrace P (bsOf j) η.dropLast).head?,
              (if γ.dropLast = [] then some (AH.pivAt P w i)
               else (bareRunTrace P (bsOf j) η.dropLast)[1]?), γ.getLast? with
          | some u', some p', some k => P.slots u' (some p') k = some (bsOf j).cur
          | _, _, _ => False
        have h1 : ∀ γ ∈ F_B1, ((d : ℝ)⁻¹) ^ γ.length ≤
            ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
              if cond1 j η γ then (d : ℝ) * ((d : ℝ)⁻¹) ^ η.length else 0 := by
          intro γ hγ
          obtain ⟨j, η, hη, hc⟩ := (mem_filter.1 hγ).2
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (mem_univ j))
          refine le_trans ?_ (Finset.single_le_sum (f := fun η => if cond1 j η γ then (d : ℝ) * ((d : ℝ)⁻¹) ^ η.length else 0)
            (fun _ _ => by split_ifs <;> positivity) hη)
          rw [if_pos hc, hc.1, pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
        refine (Finset.sum_le_sum h1).trans (sum_comm_le fun j _ => sum_comm_le fun η _ => ?_)
        by_cases htarg : bareFailTarget P (bsOf j) η = some (AH.pivAt P w i)
        · rw [if_pos htarg]
          by_cases hex : ∃ γ₀ ∈ F_B1, cond1 j η γ₀
          · obtain ⟨γ₀, hγ₀, hc₀⟩ := hex
            rw [Finset.sum_eq_single γ₀]
            · rw [if_pos hc₀]
            · intro γ hγ hne'
              rw [if_neg]; intro hc
              -- Uniqueness: `γ.dropLast = γ₀.dropLast` (by `slotWalk_inj`) and `γ.getLast = γ₀.getLast` (by `P.slot_inj`)!
              have hlen_eq : γ.length = γ₀.length := by omega
              have hne_γ : γ ≠ [] := List.ne_nil_of_length_pos (mem_slotWordsUpTo.1 (mem_filter.1 (mem_filter.1 hγ).1).1).1
              have hne_γ0 : γ₀ ≠ [] := List.ne_nil_of_length_pos (mem_slotWordsUpTo.1 (mem_filter.1 (mem_filter.1 hγ₀).1).1).1
              have hdl_eq : γ.dropLast = γ₀.dropLast :=
                slotWalk_inj P (l := γ.length - 1) γ.dropLast γ₀.dropLast (ordNbr P hd w i)
                  (AH.pivAt P w i) _ (by simp) (by simp [hlen_eq]) hc.2.2.1 hc₀.2.2.1
              have hlast_eq : γ.getLast? = γ₀.getLast? := by
                have hc4 := hc.2.2.2; have hc04 := hc₀.2.2.2
                rw [hdl_eq] at hc4
                cases hh : (bareRunTrace P (bsOf j) η.dropLast).head? with
                | none => rw [hh] at hc4; exact absurd hc4 id
                | some u' =>
                  rw [hh] at hc4 hc04
                  cases hp : (if γ₀.dropLast = [] then some (AH.pivAt P w i)
                      else (bareRunTrace P (bsOf j) η.dropLast)[1]?) with
                  | none => rw [hp] at hc4; exact absurd hc4 id
                  | some p' =>
                    rw [hp] at hc4 hc04
                    cases hk1 : γ.getLast? with
                    | none => rw [hk1] at hc4; exact absurd hc4 id
                    | some k1 =>
                      cases hk2 : γ₀.getLast? with
                      | none => rw [hk2] at hc04; exact absurd hc04 id
                      | some k2 =>
                        rw [hk1] at hc4; rw [hk2] at hc04
                        exact congrArg some (P.slot_inj u' (some p') k1 k2 (bsOf j).cur hc4 hc04)
              have hk_eq : γ.getLast hne_γ = γ₀.getLast hne_γ0 := Option.some.inj (by
                rw [← List.getLast?_eq_some_getLast hne_γ, ← List.getLast?_eq_some_getLast hne_γ0]; exact hlast_eq)
              exact hne' (by rw [← List.dropLast_append_getLast hne_γ, ← List.dropLast_append_getLast hne_γ0, hdl_eq, hk_eq])
            · intro h; exact absurd hγ₀ h
          · push Not at hex
            refine le_of_eq_of_le (Finset.sum_eq_zero fun γ hγ => by rw [if_neg (hex γ hγ)]) (by positivity)
        · rw [if_neg htarg]
          exact le_of_eq (Finset.sum_eq_zero fun γ _ => by rw [if_neg (fun hc => htarg hc.2.1)])
      -- Bound B2: `∑ γ ∈ F_B2, d^{-|γ|} ≤ ∑ j, ∑ η ∈ Ufail (bsOf j), [targ = v_i] d^2 * d^{-|η|}`
      have hB2 : ∑ γ ∈ F_B2, ((d : ℝ)⁻¹) ^ γ.length ≤
          ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ η.length else 0 := by
        let cond2 : Fin (t + 1) → List (Fin d) → List (Fin d) → Prop := fun j η γ =>
          η.length = γ.length + 2 ∧
          bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) ∧
          slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ =
            some (bareRunTrace P (bsOf j) η.dropLast).reverse
        have h1 : ∀ γ ∈ F_B2, ((d : ℝ)⁻¹) ^ γ.length ≤
            ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
              if cond2 j η γ then (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ η.length else 0 := by
          intro γ hγ
          obtain ⟨j, η, hη, hc⟩ := (mem_filter.1 hγ).2
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (mem_univ j))
          refine le_trans ?_ (Finset.single_le_sum (f := fun η => if cond2 j η γ then (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ η.length else 0)
            (fun _ _ => by split_ifs <;> positivity) hη)
          rw [if_pos hc, hc.1, pow_add, pow_two]
          refine le_of_eq ?_
          calc ((d : ℝ)⁻¹) ^ γ.length
              = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ)⁻¹) ^ γ.length := by
                rw [mul_inv_cancel₀ hd0.ne', one_mul, one_mul]
            _ = _ := by ring
        refine (Finset.sum_le_sum h1).trans (sum_comm_le fun j _ => sum_comm_le fun η _ => ?_)
        by_cases htarg : bareFailTarget P (bsOf j) η = some (AH.pivAt P w i)
        · rw [if_pos htarg]
          by_cases hex : ∃ γ₀ ∈ F_B2, cond2 j η γ₀
          · obtain ⟨γ₀, hγ₀, hc₀⟩ := hex
            rw [Finset.sum_eq_single γ₀]
            · rw [if_pos hc₀]
            · intro γ _ hne'
              rw [if_neg]; intro hc
              exact hne' (slotWalk_inj P (l := γ.length) γ γ₀ (ordNbr P hd w i) (AH.pivAt P w i) _
                rfl (by omega) hc.2.2 hc₀.2.2)
            · intro h; exact absurd hγ₀ h
          · push Not at hex
            refine le_of_eq_of_le (Finset.sum_eq_zero fun γ hγ => by rw [if_neg (hex γ hγ)]) (by positivity)
        · rw [if_neg htarg]
          exact le_of_eq (Finset.sum_eq_zero fun γ _ => by rw [if_neg (fun hc => htarg hc.2.1)])
      have hB_sum : (∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              (d : ℝ) * ((d : ℝ)⁻¹) ^ η.length else 0) +
          (∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ η.length else 0) =
          ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => by split_ifs <;> ring
      linarith
    · rw [if_neg hne, if_neg hne]
  -- Sum `hpart_i` over `i : Fin t` and collapse `∑ i, [bareFailTarget = some v_i]` by `pivAt_inj`!
  refine (Finset.sum_le_sum fun i _ => hpart_i i).trans ?_
  have hsplit_sum : ∑ i : Fin t,
      (if ¬ excDep P w i then
        ((d : ℝ) + (d : ℝ) ^ 2) * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length +
        ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
          (if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
            ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length else 0)
      else 0) ≤
      ((d : ℝ) + (d : ℝ) ^ 2) * ∑ i : Fin t, ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length +
      ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j), ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length := by
    have hdrop : ∑ i : Fin t,
        (if ¬ excDep P w i then
          ((d : ℝ) + (d : ℝ) ^ 2) * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length +
          ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            (if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length else 0)
        else 0) ≤
        ∑ i : Fin t,
          (((d : ℝ) + (d : ℝ) ^ 2) * ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length +
          ∑ j : Fin (t + 1), ∑ η ∈ Ufail (bsOf j),
            (if bareFailTarget P (bsOf j) η = some (AH.pivAt P w i) then
              ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hne : ¬ excDep P w i
      · rw [if_pos hne]
      · rw [if_neg hne]
        exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    refine hdrop.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine add_le_add le_rfl ?_
    refine sum_comm_le fun j _ => sum_comm_le fun η _ => ?_
    by_cases hex : ∃ i₀ : Fin t, bareFailTarget P (bsOf j) η = some (AH.pivAt P w i₀)
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos hi₀]
      · intro i _ hne
        rw [if_neg fun h => hne (pivAt_inj P w hw (Option.some.inj (h.symm.trans hi₀)))]
      · intro h; exact absurd (mem_univ i₀) h
    · push Not at hex
      refine le_of_eq_of_le (Finset.sum_eq_zero fun i _ => by rw [if_neg (hex i)]) (by positivity)
  refine hsplit_sum.trans ?_
  -- Split `∑ j : Fin (t + 1)` into `j.castSucc` (`j : Fin t`) plus `Fin.last t`!
  rw [Fin.sum_univ_castSucc]
  have hterm_lt : ∑ i : Fin t, ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length ≤
      cumSum P.bareLiveP (SCGreen.bareWindow P (h + 2)) t w := by
    rw [cumSum_bare_eq_sum_fin P _ w hw]
    exact Finset.sum_le_sum fun i _ => hUfail_bd (SCGreen.wpre w i.1 (le_of_lt i.2)) (hbsOf_lt i)
  have hterm_last : ∑ η ∈ Ufail (bsOf (Fin.last t)), ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length ≤
      ((d : ℝ) + (d : ℝ) ^ 2) := by
    rw [← Finset.mul_sum, hbsOf_last]
    have h1 := (hUfail_bd w hbsT).trans hwinT_le1
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) + (d : ℝ) ^ 2 by positivity]
  have hterm_mid : ∑ x : Fin t, ∑ η ∈ Ufail (bsOf x.castSucc),
        ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ η.length =
      ((d : ℝ) + (d : ℝ) ^ 2) * ∑ i : Fin t, ∑ η ∈ Ufail (bsOf i.castSucc), ((d : ℝ)⁻¹) ^ η.length := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  rw [hterm_mid]
  have hd_nn : 0 ≤ (d : ℝ) + (d : ℝ) ^ 2 := by positivity
  nlinarith

/-! ### §8.2 Exit mass `P_i` and **(Y10)** -/

/-- `|Tpow η z| = |z| ^ (1 - η / 2)`. -/
lemma abs_Tpow_eq {η : ℝ} (z : ℝ) :
    |Tpow η z| = |z| ^ (1 - η / 2) := by
  unfold Tpow
  split_ifs with hz
  · rw [abs_of_nonneg (Real.rpow_nonneg hz _), abs_of_nonneg hz]
  · push Not at hz
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), abs_of_neg hz]

/-- If `a ≤ |y| < 2a` and `¬ inEa a z` (i.e. `|z| < a/4` or `|z| > 4a`), then
`(1 / 2) * a ^ (1 - η / 2) ≤ ||T(y)| - |T(z)||`. -/
lemma abs_Tpow_gap {η a y z : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (ha : 0 < a)
    (hy1 : a ≤ |y|) (hy2 : |y| ≤ 2 * a) (hnot : ¬ (a / 4 ≤ |z| ∧ |z| ≤ 4 * a)) :
    (1 / 2 : ℝ) * a ^ (1 - η / 2) ≤ |(|Tpow η z| - |Tpow η y|)| := by
  set γ : ℝ := 1 - η / 2
  have hγ_lo : (1 / 2 : ℝ) < γ := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  rw [abs_Tpow_eq z, abs_Tpow_eq y]
  have h2γ_ge : Real.sqrt 2 ≤ (2 : ℝ) ^ γ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ_lo.le
  have h4γ_eq : (4 : ℝ) ^ γ = ((2 : ℝ) ^ γ) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_two]
  have haγ_pos : 0 < a ^ γ := Real.rpow_pos_of_pos ha γ
  rcases lt_or_ge |z| (a / 4) with hlo | hge
  · have hz_le : |z| ^ γ ≤ (a / 4) ^ γ := Real.rpow_le_rpow (abs_nonneg _) hlo.le hγ_pos.le
    have hdiv : (a / 4) ^ γ = a ^ γ / (4 : ℝ) ^ γ := Real.div_rpow ha.le (by norm_num) _
    have h4γ_ge2 : (2 : ℝ) ≤ (4 : ℝ) ^ γ := by
      rw [h4γ_eq]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h2γ_ge 2
      rwa [Real.sq_sqrt (by norm_num)] at this
    have hz_half : |z| ^ γ ≤ (1 / 2 : ℝ) * a ^ γ := by
      rw [hdiv] at hz_le
      have h1 : a ^ γ / (4 : ℝ) ^ γ ≤ a ^ γ / 2 :=
        div_le_div_of_nonneg_left haγ_pos.le (by norm_num) h4γ_ge2
      linarith
    have hy_ge : a ^ γ ≤ |y| ^ γ := Real.rpow_le_rpow ha.le hy1 hγ_pos.le
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hhi : 4 * a < |z| := by
      by_contra hle; push Not at hle; exact hnot ⟨hge, hle⟩
    have hz_ge : (4 * a) ^ γ ≤ |z| ^ γ := Real.rpow_le_rpow (by positivity) hhi.le hγ_pos.le
    have hy_le : |y| ^ γ ≤ (2 * a) ^ γ := Real.rpow_le_rpow (abs_nonneg _) hy2 hγ_pos.le
    rw [Real.mul_rpow (by norm_num) ha.le] at hz_ge hy_le
    have hgap : (1 / 2 : ℝ) ≤ (4 : ℝ) ^ γ - (2 : ℝ) ^ γ := by
      rw [h4γ_eq]
      have hsq2 : Real.sqrt 2 < 3 / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hx : (2 : ℝ) ^ γ ≥ Real.sqrt 2 := h2γ_ge
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hdiff : (1 / 2 : ℝ) * a ^ γ ≤ |z| ^ γ - |y| ^ γ := by
      have : ((4 : ℝ) ^ γ - (2 : ℝ) ^ γ) * a ^ γ ≤ |z| ^ γ - |y| ^ γ := by linarith
      nlinarith
    rw [abs_of_nonneg (by linarith)]; exact hdiff

/-- Alternating-sign telescoping inequality for any sequence `f : ℕ → ℝ`:
`|(|f (L + 1)| - |f 0|)| ≤ ∑ q ∈ Finset.range (L + 1), |f (q + 1) + f q|`. -/
lemma alt_telescope_abs (f : ℕ → ℝ) : ∀ L : ℕ,
    |(|f (L + 1)| - |f 0|)| ≤ ∑ q ∈ Finset.range (L + 1), |f (q + 1) + f q|
  | 0 => by
    simp only [Nat.zero_add, Finset.sum_range_one]
    have h1 : |f 1| - |f 0| ≤ |f 1 + f 0| := by
      have := abs_add_le (f 1 + f 0) (-f 0); simp only [add_neg_cancel_right, abs_neg] at this; linarith
    have h2 : |f 0| - |f 1| ≤ |f 1 + f 0| := by
      have := abs_add_le (f 1 + f 0) (-f 1); simp only [add_neg_cancel_comm, abs_neg] at this; linarith
    rw [abs_le]; constructor <;> linarith
  | L + 1 => by
    have ih := alt_telescope_abs f L
    rw [Finset.sum_range_succ]
    have hstep : |(|f (L + 2)| - |f (L + 1)|)| ≤ |f (L + 2) + f (L + 1)| := by
      have h1 : |f (L + 2)| - |f (L + 1)| ≤ |f (L + 2) + f (L + 1)| := by
        have := abs_add_le (f (L + 2) + f (L + 1)) (-f (L + 1))
        simp only [add_neg_cancel_right, abs_neg] at this; linarith
      have h2 : |f (L + 1)| - |f (L + 2)| ≤ |f (L + 2) + f (L + 1)| := by
        have := abs_add_le (f (L + 2) + f (L + 1)) (-f (L + 2))
        simp only [add_neg_cancel_comm, abs_neg] at this; linarith
      rw [abs_le]; constructor <;> linarith
    have htri := abs_add_le (|f (L + 2)| - |f (L + 1)|) (|f (L + 1)| - |f 0|)
    simp only [sub_add_sub_cancel] at htri
    linarith

open Classical in
/-- Minimal unstopped slot sequences of length `≤ 2 * s` exiting `E_a` (including `[]` if `r_i ∉ E_a`). -/
def ExitSet (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (a : ℝ) (s : ℕ) :
    Finset (List (Fin d)) :=
  (insert ([] : List (Fin d)) (slotWordsUpTo (d := d) (2 * s))).filter (fun γ =>
    (∀ σ : List (Fin d), σ <+: γ → ¬ IsObs P hd w i σ) ∧
    (match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ with
     | some vs => match vs.getLast? with
       | some u => ¬ inEa P a u
       | none => False
     | none => False) ∧
    (∀ γ' : List (Fin d), γ' <+: γ → γ' ≠ γ →
      match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ' with
      | some vs' => match vs'.getLast? with
        | some u' => inEa P a u'
        | none => False
      | none => False))

lemma exitSet_prefixFree (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (a : ℝ) (s : ℕ) :
    SCAng.PrefixFree (ExitSet P hd w i a s) := by
  classical
  intro γ₁ h1 γ₂ h2 hpre
  by_contra hne
  have h1' := (mem_filter.1 h1).2.2.1
  have h2' := (mem_filter.1 h2).2.2.2 γ₁ hpre hne
  cases hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) γ₁ with
  | none => rw [hsw] at h1'; exact absurd h1' id
  | some vs =>
    rw [hsw] at h1' h2'; dsimp only at h1' h2'
    cases hlast : vs.getLast? with
    | none => rw [hlast] at h1'; exact absurd h1' id
    | some u => rw [hlast] at h1' h2'; exact h1' h2'

/-- Exit mass `P_i = ∑_{γ ∈ ExitSet} d^{-|γ|}` (`static.md:201`). -/
def PiVal (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (a : ℝ) (s : ℕ) : ℝ :=
  ∑ γ ∈ ExitSet P hd w i a s, ((d : ℝ)⁻¹) ^ γ.length

lemma PiVal_nonneg (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (a : ℝ) (s : ℕ) :
    0 ≤ PiVal P hd w i a s :=
  Finset.sum_nonneg fun _ _ => by positivity

open Classical in
/-- **[Y10]** (`static.md:202–203`): sum of exit probabilities `P_i` over retained pivots at
dyadic scale `k` is bounded by `36 * d * s^2 * a^{η - 2}` times the lag-averaged (Y2) forecast. -/
theorem y10_bound (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {a₀ η δ : ℝ} (ha₀ : a₀ ≤ 1 / 2) (hη0 : 0 < η) (hη1 : η < 1) (hδ : 0 < δ) (k : ℕ) :
    let a := scaleA k
    let s := scaleS δ k
    ∑ i : Fin t,
      (if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
        PiVal P hd w i a s
      else 0) ≤
    36 * (d : ℝ) * (s : ℝ) ^ 2 * a ^ (η - 2) *
      cumSum P.bareLiveP
        (fun t' w' => ((2 * s + 1 : ℕ) : ℝ)⁻¹ *
          ∑ q ∈ Finset.range (2 * s + 1), condE (SCClkRows.curVal P (y2Cost P η)) q t' w')
        t w := by
  classical
  intro a s
  have ha0 : 0 < a := scaleA_pos k
  have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hy2_nn : ∀ v, 0 ≤ y2Cost P η v := fun v =>
    add_nonneg (pow_nonneg (abs_nonneg _) 3) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcur_nn : ∀ t' w', 0 ≤ SCClkRows.curVal P (y2Cost P η) t' w' := fun t' w' => by
    unfold SCClkRows.curVal; cases P.bareRun w' <;> [exact le_rfl; exact hy2_nn _]
  rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · obtain ⟨hret, hk⟩ := hi
    have hspec := scaleK_spec hret.2.1 (lt_of_lt_of_le hret.2.2 ha₀)
    rw [hk] at hspec
    obtain ⟨bsi, hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
    rw [bareAt_eq_wpre] at hbai
    have hord := ordNbr_spec P hd w hw hret.1
    set v₀ := AH.pivAt P w i
    set r₀ := ordNbr P hd w i
    -- For each `γ ∈ ExitSet`, `(1/4) a^{2-η} ≤ (2s+1) (y2Cost v₀ + ∑_{q=1}^{|γ|} y2Cost W_{q-1})`
    have hpath_bd : ∀ γ ∈ ExitSet P hd w i a s,
        (1 / 4 : ℝ) * a ^ (2 - η) ≤ ((2 * s + 1 : ℕ) : ℝ) *
          (y2Cost P η v₀ + ∑ q ∈ Finset.Icc 1 γ.length,
            match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
            | some x => y2Cost P η x
            | none => 0) := by
      intro γ hγ
      obtain ⟨hγ_in, hγ_un, hγ_exit, -⟩ := mem_filter.1 hγ
      have hγ_le : γ.length ≤ 2 * s := by
        rcases mem_insert.1 hγ_in with rfl | hsu
        · simp
        · exact (mem_slotWordsUpTo.1 hsu).2
      obtain ⟨-, -, u, -, vs, -, -, -, hsw, -, hhd, hlast, -, -, -, -, -⟩ :=
        unstopped_props P hd w hw hret.1 hγ_un
      rw [hsw] at hγ_exit; dsimp only at hγ_exit; rw [hlast] at hγ_exit; dsimp only at hγ_exit
      have hlen_vs := slotWalk_len P γ r₀ v₀ vs hsw
      have hch_vs := slotWalk_chain P γ r₀ v₀ vs hord.2.2.1 hsw
      have hch_full : (v₀ :: vs).IsChain P.GS.Adj := by
        rcases vs with _ | ⟨a0, rest⟩
        · simp at hhd
        · simp only [List.head?_cons, Option.some.injEq] at hhd; subst a0
          exact List.isChain_cons_cons.2 ⟨hord.2.2.2.2.1, hch_vs⟩
      let seqV : ℕ → V := fun q => ((v₀ :: vs)[q]?).getD v₀
      have hseq0 : seqV 0 = v₀ := rfl
      have hseq_last : seqV (γ.length + 1) = u := by
        have h1 : (v₀ :: vs)[γ.length + 1]? = vs[γ.length]? := rfl
        have h2 : vs[γ.length]? = some u := by
          rw [← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
        simp [seqV, h1, h2]
      have hgap := abs_Tpow_gap hη0 hη1 ha0 hspec.1 hspec.2.le hγ_exit
      have htel := alt_telescope_abs (fun q => Tpow η (AH.biasAt P (seqV q))) γ.length
      rw [hseq0, hseq_last] at htel
      have hle_sum : (1 / 2 : ℝ) * a ^ (1 - η / 2) ≤
          ∑ q ∈ Finset.range (γ.length + 1),
            |Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))| :=
        hgap.trans htel
      -- Square and apply Cauchy-Schwarz: `(∑_{q < L+1} c_q)^2 ≤ (L + 1) ∑ c_q^2`
      have hsq_lhs : ((1 / 2 : ℝ) * a ^ (1 - η / 2)) ^ 2 = (1 / 4 : ℝ) * a ^ (2 - η) := by
        rw [mul_pow, ← Real.rpow_natCast (a ^ (1 - η / 2)) 2, ← Real.rpow_mul ha0.le]
        congr 1
        · norm_num
        · congr 1; push_cast; ring
      have hcs : (∑ q ∈ Finset.range (γ.length + 1),
            |Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))|) ^ 2 ≤
          ((γ.length + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.range (γ.length + 1),
            (Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))) ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (γ.length + 1))
          (fun _ => (1 : ℝ))
          (fun q => |Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))|)
        simpa [sq_abs] using h1
      have hsq_le : (1 / 4 : ℝ) * a ^ (2 - η) ≤ ((γ.length + 1 : ℕ) : ℝ) *
          ∑ q ∈ Finset.range (γ.length + 1),
            (Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))) ^ 2 := by
        rw [← hsq_lhs]
        exact (pow_le_pow_left₀ (by positivity) hle_sum 2).trans hcs
      -- Bound each edge term by `y2Cost P η (seqV q)`
      have hedge : ∀ q ∈ Finset.range (γ.length + 1),
          (Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))) ^ 2 ≤
          y2Cost P η (seqV q) := by
        intro q hq
        rw [Finset.mem_range] at hq
        have hadj_q : P.GS.Adj (seqV q) (seqV (q + 1)) := by
          have hch_get := List.isChain_iff_getElem.1 hch_full q (by simp [hlen_vs]; omega)
          have heq1 : seqV q = (v₀ :: vs)[q]'(by simp [hlen_vs]; omega) := by
            dsimp only [seqV]; rw [List.getElem?_eq_getElem (by simp [hlen_vs]; omega)]; rfl
          have heq2 : seqV (q + 1) = (v₀ :: vs)[q + 1]'(by simp [hlen_vs]; omega) := by
            dsimp only [seqV]; rw [List.getElem?_eq_getElem (by simp [hlen_vs]; omega)]; rfl
          rw [heq1, heq2]; exact hch_get
        unfold y2Cost
        have hmem_nbr : seqV (q + 1) ∈ P.GS.neighborFinset (seqV q) :=
          (P.GS.mem_neighborFinset _ _).2 hadj_q
        have hsingle := Finset.single_le_sum (f := fun u => (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P (seqV q))) ^ 2)
          (fun _ _ => sq_nonneg _) hmem_nbr
        linarith [pow_nonneg (abs_nonneg (AH.biasAt P (seqV q))) 3]
      have hsum_eq : ∑ q ∈ Finset.range (γ.length + 1), y2Cost P η (seqV q) =
          y2Cost P η v₀ + ∑ q ∈ Finset.Icc 1 γ.length,
            match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
            | some x => y2Cost P η x
            | none => 0 := by
        rw [Finset.sum_range_succ', hseq0, add_comm]
        congr 1
        refine Finset.sum_bij (fun q _ => q + 1) ?_ ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_range] at hq; rw [Finset.mem_Icc]; omega
        · intro q₁ _ q₂ _ h; omega
        · intro q hq; rw [Finset.mem_Icc] at hq; exact ⟨q - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro q hq
          rw [Finset.mem_range] at hq
          rw [hsw, Option.bind_some, Nat.add_sub_cancel]
          have hget : vs[q]? = some (vs[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
          rw [hget]; simp [seqV, hget]
      refine hsq_le.trans ?_
      have hlen_r : ((γ.length + 1 : ℕ) : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc _ ≤ ((2 * s + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.range (γ.length + 1),
              (Tpow η (AH.biasAt P (seqV (q + 1))) + Tpow η (AH.biasAt P (seqV q))) ^ 2 :=
            mul_le_mul_of_nonneg_right hlen_r (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ ((2 * s + 1 : ℕ) : ℝ) * ∑ q ∈ Finset.range (γ.length + 1), y2Cost P η (seqV q) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) (by positivity)
        _ = _ := by rw [hsum_eq]
    -- Multiply by `d^{-|γ|}` and sum over `γ ∈ ExitSet`:
    have hPi_mul : (1 / 4 : ℝ) * a ^ (2 - η) * PiVal P hd w i a s ≤
        ((2 * s + 1 : ℕ) : ℝ) * (d : ℝ) *
          ∑ q ∈ Finset.range (2 * s + 1),
            condE (SCClkRows.curVal P (y2Cost P η)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
      unfold PiVal
      rw [Finset.mul_sum]
      have hstep1 : ∑ γ ∈ ExitSet P hd w i a s, (1 / 4 : ℝ) * a ^ (2 - η) * ((d : ℝ)⁻¹) ^ γ.length ≤
          ((2 * s + 1 : ℕ) : ℝ) * (∑ γ ∈ ExitSet P hd w i a s, ((d : ℝ)⁻¹) ^ γ.length * y2Cost P η v₀ +
            ∑ q ∈ Finset.Icc 1 (2 * s), ∑ γ ∈ (ExitSet P hd w i a s).filter (fun γ => q ≤ γ.length),
              ((d : ℝ)⁻¹) ^ γ.length *
                match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
                | some x => y2Cost P η x
                | none => 0) := by
        calc _ ≤ ∑ γ ∈ ExitSet P hd w i a s,
                (((2 * s + 1 : ℕ) : ℝ) *
                  (y2Cost P η v₀ + ∑ q ∈ Finset.Icc 1 γ.length,
                    match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
                    | some x => y2Cost P η x
                    | none => 0)) * ((d : ℝ)⁻¹) ^ γ.length :=
              Finset.sum_le_sum fun γ hγ => mul_le_mul_of_nonneg_right (hpath_bd γ hγ) (by positivity)
          _ = ((2 * s + 1 : ℕ) : ℝ) * (∑ γ ∈ ExitSet P hd w i a s, ((d : ℝ)⁻¹) ^ γ.length * y2Cost P η v₀ +
                ∑ γ ∈ ExitSet P hd w i a s, ∑ q ∈ Finset.Icc 1 (2 * s),
                  if q ≤ γ.length then ((d : ℝ)⁻¹) ^ γ.length *
                    match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
                    | some x => y2Cost P η x
                    | none => 0
                  else 0) := by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun γ hγ => ?_
              have hγ_le : γ.length ≤ 2 * s := by
                rcases mem_insert.1 (mem_filter.1 hγ).1 with rfl | hsu
                · simp
                · exact (mem_slotWordsUpTo.1 hsu).2
              have hflt : (Finset.Icc 1 (2 * s)).filter (fun q => q ≤ γ.length) = Finset.Icc 1 γ.length := by
                ext q; simp only [mem_filter, Finset.mem_Icc]; omega
              rw [← Finset.sum_filter, hflt, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · ring
              · refine Finset.sum_congr rfl fun q _ => by ring
          _ = _ := by
              congr 1; congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_filter]
      refine hstep1.trans ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_range_succ']
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- `q = 0` term: `≤ 1 * y2Cost v₀ ≤ d * condE (curVal (y2Cost η)) 0`
      have hq0 : ∑ γ ∈ ExitSet P hd w i a s, ((d : ℝ)⁻¹) ^ γ.length * y2Cost P η v₀ ≤
          (d : ℝ) * condE (SCClkRows.curVal P (y2Cost P η)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
        rw [← Finset.sum_mul]
        have hmass := prefixFree_mass_le_one hd _ (exitSet_prefixFree P hd w i a s)
        have hcond0 : condE (SCClkRows.curVal P (y2Cost P η)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) =
            y2Cost P η v₀ := by
          simp only [condE, SCClkRows.curVal, hbai, hcuri]
        rw [hcond0]
        have := hy2_nn v₀
        nlinarith
      -- `q ∈ Icc 1 (2 * s)` term: group by length-`(q - 1)` prefix `α = γ.take (q - 1)` and apply `condE_slot_prefixFree`!
      have hq_pos : ∑ q ∈ Finset.Icc 1 (2 * s),
            ∑ γ ∈ (ExitSet P hd w i a s).filter (fun γ => q ≤ γ.length),
              ((d : ℝ)⁻¹) ^ γ.length *
                (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
                 | some x => y2Cost P η x
                 | none => 0) ≤
          ∑ q ∈ Finset.range (2 * s),
            (d : ℝ) * condE (SCClkRows.curVal P (y2Cost P η)) (q + 1) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
        have hreindex : ∑ q ∈ Finset.Icc 1 (2 * s),
              ∑ γ ∈ (ExitSet P hd w i a s).filter (fun γ => q ≤ γ.length),
                ((d : ℝ)⁻¹) ^ γ.length *
                  (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[q - 1]?) with
                   | some x => y2Cost P η x
                   | none => 0) =
            ∑ m ∈ Finset.range (2 * s),
              ∑ γ ∈ (ExitSet P hd w i a s).filter (fun γ => m + 1 ≤ γ.length),
                ((d : ℝ)⁻¹) ^ γ.length *
                  (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) with
                   | some x => y2Cost P η x
                   | none => 0) := by
          refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
          · intro q hq; rw [Finset.mem_Icc] at hq; exact Finset.mem_range.2 (by omega)
          · intro q₁ h1 q₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
          · intro m hm; rw [Finset.mem_range] at hm; exact ⟨m + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
          · intro q hq
            rw [Finset.mem_Icc] at hq
            have hq1 : q - 1 + 1 = q := by omega
            simp only [hq1]
        rw [hreindex]
        refine Finset.sum_le_sum fun m _ => ?_
        -- Group `γ ∈ E_m` by `α = γ.take m`!
        let Em := (ExitSet P hd w i a s).filter (fun γ => m + 1 ≤ γ.length)
        let Am : Finset (List (Fin d)) := Em.image (fun γ => γ.take m)
        -- For every `α ∈ Am`, `α` is unstopped, `|α| = m`, `bareRunSlots P bsi (s_i :: α) = some bs_α`,
        -- and `vs[m]? = some bs_α.cur` for every `γ ∈ Em` with `γ.take m = α`!
        have hstep_α : ∀ α ∈ Am,
            ∑ γ ∈ Em.filter (fun γ => γ.take m = α),
              ((d : ℝ)⁻¹) ^ γ.length *
                (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) with
                 | some x => y2Cost P η x
                 | none => 0) ≤
            ((d : ℝ)⁻¹) ^ m *
              match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
              | some bs' => y2Cost P η bs'.cur
              | none => 0 := by
          intro α hα
          obtain ⟨γ₀, hγ₀, rfl⟩ := mem_image.1 hα
          have hγ₀_len := (mem_filter.1 hγ₀).2
          have hγ₀_un := (mem_filter.1 (mem_filter.1 hγ₀).1).2.1
          have hα_un : ∀ σ, σ <+: γ₀.take m → ¬ IsObs P hd w i σ :=
            fun σ hpre => hγ₀_un σ (hpre.trans (List.take_prefix m γ₀))
          obtain ⟨-, -, uα, -, vsα, -, -, -, hswα, hndα, -, hlastα, hvsα, -, -, -, -⟩ :=
            unstopped_props P hd w hw hret.1 hα_un
          obtain ⟨bsα, hbrα, -, -, hcurα, -, -⟩ :=
            bareRunSlots_of_slotWalk P hd w hw hret.1 hbai hswα hndα hvsα
          have hcur_eq : bsα.cur = uα := Option.some.inj (hcurα.symm.trans hlastα)
          rw [hbrα]
          -- For every `γ ∈ Em` with `γ.take m = γ₀.take m`, `(slotWalk γ).bind (·[m]?) = some uα`
          have hval_γ : ∀ γ ∈ Em.filter (fun γ => γ.take m = γ₀.take m),
              (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) = some uα := by
            intro γ hγ
            obtain ⟨hγEm, htake⟩ := mem_filter.1 hγ
            have hγ_un := (mem_filter.1 (mem_filter.1 hγEm).1).2.1
            obtain ⟨-, -, -, -, vs, -, -, -, hsw, -, -, -, -, -, -, -, -⟩ :=
              unstopped_props P hd w hw hret.1 hγ_un
            rw [hsw, Option.bind_some]
            -- Since `γ₀.take m = γ.take m <+: γ`, `vsα <+: vs`!
            have hsw_pre : ∀ (α₁ β₁ : List (Fin d)) (r₁ p₁ : V) (l₁ l₂ : List V),
                slotWalk P r₁ p₁ α₁ = some l₁ → slotWalk P r₁ p₁ (α₁ ++ β₁) = some l₂ →
                l₁ <+: l₂ := by
              intro α₁
              induction α₁ with
              | nil =>
                intro β₁ r₁ p₁ l₁ l₂ h1 h2
                simp only [slotWalk, Option.some.injEq] at h1; subst h1
                have hh := slotWalk_head P ([] ++ β₁) r₁ p₁ l₂ h2
                cases l₂ with
                | nil => simp at hh
                | cons a rest => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact ⟨rest, rfl⟩
              | cons k1 rest1 ih1 =>
                intro β₁ r₁ p₁ l₁ l₂ h1 h2
                simp only [List.cons_append, slotWalk] at h1 h2
                cases hs1 : P.slots r₁ (some p₁) k1 with
                | none => rw [hs1] at h1; simp at h1
                | some v1 =>
                  rw [hs1] at h1 h2; dsimp only at h1 h2
                  split_ifs at h1 with hv1
                  rw [if_pos hv1] at h2
                  obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
                  obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
                  exact List.cons_prefix_cons.2 ⟨rfl, ih1 β₁ v1 r₁ l₁' l₂' hl₁' hl₂'⟩
            have hcat : γ₀.take m ++ γ.drop m = γ := by rw [← htake, List.take_append_drop]
            obtain ⟨suf, hsuf⟩ := hsw_pre _ _ _ _ _ _ hswα (hcat.symm ▸ hsw)
            have hlenα : vsα.length = m + 1 := by
              rw [slotWalk_len P _ _ _ _ hswα, List.length_take_of_le (by omega)]
            rw [← hsuf, List.getElem?_append_left (by omega), ← hlastα, List.getLast?_eq_getElem?, hlenα]; simp
          have hsum_eq : ∑ γ ∈ Em.filter (fun γ => γ.take m = γ₀.take m),
                ((d : ℝ)⁻¹) ^ γ.length *
                  (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) with
                   | some x => y2Cost P η x
                   | none => 0) =
              ((d : ℝ)⁻¹) ^ m * (∑ γ ∈ Em.filter (fun γ => γ.take m = γ₀.take m),
                ((d : ℝ)⁻¹) ^ (γ.drop m).length) * y2Cost P η uα := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun γ hγ => ?_
            rw [hval_γ γ hγ]; dsimp only
            have hlen_γ : γ.length = m + (γ.drop m).length := by
              have := (mem_filter.1 (mem_filter.1 hγ).1).2; simp; omega
            rw [hlen_γ, pow_add]
          rw [hsum_eq]; dsimp only; rw [hcur_eq]
          -- Suffix set `{γ.drop m | γ ∈ Em, γ.take m = α}` is prefix-free!
          let Suf := (Em.filter (fun γ => γ.take m = γ₀.take m)).image (fun γ => γ.drop m)
          have hSuf_inj : Set.InjOn (fun γ : List (Fin d) => γ.drop m)
              (Em.filter (fun γ => γ.take m = γ₀.take m)) := by
            intro γ₁ h1 γ₂ h2 heq
            dsimp only at heq
            have t1 := (mem_filter.1 h1).2
            have t2 := (mem_filter.1 h2).2
            rw [← List.take_append_drop m γ₁, ← List.take_append_drop m γ₂, t1, t2, heq]
          have hSuf_pf : SCAng.PrefixFree Suf := by
            intro δ₁ h1 δ₂ h2 hpre
            obtain ⟨γ₁, hγ₁, rfl⟩ := mem_image.1 h1
            obtain ⟨γ₂, hγ₂, rfl⟩ := mem_image.1 h2
            have t1 := (mem_filter.1 hγ₁).2
            have t2 := (mem_filter.1 hγ₂).2
            have hpre' : γ₁ <+: γ₂ := by
              rw [← List.take_append_drop m γ₁, ← List.take_append_drop m γ₂, t1, t2]
              exact List.prefix_append_right_inj _ |>.2 hpre
            have heq := exitSet_prefixFree P hd w i a s γ₁ (mem_filter.1 (mem_filter.1 hγ₁).1).1
              γ₂ (mem_filter.1 (mem_filter.1 hγ₂).1).1 hpre'
            rw [heq]
          have hSuf_le1 : ∑ γ ∈ Em.filter (fun γ => γ.take m = γ₀.take m),
              ((d : ℝ)⁻¹) ^ (γ.drop m).length ≤ 1 := by
            rw [← Finset.sum_image (f := fun δ : List (Fin d) => ((d : ℝ)⁻¹) ^ δ.length) hSuf_inj]
            exact prefixFree_mass_le_one hd Suf hSuf_pf
          have hnn := hy2_nn uα
          have hdm : 0 ≤ ((d : ℝ)⁻¹) ^ m := by positivity
          exact mul_le_mul_of_nonneg_right
            (by nlinarith : ((d : ℝ)⁻¹) ^ m * ∑ γ ∈ Em.filter (fun γ => γ.take m = γ₀.take m),
              ((d : ℝ)⁻¹) ^ (γ.drop m).length ≤ ((d : ℝ)⁻¹) ^ m) hnn
        -- Sum over `α ∈ Am` and apply `condE_slot_prefixFree` at length `m + 1`!
        have hfib : ∑ γ ∈ Em, ((d : ℝ)⁻¹) ^ γ.length *
              (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) with
               | some x => y2Cost P η x
               | none => 0) =
            ∑ α ∈ Am, ∑ γ ∈ Em.filter (fun γ => γ.take m = α),
              ((d : ℝ)⁻¹) ^ γ.length *
                (match (slotWalk P r₀ v₀ γ).bind (fun vs => vs[m]?) with
                 | some x => y2Cost P η x
                 | none => 0) :=
          (Finset.sum_fiberwise_of_maps_to (fun γ hγ => mem_image_of_mem _ hγ) _).symm
        rw [hfib]
        refine (Finset.sum_le_sum hstep_α).trans ?_
        -- Map `α ∈ Am` to `U_m = {s_i :: α | α ∈ Am}` (all of length `m + 1`, hence prefix-free!)
        let Um : Finset (List (Fin d)) := Am.image (fun α => ordSideSlot P hd w i :: α)
        have hUm_len : ∀ δ ∈ Um, δ.length = m + 1 := by
          intro δ hδ
          obtain ⟨α, hα, rfl⟩ := mem_image.1 hδ
          obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hα
          have := (mem_filter.1 hγ).2
          simp [List.length_take_of_le (by omega : m ≤ γ.length)]
        have hUm_pf : SCAng.PrefixFree Um := fun δ₁ h1 δ₂ h2 hpre =>
          hpre.eq_of_length ((hUm_len δ₁ h1).trans (hUm_len δ₂ h2).symm)
        have hUm_eq : ∑ α ∈ Am, ((d : ℝ)⁻¹) ^ m *
              (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
               | some bs' => y2Cost P η bs'.cur
               | none => 0) =
            (d : ℝ) * ∑ δ ∈ Um, ((d : ℝ)⁻¹) ^ δ.length *
              (match bareRunSlots P bsi δ with
               | some bs' => y2Cost P η bs'.cur
               | none => 0) := by
          rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hlenα : (ordSideSlot P hd w i :: α).length = m + 1 :=
            hUm_len _ (mem_image_of_mem _ hα)
          rw [hlenα, pow_succ']
          have hd0 : (d : ℝ) ≠ 0 := by linarith
          symm; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
        rw [hUm_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine condE_slot_prefixFree hd (m + 1) (SCGreen.wpre w i.1 (le_of_lt i.2)) Um
          (SCClkRows.curVal P (y2Cost P η))
          (fun δ => match bareRunSlots P bsi δ with | some bs' => y2Cost P η bs'.cur | none => 0)
          hUm_pf (fun δ hδ => le_of_eq (hUm_len δ hδ)) hcur_nn
          (fun δ _ => by cases bareRunSlots P bsi δ <;> [exact le_rfl; exact hy2_nn _]) ?_
        intro δ hδ w' hw'
        have hlen := hUm_len δ hδ
        have hrun := bareRun_wpre_eq_bareRunSlots P _ w' δ (le_of_eq hlen) hbai hw'
        have hw'_eq : P.bareRun w' = bareRunSlots P bsi δ := by
          rw [← wpre_self w', bareRun_wpre_congr P w' (show i.1 + (m + 1) = i.1 + δ.length by omega) le_rfl (by omega)]
          exact hrun
        unfold SCClkRows.curVal; rw [hw'_eq]; exact le_rfl
      linarith
    -- Rearrange `hPi_mul` to get `PiVal ≤ 36 * d * s^2 * a^{η - 2} * avg_q`
    have hinv_a : (a ^ (2 - η))⁻¹ = a ^ (η - 2) := by
      rw [← Real.rpow_neg ha0.le]; congr 1; ring
    have h2s1_le : ((2 * s + 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) := by
      exact_mod_cast (show 2 * s + 1 ≤ 3 * s by omega)
    have h2s1_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by positivity
    have havg_nn : 0 ≤ ((2 * s + 1 : ℕ) : ℝ)⁻¹ * ∑ q ∈ Finset.range (2 * s + 1),
        condE (SCClkRows.curVal P (y2Cost P η)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => condE_nonneg hcur_nn q _ _)
    have h4a : 0 < (1 / 4 : ℝ) * a ^ (2 - η) := by positivity
    have hpi_le : PiVal P hd w i a s ≤
        4 * (d : ℝ) * ((2 * s + 1 : ℕ) : ℝ) ^ 2 * a ^ (η - 2) *
          (((2 * s + 1 : ℕ) : ℝ)⁻¹ * ∑ q ∈ Finset.range (2 * s + 1),
            condE (SCClkRows.curVal P (y2Cost P η)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2))) := by
      have h1 := (le_div_iff₀' h4a).2 hPi_mul
      refine h1.trans (le_of_eq ?_)
      rw [← hinv_a]; field_simp [h2s1_pos.ne', (Real.rpow_pos_of_pos ha0 (2 - η)).ne']
    refine hpi_le.trans ?_
    have hsq_s : ((2 * s + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (s : ℝ) ^ 2 := by nlinarith
    have hc_le : 4 * (d : ℝ) * ((2 * s + 1 : ℕ) : ℝ) ^ 2 * a ^ (η - 2) ≤
        36 * (d : ℝ) * (s : ℝ) ^ 2 * a ^ (η - 2) := by
      have ha_nn : 0 ≤ a ^ (η - 2) := Real.rpow_nonneg ha0.le _
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ)) ha_nn]
    exact mul_le_mul_of_nonneg_right hc_le havg_nn
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ha0.le _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => condE_nonneg hcur_nn q _ _))

/-! ### §8.3 Extra-removal mass `L_i` and **(Y11)** -/

open Classical in
/-- Extra vertices removed along `γ` from `(r₀, p₀)` before reaching `(W_l, W_{l-1})`:
`{p₀} ∪ {W_0, ..., W_{l-2}} ∪ ⋃_{r < l} slotPrior P W_r W_{r-1} (γ[r])`. -/
def RemSet (r₀ p₀ : V) (γ : List (Fin d)) : Finset V :=
  match slotWalk P r₀ p₀ γ with
  | none => ∅
  | some vs =>
    insert p₀ ((Finset.range γ.length).biUnion fun r =>
      match vs[r]?, (if r = 0 then some p₀ else vs[r - 1]?), γ[r]? with
      | some a, some b, some k =>
        (if r + 1 < γ.length then {a} else ∅) ∪ slotPrior P a b k
      | _, _, _ => ∅)

/-- `T₁ = (P.S.erase W_{l-1}) \ RemSet` and `T₂ = ((P.S \ pivSet).erase W_{l-1}) \ RemSet` along
any unstopped nonempty `γ` (`1 ≤ |γ|`). -/
lemma descState_eq_sdiff_remSet {T₀ : Finset V} {r₀ p₀ : V} {γ : List (Fin d)}
    {T : Finset V} {wl wprev : V} {vs : List V}
    (hS : T₀ ⊆ P.S) (hr : r₀ ∈ T₀) (hp : p₀ ∉ T₀) (hadj : P.G.Adj r₀ p₀) (hγ : γ ≠ [])
    (hds : descState P T₀ r₀ p₀ γ = some (T, wl, wprev))
    (hsw : slotWalk P r₀ p₀ γ = some vs) :
    T = (T₀.erase wprev) \ RemSet P r₀ p₀ γ := by
  classical
  have hT_sub : T ⊆ T₀ := (descState_inv P γ hS hr hp hadj hds).1
  have hlen := slotWalk_len P γ r₀ p₀ vs hsw
  obtain ⟨vs', hsw', hnd', -, -, hprev'⟩ := slotWalk_of_descState P γ hS hr hp hadj hds
  have hvs_eq : vs' = vs := Option.some.inj (hsw'.symm.trans hsw)
  subst vs'
  have hwprev_get : vs[γ.length - 1]? = some wprev := by
    have h1 := hprev' hγ
    rwa [hlen, show γ.length + 1 - 2 = γ.length - 1 by omega] at h1
  ext u
  simp only [mem_sdiff, mem_erase]
  by_cases hu0 : u ∈ T₀
  · have hiff := descState_not_mem_iff P γ hS hr hp hadj hds hsw u hu0
    constructor
    · intro huT
      have hno := mt hiff.2 (not_not.2 huT)
      refine ⟨⟨?_, hu0⟩, ?_⟩
      · intro heq; subst heq
        exact hno ⟨γ.length - 1, by cases γ <;> simp at hγ ⊢, Or.inl hwprev_get⟩
      · intro hrem
        unfold RemSet at hrem; rw [hsw] at hrem
        rcases mem_insert.1 hrem with rfl | hbi
        · exact hp hu0
        · obtain ⟨r, hr_mem, hru⟩ := mem_biUnion.1 hbi
          have hr_lt := Finset.mem_range.1 hr_mem
          have hget_r : vs[r]? = some (vs[r]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have hget_k : γ[r]? = some γ[r] := List.getElem?_eq_getElem hr_lt
          have hget_p : ∃ b, (if r = 0 then some p₀ else vs[r - 1]?) = some b := by
            cases r with
            | zero => exact ⟨p₀, rfl⟩
            | succ r' => exact ⟨vs[r']'(by omega), by simp⟩
          obtain ⟨b, hb⟩ := hget_p
          rw [hget_r, hb, hget_k] at hru
          rcases mem_union.1 hru with h1 | h2
          · split_ifs at h1 with hlt
            · have hu_eq : u = vs[r]'(by omega) := mem_singleton.1 h1
              rw [← hu_eq] at hget_r
              exact hno ⟨r, hr_lt, Or.inl hget_r⟩
            · simp at h1
          · exact hno ⟨r, hr_lt, Or.inr ⟨_, b, hget_r, hb, h2⟩⟩
    · rintro ⟨⟨hne_wp, _⟩, hnot_rem⟩
      by_contra hu_nT
      obtain ⟨r, hr_lt, hor⟩ := hiff.1 hu_nT
      apply hnot_rem
      unfold RemSet; rw [hsw]
      refine mem_insert_of_mem (mem_biUnion.2 ⟨r, Finset.mem_range.2 hr_lt, ?_⟩)
      have hget_k : γ[r]? = some γ[r] := List.getElem?_eq_getElem hr_lt
      have hget_p : ∃ b, (if r = 0 then some p₀ else vs[r - 1]?) = some b := by
        cases r with
        | zero => exact ⟨p₀, rfl⟩
        | succ r' => exact ⟨vs[r']'(by omega), by simp⟩
      rcases hor with hv | ⟨a, b, ha, hb, hpr⟩
      · obtain ⟨b, hb⟩ := hget_p
        rw [hv, hb, hget_k]
        have hlt : r + 1 < γ.length := by
          by_contra hge
          have hreq : r = γ.length - 1 := by omega
          rw [hreq, hwprev_get] at hv
          exact hne_wp (Option.some.inj hv.symm)
        exact mem_union_left _ (by rw [if_pos hlt]; exact mem_singleton_self _)
      · rw [ha, hb, hget_k]
        exact mem_union_right _ hpr
  · exact ⟨fun h => absurd (hT_sub h) hu0, fun h => absurd h.1.2 hu0⟩

open Classical in
/-- Minimal nonempty slot paths `δ` from `(W_l, W_{l-1})` in `G - W_{l-1}` that first enter
`RemSet P r₀ p₀ γ`. -/
def RemStop (r₀ p₀ : V) (γ : List (Fin d)) : Finset (List (Fin d)) :=
  match slotWalk P r₀ p₀ γ with
  | none => ∅
  | some vs =>
    match vs.getLast?, vs[vs.length - 2]? with
    | some wl, some wprev =>
      (slotWordsUpTo (d := d) (Fintype.card V)).filter (fun δ =>
        (match descState P (P.S.erase wprev) wl wprev δ with
         | some (_, u, _) => u ∈ RemSet P r₀ p₀ γ
         | none => False) ∧
        ∀ δ' : List (Fin d), δ' ≠ [] → δ' <+: δ → δ' ≠ δ →
          match descState P (P.S.erase wprev) wl wprev δ' with
          | some (_, u', _) => u' ∉ RemSet P r₀ p₀ γ
          | none => False)
    | _, _ => ∅

lemma remStop_prefixFree (r₀ p₀ : V) (γ : List (Fin d)) :
    SCAng.PrefixFree (RemStop P r₀ p₀ γ) := by
  classical
  intro δ₁ h1 δ₂ h2 hpre
  unfold RemStop at h1 h2
  cases hsw : slotWalk P r₀ p₀ γ with
  | none => simp [hsw] at h1
  | some vs =>
    rw [hsw] at h1 h2; dsimp only at h1 h2
    cases hlast : vs.getLast? with
    | none => simp [hlast] at h1
    | some wl =>
      rw [hlast] at h1 h2
      cases hprev : vs[vs.length - 2]? with
      | none => simp [hprev] at h1
      | some wprev =>
        rw [hprev] at h1 h2; dsimp only at h1 h2
        by_contra hne
        have h1_ne : δ₁ ≠ [] := List.ne_nil_of_length_pos (mem_slotWordsUpTo.1 (mem_filter.1 h1).1).1
        have h1' := (mem_filter.1 h1).2.1
        have h2' := (mem_filter.1 h2).2.2 δ₁ h1_ne hpre hne
        cases hds : descState P (P.S.erase wprev) wl wprev δ₁ with
        | none => rw [hds] at h1'; exact absurd h1' id
        | some q => rw [hds] at h1' h2'; exact h2' h1'

/-- Extra-removal probability mass `b'(γ) = ∑_{δ ∈ RemStop} d^{-|δ|}` at an endpoint `γ`. -/
def remMass (r₀ p₀ : V) (γ : List (Fin d)) : ℝ :=
  ∑ δ ∈ RemStop P r₀ p₀ γ, ((d : ℝ)⁻¹) ^ δ.length

lemma remMass_nonneg (r₀ p₀ : V) (γ : List (Fin d)) : 0 ≤ remMass P r₀ p₀ γ :=
  Finset.sum_nonneg fun _ _ => by positivity

open Classical in
/-- Averaged extra-removal mass `L_i` (`static.md:204–205`). -/
def LiVal (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (s : ℕ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
    ∑ γ : Fin l → Fin d,
      if (∀ σ : List (Fin d), σ <+: List.ofFn γ → ¬ IsObs P hd w i σ) then
        ((d : ℝ)⁻¹) ^ l * remMass P (ordNbr P hd w i) (AH.pivAt P w i) (List.ofFn γ)
      else 0

lemma LiVal_nonneg (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (s : ℕ) :
    0 ≤ LiVal P hd w i s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> [exact mul_nonneg (by positivity) (remMass_nonneg P ..); exact le_rfl])

open Classical in
/-- **[Y11]** (`static.md:204–205`): sum of extra-removal masses `L_i` over retained pivots at
dyadic scale `k` is bounded by `6 * (d + d^2) * s` times the lag-averaged `cycleSum` forecast. -/
theorem y11_bound (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    {a₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    let s := scaleS δ k
    ∑ i : Fin t,
      (if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
        LiVal P hd w i s
      else 0) ≤
    6 * ((d : ℝ) + (d : ℝ) ^ 2) * (s : ℝ) *
      cumSum P.bareLiveP
        (fun t' w' => ((2 * s + 1 : ℕ) : ℝ)⁻¹ *
          ∑ q ∈ Finset.range (2 * s + 1), condE (SCClkRows.curVal P (cycleSum P.GS d)) q t' w')
        t w := by
  classical
  intro s
  have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hcyc_nn : ∀ v, 0 ≤ cycleSum P.GS d v := fun v => by
    unfold cycleSum
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      mul_nonneg (by positivity) (Walks.greenTail_nonneg P.GS d 2 u v))
  have hcur_nn : ∀ t' w', 0 ≤ SCClkRows.curVal P (cycleSum P.GS d) t' w' := fun t' w' => by
    unfold SCClkRows.curVal; cases P.bareRun w' <;> [exact le_rfl; exact hcyc_nn _]
  rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · obtain ⟨hret, -⟩ := hi
    obtain ⟨bsi, hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
    rw [bareAt_eq_wpre] at hbai
    have hord := ordNbr_spec P hd w hw hret.1
    set v₀ := AH.pivAt P w i
    set r₀ := ordNbr P hd w i
    -- Bound each fixed `l ∈ Ico s (2 * s)` by `2 * (d + d^2) * ∑_{q < 2*s+1} condE (curVal cycleSum) q`!
    have hl_bd : ∀ l ∈ Finset.Ico s (2 * s),
        ∑ γ : Fin l → Fin d,
          (if (∀ σ : List (Fin d), σ <+: List.ofFn γ → ¬ IsObs P hd w i σ) then
            ((d : ℝ)⁻¹) ^ l * remMass P r₀ v₀ (List.ofFn γ)
          else 0) ≤
        2 * ((d : ℝ) + (d : ℝ) ^ 2) * ∑ q ∈ Finset.range (2 * s + 1),
          condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
      intro l hl
      rw [Finset.mem_Ico] at hl
      have hl1 : 1 ≤ l := by omega
      -- Helper: for any unstopped `γ : Fin l → Fin d` and `δ ∈ RemStop r₀ v₀ (List.ofFn γ)`,
      -- `δ` closes a simple cycle of length ≥ 3 either at `v₀` (`q = 0`), or at `W_r` (`q = r + 1 ≤ l - 1`),
      -- or through a prior sibling of `W_r` (`q = r + 1 ≤ l`).
      have hcycle : ∀ (γ : Fin l → Fin d) (hun : ∀ σ, σ <+: List.ofFn γ → ¬ IsObs P hd w i σ)
          (δ : List (Fin d)) (hδ : δ ∈ RemStop P r₀ v₀ (List.ofFn γ)),
          -- Case 0: hits `v₀` (`q = 0`)
          (∃ (cpath : P.GS.Path r₀ v₀), 2 ≤ cpath.1.length ∧
            cpath.1.length = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop l)
            | _, _ => False) ∨
          -- Case A: hits `W_r` (`0 ≤ r ≤ l - 2`, `q = r + 1`)
          (∃ (r : ℕ) (hr : r + 1 < l) (bsr : BareState V) (w₁ : V) (cpath : P.GS.Path w₁ bsr.cur),
            bareRunSlots P bsi (ordSideSlot P hd w i :: (List.ofFn γ).take r) = some bsr ∧
            P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧
            cpath.1.length + (r + 1) = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) =
              some (bareRunTrace P bsi (ordSideSlot P hd w i :: (List.ofFn γ).take r) ++
                cpath.1.support.take (l - r)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop (l - r - 1))
            | _, _ => False) ∨
          -- Case B: hits `u ∈ slotPrior P W_r W_{r-1} (γ[r])` (`0 ≤ r ≤ l - 1`, `q = r + 1`)
          (∃ (r : ℕ) (hr : r < l) (bsr : BareState V) (w₁ : V) (cpath : P.GS.Path w₁ bsr.cur),
            bareRunSlots P bsi (ordSideSlot P hd w i :: (List.ofFn γ).take r) = some bsr ∧
            P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧
            cpath.1.length + r = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) =
              some (bareRunTrace P bsi (ordSideSlot P hd w i :: (List.ofFn γ).take r) ++
                cpath.1.support.take (l - r)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop (l - r - 1)).dropLast
            | _, _ => False) := by
        intro γ hun δ hδ
        obtain ⟨T₁, -, wl, wprev, vs, hds1, -, -, hsw, hnd, hhd, hlast, hvs, hprev, -, -, -⟩ :=
          unstopped_props P hd w hw hret.1 hun
        have hγ_ne : List.ofFn γ ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        have hlen_vs : vs.length = l + 1 := by simpa using slotWalk_len P (List.ofFn γ) r₀ v₀ vs hsw
        have hwp_get : vs[vs.length - 2]? = some wprev := hprev hγ_ne
        unfold RemStop at hδ
        rw [hsw] at hδ; dsimp only at hδ; rw [hlast, hwp_get] at hδ; dsimp only at hδ
        obtain ⟨hδ_in, hδ_rem, hδ_min⟩ := mem_filter.1 hδ
        have hδ_len := mem_slotWordsUpTo.1 hδ_in
        cases hdsδ : descState P (P.S.erase wprev) wl wprev δ with
        | none => rw [hdsδ] at hδ_rem; exact absurd hδ_rem id
        | some qδ =>
          rcases qδ with ⟨Tδ, u, pδ⟩
          rw [hdsδ] at hδ_rem
          have hwl_S : wl ∈ P.S := (hvs wl (List.mem_of_getLast? hlast)).1
          have hwl_ne_wp : wl ≠ wprev := by
            have h1 : vs[l]? = some wl := by rw [← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
            have h2 : vs[l - 1]? = some wprev := by rwa [hlen_vs, show l + 1 - 2 = l - 1 by omega] at hwp_get
            intro heq; subst heq
            have h1' : vs[l]'(by omega) = wl := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact h1)
            have h2' : vs[l - 1]'(by omega) = wl := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega)]; exact h2)
            have hinj := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨l, by omega⟩) (a₂ := ⟨l - 1, by omega⟩) (h1'.trans h2'.symm)
            have := congrArg Fin.val hinj; simp at this; omega
          have hch_vs := slotWalk_chain P (List.ofFn γ) r₀ v₀ vs hord.2.2.1 hsw
          have hadj_wp : P.GS.Adj wprev wl := by
            have hc := List.isChain_iff_getElem.1 hch_vs (l - 1) (by omega)
            have h1 : vs[l - 1]'(by omega) = wprev := Option.some.inj (by
              rw [← List.getElem?_eq_getElem (by omega), show l - 1 = vs.length - 2 by omega]; exact hwp_get)
            have h2 : vs[l - 1 + 1]'(by omega) = wl := Option.some.inj (by
              have hget : vs[l - 1 + 1]? = some wl := by
                rw [show l - 1 + 1 = l by omega, ← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
              exact (List.getElem?_eq_getElem (by omega)).symm.trans hget)
            rw [h1, h2] at hc; exact hc
          obtain ⟨us, hswδ, hndδ, hlastδ, hmemδ, -⟩ :=
            slotWalk_of_descState P δ (erase_subset _ _) (mem_erase.2 ⟨hwl_ne_wp, hwl_S⟩)
              (notMem_erase _ _) hadj_wp.symm.1 hdsδ
          have hhdδ : us.head? = some wl := slotWalk_head P δ wl wprev us hswδ
          have hlen_us : us.length = δ.length + 1 := slotWalk_len P δ wl wprev us hswδ
          have hch_us := slotWalk_chain P δ wl wprev us hwl_S hswδ
          -- Every interior vertex `us[j]` (`1 ≤ j < δ.length`) is NOT in `RemSet` (by minimality `hδ_min`)!
          have hint_not_rem : ∀ x ∈ us.tail.dropLast, x ∉ RemSet P r₀ v₀ (List.ofFn γ) := by
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx_lt : idx + 1 < δ.length := by
              rw [List.length_dropLast, List.length_tail, hlen_us] at hidx; omega
            have hpre_ne : δ.take (idx + 1) ≠ [] := by
              intro h; have := congrArg List.length h; rw [List.length_take_of_le (by omega)] at this; simp at this
            have hpre_neq : δ.take (idx + 1) ≠ δ := by
              intro h; have := congrArg List.length h; rw [List.length_take_of_le (by omega)] at this; omega
            have hmin_j := hδ_min (δ.take (idx + 1)) hpre_ne (List.take_prefix _ δ) hpre_neq
            have hcat : δ.take (idx + 1) ++ δ.drop (idx + 1) = δ := List.take_append_drop _ _
            rw [← hcat, descState_append] at hdsδ
            obtain ⟨⟨Tj, uj, pj⟩, hdsj, -⟩ := Option.bind_eq_some_iff.1 hdsδ
            rw [hdsj] at hmin_j
            obtain ⟨usj, hswj, -, hlastj, -, -⟩ :=
              slotWalk_of_descState P (δ.take (idx + 1)) (erase_subset _ _)
                (mem_erase.2 ⟨hwl_ne_wp, hwl_S⟩) (notMem_erase _ _) hadj_wp.symm.1 hdsj
            have hsw_pre : ∀ (α₁ β₁ : List (Fin d)) (r₁ p₁ : V) (l₁ l₂ : List V),
                slotWalk P r₁ p₁ α₁ = some l₁ → slotWalk P r₁ p₁ (α₁ ++ β₁) = some l₂ →
                l₁ <+: l₂ := by
              intro α₁; induction α₁ with
              | nil =>
                intro β₁ r₁ p₁ l₁ l₂ h1 h2
                simp only [slotWalk, Option.some.injEq] at h1; subst h1
                have hh := slotWalk_head P ([] ++ β₁) r₁ p₁ l₂ h2
                cases l₂ with | nil => simp at hh | cons a rest =>
                  simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact ⟨rest, rfl⟩
              | cons k1 rest1 ih1 =>
                intro β₁ r₁ p₁ l₁ l₂ h1 h2
                simp only [List.cons_append, slotWalk] at h1 h2
                cases hs1 : P.slots r₁ (some p₁) k1 with
                | none => rw [hs1] at h1; simp at h1
                | some v1 =>
                  rw [hs1] at h1 h2; dsimp only at h1 h2
                  split_ifs at h1 with hv1; rw [if_pos hv1] at h2
                  obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
                  obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
                  exact List.cons_prefix_cons.2 ⟨rfl, ih1 β₁ v1 r₁ l₁' l₂' hl₁' hl₂'⟩
            obtain ⟨suf, hsuf⟩ := hsw_pre _ _ _ _ _ _ hswj (hcat.symm ▸ hswδ)
            have hlenj : usj.length = idx + 2 := by
              rw [slotWalk_len P _ _ _ _ hswj, List.length_take_of_le (by omega)]
            have huj_eq : uj = us.tail.dropLast[idx] := by
              have h1 : usj[idx + 1]? = some uj := by rw [← hlastj, List.getLast?_eq_getElem?, hlenj]; simp
              have h2 : us[idx + 1]? = some uj := by rw [← hsuf, List.getElem?_append_left (by omega), h1]
              have h3 : us.tail.dropLast[idx] = us[idx + 1]'(by omega) := by
                rw [List.getElem_dropLast, List.getElem_tail]
              rw [h3]; exact Option.some.inj (h2.symm.trans (List.getElem?_eq_getElem (by omega)))
            exact huj_eq ▸ hmin_j
          -- Also every vertex in `us.tail` is `≠ wl` (since `us` nodup and `head = wl`) and `≠ wprev` (`us ⊆ erase wprev`)
          have hus_eq : us = wl :: us.tail := by
            rcases us with _ | ⟨a, rest⟩
            · simp at hhdδ
            · simp only [List.head?_cons, Option.some.injEq] at hhdδ; subst a; rfl
          have hus_tail_ne : us.tail ≠ [] := by
            intro h; rw [hus_eq, h] at hlen_us; simp only [List.length_cons, List.length_nil] at hlen_us; omega
          have hus_tail_last : us.tail.getLast hus_tail_ne = u := Option.some.inj (by
            rw [← List.getLast?_eq_some_getLast hus_tail_ne, ← List.getLast?_cons_of_ne_nil hus_tail_ne,
              ← hus_eq]; exact hlastδ)
          have hus_split : us.tail = us.tail.dropLast ++ [u] := by
            rw [← hus_tail_last]; exact (List.dropLast_append_getLast hus_tail_ne).symm
          -- Interior vertices of `us` (`us.tail.dropLast`) are disjoint from `v₀ :: vs`!
          have hint_disj : ∀ x ∈ us.tail.dropLast, x ∉ v₀ :: vs := by
            intro x hx hm
            have hx_us : x ∈ us := by rw [hus_eq, hus_split]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
            have hx_nrem := hint_not_rem x hx
            rcases List.mem_cons.1 hm with rfl | hx_vs
            · apply hx_nrem; unfold RemSet; rw [hsw]; exact mem_insert_self _ _
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx_vs
              by_cases h1 : idx = l
              · have hxw : vs[idx] = wl := Option.some.inj (by
                  rw [← List.getElem?_eq_getElem hidx, h1, ← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp)
                have hx_tail : vs[idx] ∈ us.tail := by rw [hus_split]; exact List.mem_append_left _ hx
                rw [hus_eq] at hndδ
                exact (List.nodup_cons.1 hndδ).1 (hxw ▸ hx_tail)
              · by_cases h2 : idx = l - 1
                · have hxwp : vs[idx] = wprev := Option.some.inj (by
                    rw [← List.getElem?_eq_getElem hidx, h2, show l - 1 = vs.length - 2 by omega]; exact hwp_get)
                  exact (mem_erase.1 (hmemδ _ hx_us)).1 hxwp
                · apply hx_nrem
                  unfold RemSet; rw [hsw]
                  refine mem_insert_of_mem (mem_biUnion.2 ⟨idx, Finset.mem_range.2 (by simp; omega), ?_⟩)
                  have hgr : vs[idx]? = some vs[idx] := List.getElem?_eq_getElem hidx
                  have hgk : (List.ofFn γ)[idx]? = some (γ ⟨idx, by omega⟩) := by
                    rw [List.getElem?_ofFn, dif_pos (by omega)]
                  have hgp : ∃ b, (if idx = 0 then some v₀ else vs[idx - 1]?) = some b := by
                    cases idx with
                    | zero => exact ⟨v₀, rfl⟩
                    | succ idx' => exact ⟨vs[idx']'(by omega), by simp⟩
                  obtain ⟨b, hb⟩ := hgp
                  rw [hgr, hb, hgk]
                  exact mem_union_left _ (by rw [if_pos (by simp; omega)]; exact mem_singleton_self _)
          -- Now inspect `hδ_rem : u ∈ RemSet P r₀ v₀ (List.ofFn γ)`!
          unfold RemSet at hδ_rem; rw [hsw] at hδ_rem
          rcases mem_insert.1 hδ_rem with rfl | hbi
          · -- **Case 0**: `u = v₀`! Build `cpath : P.GS.Path r₀ v₀` with support `vs ++ us.tail`!
            let C := vs ++ us.tail
            have hC_nd : C.Nodup := by
              rw [show C = vs ++ us.tail.dropLast ++ [v₀] by
                dsimp only [C]; conv_lhs => rw [hus_split]; rw [← List.append_assoc]]
              have h1 : (vs ++ us.tail.dropLast).Nodup := List.nodup_append.2
                ⟨hnd, (List.nodup_cons.1 (hus_eq ▸ hndδ)).2.sublist (List.dropLast_sublist _),
                  fun a ha b hb heq => hint_disj b hb (List.mem_cons_of_mem _ (heq ▸ ha))⟩
              refine List.nodup_append.2 ⟨h1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
              rw [List.mem_singleton.1 hb] at heq; subst heq
              rcases List.mem_append.1 ha with hvs0 | hus0
              · exact (hvs v₀ hvs0).2 (pivAt_mem_visitedB P w hw i)
              · exact hint_disj v₀ hus0 (List.mem_cons_self ..)
            have hC_ch : C.IsChain P.GS.Adj := by
              have hvs_eq : vs = vs.dropLast ++ [wl] := by
                have hne : vs ≠ [] := by intro h; rw [h] at hlen_vs; simp at hlen_vs
                have hl' : vs.getLast hne = wl := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne]; exact hlast)
                rw [← hl']; exact (List.dropLast_append_getLast hne).symm
              rw [show C = vs.dropLast ++ (wl :: us.tail) by
                dsimp only [C]; conv_lhs => rw [hvs_eq]
                rw [List.append_assoc, List.singleton_append]]
              exact isChain_append_overlap vs.dropLast wl us.tail (hvs_eq ▸ hch_vs) (hus_eq ▸ hch_us)
            have hC_hd : C.head? = some r₀ := by
              rw [List.head?_append, hhd]; rfl
            have hC_last : C.getLast? = some v₀ := by
              rw [List.getLast?_append_of_ne_nil _ hus_tail_ne, ← hus_tail_last, List.getLast?_eq_some_getLast hus_tail_ne]
            obtain ⟨cpath, hc_supp, hc_len⟩ := path_of_chain P.GS C r₀ v₀ hC_nd hC_ch hC_hd hC_last
            left
            refine ⟨cpath, ?_, ?_, ?_, ?_⟩
            · have hClen : C.length = l + δ.length + 1 := by
                simp [C, hlen_vs, List.length_tail, hlen_us]; omega
              omega
            · have hClen : C.length = l + δ.length + 1 := by
                simp [C, hlen_vs, List.length_tail, hlen_us]; omega
              omega
            · rw [hc_supp, show C = vs ++ us.tail from rfl, List.take_left' hlen_vs]; exact hsw
            · rw [hsw, Option.bind_some, Option.bind_some, hlast, hwp_get, hc_supp]
              have hdrop : C.drop l = us := by
                have hvs_eq : vs = vs.dropLast ++ [wl] := by
                  have hne : vs ≠ [] := by intro h; rw [h] at hlen_vs; simp at hlen_vs
                  have hl' : vs.getLast hne = wl := Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne]; exact hlast)
                  rw [← hl']; exact (List.dropLast_append_getLast hne).symm
                have hdl_len : vs.dropLast.length = l := by rw [List.length_dropLast, hlen_vs]; omega
                rw [show C = vs.dropLast ++ (wl :: us.tail) by
                  dsimp only [C]; conv_lhs => rw [hvs_eq]
                  rw [List.append_assoc, List.singleton_append], List.drop_left' hdl_len, ← hus_eq]
              rw [hdrop]; exact hswδ
          · -- `u` came from some `r < l` in `RemSet`!
            obtain ⟨r, hr_mem, hru⟩ := mem_biUnion.1 hbi
            have hr_lt : r < l := by simpa using Finset.mem_range.1 hr_mem
            have hgr : vs[r]? = some (vs[r]'(by omega)) := List.getElem?_eq_getElem (by omega)
            have hgk : (List.ofFn γ)[r]? = some (γ ⟨r, hr_lt⟩) := by rw [List.getElem?_ofFn, dif_pos hr_lt]
            have hgp : ∃ b, (if r = 0 then some v₀ else vs[r - 1]?) = some b := by
              cases r with
              | zero => exact ⟨v₀, rfl⟩
              | succ r' => exact ⟨vs[r']'(by omega), by simp⟩
            obtain ⟨b, hb⟩ := hgp
            rw [hgr, hb, hgk] at hru
            set wr := vs[r]'(by omega)
            set w₁ := vs[r + 1]'(by omega)
            -- Run `bareRunSlots P bsi (s_i :: (List.ofFn γ).take r)` to get `bsr` with `cur = wr` and trace `vs.take (r + 1)`
            have hα_un : ∀ σ, σ <+: (List.ofFn γ).take r → ¬ IsObs P hd w i σ :=
              fun σ hpre => hun σ (hpre.trans (List.take_prefix r _))
            obtain ⟨-, -, ur, -, vsr, -, -, -, hswr, hndr, -, hlastr, hvsr, -, -, -, -⟩ :=
              unstopped_props P hd w hw hret.1 hα_un
            obtain ⟨bsr, hbrr, htrr, -, hcurr, -, -⟩ :=
              bareRunSlots_of_slotWalk P hd w hw hret.1 hbai hswr hndr hvsr
            have hvsr_eq : vsr = vs.take (r + 1) := by
              have hsw_pre : ∀ (α₁ β₁ : List (Fin d)) (r₁ p₁ : V) (l₁ l₂ : List V),
                  slotWalk P r₁ p₁ α₁ = some l₁ → slotWalk P r₁ p₁ (α₁ ++ β₁) = some l₂ →
                  l₁ <+: l₂ := by
                intro α₁; induction α₁ with
                | nil =>
                  intro β₁ r₁ p₁ l₁ l₂ h1 h2
                  simp only [slotWalk, Option.some.injEq] at h1; subst h1
                  have hh := slotWalk_head P ([] ++ β₁) r₁ p₁ l₂ h2
                  cases l₂ with | nil => simp at hh | cons a rest =>
                    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact ⟨rest, rfl⟩
                | cons k1 rest1 ih1 =>
                  intro β₁ r₁ p₁ l₁ l₂ h1 h2
                  simp only [List.cons_append, slotWalk] at h1 h2
                  cases hs1 : P.slots r₁ (some p₁) k1 with
                  | none => rw [hs1] at h1; simp at h1
                  | some v1 =>
                    rw [hs1] at h1 h2; dsimp only at h1 h2
                    split_ifs at h1 with hv1; rw [if_pos hv1] at h2
                    obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
                    obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
                    exact List.cons_prefix_cons.2 ⟨rfl, ih1 β₁ v1 r₁ l₁' l₂' hl₁' hl₂'⟩
              have hcat : (List.ofFn γ).take r ++ (List.ofFn γ).drop r = List.ofFn γ := List.take_append_drop _ _
              obtain ⟨suf, hsuf⟩ := hsw_pre _ _ _ _ _ _ hswr (hcat.symm ▸ hsw)
              have hlenr : vsr.length = r + 1 := by
                rw [slotWalk_len P _ _ _ _ hswr, List.length_take_of_le (by simp; omega)]
              rw [← hsuf, List.take_left' hlenr]
            have hcur_wr : bsr.cur = wr := Option.some.inj (by
              rw [← hcurr, hvsr_eq, List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
                Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)])
            have hadj_rw1 : P.GS.Adj wr w₁ := List.isChain_iff_getElem.1 hch_vs r (by omega)
            have hvs_drop_len : (vs.drop (r + 1)).length = l - r := by simp [hlen_vs]
            have hvs_drop_hd : (vs.drop (r + 1)).head? = some w₁ := by
              rw [List.head?_drop]; exact List.getElem?_eq_getElem (by omega)
            have hvs_drop_last : (vs.drop (r + 1)).getLast? = some wl := by
              have hne : vs.drop (r + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
              have h1 : vs.getLast? = (vs.drop (r + 1)).getLast? := by
                conv_lhs => rw [← List.take_append_drop (r + 1) vs]
                exact List.getLast?_append_of_ne_nil _ hne
              rw [← h1, hlast]
            rcases mem_union.1 hru with h1 | h2
            · -- **Case A**: `u = wr` with `r + 1 < l`!
              split_ifs at h1 with hr1_lt
              · have hr1_lt' : r + 1 < l := by simpa using hr1_lt
                have hu_wr : u = wr := mem_singleton.1 h1
                let C := vs.drop (r + 1) ++ us.tail
                have hC_nd : C.Nodup := by
                  rw [show C = vs.drop (r + 1) ++ us.tail.dropLast ++ [wr] by
                    dsimp only [C]; conv_lhs => rw [hus_split]; rw [hu_wr, ← List.append_assoc]]
                  have h1' : (vs.drop (r + 1) ++ us.tail.dropLast).Nodup := List.nodup_append.2
                    ⟨hnd.sublist (List.drop_sublist _ _),
                     (List.nodup_cons.1 (hus_eq ▸ hndδ)).2.sublist (List.dropLast_sublist _),
                     fun a ha b hb heq => hint_disj b hb (List.mem_cons_of_mem _ (List.mem_of_mem_drop (heq ▸ ha)))⟩
                  refine List.nodup_append.2 ⟨h1', List.nodup_singleton _, fun a ha b hb heq => ?_⟩
                  rw [List.mem_singleton.1 hb] at heq; subst heq
                  rcases List.mem_append.1 ha with h1a | h2a
                  · obtain ⟨j0, hj0, hj0e⟩ := List.getElem_of_mem h1a
                    rw [List.getElem_drop] at hj0e
                    have hinj := (List.nodup_iff_injective_getElem.1 hnd)
                      (a₁ := ⟨r + 1 + j0, by omega⟩) (a₂ := ⟨r, by omega⟩) hj0e
                    have := congrArg Fin.val hinj; simp at this; omega
                  · exact hint_disj wr h2a (List.mem_cons_of_mem _ (List.getElem_mem (by omega)))
                have hC_ch : C.IsChain P.GS.Adj := by
                  have hd_ne : vs.drop (r + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                  have hd_last : (vs.drop (r + 1)).getLast hd_ne = wl := Option.some.inj (by
                    rw [← List.getLast?_eq_some_getLast hd_ne]; exact hvs_drop_last)
                  have hd_eq : vs.drop (r + 1) = (vs.drop (r + 1)).dropLast ++ [wl] := by
                    rw [← hd_last]; exact (List.dropLast_append_getLast hd_ne).symm
                  rw [show C = (vs.drop (r + 1)).dropLast ++ (wl :: us.tail) by
                    dsimp only [C]; conv_lhs => rw [hd_eq]
                    rw [List.append_assoc, List.singleton_append]]
                  exact isChain_append_overlap _ wl us.tail (hd_eq ▸ hch_vs.drop (r + 1)) (hus_eq ▸ hch_us)
                have hC_hd : C.head? = some w₁ := by rw [List.head?_append, hvs_drop_hd]; rfl
                have hC_last : C.getLast? = some bsr.cur := by
                  rw [hcur_wr, List.getLast?_append_of_ne_nil _ hus_tail_ne,
                    List.getLast?_eq_some_getLast hus_tail_ne, hus_tail_last, hu_wr]
                obtain ⟨cpath, hc_supp, hc_len⟩ := path_of_chain P.GS C w₁ bsr.cur hC_nd hC_ch hC_hd hC_last
                have hC_len : C.length = (l - r) + δ.length := by
                  simp [C, hvs_drop_len, List.length_tail, hlen_us]
                right; left
                refine ⟨r, hr1_lt', bsr, w₁, cpath, hbrr, hcur_wr.symm ▸ hadj_rw1, by omega, by omega, ?_, ?_⟩
                · rw [htrr, hvsr_eq, hc_supp, show C = vs.drop (r + 1) ++ us.tail from rfl,
                    List.take_left' hvs_drop_len, List.take_append_drop]; exact hsw
                · rw [hsw, Option.bind_some, Option.bind_some, hlast, hwp_get, hc_supp]
                  have hd_ne : vs.drop (r + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                  have hd_last : (vs.drop (r + 1)).getLast hd_ne = wl := Option.some.inj (by
                    rw [← List.getLast?_eq_some_getLast hd_ne]; exact hvs_drop_last)
                  have hd_eq : vs.drop (r + 1) = (vs.drop (r + 1)).dropLast ++ [wl] := by
                    rw [← hd_last]; exact (List.dropLast_append_getLast hd_ne).symm
                  have hdl_len : (vs.drop (r + 1)).dropLast.length = l - r - 1 := by
                    rw [List.length_dropLast, hvs_drop_len]
                  rw [show C = (vs.drop (r + 1)).dropLast ++ (wl :: us.tail) by
                    dsimp only [C]; conv_lhs => rw [hd_eq]
                    rw [List.append_assoc, List.singleton_append],
                    List.drop_left' hdl_len, ← hus_eq]; exact hswδ
              · simp at h1
            · -- **Case B**: `u ∈ slotPrior P wr b γ[r]`!
              -- First check if `u ∈ v₀ :: vs`: if `u = v₀` we're already in Case 0; if `u ∈ vs`, `u` cannot be in `vs.drop (r+1)`!
              obtain ⟨j0, hj0_lt, hju⟩ := (mem_slotPrior P).1 h2
              have hadj_wru : P.GS.Adj wr u := ⟨(P.slot_adj _ _ _ _ hju).1, (hvs wr (List.getElem_mem _)).1,
                (erase_subset _ _) (hmemδ u (List.mem_of_getLast? hlastδ))⟩
              -- `u ∉ vs.drop (r + 1)` because `u` was deleted into `slotPrior` at step `r` of `descState`!
              have hu_not_drop : u ∉ vs.drop (r + 1) := by
                intro hm
                obtain ⟨j1, hj1, hj1e⟩ := List.getElem_of_mem hm
                rw [List.getElem_drop] at hj1e
                -- `descState` at `r + 1 + j1` still has `vs[r + 1 + j1] ∈ T`!
                have hcat : (List.ofFn γ).take (r + 1 + j1) ++ (List.ofFn γ).drop (r + 1 + j1) = List.ofFn γ :=
                  List.take_append_drop _ _
                have hds_step : ∃ q', descState P (P.S.erase v₀) r₀ v₀ ((List.ofFn γ).take (r + 1 + j1)) = some q' := by
                  rw [← hcat, descState_append] at hds1
                  obtain ⟨q', hq', _⟩ := Option.bind_eq_some_iff.1 hds1; exact ⟨q', hq'⟩
                obtain ⟨⟨Tq, uq, pq⟩, hdsq⟩ := hds_step
                have hu_T0 : u ∈ P.S.erase v₀ := mem_erase.2 ⟨fun heq => by
                  rw [heq] at hj1e
                  exact (hvs v₀ (hj1e ▸ List.getElem_mem _)).2 (pivAt_mem_visitedB P w hw i),
                  (erase_subset _ _) (hmemδ u (List.mem_of_getLast? hlastδ))⟩
                obtain ⟨vsq, hswq, -, hlastq, -, -⟩ :=
                  slotWalk_of_descState P _ (erase_subset _ _)
                    (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
                    (notMem_erase _ _) hord.2.2.2.2.1.symm.1 hdsq
                have hvsq_eq : vsq = vs.take (r + 1 + j1 + 1) := by
                  have hsw_pre : ∀ (α₁ β₁ : List (Fin d)) (r₁ p₁ : V) (l₁ l₂ : List V),
                      slotWalk P r₁ p₁ α₁ = some l₁ → slotWalk P r₁ p₁ (α₁ ++ β₁) = some l₂ →
                      l₁ <+: l₂ := by
                    intro α₁; induction α₁ with
                    | nil =>
                      intro β₁ r₁ p₁ l₁ l₂ h1 h2
                      simp only [slotWalk, Option.some.injEq] at h1; subst h1
                      have hh := slotWalk_head P ([] ++ β₁) r₁ p₁ l₂ h2
                      cases l₂ with | nil => simp at hh | cons a rest =>
                        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact ⟨rest, rfl⟩
                    | cons k1 rest1 ih1 =>
                      intro β₁ r₁ p₁ l₁ l₂ h1 h2
                      simp only [List.cons_append, slotWalk] at h1 h2
                      cases hs1 : P.slots r₁ (some p₁) k1 with
                      | none => rw [hs1] at h1; simp at h1
                      | some v1 =>
                        rw [hs1] at h1 h2; dsimp only at h1 h2
                        split_ifs at h1 with hv1; rw [if_pos hv1] at h2
                        obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
                        obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
                        exact List.cons_prefix_cons.2 ⟨rfl, ih1 β₁ v1 r₁ l₁' l₂' hl₁' hl₂'⟩
                  obtain ⟨suf, hsuf⟩ := hsw_pre _ _ _ _ _ _ hswq (hcat.symm ▸ hsw)
                  have hlenq : vsq.length = r + 1 + j1 + 1 := by
                    rw [slotWalk_len P _ _ _ _ hswq, List.length_take_of_le (by simp; omega)]
                  rw [← hsuf, List.take_left' hlenq]
                have huq_eq : uq = u := Option.some.inj (by
                  rw [← hlastq, hvsq_eq, List.getLast?_eq_getElem?, List.length_take_of_le (by omega),
                    Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega), hj1e])
                have hu_in_Tq : u ∈ Tq := huq_eq ▸ (descState_inv P _ (erase_subset _ _)
                  (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
                  (notMem_erase _ _) hord.2.2.2.2.1.symm.1 hdsq).2.2.1
                -- Yet `u ∉ Tq` by `descState_not_mem_iff` at index `r < r + 1 + j1`!
                have hnot_Tq : u ∉ Tq := (descState_not_mem_iff P _ (erase_subset _ _)
                  (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
                  (notMem_erase _ _) hord.2.2.2.2.1.symm.1 hdsq hswq u hu_T0).2
                  ⟨r, by rw [List.length_take_of_le (by simp; omega)]; omega, Or.inr ⟨wr, b, by
                    rw [hvsq_eq, List.getElem?_take_of_lt (by omega)]; exact hgr, by
                    cases r with
                    | zero => exact hb
                    | succ r' =>
                      rw [hvsq_eq]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hb ⊢
                      rw [List.getElem?_take_of_lt (by omega)]; exact hb, by
                    have hr_tk : r < ((List.ofFn γ).take (r + 1 + j1)).length := by
                      rw [List.length_take_of_le (by simp; omega)]; omega
                    have htk : ((List.ofFn γ).take (r + 1 + j1))[r]'hr_tk = γ ⟨r, hr_lt⟩ := by
                      rw [List.getElem_take, List.getElem_ofFn]
                    rw [htk]; exact h2⟩⟩
                exact hnot_Tq hu_in_Tq
              -- Build `cpath : P.GS.Path w₁ bsr.cur` with support `vs.drop (r + 1) ++ us.tail ++ [wr]`!
              let C := vs.drop (r + 1) ++ us.tail ++ [wr]
              have hC_nd : C.Nodup := by
                have h1' : (vs.drop (r + 1) ++ us.tail).Nodup := by
                  rw [hus_split, ← List.append_assoc]
                  have h1a : (vs.drop (r + 1) ++ us.tail.dropLast).Nodup := List.nodup_append.2
                    ⟨hnd.sublist (List.drop_sublist _ _),
                     (List.nodup_cons.1 (hus_eq ▸ hndδ)).2.sublist (List.dropLast_sublist _),
                     fun a ha b hb heq => hint_disj b hb (List.mem_cons_of_mem _ (List.mem_of_mem_drop (heq ▸ ha)))⟩
                  refine List.nodup_append.2 ⟨h1a, List.nodup_singleton u, fun a ha b hb heq => ?_⟩
                  rw [List.mem_singleton.1 hb] at heq; subst heq
                  rcases List.mem_append.1 ha with h1b | h2b
                  · exact hu_not_drop h1b
                  · have hnd_t := (List.nodup_cons.1 (hus_eq ▸ hndδ)).2
                    rw [hus_split, List.nodup_append] at hnd_t
                    exact hnd_t.2.2 a h2b a (List.mem_singleton_self _) rfl
                refine List.nodup_append.2 ⟨h1', List.nodup_singleton wr, fun a ha b hb heq => ?_⟩
                rw [List.mem_singleton.1 hb] at heq; subst heq
                rcases List.mem_append.1 ha with h1b | h2b
                · obtain ⟨j0, hj0, hj0e⟩ := List.getElem_of_mem h1b
                  rw [List.getElem_drop] at hj0e
                  have hinj := (List.nodup_iff_injective_getElem.1 hnd)
                    (a₁ := ⟨r + 1 + j0, by omega⟩) (a₂ := ⟨r, by omega⟩) hj0e
                  have := congrArg Fin.val hinj; simp at this; omega
                · rw [hus_split] at h2b
                  rcases List.mem_append.1 h2b with h2c | h2d
                  · exact hint_disj wr h2c (List.mem_cons_of_mem _ (List.getElem_mem _))
                  · exact (P.GS.ne_of_adj hadj_wru) (List.mem_singleton.1 h2d)
              have hC_ch : C.IsChain P.GS.Adj := by
                have hd_ne : vs.drop (r + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hd_last : (vs.drop (r + 1)).getLast hd_ne = wl := Option.some.inj (by
                  rw [← List.getLast?_eq_some_getLast hd_ne]; exact hvs_drop_last)
                have hd_eq : vs.drop (r + 1) = (vs.drop (r + 1)).dropLast ++ [wl] := by
                  rw [← hd_last]; exact (List.dropLast_append_getLast hd_ne).symm
                have hpart1 : (vs.drop (r + 1) ++ us.tail).IsChain P.GS.Adj := by
                  rw [show vs.drop (r + 1) ++ us.tail = (vs.drop (r + 1)).dropLast ++ (wl :: us.tail) by
                    conv_lhs => rw [hd_eq]; rw [List.append_assoc, List.singleton_append]]
                  exact isChain_append_overlap _ wl us.tail (hd_eq ▸ hch_vs.drop (r + 1)) (hus_eq ▸ hch_us)
                have htail_u : vs.drop (r + 1) ++ us.tail = (vs.drop (r + 1) ++ us.tail.dropLast) ++ [u] := by
                  conv_lhs => rw [hus_split]; rw [← List.append_assoc]
                rw [show C = (vs.drop (r + 1) ++ us.tail.dropLast) ++ (u :: [wr]) by
                  dsimp only [C]; rw [htail_u, List.append_assoc, List.singleton_append]]
                exact isChain_append_overlap _ u [wr] (htail_u ▸ hpart1)
                  (List.isChain_cons_cons.2 ⟨hadj_wru.symm, List.isChain_singleton _⟩)
              have hC_hd : C.head? = some w₁ := by
                rw [show C = vs.drop (r + 1) ++ (us.tail ++ [wr]) by simp [C, List.append_assoc],
                  List.head?_append, hvs_drop_hd]; rfl
              have hC_last : C.getLast? = some bsr.cur := by
                rw [hcur_wr]; simp [C]
              obtain ⟨cpath, hc_supp, hc_len⟩ := path_of_chain P.GS C w₁ bsr.cur hC_nd hC_ch hC_hd hC_last
              have hC_len : C.length = (l - r) + δ.length + 1 := by
                simp [C, hvs_drop_len, List.length_tail, hlen_us]; omega
              right; right
              refine ⟨r, hr_lt, bsr, w₁, cpath, hbrr, hcur_wr.symm ▸ hadj_rw1, by omega, by omega, ?_, ?_⟩
              · rw [htrr, hvsr_eq, hc_supp,
                  show C = vs.drop (r + 1) ++ (us.tail ++ [wr]) by simp [C, List.append_assoc],
                  List.take_left' hvs_drop_len, List.take_append_drop]; exact hsw
              · rw [hsw, Option.bind_some, Option.bind_some, hlast, hwp_get, hc_supp]
                have hd_ne : vs.drop (r + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hd_last : (vs.drop (r + 1)).getLast hd_ne = wl := Option.some.inj (by
                  rw [← List.getLast?_eq_some_getLast hd_ne]; exact hvs_drop_last)
                have hd_eq : vs.drop (r + 1) = (vs.drop (r + 1)).dropLast ++ [wl] := by
                  rw [← hd_last]; exact (List.dropLast_append_getLast hd_ne).symm
                have hdl_len : (vs.drop (r + 1)).dropLast.length = l - r - 1 := by
                  rw [List.length_dropLast, hvs_drop_len]
                have hC_drop : C.drop (l - r - 1) = us ++ [wr] := by
                  have hC_split : C = (vs.drop (r + 1)).dropLast ++ (us ++ [wr]) := by
                    dsimp only [C]; conv_lhs => rw [hd_eq]
                    rw [List.append_assoc, List.append_assoc, ← List.append_assoc [wl], List.singleton_append, ← hus_eq]
                  rw [hC_split, List.drop_left' hdl_len]
                rw [hC_drop, List.dropLast_append_of_ne_nil (List.cons_ne_nil wr []),
                  List.dropLast_singleton, List.append_nil]; exact hswδ
      -- Now split the sum over `(γ, δ)` into Case 0 (`q = 0`) + Case A (`q ∈ Icc 1 (l - 1)`) + Case B (`q ∈ Icc 1 l`)!
      -- Bound Case 0: `≤ 2 * d * condE (curVal cycleSum) 0`
      let g0 : (Fin l → Fin d) → List (Fin d) → P.GS.Path r₀ v₀ → ℝ := fun γ δ cpath =>
        if 2 ≤ cpath.1.length ∧ cpath.1.length = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop l)
            | _, _ => False
        then ((d : ℝ)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ δ.length else 0
      -- For each `r < l`, collect unstopped prefixes `Ar` of length `r`
      let Ar : ℕ → Finset (List (Fin d)) := fun r =>
        (univ : Finset (Fin r → Fin d)).image List.ofFn |>.filter
          (fun α => ∀ σ, σ <+: α → ¬ IsObs P hd w i σ)
      let gA : ∀ (r : ℕ) (α : List (Fin d)) (bsr : BareState V) (w₁ : V) (cpath : P.GS.Path w₁ bsr.cur),
          (Fin l → Fin d) → List (Fin d) → ℝ := fun r α bsr w₁ cpath γ δ =>
        if r + 1 < l ∧ (List.ofFn γ).take r = α ∧
            bareRunSlots P bsi (ordSideSlot P hd w i :: α) = some bsr ∧
            P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧ cpath.1.length + (r + 1) = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) =
              some (bareRunTrace P bsi (ordSideSlot P hd w i :: α) ++ cpath.1.support.take (l - r)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop (l - r - 1))
            | _, _ => False
        then ((d : ℝ)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ δ.length else 0
      let gB : ∀ (r : ℕ) (α : List (Fin d)) (bsr : BareState V) (w₁ : V) (cpath : P.GS.Path w₁ bsr.cur),
          (Fin l → Fin d) → List (Fin d) → ℝ := fun r α bsr w₁ cpath γ δ =>
        if r < l ∧ (List.ofFn γ).take r = α ∧
            bareRunSlots P bsi (ordSideSlot P hd w i :: α) = some bsr ∧
            P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧ cpath.1.length + r = l + δ.length ∧
            slotWalk P r₀ v₀ (List.ofFn γ) =
              some (bareRunTrace P bsi (ordSideSlot P hd w i :: α) ++ cpath.1.support.take (l - r)) ∧
            match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                  (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
            | some wl, some wprev => slotWalk P wl wprev δ = some (cpath.1.support.drop (l - r - 1)).dropLast
            | _, _ => False
        then ((d : ℝ)⁻¹) ^ l * ((d : ℝ)⁻¹) ^ δ.length else 0
      -- Pointwise bound on each unstopped `γ` and `δ ∈ RemStop`
      have hterm_le : ∀ (γ : Fin l → Fin d),
          (if (∀ σ : List (Fin d), σ <+: List.ofFn γ → ¬ IsObs P hd w i σ) then
            ((d : ℝ)⁻¹) ^ l * remMass P r₀ v₀ (List.ofFn γ)
          else 0) ≤
          (∑ cpath : P.GS.Path r₀ v₀, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), g0 γ δ cpath) +
          ∑ r ∈ Finset.range l, ∑ α ∈ Ar r,
            match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
            | none => 0
            | some bsr =>
              ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ) := by
        intro γ
        split_ifs with hun
        · unfold remMass; rw [Finset.mul_sum]
          have hswap : (∑ cpath : P.GS.Path r₀ v₀, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), g0 γ δ cpath) +
              ∑ r ∈ Finset.range l, ∑ α ∈ Ar r,
                (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
                 | none => 0
                 | some bsr =>
                   ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                     (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ)) =
              ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                ((∑ cpath : P.GS.Path r₀ v₀, g0 γ δ cpath) +
                  ∑ r ∈ Finset.range l, ∑ α ∈ Ar r,
                    match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
                    | none => 0
                    | some bsr =>
                      ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur,
                        (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ)) := by
            rw [Finset.sum_add_distrib]; congr 1
            · exact Finset.sum_comm
            · trans (∑ r ∈ Finset.range l, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), ∑ α ∈ Ar r,
                  match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
                  | none => 0
                  | some bsr => ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur,
                      (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ))
              · refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
                cases bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
                | none => simp
                | some bsr =>
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_comm
              · exact Finset.sum_comm
          rw [hswap]
          refine Finset.sum_le_sum fun δ hδ => ?_
          have hnn0 : ∀ cpath, 0 ≤ g0 γ δ cpath := fun _ => by dsimp only [g0]; split_ifs <;> positivity
          have hnnAB : ∀ r α bsr w₁ cpath, 0 ≤ gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ :=
            fun _ _ _ _ _ => add_nonneg (by dsimp only [gA]; split_ifs <;> positivity)
              (by dsimp only [gB]; split_ifs <;> positivity)
          have hnnR : 0 ≤ ∑ r ∈ Finset.range l, ∑ α ∈ Ar r,
              match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
              | none => 0
              | some bsr => ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur,
                  (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ) :=
            Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun α _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α) <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hnnAB ..]
          rcases hcycle γ hun δ hδ with ⟨cpath, hc⟩ | ⟨r, hr, bsr, w₁, cpath, hbrr, hc⟩ |
              ⟨r, hr, bsr, w₁, cpath, hbrr, hc⟩
          · refine le_trans ?_ (le_add_of_nonneg_right hnnR)
            refine le_trans ?_ (Finset.single_le_sum (f := fun cp => g0 γ δ cp) (fun cp _ => hnn0 cp) (mem_univ cpath))
            dsimp only [g0]; rw [if_pos hc]
          · refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun cp _ => hnn0 cp))
            have hα_in : (List.ofFn γ).take r ∈ Ar r := by
              refine mem_filter.2 ⟨mem_image.2 ⟨fun j : Fin r => γ ⟨j.1, by omega⟩, mem_univ _, ?_⟩,
                fun σ hpre => hun σ (hpre.trans (List.take_prefix r _))⟩
              apply List.ext_getElem (by simp; omega)
              intro idx h1 h2; simp
            refine le_trans ?_ (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun α' _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α') <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hnnAB ..]) (Finset.mem_range.2 (by omega : r < l)))
            refine le_trans ?_ (Finset.single_le_sum (fun α' _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α') <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hnnAB ..]) hα_in)
            rw [hbrr]
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hnnAB ..) (mem_univ w₁))
            refine le_trans ?_ (Finset.single_le_sum (f := fun cp => gA r _ bsr w₁ cp γ δ + gB r _ bsr w₁ cp γ δ)
              (fun _ _ => hnnAB ..) (mem_univ cpath))
            refine le_trans ?_ (le_add_of_nonneg_right (by dsimp only [gB]; split_ifs <;> positivity))
            dsimp only [gA]; rw [if_pos ⟨hr, rfl, hbrr, hc⟩]
          · refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun cp _ => hnn0 cp))
            have hα_in : (List.ofFn γ).take r ∈ Ar r := by
              refine mem_filter.2 ⟨mem_image.2 ⟨fun j : Fin r => γ ⟨j.1, by omega⟩, mem_univ _, ?_⟩,
                fun σ hpre => hun σ (hpre.trans (List.take_prefix r _))⟩
              apply List.ext_getElem (by simp; omega)
              intro idx h1 h2; simp
            refine le_trans ?_ (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun α' _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α') <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hnnAB ..]) (Finset.mem_range.2 hr))
            refine le_trans ?_ (Finset.single_le_sum (fun α' _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α') <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => hnnAB ..]) hα_in)
            rw [hbrr]
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hnnAB ..) (mem_univ w₁))
            refine le_trans ?_ (Finset.single_le_sum (f := fun cp => gA r _ bsr w₁ cp γ δ + gB r _ bsr w₁ cp γ δ)
              (fun _ _ => hnnAB ..) (mem_univ cpath))
            refine le_trans ?_ (le_add_of_nonneg_left (by dsimp only [gA]; split_ifs <;> positivity))
            dsimp only [gB]; rw [if_pos ⟨hr, rfl, hbrr, hc⟩]
        · exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp only [g0]; split_ifs <;> positivity)
            (Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun α' _ => by
              cases bareRunSlots P bsi (ordSideSlot P hd w i :: α') <;> [exact le_rfl; exact Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  add_nonneg (by dsimp only [gA]; split_ifs <;> positivity) (by dsimp only [gB]; split_ifs <;> positivity)])
      -- Sum `hterm_le` over `γ : Fin l → Fin d` and bound Case 0 and Case A+B!
      refine (Finset.sum_le_sum fun γ _ => hterm_le γ).trans ?_
      rw [Finset.sum_add_distrib]
      -- Case 0 sum: `≤ 2 * d * condE (curVal cycleSum) 0`
      have hCase0 : ∑ γ : Fin l → Fin d, ∑ cpath : P.GS.Path r₀ v₀,
            ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), g0 γ δ cpath ≤
          2 * (d : ℝ) * condE (SCClkRows.curVal P (cycleSum P.GS d)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
        -- For each `cpath`, at most one `(γ, δ)` satisfies `g0`'s guard!
        have hcol : ∀ cpath : P.GS.Path r₀ v₀,
            ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), g0 γ δ cpath ≤
            if 2 ≤ cpath.1.length then ((d : ℝ)⁻¹) ^ cpath.1.length else 0 := by
          intro cpath
          by_cases hc2 : 2 ≤ cpath.1.length
          · rw [if_pos hc2]
            -- First collapse `γ`: at most one `γ` has `slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1))`
            have hγ_col : ∀ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), g0 γ δ cpath ≤
                if slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1)) then
                  ((d : ℝ)⁻¹) ^ cpath.1.length else 0 := by
              intro γ
              by_cases hswγ : slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1))
              · rw [if_pos hswγ]
                by_cases hexδ : ∃ δ₀ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                    2 ≤ cpath.1.length ∧ cpath.1.length = l + δ₀.length ∧
                    slotWalk P r₀ v₀ (List.ofFn γ) = some (cpath.1.support.take (l + 1)) ∧
                    match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                          (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                    | some wl, some wprev => slotWalk P wl wprev δ₀ = some (cpath.1.support.drop l)
                    | _, _ => False
                · obtain ⟨δ₀, hδ₀, hc₀⟩ := hexδ
                  rw [Finset.sum_eq_single δ₀]
                  · dsimp only [g0]; rw [if_pos hc₀, ← pow_add, ← hc₀.2.1]
                  · intro δ _ hne
                    dsimp only [g0]; rw [if_neg]; intro hc
                    have hlen_eq : δ.length = δ₀.length := by omega
                    have h4 := hc.2.2.2; have h04 := hc₀.2.2.2
                    cases h1 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?) with
                    | none => rw [h1] at h4; exact absurd h4 id
                    | some wl =>
                      cases h2 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                      | none => rw [h1, h2] at h4; exact absurd h4 id
                      | some wprev =>
                        rw [h1, h2] at h4 h04
                        exact hne (slotWalk_inj P (l := δ.length) δ δ₀ wl wprev _ rfl hlen_eq.symm h4 h04)
                  · intro h; exact absurd hδ₀ h
                · push Not at hexδ
                  refine le_of_eq_of_le (Finset.sum_eq_zero fun δ hδ => ?_) (by positivity)
                  dsimp only [g0]; rw [if_neg]; intro hc
                  exact hexδ δ hδ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
              · rw [if_neg hswγ]
                exact le_of_eq (Finset.sum_eq_zero fun δ _ => by
                  dsimp only [g0]; rw [if_neg (fun hc => hswγ hc.2.2.1)])
            refine (Finset.sum_le_sum fun γ _ => hγ_col γ).trans ?_
            by_cases hexγ : ∃ γ₀ : Fin l → Fin d,
                slotWalk P r₀ v₀ (List.ofFn γ₀) = some (cpath.1.support.take (l + 1))
            · obtain ⟨γ₀, hγ₀⟩ := hexγ
              rw [Finset.sum_eq_single γ₀]
              · rw [if_pos hγ₀]
              · intro γ _ hne
                rw [if_neg fun hswγ => hne (List.ofFn_injective
                  (slotWalk_inj P (l := l) (List.ofFn γ) (List.ofFn γ₀) r₀ v₀ _
                    List.length_ofFn List.length_ofFn hswγ hγ₀))]
              · intro h; exact absurd (mem_univ γ₀) h
            · push Not at hexγ
              refine le_of_eq_of_le (Finset.sum_eq_zero fun γ _ => by rw [if_neg (hexγ γ)]) (by positivity)
          · rw [if_neg hc2]
            exact le_of_eq (Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => by
              dsimp only [g0]; rw [if_neg (fun hc => hc2 hc.1)])
        refine (sum_comm_le fun cpath _ => hcol cpath).trans ?_
        have hcond0 : condE (SCClkRows.curVal P (cycleSum P.GS d)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) =
            cycleSum P.GS d v₀ := by simp only [condE, SCClkRows.curVal, hbai, hcuri]
        rw [hcond0, ← Finset.sum_filter]
        have hgt : ∑ cpath ∈ univ.filter (fun p : P.GS.Path r₀ v₀ => 2 ≤ p.1.length),
            ((d : ℝ)⁻¹) ^ cpath.1.length = Walks.greenTail P.GS d 2 r₀ v₀ := rfl
        rw [hgt]
        have hcyc_ge : (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 r₀ v₀ ≤ 2 * cycleSum P.GS d v₀ := by
          unfold cycleSum
          rw [show 2 * (1 / 2 * ∑ u ∈ univ.filter (P.GS.Adj v₀), (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 u v₀) =
            ∑ u ∈ univ.filter (P.GS.Adj v₀), (d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 u v₀ by ring]
          exact Finset.single_le_sum (fun u _ => mul_nonneg (by positivity) (Walks.greenTail_nonneg P.GS d 2 u v₀))
            (mem_filter.2 ⟨mem_univ _, hord.2.2.2.2.1⟩)
        calc Walks.greenTail P.GS d 2 r₀ v₀
            = (d : ℝ) * ((d : ℝ)⁻¹ * Walks.greenTail P.GS d 2 r₀ v₀) := by
              rw [← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
          _ ≤ (d : ℝ) * (2 * cycleSum P.GS d v₀) := mul_le_mul_of_nonneg_left hcyc_ge hd0.le
          _ = 2 * (d : ℝ) * cycleSum P.GS d v₀ := by ring
      -- Case A + B sum: `≤ ∑ r ∈ range l, 2 * (d + d^2) * condE (curVal cycleSum) (r + 1)`
      have hCaseAB : ∑ γ : Fin l → Fin d, ∑ r ∈ Finset.range l, ∑ α ∈ Ar r,
            (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
             | none => 0
             | some bsr =>
               ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                 (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ)) ≤
          ∑ r ∈ Finset.range l, 2 * ((d : ℝ) + (d : ℝ) ^ 2) *
            condE (SCClkRows.curVal P (cycleSum P.GS d)) (r + 1) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
        refine sum_comm_le fun r hr => ?_
        rw [Finset.mem_range] at hr
        -- Swap `∑ γ` inside `∑ α ∈ Ar r`, bound each `α` by `2 * (d + d^2) * d^{-(r+1)} * cycleSum bsr.cur`!
        have hstep_α : ∀ α ∈ Ar r,
            ∑ γ : Fin l → Fin d,
              (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
               | none => 0
               | some bsr =>
                 ∑ w₁ : V, ∑ cpath : P.GS.Path w₁ bsr.cur, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                   (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ)) ≤
            2 * ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (r + 1) *
              match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
              | none => 0
              | some bsr => cycleSum P.GS d bsr.cur := by
          intro α hα
          cases hbr : bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
          | none => simp
          | some bsr =>
            -- Collapse `(γ, δ)` for each fixed `(w₁, cpath)` separately for `gA` and `gB`!
            have hcol_w : ∀ (w₁ : V) (cpath : P.GS.Path w₁ bsr.cur),
                ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                  (gA r α bsr w₁ cpath γ δ + gB r α bsr w₁ cpath γ δ) ≤
                if P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length then
                  ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (r + 1) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length)
                else 0 := by
              intro w₁ cpath
              simp_rw [Finset.sum_add_distrib]
              by_cases hwc : P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length
              · rw [if_pos hwc]
                -- Collapse `gA`: `≤ d * d^{-(r+1)} * (d⁻¹ * d^{-|cpath|})`
                have hcolA : ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                    gA r α bsr w₁ cpath γ δ ≤
                    (d : ℝ) * ((d : ℝ)⁻¹) ^ (r + 1) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length) := by
                  set targetS := bareRunTrace P bsi (ordSideSlot P hd w i :: α) ++ cpath.1.support.take (l - r)
                  have hγA : ∀ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), gA r α bsr w₁ cpath γ δ ≤
                      if slotWalk P r₀ v₀ (List.ofFn γ) = some targetS then
                        (d : ℝ) * ((d : ℝ)⁻¹) ^ (r + 1) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length)
                      else 0 := by
                    intro γ
                    by_cases hswγ : slotWalk P r₀ v₀ (List.ofFn γ) = some targetS
                    · rw [if_pos hswγ]
                      by_cases hexδ : ∃ δ₀ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                          r + 1 < l ∧ (List.ofFn γ).take r = α ∧
                          bareRunSlots P bsi (ordSideSlot P hd w i :: α) = some bsr ∧
                          P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧ cpath.1.length + (r + 1) = l + δ₀.length ∧
                          slotWalk P r₀ v₀ (List.ofFn γ) = some targetS ∧
                          match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                                (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                          | some wl, some wprev => slotWalk P wl wprev δ₀ = some (cpath.1.support.drop (l - r - 1))
                          | _, _ => False
                      · obtain ⟨δ₀, hδ₀, hc₀⟩ := hexδ
                        rw [Finset.sum_eq_single δ₀]
                        · dsimp only [gA]; rw [if_pos hc₀, ← pow_add, ← hc₀.2.2.2.2.2.1, pow_add]
                          exact le_of_eq (by
                            calc ((d : ℝ)⁻¹) ^ cpath.1.length * ((d : ℝ)⁻¹) ^ (r + 1)
                                = (d : ℝ) * (d : ℝ)⁻¹ * (((d : ℝ)⁻¹) ^ cpath.1.length * ((d : ℝ)⁻¹) ^ (r + 1)) := by
                                  rw [mul_inv_cancel₀ hd0.ne', one_mul]
                              _ = _ := by ring)
                        · intro δ _ hne
                          dsimp only [gA]; rw [if_neg]; intro hc
                          have hlen_eq : δ.length = δ₀.length := by omega
                          have h4 := hc.2.2.2.2.2.2.2; have h04 := hc₀.2.2.2.2.2.2.2
                          cases h1 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?) with
                          | none => rw [h1] at h4; exact absurd h4 id
                          | some wl =>
                            cases h2 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                            | none => rw [h1, h2] at h4; exact absurd h4 id
                            | some wprev =>
                              rw [h1, h2] at h4 h04
                              exact hne (slotWalk_inj P (l := δ.length) δ δ₀ wl wprev _ rfl hlen_eq.symm h4 h04)
                        · intro h; exact absurd hδ₀ h
                      · push Not at hexδ
                        refine le_of_eq_of_le (Finset.sum_eq_zero fun δ hδ => ?_) (by positivity)
                        dsimp only [gA]; rw [if_neg]; intro hc
                        exact hexδ δ hδ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2
                    · rw [if_neg hswγ]
                      exact le_of_eq (Finset.sum_eq_zero fun δ _ => by
                        dsimp only [gA]; rw [if_neg (fun hc => hswγ hc.2.2.2.2.2.2.1)])
                  refine (Finset.sum_le_sum fun γ _ => hγA γ).trans ?_
                  by_cases hexγ : ∃ γ₀ : Fin l → Fin d, slotWalk P r₀ v₀ (List.ofFn γ₀) = some targetS
                  · obtain ⟨γ₀, hγ₀⟩ := hexγ
                    rw [Finset.sum_eq_single γ₀]
                    · rw [if_pos hγ₀]
                    · intro γ _ hne
                      rw [if_neg fun hswγ => hne (List.ofFn_injective
                        (slotWalk_inj P (l := l) (List.ofFn γ) (List.ofFn γ₀) r₀ v₀ _
                          List.length_ofFn List.length_ofFn hswγ hγ₀))]
                    · intro h; exact absurd (mem_univ γ₀) h
                  · push Not at hexγ
                    refine le_of_eq_of_le (Finset.sum_eq_zero fun γ _ => by rw [if_neg (hexγ γ)]) (by positivity)
                -- Collapse `gB`: `≤ d^2 * d^{-(r+1)} * (d⁻¹ * d^{-|cpath|})`
                have hcolB : ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                    gB r α bsr w₁ cpath γ δ ≤
                    (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (r + 1) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length) := by
                  set targetS := bareRunTrace P bsi (ordSideSlot P hd w i :: α) ++ cpath.1.support.take (l - r)
                  have hγB : ∀ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), gB r α bsr w₁ cpath γ δ ≤
                      if slotWalk P r₀ v₀ (List.ofFn γ) = some targetS then
                        (d : ℝ) ^ 2 * ((d : ℝ)⁻¹) ^ (r + 1) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length)
                      else 0 := by
                    intro γ
                    by_cases hswγ : slotWalk P r₀ v₀ (List.ofFn γ) = some targetS
                    · rw [if_pos hswγ]
                      by_cases hexδ : ∃ δ₀ ∈ RemStop P r₀ v₀ (List.ofFn γ),
                          r < l ∧ (List.ofFn γ).take r = α ∧
                          bareRunSlots P bsi (ordSideSlot P hd w i :: α) = some bsr ∧
                          P.GS.Adj bsr.cur w₁ ∧ 2 ≤ cpath.1.length ∧ cpath.1.length + r = l + δ₀.length ∧
                          slotWalk P r₀ v₀ (List.ofFn γ) = some targetS ∧
                          match (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?),
                                (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                          | some wl, some wprev => slotWalk P wl wprev δ₀ = some (cpath.1.support.drop (l - r - 1)).dropLast
                          | _, _ => False
                      · obtain ⟨δ₀, hδ₀, hc₀⟩ := hexδ
                        rw [Finset.sum_eq_single δ₀]
                        · dsimp only [gB]; rw [if_pos hc₀, ← pow_add, ← hc₀.2.2.2.2.2.1, pow_add, pow_succ]
                          exact le_of_eq (by
                            calc ((d : ℝ)⁻¹) ^ cpath.1.length * ((d : ℝ)⁻¹) ^ r
                                = ((d : ℝ) * (d : ℝ)⁻¹) * ((d : ℝ) * (d : ℝ)⁻¹) *
                                    (((d : ℝ)⁻¹) ^ cpath.1.length * ((d : ℝ)⁻¹) ^ r) := by
                                  rw [mul_inv_cancel₀ hd0.ne', one_mul, one_mul]
                              _ = _ := by ring)
                        · intro δ _ hne
                          dsimp only [gB]; rw [if_neg]; intro hc
                          have hlen_eq : δ.length = δ₀.length := by omega
                          have h4 := hc.2.2.2.2.2.2.2; have h04 := hc₀.2.2.2.2.2.2.2
                          cases h1 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs.getLast?) with
                          | none => rw [h1] at h4; exact absurd h4 id
                          | some wl =>
                            cases h2 : (slotWalk P r₀ v₀ (List.ofFn γ)).bind (fun vs => vs[vs.length - 2]?) with
                            | none => rw [h1, h2] at h4; exact absurd h4 id
                            | some wprev =>
                              rw [h1, h2] at h4 h04
                              exact hne (slotWalk_inj P (l := δ.length) δ δ₀ wl wprev _ rfl hlen_eq.symm h4 h04)
                        · intro h; exact absurd hδ₀ h
                      · push Not at hexδ
                        refine le_of_eq_of_le (Finset.sum_eq_zero fun δ hδ => ?_) (by positivity)
                        dsimp only [gB]; rw [if_neg]; intro hc
                        exact hexδ δ hδ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2
                    · rw [if_neg hswγ]
                      exact le_of_eq (Finset.sum_eq_zero fun δ _ => by
                        dsimp only [gB]; rw [if_neg (fun hc => hswγ hc.2.2.2.2.2.2.1)])
                  refine (Finset.sum_le_sum fun γ _ => hγB γ).trans ?_
                  by_cases hexγ : ∃ γ₀ : Fin l → Fin d, slotWalk P r₀ v₀ (List.ofFn γ₀) = some targetS
                  · obtain ⟨γ₀, hγ₀⟩ := hexγ
                    rw [Finset.sum_eq_single γ₀]
                    · rw [if_pos hγ₀]
                    · intro γ _ hne
                      rw [if_neg fun hswγ => hne (List.ofFn_injective
                        (slotWalk_inj P (l := l) (List.ofFn γ) (List.ofFn γ₀) r₀ v₀ _
                          List.length_ofFn List.length_ofFn hswγ hγ₀))]
                    · intro h; exact absurd (mem_univ γ₀) h
                  · push Not at hexγ
                    refine le_of_eq_of_le (Finset.sum_eq_zero fun γ _ => by rw [if_neg (hexγ γ)]) (by positivity)
                linarith
              · rw [if_neg hwc]
                have h0A : ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), gA r α bsr w₁ cpath γ δ = 0 :=
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                    dsimp only [gA]; rw [if_neg (fun hc => hwc ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩)]
                have h0B : ∑ γ : Fin l → Fin d, ∑ δ ∈ RemStop P r₀ v₀ (List.ofFn γ), gB r α bsr w₁ cpath γ δ = 0 :=
                  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                    dsimp only [gB]; rw [if_neg (fun hc => hwc ⟨hc.2.2.2.1, hc.2.2.2.2.1⟩)]
                linarith
            refine (sum_comm_le fun w₁ _ => sum_comm_le fun cpath _ => hcol_w w₁ cpath).trans ?_
            have hcyc_eq : 2 * cycleSum P.GS d bsr.cur =
                ∑ w₁ : V, if P.GS.Adj bsr.cur w₁ then
                  ∑ cpath : P.GS.Path w₁ bsr.cur,
                    if 2 ≤ cpath.1.length then (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ cpath.1.length else 0
                else 0 := by
              unfold cycleSum Walks.greenTail
              rw [show 2 * (1 / 2 * ∑ w₁ ∈ univ.filter (P.GS.Adj bsr.cur),
                (d : ℝ)⁻¹ * ∑ p ∈ univ.filter (fun p : P.GS.Path w₁ bsr.cur => 2 ≤ p.1.length),
                  ((d : ℝ)⁻¹) ^ p.1.length) =
                ∑ w₁ ∈ univ.filter (P.GS.Adj bsr.cur),
                  ∑ p ∈ univ.filter (fun p : P.GS.Path w₁ bsr.cur => 2 ≤ p.1.length),
                    (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ p.1.length by
                rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
                exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun w₁ _ => ?_
              split_ifs
              · exact Finset.sum_filter ..
              · rfl
            rw [show 2 * ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (r + 1) * cycleSum P.GS d bsr.cur =
              ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (r + 1) * (2 * cycleSum P.GS d bsr.cur) by ring,
              hcyc_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun w₁ _ => ?_
            by_cases hadj : P.GS.Adj bsr.cur w₁
            · rw [if_pos hadj, Finset.mul_sum]
              refine Finset.sum_le_sum fun cpath _ => ?_
              by_cases hc2 : 2 ≤ cpath.1.length
              · rw [if_pos ⟨hadj, hc2⟩, if_pos hc2]
              · rw [if_neg (fun h => hc2 h.2), if_neg hc2, mul_zero]
            · rw [if_neg hadj, mul_zero]
              exact le_of_eq (Finset.sum_eq_zero fun cpath _ => by rw [if_neg (fun h => hadj h.1)])
        -- Sum over `α ∈ Ar r` and apply `condE_slot_prefixFree` at length `r + 1`!
        refine (sum_comm_le hstep_α).trans ?_
        have hpull : ∑ α ∈ Ar r, 2 * ((d : ℝ) + (d : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (r + 1) *
              (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
               | none => 0
               | some bsr => cycleSum P.GS d bsr.cur) =
            2 * ((d : ℝ) + (d : ℝ) ^ 2) * ∑ α ∈ Ar r, ((d : ℝ)⁻¹) ^ (r + 1) *
              (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
               | none => 0
               | some bsr => cycleSum P.GS d bsr.cur) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull]
        let Ur : Finset (List (Fin d)) := (Ar r).image (fun α => ordSideSlot P hd w i :: α)
        have hUr_len : ∀ η ∈ Ur, η.length = r + 1 := by
          intro η hη
          obtain ⟨α, hα, rfl⟩ := mem_image.1 hη
          obtain ⟨f, -, rfl⟩ := mem_image.1 (mem_filter.1 hα).1
          simp
        have hUr_pf : SCAng.PrefixFree Ur := fun η₁ h1 η₂ h2 hpre =>
          hpre.eq_of_length ((hUr_len η₁ h1).trans (hUr_len η₂ h2).symm)
        have hUr_eq : ∑ α ∈ Ar r, ((d : ℝ)⁻¹) ^ (r + 1) *
              (match bareRunSlots P bsi (ordSideSlot P hd w i :: α) with
               | none => 0
               | some bsr => cycleSum P.GS d bsr.cur) =
            ∑ η ∈ Ur, ((d : ℝ)⁻¹) ^ η.length *
              (match bareRunSlots P bsi η with
               | none => 0
               | some bsr => cycleSum P.GS d bsr.cur) := by
          rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [hUr_len _ (mem_image_of_mem _ hα)]
        rw [hUr_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine condE_slot_prefixFree hd (r + 1) (SCGreen.wpre w i.1 (le_of_lt i.2)) Ur
          (SCClkRows.curVal P (cycleSum P.GS d))
          (fun η => match bareRunSlots P bsi η with | none => 0 | some bsr => cycleSum P.GS d bsr.cur)
          hUr_pf (fun η hη => le_of_eq (hUr_len η hη)) hcur_nn
          (fun η _ => by cases bareRunSlots P bsi η <;> [exact le_rfl; exact hcyc_nn _]) ?_
        intro η hη w' hw'
        have hlen := hUr_len η hη
        have hrun := bareRun_wpre_eq_bareRunSlots P _ w' η (le_of_eq hlen) hbai hw'
        have hw'_eq : P.bareRun w' = bareRunSlots P bsi η := by
          rw [← wpre_self w', bareRun_wpre_congr P w' (show i.1 + (r + 1) = i.1 + η.length by omega) le_rfl (by omega)]
          exact hrun
        unfold SCClkRows.curVal; rw [hw'_eq]
        cases bareRunSlots P bsi η <;> exact le_rfl
      -- Combine Case 0 (`q = 0`) + Case A+B (`1 ≤ q ≤ l ≤ 2 * s`)!
      have hsub_sum : 2 * (d : ℝ) * condE (SCClkRows.curVal P (cycleSum P.GS d)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) +
          ∑ r ∈ Finset.range l, 2 * ((d : ℝ) + (d : ℝ) ^ 2) *
            condE (SCClkRows.curVal P (cycleSum P.GS d)) (r + 1) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) ≤
          2 * ((d : ℝ) + (d : ℝ) ^ 2) * ∑ q ∈ Finset.range (2 * s + 1),
            condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
        rw [Finset.mul_sum, Finset.sum_range_succ']
        have hq0_le : 2 * (d : ℝ) * condE (SCClkRows.curVal P (cycleSum P.GS d)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) ≤
            2 * ((d : ℝ) + (d : ℝ) ^ 2) * condE (SCClkRows.curVal P (cycleSum P.GS d)) 0 i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (condE_nonneg hcur_nn 0 _ _)
        have hqr_le : ∑ r ∈ Finset.range l, 2 * ((d : ℝ) + (d : ℝ) ^ 2) *
              condE (SCClkRows.curVal P (cycleSum P.GS d)) (r + 1) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) ≤
            ∑ r ∈ Finset.range (2 * s), 2 * ((d : ℝ) + (d : ℝ) ^ 2) *
              condE (SCClkRows.curVal P (cycleSum P.GS d)) (r + 1) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => mul_nonneg (by positivity) (condE_nonneg hcur_nn _ _ _)
        linarith
      linarith
    -- Average `hl_bd` over `l ∈ Ico s (2 * s)` (`s` terms, divided by `s`!)
    unfold LiVal
    have havg_sum : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
          ∑ γ : Fin l → Fin d,
            (if (∀ σ : List (Fin d), σ <+: List.ofFn γ → ¬ IsObs P hd w i σ) then
              ((d : ℝ)⁻¹) ^ l * remMass P r₀ v₀ (List.ofFn γ)
            else 0) ≤
        2 * ((d : ℝ) + (d : ℝ) ^ 2) * ∑ q ∈ Finset.range (2 * s + 1),
          condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
      calc _ ≤ (s : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico s (2 * s),
              (2 * ((d : ℝ) + (d : ℝ) ^ 2) * ∑ q ∈ Finset.range (2 * s + 1),
                condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl_bd) (by positivity)
        _ = _ := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
    have h2s1 : ((2 * s + 1 : ℕ) : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast (show 2 * s + 1 ≤ 3 * s by omega)
    have h2s1_pos : (0 : ℝ) < ((2 * s + 1 : ℕ) : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.range (2 * s + 1),
        condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) :=
      Finset.sum_nonneg fun q _ => condE_nonneg hcur_nn q _ _
    refine havg_sum.trans ?_
    have heq : 6 * ((d : ℝ) + (d : ℝ) ^ 2) * (s : ℝ) *
        (((2 * s + 1 : ℕ) : ℝ)⁻¹ * ∑ q ∈ Finset.range (2 * s + 1),
          condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2))) =
        (2 * ((d : ℝ) + (d : ℝ) ^ 2) * (3 * (s : ℝ) / ((2 * s + 1 : ℕ) : ℝ))) *
          ∑ q ∈ Finset.range (2 * s + 1),
            condE (SCClkRows.curVal P (cycleSum P.GS d)) q i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) := by
      field_simp [h2s1_pos.ne']; ring
    rw [heq]
    have hratio : 1 ≤ 3 * (s : ℝ) / ((2 * s + 1 : ℕ) : ℝ) := (one_le_div h2s1_pos).2 h2s1
    have hc_le : 2 * ((d : ℝ) + (d : ℝ) ^ 2) ≤
        2 * ((d : ℝ) + (d : ℝ) ^ 2) * (3 * (s : ℝ) / ((2 * s + 1 : ℕ) : ℝ)) := by
      nlinarith [show (0 : ℝ) ≤ 2 * ((d : ℝ) + (d : ℝ) ^ 2) by positivity]
    exact mul_le_mul_of_nonneg_right hc_le hsum_nn
  · exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => condE_nonneg hcur_nn q _ _))

end y9_y10_y11

/-! ## §9. Stopped comparison and **(Y12)** (`static.md:207–234`) -/

section y12

lemma prefix_total_of_prefix {α : Type*} : ∀ {a b c : List α},
    a <+: c → b <+: c → a <+: b ∨ b <+: a
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | x :: a, y :: b, [], h1, _ => by simp at h1
  | x :: a, y :: b, z :: c, h1, h2 => by
    obtain ⟨rfl, h1'⟩ := List.cons_prefix_cons.1 h1
    obtain ⟨rfl, h2'⟩ := List.cons_prefix_cons.1 h2
    rcases prefix_total_of_prefix h1' h2' with h | h
    · exact Or.inl (List.cons_prefix_cons.2 ⟨rfl, h⟩)
    · exact Or.inr (List.cons_prefix_cons.2 ⟨rfl, h⟩)

/-- Concave subprobability Jensen for `x ↦ x ^ β` (`0 < β ≤ 1`). -/
lemma rpow_jensen_subprob {ι : Type*} (s : Finset ι) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (wt val : ι → ℝ) (hwt0 : ∀ x ∈ s, 0 ≤ wt x) (hwt1 : ∑ x ∈ s, wt x ≤ 1)
    (hval0 : ∀ x ∈ s, 0 ≤ val x) :
    ∑ x ∈ s, wt x * (val x) ^ β ≤ (∑ x ∈ s, wt x * val x) ^ β := by
  have hj := (Real.concaveOn_rpow hβ0.le hβ1).map_add_sum_le
    hwt0 (show (1 - ∑ x ∈ s, wt x) + ∑ x ∈ s, wt x = 1 by ring)
    (fun x hx => Set.mem_Ici.2 (hval0 x hx)) (by linarith) (Set.mem_Ici.2 le_rfl)
  simp only [smul_eq_mul, Real.zero_rpow hβ0.ne', mul_zero, zero_add] at hj
  exact hj

/-- Stopped tree interpolation combining RP-MVT (`SCRP.rp_mvt_proof`) and PSH (`SCHeat.N.psh_angTree`). -/
lemma stopped_interp {d : ℕ} (hd : 2 ≤ d) {b : ℝ}
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹))
    (R : ℕ) (act y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d)))
    (hS : SCAng.PrefixFree S) (hSR : ∀ σ ∈ S, σ.length ≤ R)
    (hact : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d)
    (hy : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k])))
    (hy' : ∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
      y' γ = SCRP.angA (act γ) (fun k => y' (γ ++ [k])))
    (hleaf : ∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ)
    (hleaf_rng : ∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d)
    (hS_rng : ∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d ∧ 0 ≤ y' σ ∧ y' σ ≤ am_A0 d) :
    |y [] - y' []| ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
  obtain ⟨ys, hys_rec, hys_leaf, hys_mem, hbound⟩ :=
    SCRP.rp_mvt_proof R act y y' S hS hSR hy hy' hleaf
  have hys_S : ∀ σ ∈ S, 0 ≤ ys σ ∧ ys σ ≤ am_A0 d := by
    intro σ hσ
    have hm := hys_mem σ hσ
    rw [Set.mem_uIcc] at hm
    have hr := hS_rng σ hσ
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hys_leaf_rng : ∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) →
      0 ≤ ys γ ∧ ys γ ≤ am_A0 d := fun γ hlen hns => by
    rw [hys_leaf γ hlen hns]; exact hleaf_rng γ hlen hns
  have hpsh_ys := hpsh R act ys S hS hSR hact hys_rec hys_leaf_rng hys_S
  have hdiff_le : ∀ σ ∈ S, |y σ - y' σ| ≤ am_A0 d := by
    intro σ hσ
    have hr := hS_rng σ hσ
    rw [abs_le]; constructor <;> linarith
  calc |y [] - y' []|
      ≤ ∑ σ ∈ S, SCAng.pathW (SCRP.angDer ys) σ * |y σ - y' σ| := hbound
    _ ≤ ∑ σ ∈ S, SCAng.pathW (SCRP.angDer ys) σ * am_A0 d :=
        Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hdiff_le σ hσ)
          (SCAng.pathW_nonneg (fun _ _ => SCRP.angDer_nonneg ys _ _) σ)
    _ = am_A0 d * ∑ σ ∈ S, SCAng.pathW (SCRP.angDer ys) σ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) :=
        mul_le_mul_of_nonneg_left hpsh_ys (cs_A0_pos hd).le

open Classical in
/-- Auxiliary interpolation tree taking `y₁` on `S`, `y₂` at depth `m`, and critical recursion elsewhere. -/
def pinTree (d : ℕ) (S : Finset (List (Fin d))) (y₁ y₂ : List (Fin d) → ℝ) :
    ℕ → List (Fin d) → ℝ
  | 0, γ => if γ ∈ S then y₁ γ else y₂ γ
  | r + 1, γ => if γ ∈ S then y₁ γ else SCRP.angA (lamc d) (fun k => pinTree d S y₁ y₂ r (γ ++ [k]))

/-- Two critical angle trees off a prefix-free set `S` up to depth `m` agree at the root up to
`C_ag / √(m + 1) + A₀ · (∑_{σ ∈ S} d^{-|σ|})^{1 - 1/b}` (`static.md:214–219`). -/
lemma pin_agree {d : ℕ} (hd : 2 ≤ d) {b C_ag : ℝ} (hCag : 0 ≤ C_ag)
    (hag : ∀ (R : ℕ) (act u₁ u₂ : List (Fin d) → ℝ),
      SCAng.IsAngTree d R act u₁ → SCAng.IsAngTree d R act u₂ →
        |u₁ [] - u₂ []| ≤ C_ag / Real.sqrt (R + 1))
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹))
    (m : ℕ) (y₁ y₂ : List (Fin d) → ℝ) (S : Finset (List (Fin d)))
    (hS : SCAng.PrefixFree S) (hSm : ∀ σ ∈ S, σ.length ≤ m)
    (hy₁ : ∀ γ : List (Fin d), γ.length < m → (∀ σ ∈ S, ¬ σ <+: γ) →
      y₁ γ = SCRP.angA (lamc d) (fun k => y₁ (γ ++ [k])))
    (hy₂ : ∀ γ : List (Fin d), γ.length < m → (∀ σ ∈ S, ¬ σ <+: γ) →
      y₂ γ = SCRP.angA (lamc d) (fun k => y₂ (γ ++ [k])))
    (hleaf : ∀ γ : List (Fin d), γ.length = m → (∀ σ ∈ S, ¬ σ <+: γ) →
      0 ≤ y₁ γ ∧ y₁ γ ≤ am_A0 d ∧ 0 ≤ y₂ γ ∧ y₂ γ ≤ am_A0 d)
    (hS_rng : ∀ σ ∈ S, 0 ≤ y₁ σ ∧ y₁ σ ≤ am_A0 d ∧ 0 ≤ y₂ σ ∧ y₂ σ ≤ am_A0 d) :
    |y₁ [] - y₂ []| ≤ C_ag / Real.sqrt (m + 1) +
      am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
  classical
  let z : List (Fin d) → ℝ := fun γ => pinTree d S y₁ y₂ (m - γ.length) γ
  have hz_S : ∀ σ ∈ S, z σ = y₁ σ := fun σ hσ => by
    dsimp only [z]; cases m - σ.length <;> simp [pinTree, hσ]
  have hz_leaf : ∀ γ : List (Fin d), γ.length = m → γ ∉ S → z γ = y₂ γ := fun γ hlen hns => by
    dsimp only [z]; rw [hlen, Nat.sub_self]; simp [pinTree, hns]
  have hz_rec : ∀ γ : List (Fin d), γ.length < m → γ ∉ S →
      z γ = SCRP.angA (lamc d) (fun k => z (γ ++ [k])) := fun γ hlen hns => by
    dsimp only [z]
    have hsub : m - γ.length = (m - (γ.length + 1)) + 1 := by omega
    rw [hsub]; simp only [pinTree, if_neg hns]
    congr 1; funext k; simp
  -- Term 2: `|z [] - y₂ []| ≤ am_A0 d * (∑_{σ ∈ S} d^{-|σ|})^{1 - 1/b}` by `stopped_interp`
  have hterm2 : |z [] - y₂ []| ≤ am_A0 d * (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹) := by
    refine stopped_interp hd hpsh m (fun _ => lamc d) z y₂ S hS hSm
      (fun _ _ _ => ⟨(lamc_pos hd).le, le_rfl⟩)
      (fun γ hlen hns => hz_rec γ hlen (fun h => hns γ h (List.prefix_refl _)))
      hy₂
      (fun γ hlen hns => hz_leaf γ hlen (fun h => hns γ h (List.prefix_refl _)))
      (fun γ hlen hns => by rw [hz_leaf γ hlen (fun h => hns γ h (List.prefix_refl _))]; exact ⟨(hleaf γ hlen hns).2.2.1, (hleaf γ hlen hns).2.2.2⟩)
      (fun σ hσ => by rw [hz_S σ hσ]; exact hS_rng σ hσ)
  -- Term 1: `|y₁ [] - z []| ≤ C_ag / √(m + 1)` via `sinh²`-pinning and `critSSMGen_agree`
  have hterm1 : |y₁ [] - z []| ≤ C_ag / Real.sqrt (m + 1) := by
    by_cases hnil : ([] : List (Fin d)) ∈ S
    · rw [hz_S [] hnil, sub_self, abs_zero]; positivity
    · let actP : List (Fin d) → ℝ := fun γ =>
        if γ ∈ S then Real.sinh (y₁ γ) ^ 2
        else if (∃ σ ∈ S, σ <+: γ) then 0 else lamc d
      let u₁ : List (Fin d) → ℝ := fun γ => if (∃ σ ∈ S, σ <+: γ ∧ σ ≠ γ) then 0 else y₁ γ
      let u₂ : List (Fin d) → ℝ := fun γ => if (∃ σ ∈ S, σ <+: γ ∧ σ ≠ γ) then 0 else z γ
      have hactP_rng : ∀ γ : List (Fin d), 0 ≤ actP γ ∧ actP γ ≤ lamc d := by
        intro γ; dsimp only [actP]
        split_ifs with h1 h2
        · refine ⟨sq_nonneg _, ?_⟩
          have hr := hS_rng γ h1
          have hs0 : 0 ≤ Real.sinh (y₁ γ) := Real.sinh_nonneg_iff.2 hr.1
          have hs1 : Real.sinh (y₁ γ) ≤ Real.sqrt (lamc d) := by
            have := Real.sinh_le_sinh.2 hr.2.1
            rwa [am_A0, Real.sinh_arsinh] at this
          calc Real.sinh (y₁ γ) ^ 2 ≤ Real.sqrt (lamc d) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
            _ = lamc d := Real.sq_sqrt (lamc_pos hd).le
        · exact ⟨le_rfl, (lamc_pos hd).le⟩
        · exact ⟨(lamc_pos hd).le, le_rfl⟩
      have hpin_eq : ∀ σ ∈ S, CriticalCounting.angF (Real.sinh (y₁ σ) ^ 2) (fun _ : Fin d => (0 : ℝ)) = y₁ σ := by
        intro σ hσ
        unfold CriticalCounting.angF
        dsimp only
        rw [Real.sqrt_sq (Real.sinh_nonneg_iff.2 (hS_rng σ hσ).1), Real.cosh_zero, inv_one,
          Finset.prod_const_one, mul_one, Real.arsinh_sinh]
      have htree : ∀ (f : List (Fin d) → ℝ) (uf : List (Fin d) → ℝ),
          (uf = fun γ => if (∃ σ ∈ S, σ <+: γ ∧ σ ≠ γ) then 0 else f γ) →
          (∀ σ ∈ S, f σ = y₁ σ) →
          (∀ γ : List (Fin d), γ.length < m → (∀ σ ∈ S, ¬ σ <+: γ) →
            f γ = SCRP.angA (lamc d) (fun k => f (γ ++ [k]))) →
          (∀ γ : List (Fin d), γ.length = m → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ f γ ∧ f γ ≤ am_A0 d) →
          SCAng.IsAngTree d m actP uf := by
        intro f uf huf hfS hfrec hfleaf
        refine ⟨fun γ _ => (hactP_rng γ).1, fun γ _ => (hactP_rng γ).2, ?_, ?_, ?_⟩
        · intro γ hlen
          rw [huf]; dsimp only [actP]
          by_cases hstrict : ∃ σ ∈ S, σ <+: γ ∧ σ ≠ γ
          · have hnotS : γ ∉ S := fun hm => by
              obtain ⟨σ, hσ, hpre, hne⟩ := hstrict
              exact hne (hS σ hσ γ hm hpre)
            have hex : ∃ σ ∈ S, σ <+: γ := let ⟨σ, hσ, hpre, _⟩ := hstrict; ⟨σ, hσ, hpre⟩
            rw [if_pos hstrict, if_neg hnotS, if_pos hex]
            unfold CriticalCounting.angF; simp
          · rw [if_neg hstrict]
            by_cases hmem : γ ∈ S
            · rw [if_pos hmem, hfS γ hmem]
              have hch : (fun k : Fin d => if (∃ σ ∈ S, σ <+: γ ++ [k] ∧ σ ≠ γ ++ [k]) then (0 : ℝ) else f (γ ++ [k])) =
                  fun _ => (0 : ℝ) := by
                funext k
                rw [if_pos ⟨γ, hmem, List.prefix_append _ _, fun h => by
                  have := congrArg List.length h; simp at this⟩]
              rw [hch, hpin_eq γ hmem]
            · have hno : ∀ σ ∈ S, ¬ σ <+: γ := fun σ hσ hpre =>
                by_cases (fun heq : σ = γ => hmem (heq ▸ hσ)) (fun hne => hstrict ⟨σ, hσ, hpre, hne⟩)
              rw [if_neg hmem, if_neg (by push Not; exact hno)]
              have hch : (fun k : Fin d => if (∃ σ ∈ S, σ <+: γ ++ [k] ∧ σ ≠ γ ++ [k]) then (0 : ℝ) else f (γ ++ [k])) =
                  fun k => f (γ ++ [k]) := by
                funext k
                rw [if_neg]; rintro ⟨σ, hσ, hpre, hne⟩
                rcases List.prefix_concat_iff.1 hpre with rfl | hpre'
                · exact hne rfl
                · exact hno σ hσ hpre'
              rw [hch, ← SCRP.angA_eq_angF]
              exact hfrec γ hlen hno
        · intro γ hlen
          rw [huf]; dsimp only; split_ifs with hstrict
          · exact le_rfl
          · by_cases hmem : γ ∈ S
            · rw [hfS γ hmem]; exact (hS_rng γ hmem).1
            · exact (hfleaf γ hlen fun σ hσ hpre => by
                by_cases heq : σ = γ
                · exact hmem (heq ▸ hσ)
                · exact hstrict ⟨σ, hσ, hpre, heq⟩).1
        · intro γ hlen
          rw [huf]; dsimp only; split_ifs with hstrict
          · exact (cs_A0_pos hd).le
          · by_cases hmem : γ ∈ S
            · rw [hfS γ hmem]; exact (hS_rng γ hmem).2.1
            · exact (hfleaf γ hlen fun σ hσ hpre => by
                by_cases heq : σ = γ
                · exact hmem (heq ▸ hσ)
                · exact hstrict ⟨σ, hσ, hpre, heq⟩).2
      have hu1 := htree y₁ u₁ rfl (fun _ _ => rfl) hy₁ (fun γ hlen hns => ⟨(hleaf γ hlen hns).1, (hleaf γ hlen hns).2.1⟩)
      have hu2 := htree z u₂ rfl hz_S
        (fun γ hlen hns => hz_rec γ hlen (fun h => hns γ h (List.prefix_refl _)))
        (fun γ hlen hns => by rw [hz_leaf γ hlen (fun h => hns γ h (List.prefix_refl _))]; exact ⟨(hleaf γ hlen hns).2.2.1, (hleaf γ hlen hns).2.2.2⟩)
      have h0 : ¬ ∃ σ ∈ S, σ <+: ([] : List (Fin d)) ∧ σ ≠ [] := by
        rintro ⟨σ, _, hpre, hne⟩; exact hne (List.prefix_nil.1 hpre)
      have hres := hag m actP u₁ u₂ hu1 hu2
      simpa only [u₁, u₂, if_neg h0] using hres
  have htri := abs_add_le (y₁ [] - z []) (z [] - y₂ [])
  simpa only [sub_add_sub_cancel] using htri.trans (add_le_add hterm1 hterm2)

/-- One-step near-fixed-point smoothness bound (`static.md:211`): when all children of both trees
lie within `1/s` of `y_*`, the critical update expands the mean difference by at most
`1 + d(2d+1)/s`. -/
lemma smooth_step {d : ℕ} (hd : 2 ≤ d) {s : ℕ} (hs : 1 ≤ s) (y₁ y₂ : Fin d → ℝ)
    (h1 : ∀ k : Fin d, |y₁ k - am_y0 d| ≤ 1 / (s : ℝ))
    (h2 : ∀ k : Fin d, |y₂ k - am_y0 d| ≤ 1 / (s : ℝ)) :
    |SCRP.angA (lamc d) y₁ - SCRP.angA (lamc d) y₂| ≤
      (1 + (d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) * (d : ℝ)⁻¹ * ∑ k : Fin d, |y₁ k - y₂ k| := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  let Y₁ : List (Fin d) → ℝ := fun γ => match γ with
    | [] => SCRP.angA (lamc d) y₁
    | [k] => y₁ k
    | _ => 0
  let Y₂ : List (Fin d) → ℝ := fun γ => match γ with
    | [] => SCRP.angA (lamc d) y₂
    | [k] => y₂ k
    | _ => 0
  let S : Finset (List (Fin d)) := univ.image (fun k : Fin d => [k])
  have hS : SCAng.PrefixFree S := by
    intro a ha b hb hpre
    obtain ⟨k₁, -, rfl⟩ := mem_image.1 ha
    obtain ⟨k₂, -, rfl⟩ := mem_image.1 hb
    exact hpre.eq_of_length rfl
  obtain ⟨ys, hys_rec, -, hys_mem, hbound⟩ := SCRP.rp_mvt_proof 1 (fun _ => lamc d) Y₁ Y₂ S hS
    (fun σ hσ => by obtain ⟨k, -, rfl⟩ := mem_image.1 hσ; exact le_rfl)
    (fun γ hlen _ => by cases γ with | nil => rfl | cons _ _ => simp at hlen)
    (fun γ hlen _ => by cases γ with | nil => rfl | cons _ _ => simp at hlen)
    (fun γ hlen hns => by
      cases γ with
      | nil => simp at hlen
      | cons k rest =>
        cases rest with
        | nil => exact absurd (List.prefix_refl [k]) (hns [k] (mem_image.2 ⟨k, mem_univ k, rfl⟩))
        | cons _ _ => simp at hlen)
  have hys0 : ys [] = SCRP.angA (lamc d) (fun k => ys [k]) :=
    hys_rec [] (by simp) (fun σ hσ hpre => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hσ; simp at hpre)
  have hysk : ∀ k : Fin d, |ys [k] - am_y0 d| ≤ 1 / (s : ℝ) := by
    intro k
    have hm := hys_mem [k] (mem_image.2 ⟨k, mem_univ k, rfl⟩)
    rw [Set.mem_uIcc] at hm
    have h1k := abs_le.1 (h1 k)
    have h2k := abs_le.1 (h2 k)
    dsimp only [Y₁, Y₂] at hm
    rw [abs_le]
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
  have hys_root : |ys [] - am_y0 d| ≤ (d : ℝ) / (s : ℝ) := by
    rw [hys0, SCRP.angA_eq_angF, ← am_F_const hd, SCAng.amF_eq_angF]
    calc |CriticalCounting.angF (lamc d) (fun k => ys [k]) -
            CriticalCounting.angF (lamc d) (fun _ : Fin d => am_y0 d)|
        ≤ ∑ k : Fin d, |ys [k] - am_y0 d| := SCAng.root_lip (lamc_pos hd).le _ _
      _ ≤ ∑ _k : Fin d, (1 / (s : ℝ)) := Finset.sum_le_sum fun k _ => hysk k
      _ = (d : ℝ) / (s : ℝ) := by simp [div_eq_mul_inv]
  have ht0_nn : 0 ≤ Real.tanh (am_y0 d) := cs_tanh_nonneg (am_y0_nonneg d)
  have ht0_le1 : Real.tanh (am_y0 d) ≤ 1 := (abs_le.1 (Real.abs_tanh_lt_one (am_y0 d)).le).2
  have ht0_sq : Real.tanh (am_y0 d) ^ 2 = 1 / (d : ℝ) := cs_tanh_y0_sq hd
  have hinv_s : 1 / (s : ℝ) ≤ 1 := (div_le_one hs0).2 (by exact_mod_cast hs)
  have ht_root : |Real.tanh (ys [])| ≤ Real.tanh (am_y0 d) + (d : ℝ) / (s : ℝ) := by
    have hlip := (am_tanh_lip (ys []) (am_y0 d)).trans hys_root
    have htri := abs_sub_abs_le_abs_sub (Real.tanh (ys [])) (Real.tanh (am_y0 d))
    rw [abs_of_nonneg ht0_nn] at htri; linarith
  have ht_k : ∀ k : Fin d, |Real.tanh (ys [k])| ≤ Real.tanh (am_y0 d) + 1 / (s : ℝ) := by
    intro k
    have hlip := (am_tanh_lip (ys [k]) (am_y0 d)).trans (hysk k)
    have htri := abs_sub_abs_le_abs_sub (Real.tanh (ys [k])) (Real.tanh (am_y0 d))
    rw [abs_of_nonneg ht0_nn] at htri; linarith
  have hder_bd : ∀ k : Fin d, SCRP.angDer ys [] k ≤
      (1 + (d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) * (d : ℝ)⁻¹ := by
    intro k
    unfold SCRP.angDer
    rw [List.nil_append, abs_mul]
    calc |Real.tanh (ys [])| * |Real.tanh (ys [k])|
        ≤ (Real.tanh (am_y0 d) + (d : ℝ) / (s : ℝ)) * (Real.tanh (am_y0 d) + 1 / (s : ℝ)) :=
          mul_le_mul ht_root (ht_k k) (abs_nonneg _) (by positivity)
      _ = Real.tanh (am_y0 d) ^ 2 + ((d : ℝ) + 1) * Real.tanh (am_y0 d) / (s : ℝ) +
            ((d : ℝ) / (s : ℝ)) * (1 / (s : ℝ)) := by ring
      _ ≤ 1 / (d : ℝ) + ((d : ℝ) + 1) / (s : ℝ) + (d : ℝ) / (s : ℝ) := by
          rw [ht0_sq]
          have h1' : ((d : ℝ) + 1) * Real.tanh (am_y0 d) / (s : ℝ) ≤ ((d : ℝ) + 1) / (s : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) hs0.le
          have h2' : ((d : ℝ) / (s : ℝ)) * (1 / (s : ℝ)) ≤ (d : ℝ) / (s : ℝ) :=
            mul_le_of_le_one_right (by positivity) hinv_s
          linarith
      _ = (1 + (d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) * (d : ℝ)⁻¹ := by
          field_simp [hd0.ne', hs0.ne']; ring
  have hsum_eq : ∑ σ ∈ S, SCAng.pathW (SCRP.angDer ys) σ * |Y₁ σ - Y₂ σ| =
      ∑ k : Fin d, SCRP.angDer ys [] k * |y₁ k - y₂ k| := by
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).1)]
    refine Finset.sum_congr rfl fun k _ => by simp [SCAng.pathW, Y₁, Y₂]
  rw [hsum_eq] at hbound
  refine hbound.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hder_bd k) (abs_nonneg _)

open Classical in
/-- Complete prefix-free stopping set for predicate `Stop` capped at depth `l`. -/
def StopTree (d : ℕ) (Stop : List (Fin d) → Prop) (l : ℕ) : Finset (List (Fin d)) :=
  (insert ([] : List (Fin d)) (slotWordsUpTo (d := d) l)).filter (fun σ =>
    (Stop σ ∨ σ.length = l) ∧ ∀ τ : List (Fin d), τ <+: σ → τ ≠ σ → ¬ Stop τ)

lemma stopTree_len_le {d : ℕ} (Stop : List (Fin d) → Prop) (l : ℕ) :
    ∀ σ ∈ StopTree d Stop l, σ.length ≤ l := by
  classical
  intro σ hσ
  rcases mem_insert.1 (mem_filter.1 hσ).1 with rfl | hsu
  · exact Nat.zero_le l
  · exact (mem_slotWordsUpTo.1 hsu).2

lemma stopTree_prefixFree {d : ℕ} (Stop : List (Fin d) → Prop) (l : ℕ) :
    SCAng.PrefixFree (StopTree d Stop l) := by
  classical
  intro a ha b hb hpre
  by_contra hne
  have ha_len : a.length < b.length := by
    rcases lt_or_eq_of_le hpre.length_le with hlt | heq
    · exact hlt
    · exact absurd (hpre.eq_of_length heq) hne
  have hb_le := stopTree_len_le Stop l b hb
  have ha_stop : Stop a := ((mem_filter.1 ha).2.1).resolve_right (by omega)
  exact (mem_filter.1 hb).2.2 a hpre hne ha_stop

lemma stopTree_induction {d : ℕ} (hd : 2 ≤ d) :
    ∀ (l : ℕ) (Stop : List (Fin d) → Prop) (f : List (Fin d) → ℝ) {c : ℝ},
      1 ≤ c → (∀ σ, 0 ≤ f σ) →
      (∀ σ : List (Fin d), σ.length < l → (∀ τ, τ <+: σ → ¬ Stop τ) →
        f σ ≤ c * (d : ℝ)⁻¹ * ∑ k : Fin d, f (σ ++ [k])) →
      f [] ≤ c ^ l * ∑ σ ∈ StopTree d Stop l, ((d : ℝ)⁻¹) ^ σ.length * f σ
  | 0, Stop, f, c, _, _, _ => by
    classical
    have htree : StopTree d Stop 0 = {[]} := by
      ext σ; simp only [StopTree, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hsu, -, -⟩
        · rfl
        · have := mem_slotWordsUpTo.1 hsu; omega
      · rintro rfl
        exact ⟨Or.inl rfl, Or.inr rfl, fun τ hpre hne => absurd (List.prefix_nil.1 hpre) hne⟩
    rw [htree]; simp
  | l + 1, Stop, f, c, hc1, hf0, hstep => by
    classical
    by_cases h0 : Stop []
    · have htree : StopTree d Stop (l + 1) = {[]} := by
        ext σ; simp only [StopTree, mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨-, -, hmin⟩
          by_contra hne
          exact hmin [] List.nil_prefix (Ne.symm hne) h0
        · rintro rfl
          exact ⟨Or.inl rfl, Or.inl h0, fun τ hpre hne => absurd (List.prefix_nil.1 hpre) hne⟩
      rw [htree]; simp only [Finset.sum_singleton, List.length_nil, pow_zero, one_mul]
      have hc_pow : 1 ≤ c ^ (l + 1) := one_le_pow₀ hc1
      nlinarith [hf0 []]
    · have hroot := hstep [] (Nat.zero_lt_succ l) (fun τ hpre => by rw [List.prefix_nil.1 hpre]; exact h0)
      let Stopk : Fin d → List (Fin d) → Prop := fun k δ => Stop (k :: δ)
      let fk : Fin d → List (Fin d) → ℝ := fun k δ => f (k :: δ)
      have hih : ∀ k : Fin d,
          f [k] ≤ c ^ l * ∑ δ ∈ StopTree d (Stopk k) l, ((d : ℝ)⁻¹) ^ δ.length * f (k :: δ) := fun k =>
        stopTree_induction hd l (Stopk k) (fk k) hc1 (fun δ => hf0 (k :: δ))
          (fun δ hlen hns => by
            have hns' : ∀ τ, τ <+: k :: δ → ¬ Stop τ := by
              intro τ hpre
              cases τ with
              | nil => exact h0
              | cons k' τ' =>
                obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.1 hpre
                exact hns τ' hpre'
            simpa only [fk, List.cons_append] using hstep (k :: δ) (by simp; omega) hns')
      have hpart : StopTree d Stop (l + 1) =
          univ.biUnion (fun k : Fin d => (StopTree d (Stopk k) l).image (fun δ => k :: δ)) := by
        ext σ
        simp only [StopTree, mem_biUnion, mem_univ, true_and, mem_image, mem_filter, mem_insert]
        constructor
        · rintro ⟨hmem, hst, hmin⟩
          cases σ with
          | nil =>
            rcases hst with h | h
            · exact absurd h h0
            · simp at h
          | cons k δ =>
            refine ⟨k, δ, ⟨?_, ?_, ?_⟩, rfl⟩
            · cases δ with
              | nil => exact Or.inl rfl
              | cons k' rest' =>
                right; refine mem_slotWordsUpTo.2 ⟨by simp, ?_⟩
                rcases hmem with hnil | hsu
                · simp at hnil
                · have := (mem_slotWordsUpTo.1 hsu).2; simp at this ⊢; omega
            · simpa [Stopk] using hst
            · intro τ hpre hne
              exact hmin (k :: τ) (List.cons_prefix_cons.2 ⟨rfl, hpre⟩) (fun h => hne (List.cons.inj h).2)
        · rintro ⟨k, δ, ⟨hmem, hst, hmin⟩, rfl⟩
          refine ⟨Or.inr (mem_slotWordsUpTo.2 ⟨by simp, ?_⟩), by simpa [Stopk] using hst, ?_⟩
          · rcases hmem with rfl | hsu
            · simp
            · have := (mem_slotWordsUpTo.1 hsu).2; simp; omega
          · intro τ hpre hne
            cases τ with
            | nil => exact h0
            | cons k' τ' =>
              obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.1 hpre
              exact hmin τ' hpre' (fun h => hne (by rw [h]))
      have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin d)) : Set (Fin d))
          (fun k : Fin d => (StopTree d (Stopk k) l).image (fun δ => k :: δ)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        obtain ⟨δ₁, -, rfl⟩ := mem_image.1 h1
        obtain ⟨δ₂, -, heq⟩ := mem_image.1 h2
        exact hne (List.cons.inj heq).1.symm
      have hsum_tree : ∑ σ ∈ StopTree d Stop (l + 1), ((d : ℝ)⁻¹) ^ σ.length * f σ =
          (d : ℝ)⁻¹ * ∑ k : Fin d, ∑ δ ∈ StopTree d (Stopk k) l, ((d : ℝ)⁻¹) ^ δ.length * f (k :: δ) := by
        rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => by rw [List.length_cons, pow_succ']; ring
      have hc0 : 0 ≤ c := by linarith
      calc f [] ≤ c * (d : ℝ)⁻¹ * ∑ k : Fin d, f [k] := by simpa using hroot
        _ ≤ c * (d : ℝ)⁻¹ * ∑ k : Fin d,
              (c ^ l * ∑ δ ∈ StopTree d (Stopk k) l, ((d : ℝ)⁻¹) ^ δ.length * f (k :: δ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hih k) (by positivity)
        _ = c ^ (l + 1) * ((d : ℝ)⁻¹ * ∑ k : Fin d,
              ∑ δ ∈ StopTree d (Stopk k) l, ((d : ℝ)⁻¹) ^ δ.length * f (k :: δ)) := by
            rw [← Finset.mul_sum, pow_succ']; ring
        _ = c ^ (l + 1) * ∑ σ ∈ StopTree d Stop (l + 1), ((d : ℝ)⁻¹) ^ σ.length * f σ := by
            rw [hsum_tree]

section y12_problem

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

/-- Converse of `descState_sdiff`: if `descState P T₀ r₀ p₀ γ = some (T₁, u, p)`, `r₀ ∉ D`, and
every nonempty prefix of `γ` avoids `D`, then `descState P (T₀ \ D) r₀ p₀ γ = some (T₁ \ D, u, p)`. -/
lemma descState_sdiff_of_avoid : ∀ (γ : List (Fin d)) (T₀ D : Finset V) (r₀ p₀ : V)
    {T₁ : Finset V} {u p : V},
    descState P T₀ r₀ p₀ γ = some (T₁, u, p) → r₀ ∉ D →
    (∀ γ' : List (Fin d), γ' ≠ [] → γ' <+: γ →
      ∀ q', descState P T₀ r₀ p₀ γ' = some q' → q'.2.1 ∉ D) →
    descState P (T₀ \ D) r₀ p₀ γ = some (T₁ \ D, u, p)
  | [], T₀, D, r₀, p₀, T₁, u, p, hds, _, _ => by
    simp only [descState, Option.some.injEq] at hds
    rcases Prod.mk.inj hds with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rfl
  | k :: rest, T₀, D, r₀, p₀, T₁, u, p, hds, hrD, havoid => by
    rw [descState_cons] at hds ⊢
    obtain ⟨q', hstep, hrest⟩ := Option.bind_eq_some_iff.1 hds
    unfold descStep at hstep ⊢
    cases hs : P.slots r₀ (some p₀) k with
    | none => rw [hs] at hstep; simp at hstep
    | some u' =>
      rw [hs] at hstep; dsimp only at hstep ⊢
      split_ifs at hstep with hu'T
      cases Option.some.inj hstep
      have h1 : descState P T₀ r₀ p₀ [k] = some ((T₀.erase r₀) \ slotPrior P r₀ p₀ k, u', r₀) := by
        simp [descState, descStep, hs, hu'T]
      have hu'D : u' ∉ D := havoid [k] (List.cons_ne_nil k [])
        (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩) _ h1
      rw [if_pos (mem_sdiff.2 ⟨hu'T, hu'D⟩), Option.bind_some]
      have hT_eq : ((T₀ \ D).erase r₀) \ slotPrior P r₀ p₀ k =
          ((T₀.erase r₀) \ slotPrior P r₀ p₀ k) \ D := by
        ext x; simp only [mem_sdiff, mem_erase]; tauto
      rw [hT_eq]
      exact descState_sdiff_of_avoid rest ((T₀.erase r₀) \ slotPrior P r₀ p₀ k) D u' r₀ hrest hu'D
        (fun δ hne hpre q'' hdsδ => havoid (k :: δ) (List.cons_ne_nil k δ)
          (List.cons_prefix_cons.2 ⟨rfl, hpre⟩) q'' (by
            rw [descState_cons]; simp only [descStep, hs, hu'T, ↓reduceIte, Option.bind_some]; exact hdsδ))

/-- `Zf` only depends on activities inside `T`. -/
lemma Zf_congr_on (b₁ b₂ : V → ℝ) {T : Finset V} (h : ∀ z ∈ T, b₁ z = b₂ z) :
    SCGen.Zf P.GS b₁ T = SCGen.Zf P.GS b₂ T := by
  unfold SCGen.Zf
  refine Finset.sum_congr rfl fun J hJ => Finset.prod_congr rfl fun z hz =>
    h z ((SCGen.op_mem_indepSets.1 hJ).1 hz)

/-- `descAng` only depends on activities inside `T₀`. -/
lemma descAng_congr_act (b₁ b₂ : V → ℝ) {T₀ : Finset V} {r₀ p₀ : V}
    (hS : T₀ ⊆ P.S) (hr : r₀ ∈ T₀) (hp : p₀ ∉ T₀) (hadj : P.G.Adj r₀ p₀)
    (heq : ∀ z ∈ T₀, b₁ z = b₂ z) (γ : List (Fin d)) :
    descAng P b₁ T₀ r₀ p₀ γ = descAng P b₂ T₀ r₀ p₀ γ := by
  unfold descAng descVac
  cases hds : descState P T₀ r₀ p₀ γ with
  | none => rfl
  | some q =>
    have hsub : q.1 ⊆ T₀ := (descState_inv P γ hS hr hp hadj hds).1
    dsimp only; congr 1; unfold SCGen.vacf
    rw [Zf_congr_on P b₁ b₂ (fun z hz => heq z (hsub (erase_subset _ _ hz))),
      Zf_congr_on P b₁ b₂ (fun z hz => heq z (hsub hz))]

/-- Stopping rule 1 (1-step lookahead on obstruction or deviation `> 1/s` from `y_*`). -/
def Stop1 (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (i : Fin t) (s : ℕ) (σ : List (Fin d)) : Prop :=
  let r := ordNbr P hd w i
  let v := AH.pivAt P w i
  let yG := descAng P (actG P) (P.S.erase v) r v
  let yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
  ∃ k : Fin d, IsObs P hd w i (σ ++ [k]) ∨
    1 / (s : ℝ) < |yG (σ ++ [k]) - am_y0 d| ∨
    1 / (s : ℝ) < |yH (σ ++ [k]) - am_y0 d|

/-- Stopping rule 2: exit from `E_a`. -/
def Stop2 (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (i : Fin t) (a : ℝ) (σ : List (Fin d)) : Prop :=
  match slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) σ with
  | some vs => match vs.getLast? with
    | some u => ¬ inEa P a u
    | none => True
  | none => True

/-- Combined stopping rule `Stop1 ∨ Stop2`. -/
def StopRule (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (i : Fin t) (a : ℝ) (s : ℕ) (σ : List (Fin d)) : Prop :=
  Stop1 P hd Qd w ρ i s σ ∨ Stop2 P hd w i a σ

/-- Every node in `StopTree d (StopRule ...) l` is completely unstopped (`¬ IsObs` on all prefixes). -/
lemma stopTree_unstopped (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (ρ : Fin t → Fin m) (i : Fin t) (a : ℝ) (s l : ℕ) {σ : List (Fin d)}
    (hσ : σ ∈ StopTree d (StopRule P hd Qd w ρ i a s) l) :
    ∀ τ : List (Fin d), τ <+: σ → ¬ IsObs P hd w i τ := by
  classical
  intro τ hpre
  by_cases h0 : τ = []
  · subst h0; intro hobs; exact hobs.1 rfl
  · have hdl_pre : τ.dropLast <+: σ := (List.dropLast_prefix τ).trans hpre
    have hdl_ne : τ.dropLast ≠ σ := fun heq => by
      have h1 : τ.dropLast.length < τ.length := by rw [List.length_dropLast]; have := List.length_pos_of_ne_nil h0; omega
      have h2 := hpre.length_le
      rw [heq] at h1; omega
    have hno := (mem_filter.1 hσ).2.2 τ.dropLast hdl_pre hdl_ne
    have hno1 : ¬ Stop1 P hd Qd w ρ i s τ.dropLast := fun h => hno (Or.inl h)
    intro hobs
    apply hno1
    refine ⟨τ.getLast h0, Or.inl ?_⟩
    rwa [List.dropLast_append_getLast h0]

open Classical in
/-- **S₁ branch bound** (`static.md:209–210`): contribution of Rule-1 stops up to depth `l < 2 * s`. -/
lemma y12_S1_bound (hd : 2 ≤ d) {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (ρ : Fin t → Fin m) {i : Fin t} (hne : ¬ excDep P w i)
    {a : ℝ} {s l : ℕ} (hs1 : 1 ≤ s) (hl : l < 2 * s)
    {C_tc : ℝ} (hCtc0 : 0 ≤ C_tc)
    (htc : ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C_tc / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length)) :
    let K₁ := 4 + Nat.ceil (4 * C_tc ^ 2)
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let yG := descAng P (actG P) (P.S.erase v) r v
    let yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
    let S₁ := (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s)
    ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) * (s : ℝ) ^ 2 *
        Fih P hd w i (K₁ * s ^ 2) := by
  classical
  intro K₁ r v yG yH S₁
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hord := ordNbr_spec P hd w hw hne
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    dsimp only [r] at hk
    exact hord.2.2.2.1 (hk ▸ pivAt_mem_visitedB P w hw k)
  have hA0 : 0 < am_A0 d := cs_A0_pos hd
  have hyG_rng : ∀ γ, 0 ≤ yG γ ∧ yG γ ≤ am_A0 d := fun γ =>
    (descAng_props P hd (actG P) (actG_nonneg P hd) (actG_le P hd) (erase_subset _ _)
      (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩) (notMem_erase _ _)
      hord.2.2.2.2.1.symm.1 γ).2.1
  have hyH_rng : ∀ γ, 0 ≤ yH γ ∧ yH γ ≤ am_A0 d := fun γ =>
    (descAng_props P hd (actHRest P Qd w ρ r) (actHRest_nonneg P hd Qd w ρ r)
      (actHRest_le P hd Qd w ρ r) sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
      (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
      hord.2.2.2.2.1.symm.1 γ).2.1
  have hdiff_A0 : ∀ σ, |yG σ - yH σ| ≤ am_A0 d := fun σ => by
    rw [abs_le]; constructor <;> linarith [(hyG_rng σ).1, (hyG_rng σ).2, (hyH_rng σ).1, (hyH_rng σ).2]
  -- Bound `∑_{σ ∈ S₁} d^{-|σ|}` by `(d + 4 d A₀²) s² * Fih (K₁ s²)`!
  set C₁ : ℝ := ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) * (s : ℝ) ^ 2 with hC₁_def
  have hC₁_nn : 0 ≤ C₁ := by positivity
  set R_s : ℕ := Nat.ceil ((2 * C_tc * (s : ℝ)) ^ 2) with hRs_def
  have hdepth : 2 * s + 1 + R_s ≤ K₁ * s ^ 2 := by
    have h2s1 : 2 * s + 1 ≤ 3 * s ^ 2 := by nlinarith
    have hRs_le : R_s ≤ (Nat.ceil (4 * C_tc ^ 2) + 1) * s ^ 2 := by
      have hmul : (2 * C_tc * (s : ℝ)) ^ 2 ≤ ((Nat.ceil (4 * C_tc ^ 2) : ℝ) * (s : ℝ) ^ 2) := by
        have hle := Nat.le_ceil (4 * C_tc ^ 2)
        have : (2 * C_tc * (s : ℝ)) ^ 2 = (4 * C_tc ^ 2) * (s : ℝ) ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right hle (by positivity)
      have hceil : R_s ≤ Nat.ceil (4 * C_tc ^ 2) * s ^ 2 := by
        rw [hRs_def]
        exact Nat.ceil_le.2 (by exact_mod_cast hmul)
      nlinarith
    dsimp only [K₁]; nlinarith
  have hS₁_pf : SCAng.PrefixFree S₁ := fun a ha b hb hpre =>
    stopTree_prefixFree _ l a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hpre
  have hpt_σ : ∀ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length ≤
      ∑ γ ∈ FirstObs P hd w i (K₁ * s ^ 2), if σ <+: γ then C₁ * ((d : ℝ)⁻¹) ^ γ.length else 0 := by
    intro σ hσ
    have hσ_tree := (mem_filter.1 hσ).1
    have hσ_un := stopTree_unstopped P hd Qd w ρ i a s l hσ_tree
    have hσ_len := stopTree_len_le _ l σ hσ_tree
    obtain ⟨k, hk⟩ := (mem_filter.1 hσ).2
    by_cases hobs_k : IsObs P hd w i (σ ++ [k])
    · -- Case (a): `σ ++ [k]` is itself in `FirstObs P hd w i (K₁ * s^2)`!
      have hmem : σ ++ [k] ∈ FirstObs P hd w i (K₁ * s ^ 2) := by
        refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp, by simp; omega⟩, hobs_k, ?_⟩
        intro τ hpre hne
        rcases List.prefix_concat_iff.1 hpre with rfl | hpre'
        · exact absurd rfl hne
        · exact hσ_un τ hpre'
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity) hmem)
      rw [if_pos (List.prefix_append _ _), List.length_append, List.length_singleton, pow_succ]
      have h1 : (d : ℝ) ≤ C₁ := by
        rw [hC₁_def]
        have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ s ^ 2 by nlinarith)
        nlinarith [show (0 : ℝ) ≤ 4 * (d : ℝ) * am_A0 d ^ 2 by positivity]
      calc ((d : ℝ)⁻¹) ^ σ.length
          = (d : ℝ) * (((d : ℝ)⁻¹) ^ σ.length * (d : ℝ)⁻¹) := by field_simp [hd0.ne']
        _ ≤ C₁ * (((d : ℝ)⁻¹) ^ σ.length * (d : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
    · -- Case (b): `¬ IsObs (σ ++ [k])` and `1/s < |y_b (σ ++ [k]) - am_y0 d|` for `b ∈ {G, H}`
      have hσk_un : ∀ τ, τ <+: σ ++ [k] → ¬ IsObs P hd w i τ := by
        intro τ hpre
        rcases List.prefix_concat_iff.1 hpre with rfl | hpre'
        · exact hobs_k
        · exact hσ_un τ hpre'
      -- Local first-obstruction set below `σ ++ [k]` up to depth `R_s`
      let Sloc : Finset (List (Fin d)) := (slotWordsUpTo (d := d) R_s).filter (fun δ =>
        IsObs P hd w i ((σ ++ [k]) ++ δ) ∧
        ∀ δ' : List (Fin d), δ' <+: δ → δ' ≠ δ → ¬ IsObs P hd w i ((σ ++ [k]) ++ δ'))
      have hSloc_pf : SCAng.PrefixFree Sloc := by
        intro δ₁ h1 δ₂ h2 hpre
        by_contra hne'
        exact (mem_filter.1 h2).2.2 δ₁ hpre hne' (mem_filter.1 h1).2.1
      have hSloc_len : ∀ δ ∈ Sloc, δ.length ≤ R_s := fun δ hδ =>
        (mem_slotWordsUpTo.1 (mem_filter.1 hδ).1).2
      have hun_loc : ∀ δ : List (Fin d), δ.length < R_s → (∀ τ ∈ Sloc, ¬ τ <+: δ) →
          ∀ τ, τ <+: (σ ++ [k]) ++ δ → ¬ IsObs P hd w i τ := by
        intro δ hδ_len hns τ hpre
        rcases prefix_total_of_prefix hpre (List.prefix_append (σ ++ [k]) δ) with h1 | h2
        · exact hσk_un τ h1
        · obtain ⟨η, rfl⟩ := h2
          have hη_pre : η <+: δ := (List.prefix_append_right_inj (σ ++ [k])).1 hpre
          intro hobs_η
          have hη_ne : η ≠ [] := fun h0 => by rw [h0, List.append_nil] at hobs_η; exact hobs_k hobs_η
          -- Take shortest nonempty prefix of `η` with `IsObs`!
          have hex : ∃ m : ℕ, ∃ (hm : m ≤ η.length), IsObs P hd w i ((σ ++ [k]) ++ η.take m) :=
            ⟨η.length, le_rfl, by simpa using hobs_η⟩
          let m₀ := Nat.find hex
          obtain ⟨hm₀_le, hobs_m0⟩ := Nat.find_spec hex
          have hm₀_pos : 1 ≤ m₀ := by
            by_contra h0; push Not at h0
            have hm0 : m₀ = 0 := by omega
            dsimp only [m₀] at hm0
            rw [hm0, List.take_zero, List.append_nil] at hobs_m0; exact hobs_k hobs_m0
          have htk_in : η.take m₀ ∈ Sloc := by
            refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by rw [List.length_take_of_le hm₀_le]; omega,
              by rw [List.length_take_of_le hm₀_le]; have := hη_pre.length_le; omega⟩, hobs_m0, ?_⟩
            intro δ' hpre' hne'
            have hlt' : δ'.length < m₀ := by
              have hle := hpre'.length_le; rw [List.length_take_of_le hm₀_le] at hle
              rcases lt_or_eq_of_le hle with h | heq
              · exact h
              · exact absurd (hpre'.eq_of_length (by rw [List.length_take_of_le hm₀_le]; exact heq)) hne'
            have hδ'_eq : δ' = η.take δ'.length := by
              have h1 := hpre'.trans (List.take_prefix m₀ η)
              obtain ⟨suf, hsuf⟩ := h1
              rw [← hsuf, List.take_left]
            rw [hδ'_eq]
            exact fun h => Nat.find_min hex hlt' ⟨by omega, h⟩
          exact hns (η.take m₀) htk_in ((List.take_prefix m₀ η).trans hη_pre)
      have htc_mass : 1 / (2 * (s : ℝ)) ≤ am_A0 d * Real.sqrt (∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length) := by
        have hroot_tc : ∀ (yb : List (Fin d) → ℝ),
            (∀ γ, 0 ≤ yb γ ∧ yb γ ≤ am_A0 d) →
            (∀ γ, (∀ τ, τ <+: γ → ¬ IsObs P hd w i τ) →
              yb γ = CriticalCounting.angF (lamc d) (fun j => yb (γ ++ [j]))) →
            1 / (s : ℝ) < |yb (σ ++ [k]) - am_y0 d| →
            1 / (2 * (s : ℝ)) ≤ am_A0 d * Real.sqrt (∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length) := by
          intro yb hyb_rng hyb_rec hgt
          have h1 := htc R_s (fun δ => yb ((σ ++ [k]) ++ δ)) Sloc hSloc_pf hSloc_len
            (fun δ hlen hns => by
              have := hyb_rec ((σ ++ [k]) ++ δ) (hun_loc δ hlen hns)
              simpa only [List.append_assoc] using this)
            (fun δ _ _ => hyb_rng _) (fun δ _ => hyb_rng _)
          rw [List.append_nil] at h1
          have hctc_le : C_tc / Real.sqrt ((R_s : ℝ) + 1) ≤ 1 / (2 * (s : ℝ)) := by
            have hsq_le : (2 * C_tc * (s : ℝ)) ^ 2 ≤ (R_s : ℝ) + 1 := by
              have := Nat.le_ceil ((2 * C_tc * (s : ℝ)) ^ 2)
              dsimp only [R_s]; linarith
            have hrt_ge : 2 * C_tc * (s : ℝ) ≤ Real.sqrt ((R_s : ℝ) + 1) := by
              rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_tc * (s : ℝ))]
              exact Real.sqrt_le_sqrt hsq_le
            have hrt_pos : 0 < Real.sqrt ((R_s : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
            rw [div_le_div_iff₀ hrt_pos (by positivity)]
            linarith
          have hhalf : 1 / (s : ℝ) = 1 / (2 * (s : ℝ)) + 1 / (2 * (s : ℝ)) := by
            field_simp [hs0.ne']; ring
          linarith
        rcases hk with hobs' | hGgt | hHgt
        · exact absurd hobs' hobs_k
        · exact hroot_tc yG hyG_rng (fun γ hun => by
            have hrec := (descAng_props P hd (actG P) (actG_nonneg P hd) (actG_le P hd)
              (erase_subset _ _) (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
              (notMem_erase _ _) hord.2.2.2.2.1.symm.1 γ).2.2.2
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hact⟩ :=
              unstopped_props P hd w hw hne hun
            rw [← SCRP.angA_eq_angF, ← (hact Qd ρ).1]; exact hrec) hGgt
        · exact hroot_tc yH hyH_rng (fun γ hun => by
            have hrec := (descAng_props P hd (actHRest P Qd w ρ r) (actHRest_nonneg P hd Qd w ρ r)
              (actHRest_le P hd Qd w ρ r) sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
              (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
              hord.2.2.2.2.1.symm.1 γ).2.2.2
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hact⟩ :=
              unstopped_props P hd w hw hne hun
            rw [← SCRP.angA_eq_angF, ← (hact Qd ρ).2]; exact hrec) hHgt
      -- Square `htc_mass`: `1 ≤ 4 * A₀² * s² * ∑_{δ ∈ Sloc} d^{-|δ|}`
      have hsq : (1 : ℝ) ≤ 4 * am_A0 d ^ 2 * (s : ℝ) ^ 2 * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length := by
        have hnn : 0 ≤ ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length := Finset.sum_nonneg fun _ _ => by positivity
        have h2 := pow_le_pow_left₀ (by positivity) htc_mass 2
        rw [mul_pow, Real.sq_sqrt hnn, div_pow, one_pow] at h2
        have h4s : 0 < (2 * (s : ℝ)) ^ 2 := by positivity
        rw [div_le_iff₀ h4s] at h2
        linarith [show am_A0 d ^ 2 * (∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length) * (2 * (s : ℝ)) ^ 2 =
          4 * am_A0 d ^ 2 * (s : ℝ) ^ 2 * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length by ring]
      -- Embed `Sloc` into `FirstObs (K₁ * s^2)` via `δ ↦ (σ ++ [k]) ++ δ`!
      let img := Sloc.image (fun δ => (σ ++ [k]) ++ δ)
      have himg_sub : img ⊆ FirstObs P hd w i (K₁ * s ^ 2) := by
        intro γ hγ
        obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hγ
        have hδ_in := mem_slotWordsUpTo.1 (mem_filter.1 hδ).1
        refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp; omega, by simp; omega⟩,
          (mem_filter.1 hδ).2.1, ?_⟩
        intro τ hpre hne'
        rcases prefix_total_of_prefix hpre (List.prefix_append (σ ++ [k]) δ) with h1 | h2
        · exact hσk_un τ h1
        · obtain ⟨η, rfl⟩ := h2
          exact (mem_filter.1 hδ).2.2 η ((List.prefix_append_right_inj (σ ++ [k])).1 hpre)
            (fun h => hne' (by rw [h]))
      have hsum_img : ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ ((σ ++ [k]) ++ δ).length ≤
          ∑ γ ∈ FirstObs P hd w i (K₁ * s ^ 2), if σ <+: γ then ((d : ℝ)⁻¹) ^ γ.length else 0 := by
        have heq : ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ ((σ ++ [k]) ++ δ).length =
            ∑ γ ∈ img, if σ <+: γ then ((d : ℝ)⁻¹) ^ γ.length else 0 := by
          rw [Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [if_pos ((List.prefix_append σ [k]).trans (List.prefix_append _ δ))]
        rw [heq]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by split_ifs <;> positivity
      have hmul_sum : ((d : ℝ)⁻¹) ^ σ.length * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length =
          (d : ℝ) * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ ((σ ++ [k]) ++ δ).length := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [List.length_append, List.length_append, List.length_singleton, pow_add, pow_add, pow_one]
        field_simp [hd0.ne']
      have hC1_ge : 4 * (d : ℝ) * am_A0 d ^ 2 * (s : ℝ) ^ 2 ≤ C₁ := by rw [hC₁_def]; nlinarith
      calc ((d : ℝ)⁻¹) ^ σ.length
          ≤ ((d : ℝ)⁻¹) ^ σ.length * (4 * am_A0 d ^ 2 * (s : ℝ) ^ 2 * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length) :=
            le_mul_of_one_le_right (by positivity) hsq
        _ = 4 * am_A0 d ^ 2 * (s : ℝ) ^ 2 * (((d : ℝ)⁻¹) ^ σ.length * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ δ.length) := by ring
        _ = (4 * (d : ℝ) * am_A0 d ^ 2 * (s : ℝ) ^ 2) * ∑ δ ∈ Sloc, ((d : ℝ)⁻¹) ^ ((σ ++ [k]) ++ δ).length := by
            rw [hmul_sum]; ring
        _ ≤ C₁ * ∑ γ ∈ FirstObs P hd w i (K₁ * s ^ 2), if σ <+: γ then ((d : ℝ)⁻¹) ^ γ.length else 0 :=
            mul_le_mul hC1_ge hsum_img (Finset.sum_nonneg fun _ _ => by positivity) hC₁_nn
        _ = ∑ γ ∈ FirstObs P hd w i (K₁ * s ^ 2), if σ <+: γ then C₁ * ((d : ℝ)⁻¹) ^ γ.length else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hS₁_mass : ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length ≤ C₁ * Fih P hd w i (K₁ * s ^ 2) := by
    unfold Fih; rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hpt_σ).trans (sum_comm_le fun γ _ => ?_)
    by_cases hex : ∃ σ₀ ∈ S₁, σ₀ <+: γ
    · obtain ⟨σ₀, hσ₀, hpre₀⟩ := hex
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos hpre₀]
      · intro σ hσ hne'
        rw [if_neg]; intro hpre
        rcases prefix_total_of_prefix hpre hpre₀ with h | h
        · exact hne' (hS₁_pf σ hσ σ₀ hσ₀ h)
        · exact hne' (hS₁_pf σ₀ hσ₀ σ hσ h).symm
      · intro h; exact absurd hσ₀ h
    · push Not at hex
      refine le_of_eq_of_le (Finset.sum_eq_zero fun σ hσ => by rw [if_neg (hex σ hσ)]) (by positivity)
  calc ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|
      ≤ ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length * am_A0 d :=
        Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hdiff_A0 σ) (by positivity)
    _ = am_A0 d * ∑ σ ∈ S₁, ((d : ℝ)⁻¹) ^ σ.length := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ am_A0 d * (C₁ * Fih P hd w i (K₁ * s ^ 2)) := mul_le_mul_of_nonneg_left hS₁_mass hA0.le
    _ = am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) := by
        rw [hC₁_def]; ring

open Classical in
/-- **S₂ branch bound** (`static.md:214–221`): contribution of Rule-2 (exit from `E_a`) stops. -/
lemma y12_S2_bound (hd : 2 ≤ d) {mQ : ℕ} (Qd : AH.Quadrature d mQ) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (ρ : Fin t → Fin mQ) {i : Fin t} (hne : ¬ excDep P w i)
    {a b C_ag : ℝ} (hb1 : 1 < b) (hCag : 0 ≤ C_ag) {s l m : ℕ} (hl : l < 2 * s) (hsm : s ≤ m)
    (hag : ∀ (R : ℕ) (act u₁ u₂ : List (Fin d) → ℝ),
      SCAng.IsAngTree d R act u₁ → SCAng.IsAngTree d R act u₂ →
        |u₁ [] - u₂ []| ≤ C_ag / Real.sqrt (R + 1))
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹)) :
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let yG := descAng P (actG P) (P.S.erase v) r v
    let yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
    let S₂ := (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
      (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ)
    ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      (C_ag / Real.sqrt (m + 1)) * PiVal P hd w i a s +
      am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := by
  classical
  intro r v yG yH S₂
  have hβ0 : 0 < 1 - b⁻¹ := by
    have : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1; linarith
  have hβ1 : 1 - b⁻¹ ≤ 1 := by
    have hb0 : 0 ≤ b⁻¹ := by positivity
    linarith
  have hord := ordNbr_spec P hd w hw hne
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    dsimp only [r] at hk
    exact hord.2.2.2.1 (hk ▸ pivAt_mem_visitedB P w hw k)
  have hyG_rng : ∀ γ, 0 ≤ yG γ ∧ yG γ ≤ am_A0 d := fun γ =>
    (descAng_props P hd (actG P) (actG_nonneg P hd) (actG_le P hd) (erase_subset _ _)
      (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩) (notMem_erase _ _)
      hord.2.2.2.2.1.symm.1 γ).2.1
  have hyH_rng : ∀ γ, 0 ≤ yH γ ∧ yH γ ≤ am_A0 d := fun γ =>
    (descAng_props P hd (actHRest P Qd w ρ r) (actHRest_nonneg P hd Qd w ρ r)
      (actHRest_le P hd Qd w ρ r) sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
      (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
      hord.2.2.2.2.1.symm.1 γ).2.1
  have hS₂_pf : SCAng.PrefixFree S₂ := fun a ha b hb hpre =>
    stopTree_prefixFree _ l a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hpre
  -- `S₂ ⊆ ExitSet P hd w i a s`
  have hS₂_sub : S₂ ⊆ ExitSet P hd w i a s := by
    intro σ hσ
    have hσ_tree := (mem_filter.1 hσ).1
    have hσ_un := stopTree_unstopped P hd Qd w ρ i a s l hσ_tree
    have hσ_len := stopTree_len_le _ l σ hσ_tree
    have hσ_st2 := (mem_filter.1 hσ).2.2
    obtain ⟨-, -, u, -, vs, -, -, -, hsw, -, -, hlast, -, -, -, -, -⟩ :=
      unstopped_props P hd w hw hne hσ_un
    have hu_nEa : ¬ inEa P a u := by
      unfold Stop2 at hσ_st2; rw [hsw] at hσ_st2; dsimp only at hσ_st2
      rw [hlast] at hσ_st2; exact hσ_st2
    refine mem_filter.2 ⟨?_, hσ_un, by rw [hsw]; dsimp only; rw [hlast]; exact hu_nEa, ?_⟩
    · cases σ with
      | nil => exact mem_insert_self _ _
      | cons k rest => exact mem_insert_of_mem (mem_slotWordsUpTo.2 ⟨by simp, by omega⟩)
    · intro γ' hpre hne'
      have hγ'_un : ∀ τ, τ <+: γ' → ¬ IsObs P hd w i τ := fun τ hτ => hσ_un τ (hτ.trans hpre)
      obtain ⟨-, -, u', -, vs', -, -, -, hsw', -, -, hlast', -, -, -, -, -⟩ :=
        unstopped_props P hd w hw hne hγ'_un
      have hno2 : ¬ Stop2 P hd w i a γ' := fun h => (mem_filter.1 hσ_tree).2.2 γ' hpre hne' (Or.inr h)
      unfold Stop2 at hno2; rw [hsw'] at hno2; dsimp only at hno2; rw [hlast'] at hno2
      rw [hsw']; dsimp only; rw [hlast']; exact not_not.1 hno2
  -- Local obstruction set below `σ` up to depth `m`
  let ObsLoc : List (Fin d) → Finset (List (Fin d)) := fun σ =>
    (slotWordsUpTo (d := d) m).filter (fun δ =>
      IsObs P hd w i (σ ++ δ) ∧
      ∀ δ' : List (Fin d), δ' <+: δ → δ' ≠ δ → ¬ IsObs P hd w i (σ ++ δ'))
  have hpt : ∀ σ ∈ S₂, |yG σ - yH σ| ≤
      C_ag / Real.sqrt (m + 1) +
      am_A0 d * (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹) := by
    intro σ hσ
    have hσ_un := stopTree_unstopped P hd Qd w ρ i a s l (mem_filter.1 hσ).1
    have hσ_nobs : ¬ IsObs P hd w i σ := hσ_un σ (List.prefix_refl σ)
    have hObs_pf : SCAng.PrefixFree (ObsLoc σ) := by
      intro δ₁ h1 δ₂ h2 hpre; by_contra hne'
      exact (mem_filter.1 h2).2.2 δ₁ hpre hne' (mem_filter.1 h1).2.1
    have hObs_len : ∀ δ ∈ ObsLoc σ, δ.length ≤ m := fun δ hδ =>
      (mem_slotWordsUpTo.1 (mem_filter.1 hδ).1).2
    have hun_loc : ∀ δ : List (Fin d), δ.length < m → (∀ τ ∈ ObsLoc σ, ¬ τ <+: δ) →
        ∀ τ, τ <+: σ ++ δ → ¬ IsObs P hd w i τ := by
      intro δ hδ_len hns τ hpre
      rcases prefix_total_of_prefix hpre (List.prefix_append σ δ) with h1 | h2
      · exact hσ_un τ h1
      · obtain ⟨η, rfl⟩ := h2
        have hη_pre : η <+: δ := (List.prefix_append_right_inj σ).1 hpre
        intro hobs_η
        have hex : ∃ k : ℕ, ∃ (hk : k ≤ η.length), IsObs P hd w i (σ ++ η.take k) :=
          ⟨η.length, le_rfl, by simpa using hobs_η⟩
        let k₀ := Nat.find hex
        obtain ⟨hk₀_le, hobs_k0⟩ := Nat.find_spec hex
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h0; push Not at h0
          have hk0 : k₀ = 0 := by omega
          dsimp only [k₀] at hk0
          rw [hk0, List.take_zero, List.append_nil] at hobs_k0; exact hσ_nobs hobs_k0
        have htk_in : η.take k₀ ∈ ObsLoc σ := by
          refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by rw [List.length_take_of_le hk₀_le]; omega,
            by rw [List.length_take_of_le hk₀_le]; have := hη_pre.length_le; omega⟩, hobs_k0, ?_⟩
          intro δ' hpre' hne'
          have hlt' : δ'.length < k₀ := by
            have hle := hpre'.length_le; rw [List.length_take_of_le hk₀_le] at hle
            rcases lt_or_eq_of_le hle with h | heq
            · exact h
            · exact absurd (hpre'.eq_of_length (by rw [List.length_take_of_le hk₀_le]; exact heq)) hne'
          have hδ'_eq : δ' = η.take δ'.length := by
            obtain ⟨suf, hsuf⟩ := hpre'.trans (List.take_prefix k₀ η)
            rw [← hsuf, List.take_left]
          rw [hδ'_eq]
          exact fun h => Nat.find_min hex hlt' ⟨by omega, h⟩
        exact hns (η.take k₀) htk_in ((List.take_prefix k₀ η).trans hη_pre)
    have hpa := pin_agree hd hCag hag hpsh m (fun δ => yG (σ ++ δ)) (fun δ => yH (σ ++ δ))
      (ObsLoc σ) hObs_pf hObs_len
      (fun δ hlen hns => by
        have hrec := (descAng_props P hd (actG P) (actG_nonneg P hd) (actG_le P hd)
          (erase_subset _ _) (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
          (notMem_erase _ _) hord.2.2.2.2.1.symm.1 (σ ++ δ)).2.2.2
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hact⟩ :=
          unstopped_props P hd w hw hne (hun_loc δ hlen hns)
        rw [← (hact Qd ρ).1]; simpa only [List.append_assoc] using hrec)
      (fun δ hlen hns => by
        have hrec := (descAng_props P hd (actHRest P Qd w ρ r) (actHRest_nonneg P hd Qd w ρ r)
          (actHRest_le P hd Qd w ρ r) sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
          (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
          hord.2.2.2.2.1.symm.1 (σ ++ δ)).2.2.2
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hact⟩ :=
          unstopped_props P hd w hw hne (hun_loc δ hlen hns)
        rw [← (hact Qd ρ).2]; simpa only [List.append_assoc] using hrec)
      (fun δ _ _ => ⟨(hyG_rng _).1, (hyG_rng _).2, (hyH_rng _).1, (hyH_rng _).2⟩)
      (fun δ _ => ⟨(hyG_rng _).1, (hyG_rng _).2, (hyH_rng _).1, (hyH_rng _).2⟩)
    simpa only [List.append_nil] using hpa
  -- Bound the sum over `S₂`!
  have hsum1 : ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * (C_ag / Real.sqrt (m + 1)) ≤
      (C_ag / Real.sqrt (m + 1)) * PiVal P hd w i a s := by
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun _ _ _ => by positivity) (by positivity)
  have hsum_obs : ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * ∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length ≤
      Fih P hd w i (3 * m) := by
    have hpt_obs : ∀ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * ∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length ≤
        ∑ γ ∈ FirstObs P hd w i (3 * m), if σ <+: γ then ((d : ℝ)⁻¹) ^ γ.length else 0 := by
      intro σ hσ
      have hσ_tree := (mem_filter.1 hσ).1
      have hσ_un := stopTree_unstopped P hd Qd w ρ i a s l hσ_tree
      have hσ_len := stopTree_len_le _ l σ hσ_tree
      let img := (ObsLoc σ).image (fun δ => σ ++ δ)
      have himg_sub : img ⊆ FirstObs P hd w i (3 * m) := by
        intro γ hγ
        obtain ⟨δ, hδ, rfl⟩ := mem_image.1 hγ
        have hδ_in := mem_slotWordsUpTo.1 (mem_filter.1 hδ).1
        refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by simp; omega, by simp; omega⟩,
          (mem_filter.1 hδ).2.1, ?_⟩
        intro τ hpre hne'
        rcases prefix_total_of_prefix hpre (List.prefix_append σ δ) with h1 | h2
        · exact hσ_un τ h1
        · obtain ⟨η, rfl⟩ := h2
          exact (mem_filter.1 hδ).2.2 η ((List.prefix_append_right_inj σ).1 hpre)
            (fun h => hne' (by rw [h]))
      have heq : ((d : ℝ)⁻¹) ^ σ.length * ∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length =
          ∑ γ ∈ img, if σ <+: γ then ((d : ℝ)⁻¹) ^ γ.length else 0 := by
        rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h => List.append_cancel_left h)]
        refine Finset.sum_congr rfl fun δ _ => by
          rw [if_pos (List.prefix_append σ δ), List.length_append, pow_add]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by split_ifs <;> positivity
    unfold Fih
    refine (Finset.sum_le_sum hpt_obs).trans (sum_comm_le fun γ _ => ?_)
    by_cases hex : ∃ σ₀ ∈ S₂, σ₀ <+: γ
    · obtain ⟨σ₀, hσ₀, hpre₀⟩ := hex
      rw [Finset.sum_eq_single σ₀]
      · rw [if_pos hpre₀]
      · intro σ hσ hne'
        rw [if_neg]; intro hpre
        rcases prefix_total_of_prefix hpre hpre₀ with h | h
        · exact hne' (hS₂_pf σ hσ σ₀ hσ₀ h)
        · exact hne' (hS₂_pf σ₀ hσ₀ σ hσ h).symm
      · intro h; exact absurd hσ₀ h
    · push Not at hex
      refine le_of_eq_of_le (Finset.sum_eq_zero fun σ hσ => by rw [if_neg (hex σ hσ)]) (by positivity)
  have hsum2 : ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length *
        (am_A0 d * (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹)) ≤
      am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := by
    have hpul : ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length *
          (am_A0 d * (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹)) =
        am_A0 d * ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length *
          (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpul]
    refine mul_le_mul_of_nonneg_left ?_ (cs_A0_pos hd).le
    refine (rpow_jensen_subprob S₂ hβ0 hβ1 (fun σ => ((d : ℝ)⁻¹) ^ σ.length)
      (fun σ => ∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length)
      (fun _ _ => by positivity) (prefixFree_mass_le_one hd S₂ hS₂_pf)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
      hsum_obs hβ0.le
  calc ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|
      ≤ ∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length *
          (C_ag / Real.sqrt (m + 1) + am_A0 d * (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹)) :=
        Finset.sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (hpt σ hσ) (by positivity)
    _ = (∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length * (C_ag / Real.sqrt (m + 1))) +
        (∑ σ ∈ S₂, ((d : ℝ)⁻¹) ^ σ.length *
          (am_A0 d * (∑ δ ∈ ObsLoc σ, ((d : ℝ)⁻¹) ^ δ.length) ^ (1 - b⁻¹))) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hsum1 hsum2

/-- Pointwise bound at a single depth-`l` surviving branch `σ ∈ S₃(l)` (`static.md:223–230`). -/
lemma y12_S3_pt (hd : 2 ≤ d) {mQ : ℕ} (Qd : AH.Quadrature d mQ) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (ρ : Fin t → Fin mQ) {i : Fin t} (hne : ¬ excDep P w i)
    {b : ℝ} (hb1 : 1 < b)
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹))
    {σ : List (Fin d)} (hσ_ne : σ ≠ []) (hσ_un : ∀ τ, τ <+: σ → ¬ IsObs P hd w i τ)
    {vs : List V} {wl wprev : V}
    (hsw : slotWalk P (ordNbr P hd w i) (AH.pivAt P w i) σ = some vs)
    (hlast : vs.getLast? = some wl) (hprev : vs[vs.length - 2]? = some wprev) :
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let yG := descAng P (actG P) (P.S.erase v) r v
    let yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
    let cmin := lamc d / ((1 + lamc d) ^ (d + 1) + lamc d)
    let Cocc := ((1 + lamc d) / (2 * Real.sqrt cmin)) * (1 + lamc d) ^ 2
    |yG σ - yH σ| ≤ 2 * am_A0 d * (remMass P r v σ) ^ (1 - b⁻¹) +
      Cocc * (|occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev|) := by
  classical
  intro r v yG yH cmin Cocc
  have hl := lamc_pos hd
  have hβ0 : 0 < 1 - b⁻¹ := by have : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1; linarith
  have hord := ordNbr_spec P hd w hw hne
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h
    dsimp only [r] at hk
    exact hord.2.2.2.1 (hk ▸ pivAt_mem_visitedB P w hw k)
  obtain ⟨T₁, T₂, u, p, vs', hds1, hds2, -, hsw', hnd', hhd', hlast', hvs', hprev', -, -, hact⟩ :=
    unstopped_props P hd w hw hne hσ_un
  have hvs_eq : vs' = vs := Option.some.inj (hsw'.symm.trans hsw)
  subst vs'
  have hu_eq : u = wl := Option.some.inj (hlast'.symm.trans hlast)
  have hp_eq : p = wprev := Option.some.inj ((hprev' hσ_ne).symm.trans hprev)
  subst u; subst p
  have hlen_vs : vs.length = σ.length + 1 := slotWalk_len P σ r v vs hsw
  have hwl_mem : wl ∈ vs := List.mem_of_getLast? hlast
  have hwp_mem : wprev ∈ vs := List.mem_of_getElem? hprev
  have hwl_V := hvs' wl hwl_mem
  have hwp_V := hvs' wprev hwp_mem
  have hwl_npiv : wl ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h; exact hwl_V.2 (hk ▸ pivAt_mem_visitedB P w hw k)
  have hwp_npiv : wprev ∉ pivSet P w := fun h => by
    obtain ⟨k, -, hk⟩ := mem_image.1 h; exact hwp_V.2 (hk ▸ pivAt_mem_visitedB P w hw k)
  have hwl_ne_wp : wl ≠ wprev := by
    have hge1 : 1 ≤ σ.length := List.length_pos_of_ne_nil hσ_ne
    have h1 : vs[σ.length]? = some wl := by rw [← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
    have h2 : vs[σ.length - 1]? = some wprev := by rwa [hlen_vs, show σ.length + 1 - 2 = σ.length - 1 by omega] at hprev
    intro heq; subst heq
    have h1' : vs[σ.length]'(by omega) = wl := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h1)
    have h2' : vs[σ.length - 1]'(by omega) = wl := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h2)
    have hinj := (List.nodup_iff_injective_getElem.1 hnd')
      (a₁ := ⟨σ.length, by omega⟩) (a₂ := ⟨σ.length - 1, by omega⟩) (h1'.trans h2'.symm)
    have := congrArg Fin.val hinj; simp at this; omega
  have hwl_ne_r : wl ≠ r := by
    have hge1 : 1 ≤ σ.length := List.length_pos_of_ne_nil hσ_ne
    have h1 : vs[σ.length]? = some wl := by rw [← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
    have h2 : vs[0]? = some r := by rwa [← List.head?_eq_getElem?]
    intro heq
    have h1' : vs[σ.length]'(by omega) = r := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans (heq ▸ h1))
    have h2' : vs[0]'(by omega) = r := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans h2)
    have hinj := (List.nodup_iff_injective_getElem.1 hnd')
      (a₁ := ⟨σ.length, by omega⟩) (a₂ := ⟨0, by omega⟩) (h1'.trans h2'.symm)
    have := congrArg Fin.val hinj; dsimp only at this; omega
  have hadj_wp : P.GS.Adj wprev wl := by
    have hge1 : 1 ≤ σ.length := List.length_pos_of_ne_nil hσ_ne
    have hch := slotWalk_chain P σ r v vs hord.2.2.1 hsw
    have hc := List.isChain_iff_getElem.1 hch (σ.length - 1) (by omega)
    have h1 : vs[σ.length - 1]'(by omega) = wprev := Option.some.inj (by
      rw [← List.getElem?_eq_getElem (by omega), show σ.length - 1 = vs.length - 2 by omega]; exact hprev)
    have h2 : vs[σ.length - 1 + 1]'(by omega) = wl := Option.some.inj (by
      have hg : vs[σ.length - 1 + 1]? = some wl := by
        rw [show σ.length - 1 + 1 = σ.length by omega, ← hlast, List.getLast?_eq_getElem?, hlen_vs]; simp
      exact (List.getElem?_eq_getElem (by omega)).symm.trans hg)
    rw [h1, h2] at hc; exact hc
  -- Identify `T₁` and `T₂` via `descState_eq_sdiff_remSet`
  have hT1_eq : T₁ = (P.S.erase wprev) \ RemSet P r v σ := by
    have h1 := descState_eq_sdiff_remSet P (erase_subset _ _)
      (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
      (notMem_erase _ _) hord.2.2.2.2.1.symm.1 hσ_ne hds1 hsw
    have hv_rem : v ∈ RemSet P r v σ := by unfold RemSet; rw [hsw]; exact mem_insert_self _ _
    rw [h1]; ext x; simp only [mem_sdiff, mem_erase]
    exact ⟨fun ⟨⟨h1, _, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun heq => h3 (heq ▸ hv_rem), h2⟩, h3⟩⟩
  have hT2_eq : T₂ = ((P.S \ pivSet P w).erase wprev) \ RemSet P r v σ :=
    descState_eq_sdiff_remSet P sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
      (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
      hord.2.2.2.2.1.symm.1 hσ_ne hds2 hsw
  have hwl_nRem : wl ∉ RemSet P r v σ := by
    have hwl_T1 : wl ∈ T₁ := (descState_inv P σ (erase_subset _ _)
      (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
      (notMem_erase _ _) hord.2.2.2.2.1.symm.1 hds1).2.2.1
    rw [hT1_eq] at hwl_T1; exact (mem_sdiff.1 hwl_T1).2
  -- Show `r ∉ T₂`, so `actHRest` agrees with `actH` on `T₂`!
  have hr_nT2 : r ∉ T₂ := by
    rw [hT2_eq, mem_sdiff, mem_erase]
    rintro ⟨⟨hr_ne_wp, _⟩, hr_nR⟩
    have hge1 : 1 ≤ σ.length := List.length_pos_of_ne_nil hσ_ne
    by_cases hl1 : σ.length = 1
    · have h0 : vs[0]? = some wprev := by rwa [hlen_vs, hl1] at hprev
      have hr0 : vs[0]? = some r := by rwa [← List.head?_eq_getElem?]
      exact hr_ne_wp (Option.some.inj (hr0.symm.trans h0))
    · apply hr_nR; unfold RemSet; rw [hsw]
      refine mem_insert_of_mem (mem_biUnion.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩)
      have h0 : vs[0]? = some r := by rwa [← List.head?_eq_getElem?]
      have hk0 : σ[0]? = some (σ[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [h0, if_pos rfl, hk0]
      exact mem_union_left _ (by rw [if_pos (by omega)]; exact mem_singleton_self _)
  -- Rewrite `yG σ` and `yH σ` as root angles of `descAng` from `(T₁, wl, wprev)` and `(T₂, wl, wprev)`
  have hyG_eq : yG σ = descAng P (actG P) T₁ wl wprev [] := by
    unfold yG descAng descVac; rw [hds1]; rfl
  have hyH_eq : yH σ = descAng P (actH P Qd w ρ) T₂ wl wprev [] := by
    have h1 : yH σ = descAng P (actHRest P Qd w ρ r) T₂ wl wprev [] := by
      unfold yH descAng descVac; rw [hds2]; rfl
    rw [h1]
    have hinv2 := descState_inv P σ sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
      (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
      hord.2.2.2.2.1.symm.1 hds2
    exact descAng_congr_act P (actHRest P Qd w ρ r) (actH P Qd w ρ)
      hinv2.2.1 hinv2.2.2.1 hinv2.2.2.2.1 hinv2.2.2.2.2.1
      (fun z hz => by unfold actHRest; rw [if_neg]; intro heq; exact hr_nT2 (heq ▸ hz)) []
  -- Generic comparison lemma for `T_base \ RemSet` vs `T_base` (used for both `G` and `H`!)
  have hdel_cmp : ∀ (b_act : V → ℝ) (T_base : Finset V),
      (∀ z, 0 ≤ b_act z) → (∀ z, b_act z ≤ lamc d) →
      T_base ⊆ P.S.erase wprev → wl ∈ T_base →
      |descAng P b_act (T_base \ RemSet P r v σ) wl wprev [] -
        descAng P b_act T_base wl wprev []| ≤
      am_A0 d * (remMass P r v σ) ^ (1 - b⁻¹) := by
    intro b_act T_base hb0 hb1 hTb_sub hwl_Tb
    have hTb_S : T_base ⊆ P.S := hTb_sub.trans (erase_subset _ _)
    have hwp_nTb : wprev ∉ T_base := fun h => (notMem_erase wprev P.S) (hTb_sub h)
    have hTb_eq : T_base = (P.S.erase wprev) \ ((P.S.erase wprev) \ T_base) := by
      ext x; simp only [mem_sdiff]; constructor
      · intro hx; exact ⟨hTb_sub hx, fun h => h.2 hx⟩
      · rintro ⟨hx1, hx2⟩; by_contra hx; exact hx2 ⟨hx1, hx⟩
    let Sloc : Finset (List (Fin d)) :=
      (RemStop P r v σ).filter (fun δ => (descState P T_base wl wprev δ).isSome = true)
    have hSloc_sub : Sloc ⊆ RemStop P r v σ := filter_subset _ _
    have hSloc_pf : SCAng.PrefixFree Sloc := fun δ₁ h1 δ₂ h2 hpre =>
      remStop_prefixFree P r v σ δ₁ (hSloc_sub h1) δ₂ (hSloc_sub h2) hpre
    set R := Fintype.card V + 1
    have hSloc_R : ∀ δ ∈ Sloc, δ.length ≤ R := fun δ hδ => by
      have hm := hSloc_sub hδ
      unfold RemStop at hm; rw [hsw] at hm; dsimp only at hm
      rw [hlast, hprev] at hm; dsimp only at hm
      have := (mem_slotWordsUpTo.1 (mem_filter.1 hm).1).2; omega
    -- At any `δ` with no prefix in `Sloc`, `descState` on `T_base \ RemSet` and `T_base` give the SAME vertex!
    have hsame_act : ∀ δ : List (Fin d), (∀ τ ∈ Sloc, ¬ τ <+: δ) →
        descAct P b_act (T_base \ RemSet P r v σ) wl wprev δ = descAct P b_act T_base wl wprev δ := by
      intro δ hns
      cases hdsB : descState P T_base wl wprev δ with
      | none =>
        have hdsA : descState P (T_base \ RemSet P r v σ) wl wprev δ = none := by
          cases hA : descState P (T_base \ RemSet P r v σ) wl wprev δ with
          | none => rfl
          | some qA =>
            obtain ⟨T', hB', -⟩ := descState_sdiff P δ T_base (RemSet P r v σ) wl wprev hA
            rw [hB'] at hdsB; cases hdsB
        unfold descAct; rw [hdsA, hdsB]
      | some qB =>
        rcases qB with ⟨TB, uB, pB⟩
        -- Every nonempty prefix `δ' <+: δ` avoids `RemSet` (otherwise minimal prefix is in `Sloc`!)
        have havoid : ∀ δ' : List (Fin d), δ' ≠ [] → δ' <+: δ →
            ∀ q', descState P T_base wl wprev δ' = some q' → q'.2.1 ∉ RemSet P r v σ := by
          intro δ' hne' hpre' q' hds' hrem'
          have hex : ∃ k : ℕ, ∃ (hk : k ≤ δ'.length), 1 ≤ k ∧
              match descState P T_base wl wprev (δ'.take k) with
              | some (_, u', _) => u' ∈ RemSet P r v σ
              | none => False :=
            ⟨δ'.length, le_rfl, List.length_pos_of_ne_nil hne', by simpa [hds'] using hrem'⟩
          let k₀ := Nat.find hex
          obtain ⟨hk₀_le, hk₀_pos, hrem_k0⟩ := Nat.find_spec hex
          cases hds_k0 : descState P T_base wl wprev (δ'.take k₀) with
          | none => rw [hds_k0] at hrem_k0; exact absurd hrem_k0 id
          | some qk =>
            rw [hds_k0] at hrem_k0
            have hlen_k0 : (δ'.take k₀).length ≤ Fintype.card V := by
              have hinv := descState_inv P _ hTb_S hwl_Tb hwp_nTb hadj_wp.symm.1 hds_k0
              have := card_le_univ T_base; omega
            -- Lift `hds_k0` from `T_base` to `P.S.erase wprev` via `descState_sdiff`!
            have hds_k0_G : ∃ TG, descState P (P.S.erase wprev) wl wprev (δ'.take k₀) = some (TG, qk.2.1, qk.2.2) := by
              rw [hTb_eq] at hds_k0
              obtain ⟨TG, hTG, -⟩ := descState_sdiff P _ (P.S.erase wprev) ((P.S.erase wprev) \ T_base) wl wprev hds_k0
              exact ⟨TG, hTG⟩
            obtain ⟨TG, hTG⟩ := hds_k0_G
            have hmem_RS : δ'.take k₀ ∈ RemStop P r v σ := by
              unfold RemStop; rw [hsw]; dsimp only; rw [hlast, hprev]; dsimp only
              refine mem_filter.2 ⟨mem_slotWordsUpTo.2 ⟨by rw [List.length_take_of_le hk₀_le]; omega, hlen_k0⟩,
                by rw [hTG]; exact hrem_k0, ?_⟩
              intro η hη_ne hη_pre hη_neq
              have hη_lt : η.length < k₀ := by
                have hle := hη_pre.length_le; rw [List.length_take_of_le hk₀_le] at hle
                rcases lt_or_eq_of_le hle with h | heq
                · exact h
                · exact absurd (hη_pre.eq_of_length (by rw [List.length_take_of_le hk₀_le]; exact heq)) hη_neq
              have hη_eq : η = δ'.take η.length := by
                obtain ⟨suf, hsuf⟩ := hη_pre.trans (List.take_prefix k₀ δ')
                rw [← hsuf, List.take_left]
              -- Since `δ'.take k₀` is `some` in `T_base`, its prefix `η` is also `some` in `T_base`, hence in `P.S.erase wprev`!
              have hcat : η ++ (δ'.take k₀).drop η.length = δ'.take k₀ := by
                obtain ⟨suf, hsuf⟩ := hη_pre
                rw [← hsuf, List.drop_left]
              rw [← hcat, descState_append] at hds_k0
              obtain ⟨qη, hdsη, _⟩ := Option.bind_eq_some_iff.1 hds_k0
              have hdsη_G : ∃ TηG, descState P (P.S.erase wprev) wl wprev η = some (TηG, qη.2.1, qη.2.2) := by
                rw [hTb_eq] at hdsη
                obtain ⟨TηG, hTηG, -⟩ := descState_sdiff P _ (P.S.erase wprev) ((P.S.erase wprev) \ T_base) wl wprev hdsη
                exact ⟨TηG, hTηG⟩
              obtain ⟨TηG, hTηG⟩ := hdsη_G
              rw [hTηG]
              intro hrem_η
              have hmin := Nat.find_min hex hη_lt
              exact hmin ⟨by omega, List.length_pos_of_ne_nil hη_ne, by rw [← hη_eq, hdsη]; exact hrem_η⟩
            have hmem_Sloc : δ'.take k₀ ∈ Sloc := mem_filter.2 ⟨hmem_RS, by simp [hds_k0]⟩
            exact hns (δ'.take k₀) hmem_Sloc ((List.take_prefix k₀ δ').trans hpre')
        have hdsA := descState_sdiff_of_avoid P δ T_base (RemSet P r v σ) wl wprev hdsB hwl_nRem havoid
        unfold descAct; rw [hdsA, hdsB]
    have hpA := descAng_props P hd b_act hb0 hb1 (sdiff_subset.trans hTb_S)
      (mem_sdiff.2 ⟨hwl_Tb, hwl_nRem⟩) (fun h => hwp_nTb (mem_sdiff.1 h).1) hadj_wp.symm.1
    have hpB := descAng_props P hd b_act hb0 hb1 hTb_S hwl_Tb hwp_nTb hadj_wp.symm.1
    have hnone_R : ∀ δ : List (Fin d), δ.length = R →
        descAng P b_act (T_base \ RemSet P r v σ) wl wprev δ =
        descAng P b_act T_base wl wprev δ := by
      intro δ hlen
      have hgtA : (T_base \ RemSet P r v σ).card < δ.length := by
        have := card_le_univ (T_base \ RemSet P r v σ); omega
      have hgtB : T_base.card < δ.length := by
        have := card_le_univ T_base; omega
      unfold descAng descVac
      rw [descState_none_of_gt P (sdiff_subset.trans hTb_S) (mem_sdiff.2 ⟨hwl_Tb, hwl_nRem⟩)
          (fun h => hwp_nTb (mem_sdiff.1 h).1) hadj_wp.symm.1 hgtA,
        descState_none_of_gt P hTb_S hwl_Tb hwp_nTb hadj_wp.symm.1 hgtB]
    have hsi := stopped_interp hd hpsh R (descAct P b_act T_base wl wprev)
      (descAng P b_act (T_base \ RemSet P r v σ) wl wprev)
      (descAng P b_act T_base wl wprev) Sloc hSloc_pf hSloc_R
      (fun γ _ _ => (hpB γ).2.2.1)
      (fun γ _ hns => by rw [← hsame_act γ hns]; exact (hpA γ).2.2.2)
      (fun γ _ _ => (hpB γ).2.2.2)
      (fun γ hlen _ => hnone_R γ hlen)
      (fun γ _ _ => (hpA γ).2.1)
      (fun σ' _ => ⟨(hpA σ').2.1.1, (hpA σ').2.1.2, (hpB σ').2.1.1, (hpB σ').2.1.2⟩)
    refine hsi.trans (mul_le_mul_of_nonneg_left ?_ (cs_A0_pos hd).le)
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity)
      (Finset.sum_le_sum_of_subset_of_nonneg hSloc_sub fun _ _ _ => by positivity) hβ0.le
  -- Apply `hdel_cmp` to `G` and `H`!
  have hcmpG : |yG σ - descAng P (actG P) (P.S.erase wprev) wl wprev []| ≤
      am_A0 d * (remMass P r v σ) ^ (1 - b⁻¹) := by
    rw [hyG_eq, hT1_eq]
    exact hdel_cmp (actG P) (P.S.erase wprev) (actG_nonneg P hd) (actG_le P hd) (subset_refl _)
      (mem_erase.2 ⟨hwl_ne_wp, hwl_V.1⟩)
  have hcmpH : |yH σ - descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev []| ≤
      am_A0 d * (remMass P r v σ) ^ (1 - b⁻¹) := by
    rw [hyH_eq, hT2_eq]
    exact hdel_cmp (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev)
      (actH_nonneg P hd Qd w ρ) (actH_le P hd Qd w ρ)
      (fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, (mem_sdiff.1 (mem_erase.1 hx).2).1⟩)
      (mem_erase.2 ⟨hwl_ne_wp, mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩⟩)
  -- Compare `G - wprev` vs `H - wprev` at `wl` via `occf_total`, `occf_ge_cmin`, `ang_sub_le_of_occ_ge`!
  have hmid : |descAng P (actG P) (P.S.erase wprev) wl wprev [] -
      descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev []| ≤
      Cocc * (|occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev|) := by
    set pG := SCGen.occf P.GS (actG P) (P.S.erase wprev) wl with hpG_def
    set pH := SCGen.occf P.GS (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl with hpH_def
    have hZG : ∀ R ⊆ P.S, SCGen.Zf P.GS (actG P) R ≠ 0 := fun R _ =>
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actG_nonneg P hd) R)).ne'
    have hZH : ∀ R ⊆ P.S \ pivSet P w, SCGen.Zf P.GS (actH P Qd w ρ) R ≠ 0 := fun R _ =>
      (lt_of_lt_of_le one_pos (SCGen.one_le_Zf (actH_nonneg P hd Qd w ρ) R)).ne'
    have h1pG : 1 - pG = descVac P (actG P) (P.S.erase wprev) wl wprev [] := by
      unfold descVac descState; dsimp only
      rw [hpG_def, SCGen.occf_self _ (mem_erase.2 ⟨hwl_ne_wp, hwl_V.1⟩), SCGen.vacf]
      have hT := hZG (P.S.erase wprev) (erase_subset _ _)
      have hdel := SCGen.Zf_delete (G := P.GS) (actG P) (mem_erase.2 ⟨hwl_ne_wp, hwl_V.1⟩)
      field_simp; linarith
    have h1pH : 1 - pH = descVac P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev [] := by
      unfold descVac descState; dsimp only
      rw [hpH_def, SCGen.occf_self _ (mem_erase.2 ⟨hwl_ne_wp, mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩⟩), SCGen.vacf]
      have hT := hZH ((P.S \ pivSet P w).erase wprev) (erase_subset _ _)
      have hdel := SCGen.Zf_delete (G := P.GS) (actH P Qd w ρ)
        (mem_erase.2 ⟨hwl_ne_wp, mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩⟩)
      field_simp; linarith
    have hactG_wl : actG P wl = lamc d := by unfold actG; rw [if_pos hwl_V.1]
    have hactH_wl : actH P Qd w ρ wl = lamc d := by
      have h2 := (hact Qd ρ).2
      unfold descAct at h2; rw [hds2] at h2; dsimp only [actHRest] at h2
      rwa [if_neg hwl_ne_r] at h2
    have hpG_lo : cmin ≤ pG := occf_ge_cmin P hd (actG P) (actG_nonneg P hd) (actG_le P hd)
      (mem_erase.2 ⟨hwl_ne_wp, hwl_V.1⟩) hactG_wl
    have hpH_lo : cmin ≤ pH := occf_ge_cmin P hd (actH P Qd w ρ) (actH_nonneg P hd Qd w ρ)
      (actH_le P hd Qd w ρ) (mem_erase.2 ⟨hwl_ne_wp, mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩⟩) hactH_wl
    have hpG_hi : pG ≤ lamc d / (1 + lamc d) := by
      have hv := (SCGen.vacf_bounds (G := P.GS) (actG_nonneg P hd) (actG_le P hd) (P.S.erase wprev) wl).1
      have : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
      have : descVac P (actG P) (P.S.erase wprev) wl wprev [] = SCGen.vacf P.GS (actG P) (P.S.erase wprev) wl := rfl
      linarith
    have hpH_hi : pH ≤ lamc d / (1 + lamc d) := by
      have hv := (SCGen.vacf_bounds (G := P.GS) (actH_nonneg P hd Qd w ρ) (actH_le P hd Qd w ρ)
        ((P.S \ pivSet P w).erase wprev) wl).1
      have : 1 - 1 / (1 + lamc d) = lamc d / (1 + lamc d) := by field_simp; ring
      have : descVac P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev [] =
        SCGen.vacf P.GS (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl := rfl
      linarith
    have hcmin_pos : 0 < cmin := by unfold cmin; positivity
    have hang_le : |descAng P (actG P) (P.S.erase wprev) wl wprev [] -
        descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev []| ≤
        ((1 + lamc d) / (2 * Real.sqrt cmin)) * |pG - pH| := by
      unfold descAng; rw [← h1pG, ← h1pH]
      exact ang_sub_le_of_occ_ge hd hcmin_pos hpG_lo hpG_hi hpH_lo hpH_hi
    -- Express `pG = occG wl / (1 - occG wprev)` and `pH = occH wl / (1 - occH wprev)` via `occf_total`!
    have htotG : occG P wl = (1 - occG P wprev) * pG := by
      have ht := SCGen.occf_total (G := P.GS) (actG P) hwp_V.1 hwl_ne_wp hZG
      have h0 : SCGen.occf P.GS (actG P) (delN P.GS P.S wprev) wl = 0 :=
        SCGen.occf_of_notMem (actG P) (fun h => (mem_filter.1 h).2 hadj_wp)
      rw [h0, mul_zero, zero_add, ← occG_eq_occf P wl, ← occG_eq_occf P wprev] at ht
      exact ht
    have htotH : occH P Qd w ρ wl = (1 - occH P Qd w ρ wprev) * pH := by
      have ht := SCGen.occf_total (G := P.GS) (actH P Qd w ρ) (mem_sdiff.2 ⟨hwp_V.1, hwp_npiv⟩) hwl_ne_wp hZH
      have h0 : SCGen.occf P.GS (actH P Qd w ρ) (delN P.GS (P.S \ pivSet P w) wprev) wl = 0 :=
        SCGen.occf_of_notMem (actH P Qd w ρ) (fun h => (mem_filter.1 h).2 hadj_wp)
      rw [h0, mul_zero, zero_add, ← occH_eq_occf P Qd w ρ wl, ← occH_eq_occf P Qd w ρ wprev] at ht
      exact ht
    have hvacG_wp : 1 / (1 + lamc d) ≤ 1 - occG P wprev := by
      rw [occG_eq_occf]
      have hv := (SCGen.vacf_bounds (G := P.GS) (actG_nonneg P hd) (actG_le P hd) P.S wprev).1
      have hocc_eq : SCGen.occf P.GS (actG P) P.S wprev = 1 - SCGen.vacf P.GS (actG P) P.S wprev := by
        rw [SCGen.occf_self _ hwp_V.1, SCGen.vacf]
        have hT := hZG P.S (subset_refl _); have hdel := SCGen.Zf_delete (G := P.GS) (actG P) hwp_V.1
        field_simp; linarith
      linarith
    have hvacH_wp : 1 / (1 + lamc d) ≤ 1 - occH P Qd w ρ wprev ∧ 1 - occH P Qd w ρ wprev ≤ 1 := by
      rw [occH_eq_occf]
      have hv := SCGen.vacf_bounds (G := P.GS) (actH_nonneg P hd Qd w ρ) (actH_le P hd Qd w ρ)
        (P.S \ pivSet P w) wprev
      have hocc_eq : SCGen.occf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) wprev =
          1 - SCGen.vacf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) wprev := by
        rw [SCGen.occf_self _ (mem_sdiff.2 ⟨hwp_V.1, hwp_npiv⟩), SCGen.vacf]
        have hT := hZH (P.S \ pivSet P w) (subset_refl _)
        have hdel := SCGen.Zf_delete (G := P.GS) (actH P Qd w ρ) (mem_sdiff.2 ⟨hwp_V.1, hwp_npiv⟩)
        field_simp; linarith
      exact ⟨by linarith, by linarith⟩
    have hoccH_wl_le1 : 0 ≤ occH P Qd w ρ wl ∧ occH P Qd w ρ wl ≤ 1 := by
      rw [occH_eq_occf]
      have hv := SCGen.vacf_bounds (G := P.GS) (actH_nonneg P hd Qd w ρ) (actH_le P hd Qd w ρ)
        (P.S \ pivSet P w) wl
      have hocc_eq : SCGen.occf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) wl =
          1 - SCGen.vacf P.GS (actH P Qd w ρ) (P.S \ pivSet P w) wl := by
        rw [SCGen.occf_self _ (mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩), SCGen.vacf]
        have hT := hZH (P.S \ pivSet P w) (subset_refl _)
        have hdel := SCGen.Zf_delete (G := P.GS) (actH P Qd w ρ) (mem_sdiff.2 ⟨hwl_V.1, hwl_npiv⟩)
        field_simp; linarith
      exact ⟨by linarith, by linarith [show 0 < 1 / (1 + lamc d) by positivity]⟩
    have h1G_pos : 0 < 1 - occG P wprev := lt_of_lt_of_le (by positivity) hvacG_wp
    have h1H_pos : 0 < 1 - occH P Qd w ρ wprev := lt_of_lt_of_le (by positivity) hvacH_wp.1
    have hpGH_diff : |pG - pH| ≤ (1 + lamc d) ^ 2 *
        (|occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev|) := by
      have hnum : (1 - occG P wprev) * (1 - occH P Qd w ρ wprev) * (pG - pH) =
          (1 - occH P Qd w ρ wprev) * (occG P wl - occH P Qd w ρ wl) +
          occH P Qd w ρ wl * (occG P wprev - occH P Qd w ρ wprev) := by
        linear_combination (1 - occH P Qd w ρ wprev) * (-htotG) + (1 - occG P wprev) * htotH
      have hprod_lb : ((1 + lamc d) ^ 2)⁻¹ ≤ (1 - occG P wprev) * (1 - occH P Qd w ρ wprev) := by
        rw [← inv_pow, ← one_div, mul_comm]
        calc (1 / (1 + lamc d)) ^ 2 = (1 / (1 + lamc d)) * (1 / (1 + lamc d)) := sq _
          _ ≤ (1 - occH P Qd w ρ wprev) * (1 - occG P wprev) :=
              mul_le_mul hvacH_wp.1 hvacG_wp (by positivity) h1H_pos.le
      have habs_num : |(1 - occG P wprev) * (1 - occH P Qd w ρ wprev)| * |pG - pH| ≤
          |occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev| := by
        rw [← abs_mul, hnum]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos h1H_pos, abs_sub_comm]
          exact mul_le_of_le_one_left (abs_nonneg _) hvacH_wp.2
        · rw [abs_mul, abs_of_nonneg hoccH_wl_le1.1, abs_sub_comm]
          exact mul_le_of_le_one_left (abs_nonneg _) hoccH_wl_le1.2
      rw [abs_of_pos (mul_pos h1G_pos h1H_pos)] at habs_num
      have h1 : ((1 + lamc d) ^ 2)⁻¹ * |pG - pH| ≤
          |occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev| :=
        (mul_le_mul_of_nonneg_right hprod_lb (abs_nonneg _)).trans habs_num
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 + lamc d) ^ 2 by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
      exact h2
    refine hang_le.trans ?_
    rw [show Cocc * (|occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev|) =
      ((1 + lamc d) / (2 * Real.sqrt cmin)) * ((1 + lamc d) ^ 2 *
        (|occH P Qd w ρ wl - occG P wl| + |occH P Qd w ρ wprev - occG P wprev|)) by dsimp only [Cocc]; ring]
    exact mul_le_mul_of_nonneg_left hpGH_diff (by positivity)
  -- Final triangle inequality!
  have htri1 := abs_add_le (yG σ - descAng P (actG P) (P.S.erase wprev) wl wprev [])
    (descAng P (actG P) (P.S.erase wprev) wl wprev [] - yH σ)
  have htri2 := abs_add_le (descAng P (actG P) (P.S.erase wprev) wl wprev [] -
      descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev [])
    (descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev [] - yH σ)
  simp only [sub_add_sub_cancel] at htri1 htri2
  rw [abs_sub_comm (descAng P (actH P Qd w ρ) ((P.S \ pivSet P w).erase wprev) wl wprev []) (yH σ)] at htri2
  linarith

open Classical in
/-- **S₃ averaged branch bound** (`static.md:223–231`): average over `l ∈ [s, 2s)` of the depth-`l`
surviving branches. -/
lemma y12_S3_avg_bound (hd : 2 ≤ d) {mQ : ℕ} (Qd : AH.Quadrature d mQ) {t : ℕ} (w : Word d t)
    (hw : P.bareLiveP t w) (ρ : Fin t → Fin mQ) {a₀ δ b : ℝ} (hδ : 0 < δ) (hb1 : 1 < b)
    {i : Fin t} (hret : isRetained P w a₀ i)
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹)) :
    let k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    let a := scaleA k
    let s := scaleS δ k
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let yG := descAng P (actG P) (P.S.erase v) r v
    let yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
    let cmin := lamc d / ((1 + lamc d) ^ (d + 1) + lamc d)
    let Cocc := ((1 + lamc d) / (2 * Real.sqrt cmin)) * (1 + lamc d) ^ 2
    let S₃ : ℕ → Finset (List (Fin d)) := fun l =>
      (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
        (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ ¬ Stop2 P hd w i a σ)
    (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
      ∑ σ ∈ S₃ l, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      2 * am_A0 d * (LiVal P hd w i s) ^ (1 - b⁻¹) +
      Cocc * ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z| := by
  classical
  intro k a s r v yG yH cmin Cocc S₃
  have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hβ0 : 0 < 1 - b⁻¹ := by have : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb1; linarith
  have hβ1 : 1 - b⁻¹ ≤ 1 := by
    have hb0 : 0 ≤ b⁻¹ := by positivity
    linarith
  have hA0 : 0 < am_A0 d := cs_A0_pos hd
  have hCocc_nn : 0 ≤ Cocc := by dsimp only [Cocc, cmin]; have := lamc_pos hd; positivity
  -- Every `σ ∈ S₃ l` has `σ.length = l`, is unstopped, and satisfies `GoodPath P hd w i a σ`!
  have hS3_props : ∀ l ∈ Finset.Ico s (2 * s), ∀ σ ∈ S₃ l,
      σ.length = l ∧ (∀ τ, τ <+: σ → ¬ IsObs P hd w i τ) ∧ GoodPath P hd w i a σ := by
    intro l hl σ hσ
    have hσ_tree := (mem_filter.1 hσ).1
    have hns1 := (mem_filter.1 hσ).2.1
    have hns2 := (mem_filter.1 hσ).2.2
    have hlen : σ.length = l :=
      ((mem_filter.1 hσ_tree).2.1).resolve_left (fun h => h.elim hns1 hns2)
    have hun := stopTree_unstopped P hd Qd w ρ i a s l hσ_tree
    obtain ⟨-, -, -, -, vs, -, -, -, hsw, hnd, -, -, hvs, -, -, -, -⟩ :=
      unstopped_props P hd w hw hret.1 hun
    refine ⟨hlen, hun, vs, hsw, hnd, fun x hx => ⟨(hvs x hx).2, ?_⟩⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have hlen_vs := slotWalk_len P σ r v vs hsw
    have htk_pre : σ.take idx <+: σ := List.take_prefix idx σ
    have htk_nS2 : ¬ Stop2 P hd w i a (σ.take idx) := by
      by_cases heq : σ.take idx = σ
      · rwa [heq]
      · exact fun h => (mem_filter.1 hσ_tree).2.2 (σ.take idx) htk_pre heq (Or.inr h)
    have htk_un : ∀ τ, τ <+: σ.take idx → ¬ IsObs P hd w i τ := fun τ hτ => hun τ (hτ.trans htk_pre)
    obtain ⟨-, -, ux, -, vsx, -, -, -, hswx, -, -, hlastx, -, -, -, -, -⟩ :=
      unstopped_props P hd w hw hret.1 htk_un
    -- `vsx <+: vs` and `vsx.length = idx + 1`, so `ux = vs[idx]`!
    have hsw_pre : ∀ (α₁ β₁ : List (Fin d)) (r₁ p₁ : V) (l₁ l₂ : List V),
        slotWalk P r₁ p₁ α₁ = some l₁ → slotWalk P r₁ p₁ (α₁ ++ β₁) = some l₂ → l₁ <+: l₂ := by
      intro α₁; induction α₁ with
      | nil =>
        intro β₁ r₁ p₁ l₁ l₂ h1 h2
        simp only [slotWalk, Option.some.injEq] at h1; subst h1
        have hh := slotWalk_head P ([] ++ β₁) r₁ p₁ l₂ h2
        cases l₂ with | nil => simp at hh | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact ⟨rest, rfl⟩
      | cons k1 rest1 ih1 =>
        intro β₁ r₁ p₁ l₁ l₂ h1 h2
        simp only [List.cons_append, slotWalk] at h1 h2
        cases hs1 : P.slots r₁ (some p₁) k1 with
        | none => rw [hs1] at h1; simp at h1
        | some v1 =>
          rw [hs1] at h1 h2; dsimp only at h1 h2
          split_ifs at h1 with hv1; rw [if_pos hv1] at h2
          obtain ⟨l₁', hl₁', rfl⟩ := Option.map_eq_some_iff.1 h1
          obtain ⟨l₂', hl₂', rfl⟩ := Option.map_eq_some_iff.1 h2
          exact List.cons_prefix_cons.2 ⟨rfl, ih1 β₁ v1 r₁ l₁' l₂' hl₁' hl₂'⟩
    have hcat : σ.take idx ++ σ.drop idx = σ := List.take_append_drop idx σ
    obtain ⟨suf, hsuf⟩ := hsw_pre _ _ _ _ _ _ hswx (hcat.symm ▸ hsw)
    have hlenx : vsx.length = idx + 1 := by
      rw [slotWalk_len P _ _ _ _ hswx, List.length_take_of_le (by omega)]
    have hux_eq : ux = vs[idx] := Option.some.inj (by
      have h1 : vsx[idx]? = some ux := by rw [← hlastx, List.getLast?_eq_getElem?, hlenx]; simp
      have h2 : vs[idx]? = some ux := by rw [← hsuf, List.getElem?_append_left (by omega), h1]
      exact h2.symm.trans (List.getElem?_eq_getElem hidx))
    unfold Stop2 at htk_nS2; rw [hswx] at htk_nS2; dsimp only at htk_nS2
    rw [hlastx, hux_eq] at htk_nS2
    exact not_not.1 htk_nS2
  -- For each `l ∈ Ico s (2*s)`, reindex `σ ∈ S₃ l` over `γ : Fin l → Fin d` and apply `y12_S3_pt`!
  have hper_l : ∀ l ∈ Finset.Ico s (2 * s),
      ∑ σ ∈ S₃ l, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      2 * am_A0 d * ∑ γ : Fin l → Fin d,
        (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹)
        else 0) +
      Cocc * ∑ γ : Fin l → Fin d,
        if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P r v (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
               (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
          | none => 0
        else 0 := by
    intro l hl
    have hl1 : 1 ≤ l := by have := (Finset.mem_Ico.1 hl).1; omega
    let G_l : Finset (Fin l → Fin d) := univ.filter (fun γ => List.ofFn γ ∈ S₃ l)
    have himg : G_l.image List.ofFn = S₃ l := by
      ext σ; simp only [G_l, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨γ, hγ, rfl⟩; exact hγ
      · intro hσ
        have hlen := (hS3_props l hl σ hσ).1
        refine ⟨fun j : Fin l => σ[j.1]'(by omega), ?_, ?_⟩
        · have heq : List.ofFn (fun j : Fin l => σ[j.1]'(by omega)) = σ := by
            apply List.ext_getElem (by simp [hlen]); intro j h1 h2; simp
          rwa [heq]
        · apply List.ext_getElem (by simp [hlen]); intro j h1 h2; simp
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
    have hpt_γ : ∀ γ ∈ G_l,
        ((d : ℝ)⁻¹) ^ (List.ofFn γ).length * |yG (List.ofFn γ) - yH (List.ofFn γ)| ≤
        2 * am_A0 d * (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) +
        Cocc * (if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P r v (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
               (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
          | none => 0
        else 0) := by
      intro γ hγ
      have hσ := (mem_filter.1 hγ).2
      obtain ⟨hlen, hun, hgp⟩ := hS3_props l hl (List.ofFn γ) hσ
      have hne : List.ofFn γ ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨-, -, wl, wprev, vs, -, -, -, hsw, -, -, hlast, -, hprev, -, -, -⟩ :=
        unstopped_props P hd w hw hret.1 hun
      have hwp := hprev hne
      have hpt := y12_S3_pt P hd Qd w hw ρ hret.1 hb1 hpsh hne hun hsw hlast hwp
      have hsum_opt : ∀ x : V, ∑ z : V, (if some x = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z| =
          |occH P Qd w ρ x - occG P x| := fun x => by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hzx; rw [if_neg (fun h => hzx (Option.some.inj h).symm), zero_mul]
        · intro h; exact absurd (mem_univ x) h
      rw [if_pos hun, if_pos hgp, hsw]; dsimp only
      rw [hwp, hlast, hsum_opt wprev, hsum_opt wl, hlen]
      have hmul := mul_le_mul_of_nonneg_left hpt (show (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ l by positivity)
      linarith
    have hnn1 : ∀ γ : Fin l → Fin d, 0 ≤
        if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0 := fun γ => by
      split_ifs
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (remMass_nonneg P ..) _)
      · exact le_rfl
    have hnn2 : ∀ γ : Fin l → Fin d, 0 ≤
        if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P r v (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
               (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
          | none => 0
        else 0 := fun γ => by
      split_ifs
      · cases slotWalk P r v (List.ofFn γ) with
        | none => exact le_rfl
        | some vs =>
          exact mul_nonneg (by positivity) (add_nonneg
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by split_ifs <;> norm_num) (abs_nonneg _)))
      · exact le_rfl
    calc ∑ γ ∈ G_l, ((d : ℝ)⁻¹) ^ (List.ofFn γ).length * |yG (List.ofFn γ) - yH (List.ofFn γ)|
        ≤ ∑ γ ∈ G_l, (2 * am_A0 d * (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
              ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) +
            Cocc * (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P r v (List.ofFn γ) with
              | some vs => ((d : ℝ)⁻¹) ^ l *
                  ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
                   (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
              | none => 0
            else 0)) := Finset.sum_le_sum hpt_γ
      _ = 2 * am_A0 d * ∑ γ ∈ G_l, (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
              ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) +
          Cocc * ∑ γ ∈ G_l, (if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P r v (List.ofFn γ) with
              | some vs => ((d : ℝ)⁻¹) ^ l *
                  ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
                   (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
              | none => 0
            else 0) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ G_l) fun γ _ _ => hnn1 γ) (by positivity))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ G_l) fun γ _ _ => hnn2 γ) hCocc_nn)
  -- Average over `l ∈ Ico s (2*s)`!
  -- First, bound the `remMass` average via two applications of `rpow_jensen_subprob` (inner `γ`, outer `l`)!
  have hLi_avg : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹)
        else 0) ≤
      (LiVal P hd w i s) ^ (1 - b⁻¹) := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hinner : ∀ l ∈ Finset.Ico s (2 * s),
        ∑ γ : Fin l → Fin d, (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) ≤
        (∑ γ : Fin l → Fin d, if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
          ((d : ℝ)⁻¹) ^ l * remMass P r v (List.ofFn γ) else 0) ^ (1 - b⁻¹) := by
      intro l _
      have heq1 : ∑ γ : Fin l → Fin d, (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
            ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) =
          ∑ γ : Fin l → Fin d, ((d : ℝ)⁻¹) ^ l *
            (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then remMass P r v (List.ofFn γ) else 0) ^ (1 - b⁻¹) :=
        Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp [Real.zero_rpow hβ0.ne']
      have heq2 : ∑ γ : Fin l → Fin d, (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
            ((d : ℝ)⁻¹) ^ l * remMass P r v (List.ofFn γ) else 0) =
          ∑ γ : Fin l → Fin d, ((d : ℝ)⁻¹) ^ l *
            (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then remMass P r v (List.ofFn γ) else 0) :=
        Finset.sum_congr rfl fun γ _ => by split_ifs <;> simp
      rw [heq1, heq2]
      refine rpow_jensen_subprob univ hβ0 hβ1 (fun _ => ((d : ℝ)⁻¹) ^ l) _
        (fun _ _ => by positivity) ?_ (fun γ _ => by split_ifs; exact remMass_nonneg P ..; exact le_rfl)
      rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero l hd0)]
    have houter : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
          (∑ γ : Fin l → Fin d, if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
            ((d : ℝ)⁻¹) ^ l * remMass P r v (List.ofFn γ) else 0) ^ (1 - b⁻¹) ≤
        ((s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
          ∑ γ : Fin l → Fin d, if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
            ((d : ℝ)⁻¹) ^ l * remMass P r v (List.ofFn γ) else 0) ^ (1 - b⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine rpow_jensen_subprob (Finset.Ico s (2 * s)) hβ0 hβ1 (fun _ => (s : ℝ)⁻¹) _
        (fun _ _ => by positivity) ?_ (fun l _ => Finset.sum_nonneg fun γ _ => by
          split_ifs; exact mul_nonneg (by positivity) (remMass_nonneg P ..); exact le_rfl)
      rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul, mul_inv_cancel₀ hs0.ne']
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)).trans houter
  -- Second, identify the `occH - occG` average with `∑ z, branchW i z * |occH z - occG z|`!
  have hB_eq : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
        (if GoodPath P hd w i a (List.ofFn γ) then
          match slotWalk P r v (List.ofFn γ) with
          | some vs => ((d : ℝ)⁻¹) ^ l *
              ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
               (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
          | none => 0
        else 0) =
      ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z| := by
    have hbr_unfold : ∀ z : V, branchW P hd w a₀ δ i z =
        (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
          if GoodPath P hd w i a (List.ofFn γ) then
            match slotWalk P r v (List.ofFn γ) with
            | some vs => ((d : ℝ)⁻¹) ^ l *
                ((if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) +
                 (if vs.getLast? = some z then (1 : ℝ) else 0))
            | none => 0
          else 0 := fun z => by unfold branchW; rw [if_pos hret]
    simp_rw [hbr_unfold, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs
    · cases slotWalk P r v (List.ofFn γ) with
      | none => simp
      | some vs =>
        dsimp only
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    · simp
  calc (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ σ ∈ S₃ l, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|
      ≤ (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
          (2 * am_A0 d * ∑ γ : Fin l → Fin d,
              (if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
                ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) +
            Cocc * ∑ γ : Fin l → Fin d,
              if GoodPath P hd w i a (List.ofFn γ) then
                match slotWalk P r v (List.ofFn γ) with
                | some vs => ((d : ℝ)⁻¹) ^ l *
                    ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
                     (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
                | none => 0
              else 0) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_l) (by positivity)
    _ = 2 * am_A0 d * ((s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
            if (∀ τ, τ <+: List.ofFn γ → ¬ IsObs P hd w i τ) then
              ((d : ℝ)⁻¹) ^ l * (remMass P r v (List.ofFn γ)) ^ (1 - b⁻¹) else 0) +
        Cocc * ((s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), ∑ γ : Fin l → Fin d,
            if GoodPath P hd w i a (List.ofFn γ) then
              match slotWalk P r v (List.ofFn γ) with
              | some vs => ((d : ℝ)⁻¹) ^ l *
                  ((∑ z : V, (if vs[vs.length - 2]? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|) +
                   (∑ z : V, (if vs.getLast? = some z then (1 : ℝ) else 0) * |occH P Qd w ρ z - occG P z|))
              | none => 0
            else 0) := by
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ _ := by
        rw [hB_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left hLi_avg (by positivity)) le_rfl

/-- **[Y12]** (`static.md:207–234`): complete stopped comparison bound on `e_i = |yG [] - yH []|`
at any retained pivot `i` with `s_i ≤ m_i`. -/
theorem y12_bound (hd : 2 ≤ d) {b C_ag C_tc : ℝ} (hb1 : 1 < b) (hCag : 0 ≤ C_ag) (hCtc : 0 ≤ C_tc)
    (hag : ∀ (R : ℕ) (act u₁ u₂ : List (Fin d) → ℝ),
      SCAng.IsAngTree d R act u₁ → SCAng.IsAngTree d R act u₂ →
        |u₁ [] - u₂ []| ≤ C_ag / Real.sqrt (R + 1))
    (htc : ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C_tc / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹))
    {mQ : ℕ} (Qd : AH.Quadrature d mQ) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (ρ : Fin t → Fin mQ) {a₀ δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) (hδν : δ ≤ 2 * ν)
    {i : Fin t} (hret : isRetained P w a₀ i) :
    let k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    let a := scaleA k
    let s := scaleS δ k
    let m := scaleM ν k
    let K₁ := 4 + Nat.ceil (4 * C_tc ^ 2)
    let r := ordNbr P hd w i
    let v := AH.pivAt P w i
    let cmin := lamc d / ((1 + lamc d) ^ (d + 1) + lamc d)
    let Cocc := ((1 + lamc d) / (2 * Real.sqrt cmin)) * (1 + lamc d) ^ 2
    let C₁₂ := Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) *
      (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) + C_ag + 2 * am_A0 d + Cocc)
    |descAng P (actG P) (P.S.erase v) r v [] -
      descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v []| ≤
      C₁₂ * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) +
        a ^ ν * PiVal P hd w i a s +
        (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
        (LiVal P hd w i s) ^ (1 - b⁻¹) +
        ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|) := by
  classical
  intro k a s m K₁ r v cmin Cocc C₁₂
  set yG := descAng P (actG P) (P.S.erase v) r v
  set yH := descAng P (actHRest P Qd w ρ r) (P.S \ pivSet P w) r v
  have hs1 : 1 ≤ s := (scaleS_bounds hδ k).1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hm1 : 1 ≤ m := (scaleM_bounds hν k).1
  have ha0 : 0 < a := scaleA_pos k
  have ha1 : a ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
  have hsm : s ≤ m := by
    have hpow : a ^ (-δ) ≤ a ^ (-2 * ν) := by
      rw [Real.rpow_neg ha0.le, show (-2 * ν : ℝ) = -(2 * ν) by ring, Real.rpow_neg ha0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _) (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hδν)
    exact Nat.ceil_mono hpow
  have hord := ordNbr_spec P hd w hw hret.1
  have hrp : r ∉ pivSet P w := fun h => by
    obtain ⟨j, -, hj⟩ := mem_image.1 h
    dsimp only [r] at hj
    exact hord.2.2.2.1 (hj ▸ pivAt_mem_visitedB P w hw j)
  -- `1 / √(m + 1) ≤ a^ν` since `m ≥ a^{-2ν}`
  have hsqrt_m : 1 / Real.sqrt ((m : ℝ) + 1) ≤ a ^ ν := by
    have hm_ge : a ^ (-2 * ν) ≤ (m : ℝ) := (scaleM_bounds hν k).2.1
    have hsq : (a ^ (-ν)) ^ 2 ≤ (m : ℝ) + 1 := by
      have heq : (a ^ (-ν)) ^ 2 = a ^ (-2 * ν) := by
        rw [← Real.rpow_natCast (a ^ (-ν)) 2, ← Real.rpow_mul ha0.le]; congr 1; push_cast; ring
      linarith
    have hrt : a ^ (-ν) ≤ Real.sqrt ((m : ℝ) + 1) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg ha0.le (-ν))]; exact Real.sqrt_le_sqrt hsq
    calc 1 / Real.sqrt ((m : ℝ) + 1) ≤ 1 / a ^ (-ν) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos ha0 _) hrt
      _ = a ^ ν := by rw [Real.rpow_neg ha0.le, one_div, inv_inv]
  -- Smooth tree bound at each `l ∈ Ico s (2 * s)`
  let E := Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) + 1))
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have htree_l : ∀ l ∈ Finset.Ico s (2 * s),
      |yG [] - yH []| ≤ E * (
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
            (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
            (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ ¬ Stop2 P hd w i a σ),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|) := by
    intro l hl
    have hl_lt : l < 2 * s := (Finset.mem_Ico.1 hl).2
    let c : ℝ := 1 + (d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)
    have hc1 : 1 ≤ c := by
      dsimp only [c]
      have hpos : (0 : ℝ) ≤ (d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ) := by positivity
      linarith
    have hind := stopTree_induction hd l (StopRule P hd Qd w ρ i a s) (fun σ => |yG σ - yH σ|) hc1
      (fun _ => abs_nonneg _) (fun σ _ hns => by
        have hσ_un : ∀ τ, τ <+: σ → ¬ IsObs P hd w i τ := by
          intro τ hpre
          by_cases h0 : τ = []
          · subst h0; intro hobs; exact hobs.1 rfl
          · have hno := hns τ.dropLast ((List.dropLast_prefix τ).trans hpre)
            intro hobs; apply hno; left
            refine ⟨τ.getLast h0, Or.inl ?_⟩
            rwa [List.dropLast_append_getLast h0]
        have hno1 : ¬ Stop1 P hd Qd w ρ i s σ := fun h => hns σ (List.prefix_refl σ) (Or.inl h)
        have h1 : ∀ j : Fin d, |yG (σ ++ [j]) - am_y0 d| ≤ 1 / (s : ℝ) := fun j =>
          not_lt.1 fun hgt => hno1 ⟨j, Or.inr (Or.inl hgt)⟩
        have h2 : ∀ j : Fin d, |yH (σ ++ [j]) - am_y0 d| ≤ 1 / (s : ℝ) := fun j =>
          not_lt.1 fun hgt => hno1 ⟨j, Or.inr (Or.inr hgt)⟩
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hact⟩ :=
          unstopped_props P hd w hw hret.1 hσ_un
        have hrecG := (descAng_props P hd (actG P) (actG_nonneg P hd) (actG_le P hd)
          (erase_subset _ _) (mem_erase.2 ⟨(P.GS.ne_of_adj hord.2.2.2.2.1).symm, hord.2.2.1⟩)
          (notMem_erase _ _) hord.2.2.2.2.1.symm.1 σ).2.2.2
        have hrecH := (descAng_props P hd (actHRest P Qd w ρ r) (actHRest_nonneg P hd Qd w ρ r)
          (actHRest_le P hd Qd w ρ r) sdiff_subset (mem_sdiff.2 ⟨hord.2.2.1, hrp⟩)
          (fun h => (mem_sdiff.1 h).2 (mem_image.2 ⟨i, mem_univ _, rfl⟩))
          hord.2.2.2.2.1.symm.1 σ).2.2.2
        rw [(hact Qd ρ).1] at hrecG; rw [(hact Qd ρ).2] at hrecH
        dsimp only [yG, yH]
        rw [hrecG, hrecH]
        exact smooth_step hd hs1 _ _ h1 h2)
    -- `c ^ l ≤ E`
    have hc_le_E : c ^ l ≤ E := by
      have hexp1 : c ≤ Real.exp ((d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) := by
        dsimp only [c]; linarith [Real.add_one_le_exp ((d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ))]
      calc c ^ l ≤ Real.exp ((d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) ^ l :=
            pow_le_pow_left₀ (by linarith) hexp1 l
        _ = Real.exp ((l : ℝ) * ((d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ))) := by rw [← Real.exp_nat_mul]
        _ ≤ E := Real.exp_le_exp.2 (by
            have hl_r : (l : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hl_lt.le
            have hfrac : (l : ℝ) / (s : ℝ) ≤ 2 := (div_le_iff₀ hs0).2 hl_r
            have heq : (l : ℝ) * ((d : ℝ) * (2 * (d : ℝ) + 1) / (s : ℝ)) =
                ((l : ℝ) / (s : ℝ)) * ((d : ℝ) * (2 * (d : ℝ) + 1)) := by ring
            rw [heq]
            nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (2 * (d : ℝ) + 1) by positivity])
    -- Partition `StopTree` into `S₁, S₂, S₃`
    have hsplit : ∑ σ ∈ StopTree d (StopRule P hd Qd w ρ i a s) l, ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| =
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
            (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
            (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ ¬ Stop2 P hd w i a σ),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h1 : Stop1 P hd Qd w ρ i s σ <;> by_cases h2 : Stop2 P hd w i a σ <;> simp [h1, h2]
    refine hind.trans ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hc_le_E (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)))
  -- Average `htree_l` over `l ∈ Ico s (2 * s)` and substitute `y12_S1_bound`, `y12_S2_bound`, `y12_S3_avg_bound`!
  have havg_const : |yG [] - yH []| = (s : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico s (2 * s), |yG [] - yH []| := by
    rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  have hS1_avg : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) := by
    calc _ ≤ (s : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico s (2 * s),
            (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl =>
            y12_S1_bound P hd Qd w hw ρ hret.1 hs1 (Finset.mem_Ico.1 hl).2 hCtc htc) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  have hS2_avg : (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
        ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
            (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ),
          ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| ≤
      C_ag * (a ^ ν * PiVal P hd w i a s) + am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := by
    calc _ ≤ (s : ℝ)⁻¹ * ∑ _l ∈ Finset.Ico s (2 * s),
            ((C_ag / Real.sqrt (m + 1)) * PiVal P hd w i a s + am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl =>
            y12_S2_bound P hd Qd w hw ρ hret.1 hb1 hCag (Finset.mem_Ico.1 hl).2 hsm hag hpsh) (by positivity)
      _ = (C_ag / Real.sqrt (m + 1)) * PiVal P hd w i a s + am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * s - s = s by omega, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
      _ ≤ C_ag * (a ^ ν * PiVal P hd w i a s) + am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := by
          refine add_le_add ?_ le_rfl
          rw [div_eq_mul_inv, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hCag
          rw [← one_div]
          exact mul_le_mul_of_nonneg_right hsqrt_m (PiVal_nonneg P hd w i a s)
  have hS3_avg := y12_S3_avg_bound P hd Qd w hw ρ hδ hb1 hret hpsh
  dsimp only at hS3_avg
  have hmain : |yG [] - yH []| ≤ E * (
      (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2)) * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2)) +
      C_ag * (a ^ ν * PiVal P hd w i a s) +
      am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
      (2 * am_A0 d) * (LiVal P hd w i s) ^ (1 - b⁻¹) +
      Cocc * ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|) := by
    rw [havg_const]
    calc (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), |yG [] - yH []|
        ≤ (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s), E * (
            ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s),
              ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
            ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
                (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ),
              ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
            ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
                (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ ¬ Stop2 P hd w i a σ),
              ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum htree_l) (by positivity)
      _ = E * ((s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
              ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter (Stop1 P hd Qd w ρ i s),
                ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
            (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
              ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
                  (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ Stop2 P hd w i a σ),
                ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ| +
            (s : ℝ)⁻¹ * ∑ l ∈ Finset.Ico s (2 * s),
              ∑ σ ∈ (StopTree d (StopRule P hd Qd w ρ i a s) l).filter
                  (fun σ => ¬ Stop1 P hd Qd w ρ i s σ ∧ ¬ Stop2 P hd w i a σ),
                ((d : ℝ)⁻¹) ^ σ.length * |yG σ - yH σ|) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hE0
  -- Pull out `C_sum := A₀*(d + 4 d A₀²) + C_ag + 2 A₀ + Cocc`!
  set Csum := am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) + C_ag + 2 * am_A0 d + Cocc
  have hA0 := (cs_A0_pos hd).le
  have hCocc0 : 0 ≤ Cocc := by dsimp only [Cocc, cmin]; have := lamc_pos hd; positivity
  have hF1_nn : 0 ≤ (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) := mul_nonneg (by positivity) (Fih_nonneg P ..)
  have hPi_nn : 0 ≤ a ^ ν * PiVal P hd w i a s := mul_nonneg (Real.rpow_nonneg ha0.le _) (PiVal_nonneg P ..)
  have hF3_nn : 0 ≤ (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) := Real.rpow_nonneg (Fih_nonneg P ..) _
  have hLi_nn : 0 ≤ (LiVal P hd w i s) ^ (1 - b⁻¹) := Real.rpow_nonneg (LiVal_nonneg P ..) _
  have hB_nn : 0 ≤ ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z| :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (branchW_nonneg P ..) (abs_nonneg _)
  have hterm_pos : (0 : ℝ) ≤ am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) := by positivity
  have c1 : am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) ≤ Csum := by dsimp only [Csum]; linarith
  have c2 : C_ag ≤ Csum := by dsimp only [Csum]; linarith
  have c3 : am_A0 d ≤ Csum := by dsimp only [Csum]; linarith
  have c4 : 2 * am_A0 d ≤ Csum := by dsimp only [Csum]; linarith
  have c5 : Cocc ≤ Csum := by dsimp only [Csum]; linarith
  have hsum_le :
      (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2)) * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2)) +
      C_ag * (a ^ ν * PiVal P hd w i a s) +
      am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
      (2 * am_A0 d) * (LiVal P hd w i s) ^ (1 - b⁻¹) +
      Cocc * ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z| ≤
      Csum * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) +
        a ^ ν * PiVal P hd w i a s +
        (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
        (LiVal P hd w i s) ^ (1 - b⁻¹) +
        ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|) := by
    rw [mul_add Csum, mul_add Csum, mul_add Csum, mul_add Csum]
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right c1 hF1_nn)
      (mul_le_mul_of_nonneg_right c2 hPi_nn))
      (mul_le_mul_of_nonneg_right c3 hF3_nn))
      (mul_le_mul_of_nonneg_right c4 hLi_nn))
      (mul_le_mul_of_nonneg_right c5 hB_nn)
  calc |yG [] - yH []|
      ≤ E * ((am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2)) * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2)) +
          C_ag * (a ^ ν * PiVal P hd w i a s) +
          am_A0 d * (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
          (2 * am_A0 d) * (LiVal P hd w i s) ^ (1 - b⁻¹) +
          Cocc * ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|) := hmain
    _ ≤ E * (Csum * ((s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) +
          a ^ ν * PiVal P hd w i a s +
          (Fih P hd w i (3 * m)) ^ (1 - b⁻¹) +
          (LiVal P hd w i s) ^ (1 - b⁻¹) +
          ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|)) :=
        mul_le_mul_of_nonneg_left hsum_le hE0
    _ = C₁₂ * _ := by dsimp only [C₁₂, E, Csum]; ring

end y12_problem

end y12

/-! ## §10. Capped-squares, dyadic summation, and final assembly (`static.md:235–245`) -/

section assembly

/-- 6-term capped-squares bound (`static.md:235–236`). -/
lemma capped_sq_6 {y M C x₁ x₂ x₃ x₄ x₅ x₆ : ℝ}
    (hy0 : 0 ≤ y) (hyM : y ≤ M) (hC1 : 1 ≤ C)
    (_h1 : 0 ≤ x₁) (_h2 : 0 ≤ x₂) (_h3 : 0 ≤ x₃) (_h4 : 0 ≤ x₄) (_h5 : 0 ≤ x₅) (_h6 : 0 ≤ x₆)
    (hle : y ≤ C * (x₁ + x₂ + x₃ + x₄ + x₅ + x₆)) :
    y ^ 2 ≤ 6 * C ^ 2 * (min M x₁ ^ 2 + min M x₂ ^ 2 + min M x₃ ^ 2 +
      min M x₄ ^ 2 + min M x₅ ^ 2 + min M x₆ ^ 2) := by
  have hCsq : 1 ≤ 6 * C ^ 2 := by nlinarith
  have hM2 : y ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hy0 hyM 2
  by_cases hcap : M ≤ x₁ ∨ M ≤ x₂ ∨ M ≤ x₃ ∨ M ≤ x₄ ∨ M ≤ x₅ ∨ M ≤ x₆
  · have hge : M ^ 2 ≤ min M x₁ ^ 2 + min M x₂ ^ 2 + min M x₃ ^ 2 +
        min M x₄ ^ 2 + min M x₅ ^ 2 + min M x₆ ^ 2 := by
      rcases hcap with h | h | h | h | h | h
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₂), sq_nonneg (min M x₃),
          sq_nonneg (min M x₄), sq_nonneg (min M x₅), sq_nonneg (min M x₆)]
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₁), sq_nonneg (min M x₃),
          sq_nonneg (min M x₄), sq_nonneg (min M x₅), sq_nonneg (min M x₆)]
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₁), sq_nonneg (min M x₂),
          sq_nonneg (min M x₄), sq_nonneg (min M x₅), sq_nonneg (min M x₆)]
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₁), sq_nonneg (min M x₂),
          sq_nonneg (min M x₃), sq_nonneg (min M x₅), sq_nonneg (min M x₆)]
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₁), sq_nonneg (min M x₂),
          sq_nonneg (min M x₃), sq_nonneg (min M x₄), sq_nonneg (min M x₆)]
      · rw [min_eq_left h]; linarith [sq_nonneg (min M x₁), sq_nonneg (min M x₂),
          sq_nonneg (min M x₃), sq_nonneg (min M x₄), sq_nonneg (min M x₅)]
    nlinarith [sq_nonneg M]
  · push Not at hcap
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcap
    rw [min_eq_right c1.le, min_eq_right c2.le, min_eq_right c3.le,
        min_eq_right c4.le, min_eq_right c5.le, min_eq_right c6.le]
    have hsq1 : y ^ 2 ≤ C ^ 2 * (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) ^ 2 := by
      have := pow_le_pow_left₀ hy0 hle 2; rwa [mul_pow] at this
    have hcs : (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) ^ 2 ≤
        6 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2) := by
      nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
        sq_nonneg (x₁ - x₅), sq_nonneg (x₁ - x₆), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄),
        sq_nonneg (x₂ - x₅), sq_nonneg (x₂ - x₆), sq_nonneg (x₃ - x₄), sq_nonneg (x₃ - x₅),
        sq_nonneg (x₃ - x₆), sq_nonneg (x₄ - x₅), sq_nonneg (x₄ - x₆), sq_nonneg (x₅ - x₆)]
    nlinarith [sq_nonneg C]

lemma min_sq_le_mul {M x : ℝ} (hM : 0 ≤ M) (hx : 0 ≤ x) : min M x ^ 2 ≤ M * x := by
  rcases le_total M x with h | h
  · rw [min_eq_left h, sq]; nlinarith
  · rw [min_eq_right h, sq]; nlinarith

lemma min_sq_rpow {M z β : ℝ} (hM : 0 < M) (hz : 0 ≤ z) (hβ0 : 0 < β) (hβhalf : 1 / 2 < β) :
    min M (z ^ β) ^ 2 ≤ M ^ (2 - β⁻¹) * z := by
  have hu_lt2 : β⁻¹ < 2 := by
    rw [inv_lt_iff_one_lt_mul₀' hβ0]; linarith
  have h2u : 0 < 2 - β⁻¹ := by linarith
  have hinv_eq : (z ^ β) ^ β⁻¹ = z := by
    rw [← Real.rpow_mul hz, mul_inv_cancel₀ hβ0.ne', Real.rpow_one]
  rcases le_or_gt (z ^ β) M with hle | hlt
  · rw [min_eq_right hle]
    rcases eq_or_lt_of_le hz with rfl | hzpos
    · rw [Real.zero_rpow hβ0.ne']; simp
    · have hzβ_pos : 0 < z ^ β := Real.rpow_pos_of_pos hzpos β
      have hdecomp : (z ^ β) ^ 2 = (z ^ β) ^ (2 - β⁻¹) * (z ^ β) ^ β⁻¹ := by
        rw [← Real.rpow_add hzβ_pos, sub_add_cancel, Real.rpow_two]
      rw [hdecomp, hinv_eq]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hzβ_pos.le hle h2u.le) hz
  · rw [min_eq_left hlt.le]
    have hdecomp : M ^ 2 = M ^ (2 - β⁻¹) * M ^ β⁻¹ := by
      rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_two]
    rw [hdecomp]
    have hMu : M ^ β⁻¹ ≤ z := by
      rw [← hinv_eq]
      exact Real.rpow_le_rpow hM.le hlt.le (by positivity)
    exact mul_le_mul_of_nonneg_left hMu (Real.rpow_nonneg hM.le _)

/-- Choice of small bias threshold `a₀(κ) ∈ (0, 1/2]` absorbing `8 d (d + 1) d^{-s} / s ≤ κ a²`
(`static.md:247`). -/
lemma exists_a0_of_kappa {d : ℕ} (hd : 2 ≤ d) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧
      ∀ k : ℕ, scaleA k < a₀ →
        8 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ (scaleS δ k) / (scaleS δ k : ℝ) ≤
          κ * (scaleA k) ^ 2 := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  set L : ℝ := Real.log (d : ℝ) with hL_def
  have hL0 : 0 < L := Real.log_pos hd1
  set N : ℕ := Nat.ceil (3 / δ) + 1 with hN_def
  have hN_ge : 3 ≤ δ * (N : ℝ) := by
    have h1 : 3 / δ ≤ (N : ℝ) := by
      have := Nat.le_ceil (3 / δ); rw [hN_def]; push_cast; linarith
    have := (div_le_iff₀ hδ).1 h1; linarith
  set M : ℝ := 8 * (d : ℝ) * ((d : ℝ) + 1) * (N.factorial : ℝ) / L ^ N with hM_def
  have hM0 : 0 < M := by
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    rw [hM_def]; positivity
  refine ⟨min (1 / 2) (κ / M), lt_min (by norm_num) (div_pos hκ hM0), min_le_left _ _, ?_⟩
  intro k ha_lt
  set a := scaleA k
  set s := scaleS δ k
  have ha0 : 0 < a := scaleA_pos k
  have ha1 : a ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
  obtain ⟨hs1, hsa, -⟩ := scaleS_bounds hδ k
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hexp : ((s : ℝ) * L) ^ N / (N.factorial : ℝ) ≤ (d : ℝ) ^ s := by
    have h1 := Real.pow_div_factorial_le_exp ((s : ℝ) * L) (by positivity) N
    have h2 : Real.exp ((s : ℝ) * L) = (d : ℝ) ^ s := by
      rw [Real.exp_nat_mul, Real.exp_log hd0]
    rwa [h2] at h1
  have hds_inv : ((d : ℝ)⁻¹) ^ s ≤ (N.factorial : ℝ) / L ^ N * ((s : ℝ)⁻¹) ^ N := by
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hds_pos : (0 : ℝ) < (d : ℝ) ^ s := by positivity
    have hsL_pos : (0 : ℝ) < ((s : ℝ) * L) ^ N := by positivity
    rw [inv_pow]
    have h1 : ((s : ℝ) * L) ^ N ≤ (N.factorial : ℝ) * (d : ℝ) ^ s := by
      rw [div_le_iff₀ hfac] at hexp; linarith
    have h2 : ((d : ℝ) ^ s)⁻¹ ≤ (N.factorial : ℝ) / ((s : ℝ) * L) ^ N := by
      rw [le_div_iff₀ hsL_pos, inv_mul_le_iff₀ hds_pos]; linarith
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, inv_pow]; field_simp [hs0.ne', hL0.ne']
  have hs_inv_le : (s : ℝ)⁻¹ ≤ a ^ δ := by
    have h1 : (s : ℝ)⁻¹ ≤ (a ^ (-δ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos ha0 _) hsa
    rwa [Real.rpow_neg ha0.le, inv_inv] at h1
  have hpow_le : ((s : ℝ)⁻¹) ^ N ≤ a ^ 3 := by
    calc ((s : ℝ)⁻¹) ^ N ≤ (a ^ δ) ^ N := pow_le_pow_left₀ (by positivity) hs_inv_le N
      _ = a ^ (δ * (N : ℝ)) := by rw [← Real.rpow_natCast (a ^ δ) N, ← Real.rpow_mul ha0.le]
      _ ≤ a ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hN_ge
      _ = a ^ (3 : ℕ) := by norm_cast
  have hdiv_s : 8 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s / (s : ℝ) ≤
      8 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s :=
    div_le_self (by positivity) (by exact_mod_cast hs1)
  have hMa : M * a ≤ κ := by
    have ha_kM : a ≤ κ / M := (ha_lt.le).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left ha_kM hM0.le
    rwa [mul_div_cancel₀ _ hM0.ne'] at this
  calc 8 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s / (s : ℝ)
      ≤ 8 * (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ)⁻¹) ^ s := hdiv_s
    _ ≤ 8 * (d : ℝ) * ((d : ℝ) + 1) * ((N.factorial : ℝ) / L ^ N * ((s : ℝ)⁻¹) ^ N) :=
        mul_le_mul_of_nonneg_left hds_inv (by positivity)
    _ = M * ((s : ℝ)⁻¹) ^ N := by rw [hM_def]; ring
    _ ≤ M * a ^ 3 := mul_le_mul_of_nonneg_left hpow_le hM0.le
    _ = (M * a) * a ^ 2 := by ring
    _ ≤ κ * a ^ 2 := mul_le_mul_of_nonneg_right hMa (sq_nonneg a)

lemma geom_weight_sum_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : Finset ℕ) :
    ∑ k ∈ K, (1 - r) * r ^ k ≤ 1 := by
  let M := K.sup id + 1
  have hsub : K ⊆ Finset.range M := fun k hk =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  calc ∑ k ∈ K, (1 - r) * r ^ k
      ≤ ∑ k ∈ Finset.range M, (1 - r) * r ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by linarith) (by positivity)
    _ = (1 - r) * ∑ k ∈ Finset.range M, r ^ k := by rw [← Finset.mul_sum]
    _ = (1 - r) * ((r ^ M - 1) / (r - 1)) := by rw [geom_sum_eq (ne_of_lt hr1)]
    _ = 1 - r ^ M := by
          have hrne : r - 1 ≠ 0 := sub_ne_zero.2 hr1.ne
          rw [show (1 - r) * ((r ^ M - 1) / (r - 1)) = ((r - 1) * (1 - r ^ M)) / (r - 1) by ring,
            mul_div_cancel_left₀ _ hrne]
    _ ≤ 1 := by linarith [pow_nonneg hr0.le M]

lemma scaleA_rpow_le_r_pow {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (scaleA k) ^ (ν / 4) ≤ ((1 / 2 : ℝ) ^ (ν / 4)) ^ k := by
  have h1 : scaleA k ≤ (1 / 2 : ℝ) ^ k := by
    unfold scaleA; rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  calc (scaleA k) ^ (ν / 4) ≤ ((1 / 2 : ℝ) ^ k) ^ (ν / 4) :=
        Real.rpow_le_rpow (scaleA_pos k).le h1 (by positivity)
    _ = ((1 / 2 : ℝ) ^ (ν / 4)) ^ k := by
        rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (ν / 4)) k, ← Real.rpow_mul (by norm_num), mul_comm]

lemma unifRem_curVal_shift_avg {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) {M : ℝ}
    (hM : UnifRem P.bareLiveP (SCClkRows.curVal P f) M) {L : ℕ} (hL : 1 ≤ L) :
    UnifRem P.bareLiveP
      (fun t w => (L : ℝ)⁻¹ * ∑ q ∈ Finset.range L, condE (SCClkRows.curVal P f) q t w) M := by
  classical
  have hcur_nn : ∀ t w, 0 ≤ SCClkRows.curVal P f t w := fun t w => by
    unfold SCClkRows.curVal; cases P.bareRun w <;> [exact le_rfl; exact hf _]
  have hcur_eq : (fun t' w' => if P.bareLiveP t' w' then SCClkRows.curVal P f t' w' else 0) =
      SCClkRows.curVal P f := by
    funext t' w'
    unfold DirectedProblem.bareLiveP SCClkRows.curVal
    cases P.bareRun w' <;> simp
  have havg := unifRem_avg_fin (Finset.range L) (Finset.nonempty_range_iff.2 (by omega))
    (a := fun q t w => condE (SCClkRows.curVal P f) q t w)
    (fun q _ => by
      have hsh := unifRem_shift hd P.bareLive_closed hcur_nn hM q
      rwa [hcur_eq] at hsh)
  simpa only [Finset.card_range] using havg

/-- Normalized unit-norm charge from `UnifRem P.bareLiveP e M` (`0 < M`). -/
lemma norm_charge_of_unifRem {V : Type*} [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)
    (e : Fn d) (he : ∀ t w, 0 ≤ e t w) {M : ℝ} (hM0 : 0 < M) (hM : UnifRem P.bareLiveP e M)
    (t n : ℕ) :
    let Z : Word d t → ℝ := fun w => 1 + cumSum P.bareLiveP (fun t' w' => M⁻¹ * e t' w') t w
    (∀ w, 0 ≤ Z w) ∧
      (∀ w, 1 ≤ Z w) ∧
      (∀ w, cumSum P.bareLiveP e t w ≤ M * Z w) ∧
      ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Z w) ≤
        (2 * (n : ℝ) + 2) ^ (1 + 1 / (2 * Real.log 2)) := by
  intro Z
  have he' : ∀ t' w', 0 ≤ M⁻¹ * e t' w' := fun t' w' => mul_nonneg (by positivity) (he t' w')
  have hM' : UnifRem P.bareLiveP (fun t' w' => M⁻¹ * e t' w') 1 := by
    have h1 := unifRem_smul (show (0 : ℝ) ≤ M⁻¹ by positivity) hM
    rwa [inv_mul_cancel₀ hM0.ne'] at h1
  have hch := SCForest.isCharge_of_unifRem P _ he' zero_lt_one hM' t n
  have hsc : ∀ k (w : Word d k),
      cumSum P.bareLiveP (fun t' w' => M⁻¹ * e t' w') k w = M⁻¹ * cumSum P.bareLiveP e k w := by
    intro k
    induction k with
    | zero => intro w; simp [cumSum]
    | succ k ih =>
      intro w; simp only [cumSum, ih]
      split_ifs <;> ring
  refine ⟨fun w => le_trans zero_le_one (hch.1 w), hch.1, fun w => ?_, ?_⟩
  · dsimp only [Z]; rw [hsc t w]
    have hcs_nn : 0 ≤ cumSum P.bareLiveP e t w := by
      have := hch.1 w; dsimp only [Z] at this; rw [hsc t w] at this
      have h1 : 0 ≤ M⁻¹ * cumSum P.bareLiveP e t w := by linarith
      have := mul_nonneg hM0.le h1
      rwa [← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul] at this
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul]
    linarith
  · simpa only [mul_one] using hch.2

private lemma add_sq_le_two_sq {x y : ℝ} : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

private lemma combine_Y0_terms {Y E Big Ret z2 z3 z4 z5 z6 z7 z8 y2 a c d0 bsum z : ℝ}
    (hsplit : Y ≤ E + Big + Ret)
    (he : E ≤ z2 + z3)
    (hbig : Big ≤ a * y2)
    (hret : Ret ≤ z5 + z6 + z7 + z8 + c * y2 + d0 + bsum)
    (hz4 : (a + c) * y2 ≤ z4)
    (hz28 : z2 + z3 + z4 + z5 + z6 + z7 + z8 ≤ z) :
    Y ≤ z + d0 + bsum := by
  rw [add_mul] at hz4
  linarith

private lemma combine_final_CT {Y z d0 bsum c1 c2 CT : ℝ}
    (hY : Y ≤ z + c1 + c2) (h1 : z ≤ CT * z) (h2 : c1 ≤ CT * d0) (h3 : c2 ≤ CT * bsum) :
    Y ≤ CT * (d0 + z + bsum) := by
  rw [mul_add, mul_add]
  linarith

/-- Pointwise capped-squares bound at a retained pivot `i` (`static.md:235–238`), combining
(Y8), (Y12), and `abs_add_le_two_Tpow`. -/
private lemma retained_pt_bound {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (hd : 2 ≤ d)
    {b C_ag C_tc : ℝ} (hb1 : 1 < b) (hCag0 : 0 ≤ C_ag) (hCtc0 : 0 ≤ C_tc)
    (hag : ∀ (R : ℕ) (act u₁ u₂ : List (Fin d) → ℝ),
      SCAng.IsAngTree d R act u₁ → SCAng.IsAngTree d R act u₂ →
        |u₁ [] - u₂ []| ≤ C_ag / Real.sqrt (R + 1))
    (htc : ∀ (R : ℕ) (y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C_tc / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length))
    (hpsh : ∀ (R : ℕ) (act y : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      SCAng.PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ act γ ∧ act γ ≤ lamc d) →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = SCRP.angA (act γ) (fun k => y (γ ++ [k]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → 0 ≤ y γ ∧ y γ ≤ am_A0 d) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        ∑ σ ∈ S, SCAng.pathW (SCRP.angDer y) σ ≤ (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) ^ (1 - b⁻¹))
    {m : ℕ} (Qd : AH.Quadrature d m) {t : ℕ} (w : Word d t) (hw : P.bareLiveP t w)
    (ρ : Fin t → Fin m) {αmin a₀ δ ν η : ℝ} (hαmin : 0 < αmin)
    (hαle : ∀ i : Fin t, αmin ≤ oddsF d (priAt Qd ρ i))
    (ha₀_half : a₀ ≤ 1 / 2) (hδ0 : 0 < δ) (hν0 : 0 < ν) (hδν : δ ≤ 2 * ν)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hβ0 : 0 < 1 - b⁻¹) (hβ_half : 1 / 2 < 1 - b⁻¹) (hu_ge : 3 / 2 ≤ (1 - b⁻¹)⁻¹)
    {i : Fin t} (hret : isRetained P w a₀ i) :
    let K₁ := 4 + Nat.ceil (4 * C_tc ^ 2)
    let cmin := lamc d / ((1 + lamc d) ^ (d + 1) + lamc d)
    let Cocc := ((1 + lamc d) / (2 * Real.sqrt cmin)) * (1 + lamc d) ^ 2
    let C₁₂ := Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) *
      (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) + C_ag + 2 * am_A0 d + Cocc)
    let C_comb := (4 + 2 / αmin) * max 1 C₁₂
    let k := scaleK |AH.biasAt P (AH.pivAt P w i)|
    let a := scaleA k
    let s := scaleS δ k
    let m_k := scaleM ν k
    AH.biasAt P (AH.pivAt P w i) ^ 2 ≤
      6 * C_comb ^ 2 * (
        2 * a * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) +
        2 * a ^ (1 + ν) * PiVal P hd w i a s +
        2 * a ^ (2 - (1 - b⁻¹)⁻¹) * Fih P hd w i (3 * m_k) +
        2 * a ^ (2 - (1 - b⁻¹)⁻¹) * LiVal P hd w i s +
        2 * |AH.biasAt P (AH.pivAt P w i)| *
          ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z| +
        (8 * y2Cost P η (AH.pivAt P w i) +
          2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2)) := by
  intro K₁ cmin Cocc C₁₂ C_comb k a s m_k
  set β : ℝ := 1 - b⁻¹
  set u : ℝ := β⁻¹
  set C₈ : ℝ := 4 + 2 / αmin
  have hC₈_ge1 : 1 ≤ C₈ := by dsimp only [C₈]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hαmin]
  have hCcomb_ge1 : 1 ≤ C_comb := one_le_mul_of_one_le_of_one_le hC₈_ge1 (le_max_left _ _)
  have hspec := scaleK_spec hret.2.1 (lt_of_lt_of_le hret.2.2 ha₀_half)
  have ha0 : 0 < a := scaleA_pos k
  have hord := ordNbr_spec P hd w hw hret.1
  have hy8 := y8_pointwise P hd Qd w hw ρ hret.1 hord.1 hord.2.1 hord.2.2.1 hord.2.2.2.1
    hord.2.2.2.2.1 hαmin (hαle i)
  dsimp only at hy8
  have hy12 := y12_bound P hd hb1 hCag0 hCtc0 hag htc hpsh Qd w hw ρ hδ0 hν0 hδν hret
  dsimp only at hy12
  set x₁ := (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2)
  set x₂ := a ^ ν * PiVal P hd w i a s
  set x₃ := (Fih P hd w i (3 * m_k)) ^ β
  set x₄ := (LiVal P hd w i s) ^ β
  set x₅ := ∑ z : V, branchW P hd w a₀ δ i z * |occH P Qd w ρ z - occG P z|
  set x₆ := |AH.biasAt P (ordNbr P hd w i) + AH.biasAt P (AH.pivAt P w i)| +
    |occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)|
  have hx1 : 0 ≤ x₁ := mul_nonneg (by positivity) (Fih_nonneg P ..)
  have hx2 : 0 ≤ x₂ := mul_nonneg (Real.rpow_nonneg ha0.le _) (PiVal_nonneg P ..)
  have hx3 : 0 ≤ x₃ := Real.rpow_nonneg (Fih_nonneg P ..) _
  have hx4 : 0 ≤ x₄ := Real.rpow_nonneg (LiVal_nonneg P ..) _
  have hx5 : 0 ≤ x₅ := Finset.sum_nonneg fun _ _ => mul_nonneg (branchW_nonneg P ..) (abs_nonneg _)
  have hx6 : 0 ≤ x₆ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcomb : |AH.biasAt P (AH.pivAt P w i)| ≤ C_comb * (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) := by
    have hC₁₂_le : C₁₂ ≤ max 1 C₁₂ := le_max_right _ _
    have h1_le : (1 : ℝ) ≤ max 1 C₁₂ := le_max_left _ _
    have hsum5_nn : 0 ≤ x₁ + x₂ + x₃ + x₄ + x₅ := by linarith only [hx1, hx2, hx3, hx4, hx5]
    have he_le : |descAng P (actG P) (P.S.erase (AH.pivAt P w i)) (ordNbr P hd w i) (AH.pivAt P w i) [] -
        descAng P (actHRest P Qd w ρ (ordNbr P hd w i)) (P.S \ pivSet P w) (ordNbr P hd w i) (AH.pivAt P w i) []| ≤
        max 1 C₁₂ * (x₁ + x₂ + x₃ + x₄ + x₅) :=
      hy12.trans (mul_le_mul_of_nonneg_right hC₁₂_le hsum5_nn)
    have hC8_nn : 0 ≤ C₈ := le_trans zero_le_one hC₈_ge1
    calc |AH.biasAt P (AH.pivAt P w i)|
        ≤ C₈ * (|descAng P (actG P) (P.S.erase (AH.pivAt P w i)) (ordNbr P hd w i) (AH.pivAt P w i) [] -
            descAng P (actHRest P Qd w ρ (ordNbr P hd w i)) (P.S \ pivSet P w) (ordNbr P hd w i) (AH.pivAt P w i) []| + x₆) := hy8
      _ ≤ C₈ * (max 1 C₁₂ * (x₁ + x₂ + x₃ + x₄ + x₅) + max 1 C₁₂ * x₆) :=
          mul_le_mul_of_nonneg_left (add_le_add he_le (le_mul_of_one_le_left hx6 h1_le)) hC8_nn
      _ = C_comb * (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) := by dsimp only [C_comb, C₈]; ring
  have hcap := capped_sq_6 (abs_nonneg _) hspec.2.le hCcomb_ge1 hx1 hx2 hx3 hx4 hx5 hx6 hcomb
  rw [sq_abs] at hcap
  have ht1 : min (2 * a) x₁ ^ 2 ≤ 2 * a * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) := by
    simpa only [x₁, mul_assoc] using min_sq_le_mul (by positivity : 0 ≤ 2 * a) hx1
  have ht2 : min (2 * a) x₂ ^ 2 ≤ 2 * a ^ (1 + ν) * PiVal P hd w i a s := by
    have h1 := min_sq_le_mul (by positivity : 0 ≤ 2 * a) hx2
    refine h1.trans (le_of_eq ?_)
    dsimp only [x₂]; rw [Real.rpow_add ha0, Real.rpow_one]; ring
  have h2rpow : (2 * a) ^ (2 - u) ≤ 2 * a ^ (2 - u) := by
    rw [Real.mul_rpow (by norm_num) ha0.le]
    have h2le : (2 : ℝ) ^ (2 - u) ≤ 2 := by
      calc (2 : ℝ) ^ (2 - u) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hu_ge])
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg ha0.le _)
  have ht3 : min (2 * a) x₃ ^ 2 ≤ 2 * a ^ (2 - u) * Fih P hd w i (3 * m_k) :=
    (min_sq_rpow (by positivity) (Fih_nonneg P ..) hβ0 hβ_half).trans
      (mul_le_mul_of_nonneg_right h2rpow (Fih_nonneg P ..))
  have ht4 : min (2 * a) x₄ ^ 2 ≤ 2 * a ^ (2 - u) * LiVal P hd w i s :=
    (min_sq_rpow (by positivity) (LiVal_nonneg P ..) hβ0 hβ_half).trans
      (mul_le_mul_of_nonneg_right h2rpow (LiVal_nonneg P ..))
  have ht5 : min (2 * a) x₅ ^ 2 ≤ 2 * |AH.biasAt P (AH.pivAt P w i)| * x₅ := by
    refine (min_sq_le_mul (by positivity : 0 ≤ 2 * a) hx5).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hspec.1]) hx5
  have ht6 : min (2 * a) x₆ ^ 2 ≤ 8 * y2Cost P η (AH.pivAt P w i) +
      2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2 := by
    have h1 : min (2 * a) x₆ ^ 2 ≤ x₆ ^ 2 :=
      pow_le_pow_left₀ (le_min (by positivity) hx6) (min_le_right _ _) 2
    have h2 : x₆ ^ 2 ≤ 2 * |AH.biasAt P (ordNbr P hd w i) + AH.biasAt P (AH.pivAt P w i)| ^ 2 +
        2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2 := by
      dsimp only [x₆]
      rw [← sq_abs (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ))]
      exact add_sq_le_two_sq
    have h3 : |AH.biasAt P (ordNbr P hd w i) + AH.biasAt P (AH.pivAt P w i)| ^ 2 ≤
        4 * y2Cost P η (AH.pivAt P w i) := by
      have hT := abs_add_le_two_Tpow hη0 hη1 (biasAt_abs_le_one P hd (ordNbr P hd w i))
        (biasAt_abs_le_one P hd (AH.pivAt P w i))
      have hsqT : |AH.biasAt P (ordNbr P hd w i) + AH.biasAt P (AH.pivAt P w i)| ^ 2 ≤
          4 * (Tpow η (AH.biasAt P (ordNbr P hd w i)) + Tpow η (AH.biasAt P (AH.pivAt P w i))) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hT 2
        rw [mul_pow, sq_abs] at h
        norm_num at h
        rw [sq_abs]
        exact h
      have hmem_nbr : ordNbr P hd w i ∈ P.GS.neighborFinset (AH.pivAt P w i) :=
        (P.GS.mem_neighborFinset _ _).2 hord.2.2.2.2.1
      have hle_y2 : (Tpow η (AH.biasAt P (ordNbr P hd w i)) + Tpow η (AH.biasAt P (AH.pivAt P w i))) ^ 2 ≤
          y2Cost P η (AH.pivAt P w i) := by
        unfold y2Cost
        have hsingle := Finset.single_le_sum
          (f := fun u => (Tpow η (AH.biasAt P u) + Tpow η (AH.biasAt P (AH.pivAt P w i))) ^ 2)
          (fun _ _ => sq_nonneg _) hmem_nbr
        exact hsingle.trans (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) 3))
      exact hsqT.trans (mul_le_mul_of_nonneg_left hle_y2 (by norm_num))
    linarith only [h1, h2, h3]
  refine hcap.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5) ht6

set_option maxHeartbeats 600000 in
/-- Main proof of `TransportStmt d` from `Y2Stmt d`. -/
theorem transport_main {d : ℕ} (hd : 2 ≤ d) (H_y2 : Y2Stmt d) : TransportStmt d := by
  classical
  intro m Qd
  -- `0 < m` follows from `Qd.exact 0`
  have hm_pos : 0 < m := by
    by_contra hm0; push Not at hm0
    have h0 : m = 0 := by omega
    subst h0
    have he := Qd.exact 0 (Nat.zero_le _)
    simp at he
  -- Step 1: Universal exponents and constants depending ONLY on `(d, m, Qd)` (BEFORE `κ`)!
  let αset := (univ : Finset (Fin m)).image (fun j => oddsF d (Qd.node j))
  have hα_ne : αset.Nonempty := Finset.image_nonempty.2 ⟨⟨0, hm_pos⟩, mem_univ _⟩
  set αmin : ℝ := αset.min' hα_ne
  have hαmin : 0 < αmin := by
    obtain ⟨j₀, -, hj₀⟩ := mem_image.1 (Finset.min'_mem αset hα_ne)
    dsimp only [αmin]
    rw [← hj₀]
    exact oddsF_pos hd (Qd.node_mem j₀).1.le (Qd.node_mem j₀).2
  have hαle : ∀ {t : ℕ} (ρ : Fin t → Fin m) (i : Fin t), αmin ≤ oddsF d (priAt Qd ρ i) :=
    fun ρ i => Finset.min'_le αset _ (mem_image.2 ⟨ρ (Fin.rev i), mem_univ _, rfl⟩)
  -- PSH, agreement, tree-comparison, Green-aux, and Y2 constants
  obtain ⟨ρ_psh, hρ_gt2, hpsh_all⟩ := SCHeat.N.psh_angTree hd
  obtain ⟨C_ag, hCag0, hag⟩ := SCAng.critSSMGen_agree hd
  obtain ⟨C_tc, hCtc0, htc⟩ := SCAng.critSSMGen_tc_full hd
  obtain ⟨Cga, hCga0, hga_all⟩ := SCGreen.greenAux_bundle hd
  set b : ℝ := min ((2 + ρ_psh) / 2) 3
  have hb_gt2 : 2 < b := lt_min (by linarith) (by norm_num)
  have hb_le3 : b ≤ 3 := min_le_right _ _
  have hb_leρ : b ≤ ρ_psh := (min_le_left _ _).trans (by linarith)
  have hb1 : 1 < b := by linarith
  have hpsh := hpsh_all b hb1.le hb_leρ
  set β : ℝ := 1 - b⁻¹
  have hβ_half : 1 / 2 < β := by
    have : b⁻¹ < 1 / 2 := by rw [inv_lt_iff_one_lt_mul₀' (by linarith : 0 < b)]; linarith
    dsimp only [β]; linarith
  have hβ_le : β ≤ 2 / 3 := by
    have : 1 / 3 ≤ b⁻¹ := by rw [le_inv_comm₀ (by norm_num) (by linarith : 0 < b)]; linarith
    dsimp only [β]; linarith
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := by linarith
  set u : ℝ := β⁻¹
  have hu_ge : 3 / 2 ≤ u := by
    dsimp only [u]; rw [le_inv_comm₀ (by norm_num) hβ0]; linarith
  have hu_lt2 : u < 2 := by
    dsimp only [u]; rw [inv_lt_iff_one_lt_mul₀' hβ0]; linarith
  set ν : ℝ := (2 - u) / 4
  have hν0 : 0 < ν := by dsimp only [ν]; linarith
  have hν_le : ν ≤ 1 / 8 := by dsimp only [ν]; linarith
  set η : ℝ := 1 - ν / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η < 1 := by dsimp only [η]; linarith
  set δ : ℝ := ν / 8
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ12 : δ ≤ 1 / 12 := by dsimp only [δ]; linarith
  have hδν : δ ≤ 2 * ν := by dsimp only [δ]; linarith
  obtain ⟨C_y2, hCy2_0, hy2_all⟩ := H_y2 η hη0 hη1
  set M_y2 : ℝ := max 1 C_y2
  have hMy2_pos : 0 < M_y2 := lt_of_lt_of_le one_pos (le_max_left _ _)
  set Bga : ℝ := max 1 Cga
  have hBga_pos : 0 < Bga := lt_of_lt_of_le one_pos (le_max_left _ _)
  set M_gCyc : ℝ := 4 * Bga ^ 2
  have hMgCyc_pos : 0 < M_gCyc := by positivity
  set K₁ : ℕ := 4 + Nat.ceil (4 * C_tc ^ 2)
  set cmin : ℝ := lamc d / ((1 + lamc d) ^ (d + 1) + lamc d)
  set Cocc : ℝ := ((1 + lamc d) / (2 * Real.sqrt cmin)) * (1 + lamc d) ^ 2
  set C₁₂ : ℝ := Real.exp (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) *
    (am_A0 d * ((d : ℝ) + 4 * (d : ℝ) * am_A0 d ^ 2) + C_ag + 2 * am_A0 d + Cocc)
  set C₈ : ℝ := 4 + 2 / αmin
  have hC₈_ge1 : 1 ≤ C₈ := by dsimp only [C₈]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hαmin]
  set C_comb : ℝ := C₈ * max 1 C₁₂
  have hCcomb_ge1 : 1 ≤ C_comb := by
    dsimp only [C_comb]; exact one_le_mul_of_one_le_of_one_le hC₈_ge1 (le_max_left _ _)
  have hCcomb_nn : 0 ≤ C_comb := le_trans zero_le_one hCcomb_ge1
  set CT : ℝ := max 8 (12 * C_comb ^ 2)
  have hCT0 : 0 ≤ CT := le_trans (by norm_num) (le_max_left _ _)
  have hCT_ge8 : 8 ≤ CT := le_max_left _ _
  have hCT_ge12 : 12 * C_comb ^ 2 ≤ CT := le_max_right _ _
  have hCT_ge1 : 1 ≤ CT := by linarith
  -- Choose `CT` BEFORE `κ`!
  refine ⟨CT, hCT0, ?_⟩
  intro κ hκ
  -- Step 2: Given `κ > 0`, choose `a₀(κ)` and universal charge rate `(c, C)`!
  obtain ⟨a₀, ha₀_pos, ha₀_half, ha₀_bd⟩ := exists_a0_of_kappa hd hδ0 hκ
  set r : ℝ := (1 / 2 : ℝ) ^ (ν / 4)
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have h1mr : 0 < 1 - r := by linarith
  set C_T1 : ℝ := 96 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2)
  set C_T2 : ℝ := 288 * (d : ℝ) * M_y2
  set C_T3 : ℝ := 44 * ((d : ℝ) + (d : ℝ) ^ 2)
  set C_T4 : ℝ := 24 * ((d : ℝ) + (d : ℝ) ^ 2) * Bga
  have hCT1_nn : 0 ≤ C_T1 := by dsimp only [C_T1]; positivity
  have hCT2_nn : 0 ≤ C_T2 := by dsimp only [C_T2]; positivity
  have hCT3_nn : 0 ≤ C_T3 := by dsimp only [C_T3]; positivity
  have hCT4_nn : 0 ≤ C_T4 := by dsimp only [C_T4]; positivity
  let A : Fin 9 → ℝ := fun j =>
    match j.1 with
    | 0 => 32 * (d : ℝ) ^ 2 * Bga * M_gCyc
    | 1 => 320 * (d : ℝ) ^ 2 * Bga * 40
    | 2 => ((d : ℝ) + 3) + ((d : ℝ) + 2) * (1 * (d : ℝ))
    | 3 => ((d : ℝ) * ((d : ℝ) + 1) + 1) * (2 * (d : ℝ) ^ 2)
    | 4 => (a₀⁻¹ + 48 * C_comb ^ 2) * M_y2
    | 5 => 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T1
    | 6 => 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T2
    | 7 => 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T3
    | _ => 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T4
  have hA0 : A 0 = 32 * (d : ℝ) ^ 2 * Bga * M_gCyc := rfl
  have hA1 : A 1 = 320 * (d : ℝ) ^ 2 * Bga * 40 := rfl
  have hA2 : A 2 = ((d : ℝ) + 3) + ((d : ℝ) + 2) * (1 * (d : ℝ)) := rfl
  have hA3 : A 3 = ((d : ℝ) * ((d : ℝ) + 1) + 1) * (2 * (d : ℝ) ^ 2) := rfl
  have hA4 : A 4 = (a₀⁻¹ + 48 * C_comb ^ 2) * M_y2 := rfl
  have hA5 : A 5 = 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T1 := rfl
  have hA6 : A 6 = 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T2 := rfl
  have hA7 : A 7 = 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T3 := rfl
  have hA8 : A 8 = 6 * C_comb ^ 2 * (1 - r)⁻¹ * C_T4 := rfl
  have hA_nn : ∀ j : Fin 9, 0 ≤ A j := fun j => by
    fin_cases j
    · exact show 0 ≤ A 0 by rw [hA0]; positivity
    · exact show 0 ≤ A 1 by rw [hA1]; positivity
    · exact show 0 ≤ A 2 by rw [hA2]; positivity
    · exact show 0 ≤ A 3 by rw [hA3]; positivity
    · exact show 0 ≤ A 4 by rw [hA4]; positivity
    · exact show 0 ≤ A 5 by rw [hA5]; positivity
    · exact show 0 ≤ A 6 by rw [hA6]; positivity
    · exact show 0 ≤ A 7 by rw [hA7]; positivity
    · exact show 0 ≤ A 8 by rw [hA8]; positivity
  set A_tot : ℝ := max 1 (∑ j : Fin 9, A j)
  have hAtot_ge1 : 1 ≤ A_tot := le_max_left _ _
  have hAtot_pos : 0 < A_tot := lt_of_lt_of_le one_pos hAtot_ge1
  set c_rate : ℝ := 1 / (2 * A_tot)
  set C_exp : ℝ := 1 + 1 / (2 * Real.log 2)
  have hCexp0 : 0 ≤ C_exp := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C_exp]; positivity
  refine ⟨c_rate, C_exp, by dsimp only [c_rate]; positivity, ?_⟩
  -- Step 3: Given problem `(V, P, Dp, n)`, construct the 9 normalized charges and `Z`!
  intro V _ _ P Dp n _ _ _
  have hga := hga_all V P.GS (fun v => P.GS_degree_le v)
  have hBga_sq : ∀ x : V, ∑ y : V, Walks.greenFn P.GS d x y ^ 2 ≤ Bga := fun x =>
    (hga.1 x).trans (le_max_right _ _)
  have hBga_cyc : ∀ x : V, ∑ v : V, Walks.greenFn P.GS d x v * cycleSum P.GS d v ≤ Bga := fun x =>
    (hga.2.1 x).trans (le_max_right _ _)
  have hBga_spl : ∀ (w h : ℕ) (x y : V),
      ∑ v : V, SCGreen.greenLe P.GS d w x v * SCGreen.greenLe P.GS d h v y ≤
        Bga * (((min w h : ℕ) : ℝ) + 1) * SCGreen.greenLe P.GS d (w + h) x y := fun w h x y =>
    (hga.2.2.2.1 w h x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (SCGreen.greenLe_nonneg P.GS d _ x y))
  have hy2_nn : ∀ v : V, 0 ≤ y2Cost P η v := fun v =>
    add_nonneg (pow_nonneg (abs_nonneg _) 3) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcyc_nn : ∀ v : V, 0 ≤ cycleSum P.GS d v := fun v => by
    unfold cycleSum
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hcur_y2_nn : ∀ t' w', 0 ≤ SCClkRows.curVal P (y2Cost P η) t' w' := fun t' w' => by
    unfold SCClkRows.curVal; cases P.bareRun w' <;> [exact le_rfl; exact hy2_nn _]
  have hcur_gCyc_nn : ∀ t' w', 0 ≤ SCClkRows.curVal P (gCyc P) t' w' := fun t' w' => by
    unfold SCClkRows.curVal; cases P.bareRun w' <;> [exact le_rfl; exact gCyc_nonneg P _]
  have hcur_cyc_nn : ∀ t' w', 0 ≤ SCClkRows.curVal P (cycleSum P.GS d) t' w' := fun t' w' => by
    unfold SCClkRows.curVal; cases P.bareRun w' <;> [exact le_rfl; exact hcyc_nn _]
  have hUnif_gCyc : UnifRem P.bareLiveP (SCClkRows.curVal P (gCyc P)) M_gCyc :=
    SCClkRows.NP.costNorm_pot hd P (gCyc P) (gCyc_nonneg P)
      (potLe_gCyc P hd hBga_pos.le hBga_cyc hBga_spl)
  have hUnif_gf : UnifRem P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) 40 :=
    goodFail_unifRem P hd hδ0 hδ12
  have hgf_nn : ∀ t' w', 0 ≤ SCGreen.fcast P.S.card (goodFailInd P a₀ δ) t' w' := fun t' w' =>
    SCGreen.fcast_nonneg _ _ (goodFailInd_nonneg P a₀ δ) t' w'
  have hbc1_nn : ∀ t' w', 0 ≤ P.bareCloseInd 1 t' w' := fun t' w' => by
    unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
  have hbc2_nn : ∀ t' w', 0 ≤ P.bareCloseInd 2 t' w' := fun t' w' => by
    unfold DirectedProblem.bareCloseInd; split_ifs <;> norm_num
  have hUnif_bc1 : UnifRem P.bareLiveP (P.bareCloseInd 1) (1 * (d : ℝ)) := by
    simpa only [Nat.cast_one, pow_one] using P.bareClose_sum hd 1
  have hUnif_bc2 : UnifRem P.bareLiveP (P.bareCloseInd 2) (2 * (d : ℝ) ^ 2) := by
    simpa only [Nat.cast_ofNat] using P.bareClose_sum hd 2
  have hUnif_y2 : UnifRem P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) M_y2 := fun k t w =>
    (hy2_all V P k t w).trans (le_max_right _ _)
  have hUnif_cyc : UnifRem P.bareLiveP (SCClkRows.curVal P (cycleSum P.GS d)) Bga :=
    SCClkRows.NP.costNorm_pot hd P (cycleSum P.GS d) hcyc_nn hBga_cyc
  -- Finite set of dyadic scales present in `P.S`
  let K_P : Finset ℕ := P.S.image (fun v => scaleK |AH.biasAt P v|)
  -- Per-scale normalized charges `Z1_k, Z2_k, Z3_k, Z4_k`
  let Z1_k : ℕ → Fn d := fun k t w =>
    1 + cumSum P.bareLiveP (fun t' w' =>
      ((K₁ * (scaleS δ k) ^ 2 + 2 : ℕ) : ℝ)⁻¹ * SCGreen.bareWindow P (K₁ * (scaleS δ k) ^ 2 + 2) t' w') t w
  let Z2_k : ℕ → Fn d := fun k t w =>
    1 + cumSum P.bareLiveP (fun t' w' =>
      M_y2⁻¹ * (((2 * scaleS δ k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ Finset.range (2 * scaleS δ k + 1), condE (SCClkRows.curVal P (y2Cost P η)) q t' w')) t w
  let Z3_k : ℕ → Fn d := fun k t w =>
    1 + cumSum P.bareLiveP (fun t' w' =>
      ((3 * scaleM ν k + 2 : ℕ) : ℝ)⁻¹ * SCGreen.bareWindow P (3 * scaleM ν k + 2) t' w') t w
  let Z4_k : ℕ → Fn d := fun k t w =>
    1 + cumSum P.bareLiveP (fun t' w' =>
      Bga⁻¹ * (((2 * scaleS δ k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ Finset.range (2 * scaleS δ k + 1), condE (SCClkRows.curVal P (cycleSum P.GS d)) q t' w')) t w
  have hbw_nn : ∀ r t' w', 0 ≤ SCGreen.bareWindow P r t' w' := fun r t' w' => by
    unfold SCGreen.bareWindow
    linarith [(P.bareSurv_bounds hd r t' w').2]
  have hZ1k_ch : ∀ k t, (∀ w, 0 ≤ Z1_k k t w) ∧ (∀ w, 1 ≤ Z1_k k t w) ∧
      (∀ w, cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * (scaleS δ k) ^ 2 + 2)) t w ≤
        ((K₁ * (scaleS δ k) ^ 2 + 2 : ℕ) : ℝ) * Z1_k k t w) ∧
      ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Z1_k k t w) ≤ (2 * (n : ℝ) + 2) ^ C_exp :=
    fun k t => norm_charge_of_unifRem P _ (hbw_nn _) (by positivity)
      (SCGreen.bare_window_unifRem P hd _) t n
  have hZ2k_ch : ∀ k t, (∀ w, 0 ≤ Z2_k k t w) ∧ (∀ w, 1 ≤ Z2_k k t w) ∧
      (∀ w, cumSum P.bareLiveP (fun t' w' => ((2 * scaleS δ k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ Finset.range (2 * scaleS δ k + 1), condE (SCClkRows.curVal P (y2Cost P η)) q t' w') t w ≤
        M_y2 * Z2_k k t w) ∧
      ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Z2_k k t w) ≤ (2 * (n : ℝ) + 2) ^ C_exp :=
    fun k t => norm_charge_of_unifRem P _
      (fun t' w' => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => condE_nonneg hcur_y2_nn q t' w'))
      hMy2_pos (unifRem_curVal_shift_avg hd P (y2Cost P η) hy2_nn hUnif_y2 (by omega)) t n
  have hZ3k_ch : ∀ k t, (∀ w, 0 ≤ Z3_k k t w) ∧ (∀ w, 1 ≤ Z3_k k t w) ∧
      (∀ w, cumSum P.bareLiveP (SCGreen.bareWindow P (3 * scaleM ν k + 2)) t w ≤
        ((3 * scaleM ν k + 2 : ℕ) : ℝ) * Z3_k k t w) ∧
      ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Z3_k k t w) ≤ (2 * (n : ℝ) + 2) ^ C_exp :=
    fun k t => norm_charge_of_unifRem P _ (hbw_nn _) (by positivity)
      (SCGreen.bare_window_unifRem P hd _) t n
  have hZ4k_ch : ∀ k t, (∀ w, 0 ≤ Z4_k k t w) ∧ (∀ w, 1 ≤ Z4_k k t w) ∧
      (∀ w, cumSum P.bareLiveP (fun t' w' => ((2 * scaleS δ k + 1 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ Finset.range (2 * scaleS δ k + 1), condE (SCClkRows.curVal P (cycleSum P.GS d)) q t' w') t w ≤
        Bga * Z4_k k t w) ∧
      ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Z4_k k t w) ≤ (2 * (n : ℝ) + 2) ^ C_exp :=
    fun k t => norm_charge_of_unifRem P _
      (fun t' w' => mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => condE_nonneg hcur_cyc_nn q t' w'))
      hBga_pos (unifRem_curVal_shift_avg hd P (cycleSum P.GS d) hcyc_nn hUnif_cyc (by omega)) t n
  -- Define the 9 normalized charges `Zcomp : Fin 9 → Fn d`
  let Zcomp : Fin 9 → Fn d := fun j t w =>
    match j.1 with
    | 0 => 1 + cumSum P.bareLiveP (fun t' w' => M_gCyc⁻¹ * SCClkRows.curVal P (gCyc P) t' w') t w
    | 1 => 1 + cumSum P.bareLiveP (fun t' w' => (40 : ℝ)⁻¹ * SCGreen.fcast P.S.card (goodFailInd P a₀ δ) t' w') t w
    | 2 => 1 + cumSum P.bareLiveP (fun t' w' => (1 * (d : ℝ))⁻¹ * P.bareCloseInd 1 t' w') t w
    | 3 => 1 + cumSum P.bareLiveP (fun t' w' => (2 * (d : ℝ) ^ 2)⁻¹ * P.bareCloseInd 2 t' w') t w
    | 4 => 1 + cumSum P.bareLiveP (fun t' w' => M_y2⁻¹ * SCClkRows.curVal P (y2Cost P η) t' w') t w
    | 5 => ∑ k ∈ K_P, (1 - r) * r ^ k * Z1_k k t w
    | 6 => ∑ k ∈ K_P, (1 - r) * r ^ k * Z2_k k t w
    | 7 => ∑ k ∈ K_P, (1 - r) * r ^ k * Z3_k k t w
    | _ => ∑ k ∈ K_P, (1 - r) * r ^ k * Z4_k k t w
  have hZ0 : ∀ t w, Zcomp 0 t w = 1 + cumSum P.bareLiveP (fun t' w' => M_gCyc⁻¹ * SCClkRows.curVal P (gCyc P) t' w') t w := fun _ _ => rfl
  have hZ1 : ∀ t w, Zcomp 1 t w = 1 + cumSum P.bareLiveP (fun t' w' => (40 : ℝ)⁻¹ * SCGreen.fcast P.S.card (goodFailInd P a₀ δ) t' w') t w := fun _ _ => rfl
  have hZ2 : ∀ t w, Zcomp 2 t w = 1 + cumSum P.bareLiveP (fun t' w' => (1 * (d : ℝ))⁻¹ * P.bareCloseInd 1 t' w') t w := fun _ _ => rfl
  have hZ3 : ∀ t w, Zcomp 3 t w = 1 + cumSum P.bareLiveP (fun t' w' => (2 * (d : ℝ) ^ 2)⁻¹ * P.bareCloseInd 2 t' w') t w := fun _ _ => rfl
  have hZ4 : ∀ t w, Zcomp 4 t w = 1 + cumSum P.bareLiveP (fun t' w' => M_y2⁻¹ * SCClkRows.curVal P (y2Cost P η) t' w') t w := fun _ _ => rfl
  have hZ5 : ∀ t w, Zcomp 5 t w = ∑ k ∈ K_P, (1 - r) * r ^ k * Z1_k k t w := fun _ _ => rfl
  have hZ6 : ∀ t w, Zcomp 6 t w = ∑ k ∈ K_P, (1 - r) * r ^ k * Z2_k k t w := fun _ _ => rfl
  have hZ7 : ∀ t w, Zcomp 7 t w = ∑ k ∈ K_P, (1 - r) * r ^ k * Z3_k k t w := fun _ _ => rfl
  have hZ8 : ∀ t w, Zcomp 8 t w = ∑ k ∈ K_P, (1 - r) * r ^ k * Z4_k k t w := fun _ _ => rfl
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hZcomp_ch : ∀ (j : Fin 9) (t : ℕ),
      (∀ w, 0 ≤ Zcomp j t w) ∧
        ∑ w : Word d t, mass d t * Real.exp ((1 / 2 : ℝ) * Zcomp j t w) ≤ (2 * (n : ℝ) + 2) ^ C_exp := by
    intro j t
    fin_cases j
    · have h := norm_charge_of_unifRem P _ hcur_gCyc_nn hMgCyc_pos hUnif_gCyc t n
      exact ⟨h.1, h.2.2.2⟩
    · have h := norm_charge_of_unifRem P _ hgf_nn (by norm_num) hUnif_gf t n
      exact ⟨h.1, h.2.2.2⟩
    · have h := norm_charge_of_unifRem P _ hbc1_nn (by positivity) hUnif_bc1 t n
      exact ⟨h.1, h.2.2.2⟩
    · have h := norm_charge_of_unifRem P _ hbc2_nn (by positivity) hUnif_bc2 t n
      exact ⟨h.1, h.2.2.2⟩
    · have h := norm_charge_of_unifRem P _ hcur_y2_nn hMy2_pos hUnif_y2 t n
      exact ⟨h.1, h.2.2.2⟩
    · exact charge_convex_mix hd K_P (fun k => (1 - r) * r ^ k)
        (fun k _ => mul_nonneg h1mr.le (by positivity)) (geom_weight_sum_le_one hr0 hr1 K_P)
        (by norm_num) hCexp0 (fun k w => Z1_k k t w) (fun k _ => (hZ1k_ch k t).1) (fun k _ => (hZ1k_ch k t).2.2.2)
    · exact charge_convex_mix hd K_P (fun k => (1 - r) * r ^ k)
        (fun k _ => mul_nonneg h1mr.le (by positivity)) (geom_weight_sum_le_one hr0 hr1 K_P)
        (by norm_num) hCexp0 (fun k w => Z2_k k t w) (fun k _ => (hZ2k_ch k t).1) (fun k _ => (hZ2k_ch k t).2.2.2)
    · exact charge_convex_mix hd K_P (fun k => (1 - r) * r ^ k)
        (fun k _ => mul_nonneg h1mr.le (by positivity)) (geom_weight_sum_le_one hr0 hr1 K_P)
        (by norm_num) hCexp0 (fun k w => Z3_k k t w) (fun k _ => (hZ3k_ch k t).1) (fun k _ => (hZ3k_ch k t).2.2.2)
    · exact charge_convex_mix hd K_P (fun k => (1 - r) * r ^ k)
        (fun k _ => mul_nonneg h1mr.le (by positivity)) (geom_weight_sum_le_one hr0 hr1 K_P)
        (by norm_num) hCexp0 (fun k w => Z4_k k t w) (fun k _ => (hZ4k_ch k t).1) (fun k _ => (hZ4k_ch k t).2.2.2)
  let Zfn : Fn d := fun t w => ∑ j : Fin 9, A j * Zcomp j t w
  let Z : AH.AugFn d m := fun t w _ => Zfn t w
  have hZ_nn : ∀ t w ρ, 0 ≤ Z t w ρ := fun t w _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA_nn j) ((hZcomp_ch j t).1 w)
  have hZ_exp : ∀ t : ℕ, AH.augLiveSum P Qd (fun t w ρ => Real.exp (c_rate * Z t w ρ)) t ≤
      (2 * (n : ℝ) + 2) ^ C_exp := by
    intro t
    refine augLiveSum_le_of_nomE P Qd hd Zfn c_rate ((2 * (n : ℝ) + 2) ^ C_exp) t ?_
    have hp_sum : ∑ j : Fin 9, A j / A_tot ≤ 1 := by
      rw [← Finset.sum_div, div_le_one hAtot_pos]; exact le_max_right _ _
    have hmix := charge_convex_mix hd (univ : Finset (Fin 9)) (fun j => A j / A_tot)
      (fun j _ => div_nonneg (hA_nn j) hAtot_pos.le) hp_sum (by norm_num) hCexp0
      (fun j w => Zcomp j t w) (fun j _ => (hZcomp_ch j t).1) (fun j _ => (hZcomp_ch j t).2)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) hmix.2
    congr 2; dsimp only [Zfn, c_rate]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by field_simp [hAtot_pos.ne']
  refine ⟨Z, hZ_nn, hZ_exp, ?_⟩
  -- Step 4: Verify all 5 conclusions of `TransportStmt` on any live `(t, w, ρ)`!
  intro t w ρ hl
  have hw : P.bareLiveP t w := live_to_bareLive P w hl
  let B : Fin t → V → ℝ := branchW P hd w a₀ δ
  have hZ_ge_term : ∀ (j : Fin 9), A j * Zcomp j t w ≤ Z t w ρ := fun j =>
    Finset.single_le_sum (fun j' _ => mul_nonneg (hA_nn j') ((hZcomp_ch j' t).1 w)) (mem_univ j)
  have hZ_ge_sum : ∀ (S : Finset (Fin 9)), ∑ j ∈ S, A j * Zcomp j t w ≤ Z t w ρ := fun S =>
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun j' _ _ => mul_nonneg (hA_nn j') ((hZcomp_ch j' t).1 w)
  refine ⟨B, fun i z => branchW_nonneg P hd w a₀ δ i z,
    fun i => (branchW_sum_le_two P hd w a₀ hδ0 i).trans (by linarith only [hCT_ge8]),
    fun i z hpos => (branchW_support P hd w ha₀_half hpos).trans
      (mul_le_mul_of_nonneg_right hCT_ge8 (abs_nonneg _)), ?_, ?_⟩
  · -- **(Y7) square-sum bound**: `∑ z, (∑ i, B i z)² ≤ Z t w ρ + κ * Y0 P w`
    have hy7 := y7_bound P hd w hl ha₀_half hδ0 hδ12 hBga_sq
    have h0 := (norm_charge_of_unifRem P _ hcur_gCyc_nn hMgCyc_pos hUnif_gCyc t n).2.2.1 w
    have h1 := (norm_charge_of_unifRem P _ hgf_nn (by norm_num) hUnif_gf t n).2.2.1 w
    have h7_Z : 32 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCClkRows.curVal P (gCyc P)) t w +
        320 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) t w ≤
        Z t w ρ := by
      have ht0 : 32 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCClkRows.curVal P (gCyc P)) t w ≤
          A 0 * Zcomp 0 t w := by
        rw [hA0, hZ0, mul_assoc (32 * (d : ℝ) ^ 2 * Bga)]
        exact mul_le_mul_of_nonneg_left h0 (by positivity)
      have ht1 : 320 * (d : ℝ) ^ 2 * Bga * cumSum P.bareLiveP (SCGreen.fcast P.S.card (goodFailInd P a₀ δ)) t w ≤
          A 1 * Zcomp 1 t w := by
        rw [hA1, hZ1, mul_assoc (320 * (d : ℝ) ^ 2 * Bga)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hsub := hZ_ge_sum ({0, 1} : Finset (Fin 9))
      rw [Finset.sum_pair (by decide : (0 : Fin 9) ≠ 1)] at hsub
      linarith only [ht0, ht1, hsub]
    have h7_κ : 8 * (d : ℝ) * ((d : ℝ) + 1) * ∑ i : Fin t,
          (if isRetained P w a₀ i then
            ((d : ℝ)⁻¹) ^ (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) /
              (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ)
          else 0) ≤ κ * Y0 P w := by
      unfold Y0; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hret
      · have hspec := scaleK_spec hret.2.1 (lt_of_lt_of_le hret.2.2 ha₀_half)
        have ha_lt : scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) < a₀ :=
          lt_of_le_of_lt hspec.1 hret.2.2
        have hbd := ha₀_bd (scaleK |AH.biasAt P (AH.pivAt P w i)|) ha_lt
        have hsq : scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ 2 ≤
            AH.biasAt P (AH.pivAt P w i) ^ 2 := by
          rw [← sq_abs (AH.biasAt P (AH.pivAt P w i))]
          exact pow_le_pow_left₀ (scaleA_pos _).le hspec.1 2
        calc 8 * (d : ℝ) * ((d : ℝ) + 1) *
              (((d : ℝ)⁻¹) ^ scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) /
                (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ))
            = 8 * (d : ℝ) * ((d : ℝ) + 1) *
                ((d : ℝ)⁻¹) ^ scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) /
                (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ) := by ring
          _ ≤ κ * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ 2 := hbd
          _ ≤ κ * AH.biasAt P (AH.pivAt P w i) ^ 2 := mul_le_mul_of_nonneg_left hsq hκ.le
      · rw [mul_zero]; exact mul_nonneg hκ.le (sq_nonneg _)
    linarith only [hy7, h7_Z, h7_κ]
  · -- **Main `Y0` bound**: `Y0 P w ≤ CT * (D0 + Z + ∑ i, ∑ z, |y(v_i)| * B i z * |occH z - occG z|)`
    -- Partition `Y0 P w = ∑_{exc} + ∑_{big} + ∑_{ret}` (zero bias contributes `0`)!
    have hY0_split : Y0 P w ≤
        (∑ i : Fin t, if excDep P w i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) +
        (∑ i : Fin t, if ¬ excDep P w i ∧ a₀ ≤ |AH.biasAt P (AH.pivAt P w i)| then
          AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) +
        (∑ i : Fin t, if isRetained P w a₀ i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) := by
      unfold Y0
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases he : excDep P w i
      · rw [if_pos he, if_neg (fun h => h.1 he), if_neg (fun h => h.1 he)]
        simp only [add_zero]; exact le_rfl
      · rw [if_neg he, zero_add]
        by_cases hbig : a₀ ≤ |AH.biasAt P (AH.pivAt P w i)|
        · rw [if_pos ⟨he, hbig⟩, if_neg (fun h => not_lt.2 hbig h.2.2)]
          simp only [add_zero]; exact le_rfl
        · rw [if_neg (fun h => hbig h.2), zero_add]
          by_cases hpos : 0 < |AH.biasAt P (AH.pivAt P w i)|
          · rw [if_pos ⟨he, hpos, lt_of_not_ge hbig⟩]
          · have hz : AH.biasAt P (AH.pivAt P w i) = 0 := abs_eq_zero.1 (le_antisymm (not_lt.1 hpos) (abs_nonneg _))
            rw [hz]; simp
    -- Part A: Exceptional departures bounded by `A 2 * Zcomp 2 + A 3 * Zcomp 3`
    have hpart_exc : (∑ i : Fin t, if excDep P w i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) ≤
        A 2 * Zcomp 2 t w + A 3 * Zcomp 3 t w := by
      have hcnt := excDep_count_le P hd w hw
      have hle_card : (∑ i : Fin t, if excDep P w i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) ≤
          (((univ : Finset (Fin t)).filter (fun k => excDep P w k)).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · exact_mod_cast biasAt_sq_le_one P hd (AH.pivAt P w i)
        · exact le_rfl
      have hbc1_eq : cumSum P.bareLiveP (P.bareCloseInd 1) t w =
          ∑ k : Fin t, if P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℝ) else 0 := by
        rw [cumSum_bare_eq_sum_fin P _ w hw]; rfl
      have hbc2_eq : cumSum P.bareLiveP (P.bareCloseInd 2) t w =
          ∑ k : Fin t, if P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℝ) else 0 := by
        rw [cumSum_bare_eq_sum_fin P _ w hw]; rfl
      have hcnt_r : (((univ : Finset (Fin t)).filter (fun k => excDep P w k)).card : ℝ) ≤
          ((d : ℝ) + 3) + ((d : ℝ) + 2) * cumSum P.bareLiveP (P.bareCloseInd 1) t w +
          ((d : ℝ) * ((d : ℝ) + 1) + 1) * cumSum P.bareLiveP (P.bareCloseInd 2) t w := by
        have h1 : (((univ : Finset (Fin t)).filter (fun k => excDep P w k)).card : ℝ) ≤
            ((2 + (d + 1) + (d + 2) * ∑ k : Fin t,
                (if P.bareClose 1 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) +
              (d * (d + 1) + 1) * ∑ k : Fin t,
                (if P.bareClose 2 (SCGreen.wpre w k.1 (le_of_lt k.2)) then (1 : ℕ) else 0) : ℕ) : ℝ) := by
          exact_mod_cast hcnt
        refine h1.trans (le_of_eq ?_)
        rw [hbc1_eq, hbc2_eq]
        push_cast
        ring
      have hc2 := norm_charge_of_unifRem P _ hbc1_nn (by positivity) hUnif_bc1 t n
      have hc3 := norm_charge_of_unifRem P _ hbc2_nn (by positivity) hUnif_bc2 t n
      have hZ2_1 : 1 ≤ Zcomp 2 t w := hc2.2.1 w
      have hZ2_cs : cumSum P.bareLiveP (P.bareCloseInd 1) t w ≤ (1 * (d : ℝ)) * Zcomp 2 t w := hc2.2.2.1 w
      have hZ3_cs : cumSum P.bareLiveP (P.bareCloseInd 2) t w ≤ (2 * (d : ℝ) ^ 2) * Zcomp 3 t w := hc3.2.2.1 w
      have h2_le : ((d : ℝ) + 3) + ((d : ℝ) + 2) * cumSum P.bareLiveP (P.bareCloseInd 1) t w ≤
          A 2 * Zcomp 2 t w := by
        rw [hA2, add_mul ((d : ℝ) + 3), mul_assoc ((d : ℝ) + 2)]
        exact add_le_add (le_mul_of_one_le_right (by positivity) hZ2_1)
          (mul_le_mul_of_nonneg_left hZ2_cs (by positivity))
      have h3_le : ((d : ℝ) * ((d : ℝ) + 1) + 1) * cumSum P.bareLiveP (P.bareCloseInd 2) t w ≤
          A 3 * Zcomp 3 t w := by
        rw [hA3, mul_assoc]
        exact mul_le_mul_of_nonneg_left hZ3_cs (by positivity)
      linarith only [hle_card, hcnt_r, h2_le, h3_le]
    -- Part B: Large-bias departures bounded by `a₀⁻¹ * cumSum (curVal (y2Cost η))`
    have hpart_big : (∑ i : Fin t, if ¬ excDep P w i ∧ a₀ ≤ |AH.biasAt P (AH.pivAt P w i)| then
          AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) ≤
        a₀⁻¹ * cumSum P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) t w := by
      rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨bsi, hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
      rw [bareAt_eq_wpre] at hbai
      have hcur_eq : SCClkRows.curVal P (y2Cost P η) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) =
          y2Cost P η (AH.pivAt P w i) := by unfold SCClkRows.curVal; rw [hbai]; dsimp only; rw [hcuri]
      rw [hcur_eq]
      split_ifs with hbig
      · have h1 : AH.biasAt P (AH.pivAt P w i) ^ 2 ≤ a₀⁻¹ * |AH.biasAt P (AH.pivAt P w i)| ^ 3 := by
          rw [← sq_abs (AH.biasAt P (AH.pivAt P w i))]
          have hge1 : 1 ≤ a₀⁻¹ * |AH.biasAt P (AH.pivAt P w i)| := by
            rw [← div_eq_inv_mul, one_le_div ha₀_pos]; exact hbig.2
          calc |AH.biasAt P (AH.pivAt P w i)| ^ 2 = 1 * |AH.biasAt P (AH.pivAt P w i)| ^ 2 := (one_mul _).symm
            _ ≤ (a₀⁻¹ * |AH.biasAt P (AH.pivAt P w i)|) * |AH.biasAt P (AH.pivAt P w i)| ^ 2 :=
                mul_le_mul_of_nonneg_right hge1 (sq_nonneg _)
            _ = a₀⁻¹ * |AH.biasAt P (AH.pivAt P w i)| ^ 3 := by ring
        have h2 : |AH.biasAt P (AH.pivAt P w i)| ^ 3 ≤ y2Cost P η (AH.pivAt P w i) := by
          unfold y2Cost
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      · exact mul_nonneg (by positivity) (hy2_nn _)
    -- Part C: Retained departures via capped-squares + (Y8) + (Y12) + (Y9)–(Y11)!
    have hret_pt : ∀ (i : Fin t), isRetained P w a₀ i →
        AH.biasAt P (AH.pivAt P w i) ^ 2 ≤
          6 * C_comb ^ 2 * (
            2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) *
              (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ) ^ 2 *
              Fih P hd w i (K₁ * (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) ^ 2) +
            2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (1 + ν) *
              PiVal P hd w i (scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|))
                (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) +
            2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
              Fih P hd w i (3 * scaleM ν (scaleK |AH.biasAt P (AH.pivAt P w i)|)) +
            2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
              LiVal P hd w i (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) +
            2 * |AH.biasAt P (AH.pivAt P w i)| *
              ∑ z : V, B i z * |occH P Qd w ρ z - occG P z| +
            (8 * y2Cost P η (AH.pivAt P w i) +
              2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2)) :=
      fun i hret => retained_pt_bound P hd hb1 hCag0 hCtc0 hag htc hpsh Qd w hw ρ
        hαmin (hαle ρ) ha₀_half hδ0 hν0 hδν hη0 hη1 hβ0 hβ_half hu_ge hret
    -- Sum `hret_pt` over retained `i`!
    -- Group terms 1–4 by scale `k ∈ K_P`!
    have hK_mem : ∀ i : Fin t, scaleK |AH.biasAt P (AH.pivAt P w i)| ∈ K_P := fun i =>
      mem_image.2 ⟨AH.pivAt P w i, pivAt_mem_S P w hw i, rfl⟩
    have hgroup : ∀ (g : Fin t → ℕ → ℝ),
        (∑ i : Fin t, if isRetained P w a₀ i then g i (scaleK |AH.biasAt P (AH.pivAt P w i)|) else 0) =
        ∑ k ∈ K_P, ∑ i : Fin t,
          if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then g i k else 0 := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (scaleK |AH.biasAt P (AH.pivAt P w i)|)]
      · by_cases hret : isRetained P w a₀ i <;> simp [hret]
      · intro k _ hne; rw [if_neg (fun h => hne h.2.symm)]
      · intro h; exact absurd (hK_mem i) h
    -- Bound each of the 4 scale-summed terms over `k ∈ K_P`:
    have hT1_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) *
            (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ) ^ 2 *
            Fih P hd w i (K₁ * (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) ^ 2) else 0) ≤
        (1 - r)⁻¹ * C_T1 * Zcomp 5 t w := by
      rw [hgroup (fun i k => 2 * scaleA k * (scaleS δ k : ℝ) ^ 2 * Fih P hd w i (K₁ * (scaleS δ k) ^ 2)),
        hZ5, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set a := scaleA k; set s := scaleS δ k
      have ha0 : 0 < a := scaleA_pos k
      have ha1 : a ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
      obtain ⟨hs1, -, hs_le⟩ := scaleS_bounds hδ0 k
      have hpull : (∑ i : Fin t, if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
            2 * a * (s : ℝ) ^ 2 * Fih P hd w i (K₁ * s ^ 2) else 0) ≤
          2 * a * (s : ℝ) ^ 2 * ∑ i : Fin t, (if ¬ excDep P w i then Fih P hd w i (K₁ * s ^ 2) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h1 : isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k
        · rw [if_pos h1, if_pos h1.1.1]
        · rw [if_neg h1]
          by_cases h2 : ¬ excDep P w i
          · rw [if_pos h2]; exact mul_nonneg (by positivity) (Fih_nonneg P ..)
          · rw [if_neg h2, mul_zero]
      have hy9 := y9_bound P hd w hw (K₁ * s ^ 2)
      have hz1 := hZ1k_ch k t
      have h12 : ((d : ℝ) + (d : ℝ) ^ 2) +
            2 * ((d : ℝ) + (d : ℝ) ^ 2) * cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * s ^ 2 + 2)) t w ≤
          3 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 * Z1_k k t w := by
        have hZ1_ge1 : 1 ≤ Z1_k k t w := hz1.2.1 w
        have hZ1_cs := hz1.2.2.1 w
        have hZ1_nn : 0 ≤ Z1_k k t w := hz1.1 w
        have hs2 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast (show 1 ≤ s ^ 2 by nlinarith only [hs1])
        have hK_nn : (0 : ℝ) ≤ (K₁ : ℝ) := by positivity
        have hbd1 : (1 : ℝ) + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * s ^ 2 + 2)) t w ≤
            3 * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 * Z1_k k t w := by
          have hcoef : (1 : ℝ) + 2 * ((K₁ * s ^ 2 + 2 : ℕ) : ℝ) ≤ 3 * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 := by
            push_cast; nlinarith only [hs2, hK_nn]
          calc (1 : ℝ) + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * s ^ 2 + 2)) t w
              ≤ 1 * Z1_k k t w + 2 * (((K₁ * s ^ 2 + 2 : ℕ) : ℝ) * Z1_k k t w) := by linarith only [hZ1_ge1, hZ1_cs]
            _ = (1 + 2 * ((K₁ * s ^ 2 + 2 : ℕ) : ℝ)) * Z1_k k t w := by ring
            _ ≤ (3 * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2) * Z1_k k t w :=
                mul_le_mul_of_nonneg_right hcoef hZ1_nn
        calc ((d : ℝ) + (d : ℝ) ^ 2) +
              2 * ((d : ℝ) + (d : ℝ) ^ 2) * cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * s ^ 2 + 2)) t w
            = ((d : ℝ) + (d : ℝ) ^ 2) * (1 + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (K₁ * s ^ 2 + 2)) t w) := by ring
          _ ≤ ((d : ℝ) + (d : ℝ) ^ 2) * (3 * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 * Z1_k k t w) :=
              mul_le_mul_of_nonneg_left hbd1 (by positivity)
          _ = 3 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 * Z1_k k t w := by ring
      have hpow_as4 : a * (s : ℝ) ^ 4 ≤ 16 * r ^ k := by
        have hs4 : (s : ℝ) ^ 4 ≤ 16 * a ^ (-(4 * δ)) := by
          have h1 := pow_le_pow_left₀ (by positivity) hs_le 4
          rw [mul_pow, ← Real.rpow_natCast (a ^ (-δ)) 4, ← Real.rpow_mul ha0.le] at h1
          refine h1.trans (le_of_eq ?_)
          congr 1
          · norm_num
          · congr 1; push_cast; ring
        have hmul : a * (s : ℝ) ^ 4 ≤ 16 * a ^ (1 - 4 * δ) := by
          calc a * (s : ℝ) ^ 4 ≤ a * (16 * a ^ (-(4 * δ))) := mul_le_mul_of_nonneg_left hs4 ha0.le
            _ = 16 * (a ^ (1 : ℝ) * a ^ (-(4 * δ))) := by rw [Real.rpow_one]; ring
            _ = 16 * a ^ (1 - 4 * δ) := by rw [← Real.rpow_add ha0, sub_eq_add_neg]
        have hexp_ge : ν / 4 ≤ 1 - 4 * δ := by dsimp only [δ]; linarith only [hν_le]
        calc a * (s : ℝ) ^ 4 ≤ 16 * a ^ (1 - 4 * δ) := hmul
          _ ≤ 16 * a ^ (ν / 4) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hexp_ge) (by norm_num)
          _ ≤ 16 * r ^ k := mul_le_mul_of_nonneg_left (scaleA_rpow_le_r_pow hν0 k) (by norm_num)
      have hconst : (1 - r)⁻¹ * C_T1 * ((1 - r) * r ^ k * Z1_k k t w) =
          6 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (16 * r ^ k) * Z1_k k t w := by
        rw [show (1 - r)⁻¹ * C_T1 * ((1 - r) * r ^ k * Z1_k k t w) =
            ((1 - r)⁻¹ * (1 - r)) * (C_T1 * r ^ k * Z1_k k t w) by ring,
          inv_mul_cancel₀ h1mr.ne', one_mul]
        dsimp only [C_T1]; ring
      rw [hconst]
      calc _ ≤ 2 * a * (s : ℝ) ^ 2 * (3 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (s : ℝ) ^ 2 * Z1_k k t w) :=
            hpull.trans (mul_le_mul_of_nonneg_left (hy9.trans h12) (by positivity))
        _ = 6 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (a * (s : ℝ) ^ 4) * Z1_k k t w := by ring
        _ ≤ 6 * ((d : ℝ) + (d : ℝ) ^ 2) * ((K₁ : ℝ) + 2) * (16 * r ^ k) * Z1_k k t w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_as4 (by positivity)) (hz1.1 w)
    have hT2_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (1 + ν) *
            PiVal P hd w i (scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|))
              (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) ≤
        (1 - r)⁻¹ * C_T2 * Zcomp 6 t w := by
      rw [hgroup (fun i k => 2 * scaleA k ^ (1 + ν) * PiVal P hd w i (scaleA k) (scaleS δ k)),
        hZ6, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set a := scaleA k; set s := scaleS δ k
      have ha0 : 0 < a := scaleA_pos k
      obtain ⟨-, -, hs_le⟩ := scaleS_bounds hδ0 k
      have hpull : (∑ i : Fin t, if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
            2 * a ^ (1 + ν) * PiVal P hd w i a s else 0) =
          2 * a ^ (1 + ν) * ∑ i : Fin t,
            if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then PiVal P hd w i a s else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hpull]
      have hy10 := y10_bound P hd w hw ha₀_half hη0 hη1 hδ0 k
      dsimp only at hy10
      have hz2 := hZ2k_ch k t
      have hpow_a2 : a ^ (1 + ν) * (s : ℝ) ^ 2 * a ^ (η - 2) ≤ 4 * r ^ k := by
        have hs2 : (s : ℝ) ^ 2 ≤ 4 * a ^ (-(2 * δ)) := by
          have h1 := pow_le_pow_left₀ (by positivity) hs_le 2
          rw [mul_pow, ← Real.rpow_natCast (a ^ (-δ)) 2, ← Real.rpow_mul ha0.le] at h1
          refine h1.trans (le_of_eq ?_)
          congr 1
          · norm_num
          · congr 1; push_cast; ring
        have hexp_eq : (1 + ν) + (-(2 * δ)) + (η - 2) = ν / 4 := by dsimp only [δ, η]; ring
        calc a ^ (1 + ν) * (s : ℝ) ^ 2 * a ^ (η - 2)
            ≤ a ^ (1 + ν) * (4 * a ^ (-(2 * δ))) * a ^ (η - 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg ha0.le _))
                (Real.rpow_nonneg ha0.le _)
          _ = 4 * (a ^ (1 + ν) * a ^ (-(2 * δ)) * a ^ (η - 2)) := by ring
          _ = 4 * a ^ (ν / 4) := by rw [← Real.rpow_add ha0, ← Real.rpow_add ha0, hexp_eq]
          _ ≤ 4 * r ^ k := mul_le_mul_of_nonneg_left (scaleA_rpow_le_r_pow hν0 k) (by norm_num)
      have hconst : (1 - r)⁻¹ * C_T2 * ((1 - r) * r ^ k * Z2_k k t w) =
          72 * (d : ℝ) * M_y2 * (4 * r ^ k) * Z2_k k t w := by
        rw [show (1 - r)⁻¹ * C_T2 * ((1 - r) * r ^ k * Z2_k k t w) =
            ((1 - r)⁻¹ * (1 - r)) * (C_T2 * r ^ k * Z2_k k t w) by ring,
          inv_mul_cancel₀ h1mr.ne', one_mul]
        dsimp only [C_T2]; ring
      rw [hconst]
      calc 2 * a ^ (1 + ν) * _
          ≤ 2 * a ^ (1 + ν) * (36 * (d : ℝ) * (s : ℝ) ^ 2 * a ^ (η - 2) * (M_y2 * Z2_k k t w)) :=
            mul_le_mul_of_nonneg_left (hy10.trans (mul_le_mul_of_nonneg_left (hz2.2.2.1 w)
              (mul_nonneg (by positivity) (Real.rpow_nonneg ha0.le _)))) (by positivity)
        _ = 72 * (d : ℝ) * M_y2 * (a ^ (1 + ν) * (s : ℝ) ^ 2 * a ^ (η - 2)) * Z2_k k t w := by ring
        _ ≤ 72 * (d : ℝ) * M_y2 * (4 * r ^ k) * Z2_k k t w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_a2 (by positivity)) (hz2.1 w)
    have hT3_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
            Fih P hd w i (3 * scaleM ν (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) ≤
        (1 - r)⁻¹ * C_T3 * Zcomp 7 t w := by
      rw [hgroup (fun i k => 2 * scaleA k ^ (2 - u) * Fih P hd w i (3 * scaleM ν k)),
        hZ7, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set a := scaleA k; set m_k := scaleM ν k
      have ha0 : 0 < a := scaleA_pos k
      have ha1 : a ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
      obtain ⟨hm1, -, hm_le⟩ := scaleM_bounds hν0 k
      have hpull : (∑ i : Fin t, if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
            2 * a ^ (2 - u) * Fih P hd w i (3 * m_k) else 0) ≤
          2 * a ^ (2 - u) * ∑ i : Fin t, (if ¬ excDep P w i then Fih P hd w i (3 * m_k) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h1 : isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k
        · rw [if_pos h1, if_pos h1.1.1]
        · rw [if_neg h1]
          by_cases h2 : ¬ excDep P w i
          · rw [if_pos h2]; exact mul_nonneg (by positivity) (Fih_nonneg P ..)
          · rw [if_neg h2, mul_zero]
      have hy9 := y9_bound P hd w hw (3 * m_k)
      have hz3 := hZ3k_ch k t
      have h3m : ((d : ℝ) + (d : ℝ) ^ 2) +
            2 * ((d : ℝ) + (d : ℝ) ^ 2) * cumSum P.bareLiveP (SCGreen.bareWindow P (3 * m_k + 2)) t w ≤
          11 * ((d : ℝ) + (d : ℝ) ^ 2) * (m_k : ℝ) * Z3_k k t w := by
        have hZ3_ge1 : 1 ≤ Z3_k k t w := hz3.2.1 w
        have hZ3_cs := hz3.2.2.1 w
        have hZ3_nn : 0 ≤ Z3_k k t w := hz3.1 w
        have hm1_r : (1 : ℝ) ≤ (m_k : ℝ) := by exact_mod_cast hm1
        have hbd : (1 : ℝ) + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (3 * m_k + 2)) t w ≤
            11 * (m_k : ℝ) * Z3_k k t w := by
          have hcoef : (1 : ℝ) + 2 * ((3 * m_k + 2 : ℕ) : ℝ) ≤ 11 * (m_k : ℝ) := by
            push_cast; linarith only [hm1_r]
          calc (1 : ℝ) + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (3 * m_k + 2)) t w
              ≤ 1 * Z3_k k t w + 2 * (((3 * m_k + 2 : ℕ) : ℝ) * Z3_k k t w) := by linarith only [hZ3_ge1, hZ3_cs]
            _ = (1 + 2 * ((3 * m_k + 2 : ℕ) : ℝ)) * Z3_k k t w := by ring
            _ ≤ (11 * (m_k : ℝ)) * Z3_k k t w := mul_le_mul_of_nonneg_right hcoef hZ3_nn
        calc ((d : ℝ) + (d : ℝ) ^ 2) +
              2 * ((d : ℝ) + (d : ℝ) ^ 2) * cumSum P.bareLiveP (SCGreen.bareWindow P (3 * m_k + 2)) t w
            = ((d : ℝ) + (d : ℝ) ^ 2) * (1 + 2 * cumSum P.bareLiveP (SCGreen.bareWindow P (3 * m_k + 2)) t w) := by ring
          _ ≤ ((d : ℝ) + (d : ℝ) ^ 2) * (11 * (m_k : ℝ) * Z3_k k t w) :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = 11 * ((d : ℝ) + (d : ℝ) ^ 2) * (m_k : ℝ) * Z3_k k t w := by ring
      have hpow_am : a ^ (2 - u) * (m_k : ℝ) ≤ 2 * r ^ k := by
        have hexp_ge : ν / 4 ≤ (2 - u) + (-2 * ν) := by dsimp only [ν]; linarith only [hu_lt2]
        calc a ^ (2 - u) * (m_k : ℝ) ≤ a ^ (2 - u) * (2 * a ^ (-2 * ν)) :=
              mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg ha0.le _)
          _ = 2 * a ^ ((2 - u) + (-2 * ν)) := by rw [Real.rpow_add ha0]; ring
          _ ≤ 2 * a ^ (ν / 4) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hexp_ge) (by norm_num)
          _ ≤ 2 * r ^ k := mul_le_mul_of_nonneg_left (scaleA_rpow_le_r_pow hν0 k) (by norm_num)
      have hconst : (1 - r)⁻¹ * C_T3 * ((1 - r) * r ^ k * Z3_k k t w) =
          22 * ((d : ℝ) + (d : ℝ) ^ 2) * (2 * r ^ k) * Z3_k k t w := by
        rw [show (1 - r)⁻¹ * C_T3 * ((1 - r) * r ^ k * Z3_k k t w) =
            ((1 - r)⁻¹ * (1 - r)) * (C_T3 * r ^ k * Z3_k k t w) by ring,
          inv_mul_cancel₀ h1mr.ne', one_mul]
        dsimp only [C_T3]; ring
      rw [hconst]
      calc _ ≤ 2 * a ^ (2 - u) * (11 * ((d : ℝ) + (d : ℝ) ^ 2) * (m_k : ℝ) * Z3_k k t w) :=
            hpull.trans (mul_le_mul_of_nonneg_left (hy9.trans h3m) (by positivity))
        _ = 22 * ((d : ℝ) + (d : ℝ) ^ 2) * (a ^ (2 - u) * (m_k : ℝ)) * Z3_k k t w := by ring
        _ ≤ 22 * ((d : ℝ) + (d : ℝ) ^ 2) * (2 * r ^ k) * Z3_k k t w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_am (by positivity)) (hz3.1 w)
    have hT4_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
            LiVal P hd w i (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) ≤
        (1 - r)⁻¹ * C_T4 * Zcomp 8 t w := by
      rw [hgroup (fun i k => 2 * scaleA k ^ (2 - u) * LiVal P hd w i (scaleS δ k)),
        hZ8, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      set a := scaleA k; set s := scaleS δ k
      have ha0 : 0 < a := scaleA_pos k
      have ha1 : a ≤ 1 := (scaleA_le_quarter k).trans (by norm_num)
      obtain ⟨-, -, hs_le⟩ := scaleS_bounds hδ0 k
      have hpull : (∑ i : Fin t, if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then
            2 * a ^ (2 - u) * LiVal P hd w i s else 0) =
          2 * a ^ (2 - u) * ∑ i : Fin t,
            if isRetained P w a₀ i ∧ scaleK |AH.biasAt P (AH.pivAt P w i)| = k then LiVal P hd w i s else 0 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hpull]
      have hy11 := y11_bound P hd w hw (a₀ := a₀) hδ0 k
      dsimp only at hy11
      have hz4 := hZ4k_ch k t
      have hpow_as : a ^ (2 - u) * (s : ℝ) ≤ 2 * r ^ k := by
        have hexp_ge : ν / 4 ≤ (2 - u) + (-δ) := by dsimp only [δ, ν]; linarith only [hu_lt2]
        calc a ^ (2 - u) * (s : ℝ) ≤ a ^ (2 - u) * (2 * a ^ (-δ)) :=
              mul_le_mul_of_nonneg_left hs_le (Real.rpow_nonneg ha0.le _)
          _ = 2 * a ^ ((2 - u) + (-δ)) := by rw [Real.rpow_add ha0]; ring
          _ ≤ 2 * a ^ (ν / 4) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ha0 ha1 hexp_ge) (by norm_num)
          _ ≤ 2 * r ^ k := mul_le_mul_of_nonneg_left (scaleA_rpow_le_r_pow hν0 k) (by norm_num)
      have hconst : (1 - r)⁻¹ * C_T4 * ((1 - r) * r ^ k * Z4_k k t w) =
          12 * ((d : ℝ) + (d : ℝ) ^ 2) * Bga * (2 * r ^ k) * Z4_k k t w := by
        rw [show (1 - r)⁻¹ * C_T4 * ((1 - r) * r ^ k * Z4_k k t w) =
            ((1 - r)⁻¹ * (1 - r)) * (C_T4 * r ^ k * Z4_k k t w) by ring,
          inv_mul_cancel₀ h1mr.ne', one_mul]
        dsimp only [C_T4]; ring
      rw [hconst]
      calc 2 * a ^ (2 - u) * _
          ≤ 2 * a ^ (2 - u) * (6 * ((d : ℝ) + (d : ℝ) ^ 2) * (s : ℝ) * (Bga * Z4_k k t w)) :=
            mul_le_mul_of_nonneg_left (hy11.trans (mul_le_mul_of_nonneg_left (hz4.2.2.1 w) (by positivity))) (by positivity)
        _ = 12 * ((d : ℝ) + (d : ℝ) ^ 2) * Bga * (a ^ (2 - u) * (s : ℝ)) * Z4_k k t w := by ring
        _ ≤ 12 * ((d : ℝ) + (d : ℝ) ^ 2) * Bga * (2 * r ^ k) * Z4_k k t w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_as (by positivity)) (hz4.1 w)
    -- Term 5: `∑_{ret} 2 |y(v_i)| ∑ z B i z |Δ_z| ≤ 2 ∑ i ∑ z |y(v_i)| B i z |Δ_z|`
    have hT5_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * |AH.biasAt P (AH.pivAt P w i)| * ∑ z : V, B i z * |occH P Qd w ρ z - occG P z| else 0) ≤
        2 * ∑ i : Fin t, ∑ z : V, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : 2 * |AH.biasAt P (AH.pivAt P w i)| * ∑ z : V, B i z * |occH P Qd w ρ z - occG P z| =
          2 * ∑ z : V, |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      split_ifs
      · exact le_of_eq heq
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ =>
          mul_nonneg (mul_nonneg (abs_nonneg _) (branchW_nonneg P ..)) (abs_nonneg _))
    -- Term 6a: `8 * y2Cost`
    have hT6a_sum : (∑ i : Fin t, if isRetained P w a₀ i then 8 * y2Cost P η (AH.pivAt P w i) else 0) ≤
        8 * cumSum P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) t w := by
      rw [cumSum_bare_eq_sum_fin P _ w hw, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨bsi, hbai, hcuri, -, -⟩ := bareAt_some_of_bareLive P w hw i
      rw [bareAt_eq_wpre] at hbai
      have hcur_eq : SCClkRows.curVal P (y2Cost P η) i.1 (SCGreen.wpre w i.1 (le_of_lt i.2)) =
          y2Cost P η (AH.pivAt P w i) := by unfold SCClkRows.curVal; rw [hbai]; dsimp only; rw [hcuri]
      rw [hcur_eq]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (hy2_nn _)
    -- Term 6b: `2 * D0`
    have hT6b_sum : (∑ i : Fin t, if isRetained P w a₀ i then
          2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2 else 0) ≤
        2 * D0 P Qd w ρ := by
      unfold D0; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hret hexc
      · exact absurd hexc hret.1
      · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hord := ordNbr_spec P hd w hw hret.1
        refine le_trans ?_ (Finset.single_le_sum (f := fun s =>
          match AH.slotAt P w i s with
          | some r => (occH P Qd w ρ r - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2
          | none => 0) (fun s _ => by cases AH.slotAt P w i s <;> [exact le_rfl; exact sq_nonneg _]) hord.1)
        rw [hord.2.1]
      · exact mul_nonneg (by norm_num) le_rfl
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => by
          cases AH.slotAt P w i s <;> [exact le_rfl; exact sq_nonneg _])
    -- Combine all retained terms!
    have hpart_ret : (∑ i : Fin t, if isRetained P w a₀ i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) ≤
        A 5 * Zcomp 5 t w + A 6 * Zcomp 6 t w +
        A 7 * Zcomp 7 t w + A 8 * Zcomp 8 t w +
        48 * C_comb ^ 2 * cumSum P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) t w +
        12 * C_comb ^ 2 * D0 P Qd w ρ +
        12 * C_comb ^ 2 * ∑ i : Fin t, ∑ z : V,
          |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| := by
      have hsum_ret : (∑ i : Fin t, if isRetained P w a₀ i then AH.biasAt P (AH.pivAt P w i) ^ 2 else 0) ≤
          6 * C_comb ^ 2 * (
            (∑ i : Fin t, if isRetained P w a₀ i then
              2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) *
                (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|) : ℝ) ^ 2 *
                Fih P hd w i (K₁ * (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) ^ 2) else 0) +
            (∑ i : Fin t, if isRetained P w a₀ i then
              2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (1 + ν) *
                PiVal P hd w i (scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|))
                  (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) +
            (∑ i : Fin t, if isRetained P w a₀ i then
              2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
                Fih P hd w i (3 * scaleM ν (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) +
            (∑ i : Fin t, if isRetained P w a₀ i then
              2 * scaleA (scaleK |AH.biasAt P (AH.pivAt P w i)|) ^ (2 - u) *
                LiVal P hd w i (scaleS δ (scaleK |AH.biasAt P (AH.pivAt P w i)|)) else 0) +
            (∑ i : Fin t, if isRetained P w a₀ i then
              2 * |AH.biasAt P (AH.pivAt P w i)| *
                ∑ z : V, B i z * |occH P Qd w ρ z - occG P z| else 0) +
            ((∑ i : Fin t, if isRetained P w a₀ i then 8 * y2Cost P η (AH.pivAt P w i) else 0) +
             (∑ i : Fin t, if isRetained P w a₀ i then
              2 * (occH P Qd w ρ (ordNbr P hd w i) - (1 - priAt Qd ρ i) / (d : ℝ)) ^ 2 else 0))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hret : isRetained P w a₀ i
        · simp only [if_pos hret]; exact hret_pt i hret
        · simp only [if_neg hret, add_zero, mul_zero]; exact le_rfl
      refine hsum_ret.trans ?_
      have h6_nn : (0 : ℝ) ≤ 6 * C_comb ^ 2 := by positivity
      have hstep := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1_sum hT2_sum) hT3_sum) hT4_sum) hT5_sum)
          (add_le_add hT6a_sum hT6b_sum)) h6_nn
      refine hstep.trans (le_of_eq ?_)
      rw [hA5, hA6, hA7, hA8]; ring
    -- Combine `hpart_big` + `48 * C_comb^2 * cumSum (curVal (y2Cost η))` into `A 4 * Zcomp 4`!
    have hZ4_bd : (a₀⁻¹ + 48 * C_comb ^ 2) * cumSum P.bareLiveP (SCClkRows.curVal P (y2Cost P η)) t w ≤
        A 4 * Zcomp 4 t w := by
      have hc4 := (norm_charge_of_unifRem P _ hcur_y2_nn hMy2_pos hUnif_y2 t n).2.2.1 w
      rw [hA4, hZ4, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc4 (by positivity)
    -- Sum `Zcomp 2..8 ≤ Z t w ρ`!
    have hZ_28 : A 2 * Zcomp 2 t w + A 3 * Zcomp 3 t w +
        A 4 * Zcomp 4 t w + A 5 * Zcomp 5 t w +
        A 6 * Zcomp 6 t w + A 7 * Zcomp 7 t w +
        A 8 * Zcomp 8 t w ≤ Z t w ρ := by
      have hsub := hZ_ge_sum ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9))
      have heq : ∑ j ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 9)), A j * Zcomp j t w =
          A 2 * Zcomp 2 t w + A 3 * Zcomp 3 t w +
          A 4 * Zcomp 4 t w + A 5 * Zcomp 5 t w +
          A 6 * Zcomp 6 t w + A 7 * Zcomp 7 t w +
          A 8 * Zcomp 8 t w := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        ring
      exact heq ▸ hsub
    have hD0_nn : 0 ≤ D0 P Qd w ρ := by
      unfold D0
      exact Finset.sum_nonneg fun i _ => by
        split_ifs
        · exact le_rfl
        · exact Finset.sum_nonneg fun s _ => by cases AH.slotAt P w i s <;> [exact le_rfl; exact sq_nonneg _]
    have hB_nn : 0 ≤ ∑ i : Fin t, ∑ z : V,
        |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (branchW_nonneg P ..)) (abs_nonneg _)
    have hZ_nn_pt : 0 ≤ Z t w ρ := hZ_nn t w ρ
    have hY0_bd : Y0 P w ≤ Z t w ρ + 12 * C_comb ^ 2 * D0 P Qd w ρ +
        12 * C_comb ^ 2 * ∑ i : Fin t, ∑ z : V,
          |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| :=
      combine_Y0_terms hY0_split hpart_exc hpart_big hpart_ret hZ4_bd hZ_28
    have h1 : Z t w ρ ≤ CT * Z t w ρ := le_mul_of_one_le_left hZ_nn_pt hCT_ge1
    have h2 : 12 * C_comb ^ 2 * D0 P Qd w ρ ≤ CT * D0 P Qd w ρ :=
      mul_le_mul_of_nonneg_right hCT_ge12 hD0_nn
    have h3 : 12 * C_comb ^ 2 * ∑ i : Fin t, ∑ z : V,
          |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| ≤
        CT * ∑ i : Fin t, ∑ z : V,
          |AH.biasAt P (AH.pivAt P w i)| * B i z * |occH P Qd w ρ z - occG P z| :=
      mul_le_mul_of_nonneg_right hCT_ge12 hB_nn
    exact combine_final_CT hY0_bd h1 h2 h3

end assembly

end Tr

namespace N

/-- **[TRANSPORT]** (`SCStaticNodes.lean:87`, verbatim frozen type): complete proof of the static
transport inequality (`static.md` §4 (Y7)–(Y12) and §5). -/
theorem transport_proof {d : ℕ} (hd : 2 ≤ d) (H_y2 : Y2Stmt d) (H_y1 : Y1Stmt d) :
    TransportStmt d := by
  have _ := H_y1
  exact Tr.transport_main hd H_y2

end N

end SCStatic
end CritFPTAS
