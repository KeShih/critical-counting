import CriticalCounting.HardCore.Forecast.VirtualField

/-!
# From virtual mixed derivatives to the physical forecast estimate

The analytic input is (II), an integrated bound on order-R differences
under the product of the unary passing laws. The selector is never inserted
in that product. A discarded coarse tag can be encoded by setting its
extra unary tests to false; it requires no derivative inequality. The
only loss measured on the original seeds is rejection of an *alive* draw.

All times at and beyond the initial set cardinality are free. On earlier
times we ask for a numerical degree and error allocation, not a bound on an
ANOVA sector or the distance to a span. This reduction does not supply
geometric discard estimates, physical derivative bounds or their uniform
parameter choices.

Integration notes (review). Status: conditional bookkeeping that ends in the actual forecast object. Hypotheses: PortInj, 2 ≤ d and a Good root s. forecast_of_mixed then gives P.ForecastEstimate s L h U B, the same Prop used in ForecastTheorem and in Wiring's ForecastAt: same nomSeedLaw, tests D_t(h), targets curAngle and readoutVal zero on dead histories (target_ang, target_readout), tolerance e^{-L}, all t. The inputs are 1 ≤ h, 2 ≤ M, B ≤ M, the cube embedding into U, and, for every t < |S|, for the current angle and for every Gf ∈ AnalyticReadout d U B, an Allocation. An Allocation supplies, per level r, an extra unary screen E_r and an Order D_r such that: (a) Mixed holds for both Re and Im. Mixed is the base-averaged (II) for the union-only virtual child tuple, c_R² Σ_{|Q|=R} pairSq ≤ C, under the passing law conditioned on unaryPass ∧ E ∧ ownStart. It is required at every tag with all pass masses positive, averaging over all base draws, including jointly illegal and high-score ones. (b) 1 + Σ_r (j_r + k_r) ≤ h with k_r = cutoff(R, α, a) = R + ⌈4e^a R²/α²⌉. (c) Σ_r 4(2M²·discard_r + 2·validityCost(cells r, j_r, k_r, M, 1, C e^{-aR})) ≤ e^{-2L}, where discard_r = Pr_orig(live ∧ some E_r test fails). Times t ≥ |S| are dead and use the terminal-only budget. The 4^R replacement factor is paid by the larger cutoff; the paper's 2^R gain is not used. The product of pass masses is replaced by 1. This is valid since it is ≤ 1, but every positive tag must then meet the same err budget. Tags the paper discards (tiny endpoint transition, low unary pass, low joint event) must be removed through E (E c ≡ false, false_tag), and their live mass is charged in discard. E and D may depend on t and on the readout. Relative to the dependency table, this closes step 14 on the actual virtual field, selector and original block law. It closes the structural part of step 15 (Re/Im on the same original target, terminal seed reserved, all times) and applies step 16. Still open: Mixed itself, i.e. steps 0–11, the passing-law density transfer, the profile/score bound and the exceptional-base payment; a concrete E with bounds on its discard (step 13); and the numerical part of step 15, a uniform choice of R, α, a, j, k achieving h = ⌈L^C⌉ for all graphs, roots, times and readouts. In particular, neither ForecastTheorem nor ForecastAt d C (U = Uread d, B = Bread d, K0 = 0, which Wiring consumes) is proved. Allocation is trivially satisfiable at h of order t (take R > cells r, so the sum in Mixed is empty), so its content lies entirely in the polylogarithmic regime. No Gram-oracle construction and no runtime statement.

Integration notes (review, hypothesis lens). Status: a conditional, exact reduction. Given PortInj, 2 ≤ d, a Good root, 1 ≤ h, 2 ≤ M, B ≤ M and U ⊇ [0,2]^d, forecast_of_mixed proves P.ForecastEstimate s L h U B for every t : ℕ, for the current angle and for every Gf ∈ AnalyticReadout d U B, on the original nomSeedLaw with tolerance e^{-L}. It goes through forecast_of_levels and asks for an Allocation only when t < |s.S|. For t ≥ |s.S| the target is identically zero by histOf_eq_none. For t ≤ 1 (padExp t = 0), Allocation reduces to 1 ≤ h. An Allocation at time t picks, per level r, an arbitrary per-tag, per-word screen E_r and an Order (j, R, α, a, C). It requires (i) Mixed for both Re and Im; (ii) 1 + Σ_r (j_r + k_r) ≤ h with k_r = R_r + ⌈4e^{a_r}R_r²/α_r²⌉; and (iii) Σ_r [4M²·disc_r + 8·C_r e^{-a_r R_r} + 32 M²(Σ_{i≤k_r} C(m_r,i)2^i)²(256/257)^{j_r+1}] ≤ e^{-2L}, where m_r = cells r. The last term forces j_r of roughly 514(L + k_r log(2m_r+1)) at every level. Mixed is not the pointwise (II) of Appendix E. It is the base-averaged form: c_R² Σ_{|Q|=R} E_{x,y}|∂_Q part(g∘field)|² ≤ C, with x and y both drawn from the product conditioned on each word's unary pass (internal legality, E and its own start test, never the joint chronology). It is required at every tag with all pass masses positive, including jointly invalid draws, with exceptional bases charged inside C. It is implied by (II) at good bases plus their crude cost. disc_r = Pr_nominal(live ∧ some E_r fails) is the exact loss. Tag-level discards (tiny endpoint transitions, low pass, low joint event, zero-weight tags) are encoded as E ≡ false (false_tag), so disc_r must bound the full live mass of every rejected tag as well as the raw screen failures on retained tags. Charging P = 1 in place of the pass product is a valid upper bound. E and D may depend on t and on the readout. Degenerate choices (R > cells r, which makes Mixed hold with C = 0, or a point-mass E) give only the trivial degree, of order t, or move all the mass into disc. The content therefore lies in meeting (iii) with h = ⌈L^C⌉. Still open: the proof of Mixed (order induction (I), score and profile bounds, screened density, the analytic Cauchy step); concrete screens and bounds on disc from (G1)–(G5) and the step-13 discards; and graph-uniform parameters R ≍ L, α ≥ L^{-A} and j_r that give one exponent C, and hence ForecastTheorem. There is no runtime content.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-branch-mixed (sha256 bf68fbab...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers.Dyadic.Branch

open Finset Seeds Integration Fourier Chronology
open scoped Classical

/-- Common numerical choices for both components of one readout and one level. -/
structure Order where
  j : ℕ
  R : ℕ
  α : ℝ
  a : ℝ
  C : ℝ
  hα : 0 < α
  hC : 0 ≤ C

def Order.k (D : Order) : ℕ := ForecastSwap.cutoff D.R D.α D.a

def Order.err (D : Order) : ℝ := D.C * Real.exp (-D.a * (D.R : ℝ))

def part (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem abs_part (b : Bool) (z : ℂ) : |part b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_im_le_norm z
  · exact Complex.abs_re_le_norm z

theorem part_zero (b : Bool) : part b 0 = 0 := by cases b <;> rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d) (s : HState V d) (t : ℕ)

abbrev Read (d : ℕ) := (Fin d → ℝ) → ℂ

def target (g : Read d) (σ : P.Sd s t) : ℂ :=
  if P.liveS s t σ then g (fun k => P.childAngle G (lamC d) s t (P.Xs s t σ) k) else 0

/-- This is the current-angle observable computed on the *physical* history. -/
theorem target_ang (hd : 2 ≤ d) (hs : P.Good s) :
    target P s t (fun y => (angF (lamC d) y : ℂ)) =
      (fun σ => (P.curAngle G (lamC d) s t (P.Xs s t σ) : ℂ)) := by
  funext σ
  unfold target PortNumbering.liveS PortNumbering.curAngle PortNumbering.childAngle
  cases h : P.histOf s (P.Xs s t σ) t with
  | none => simp [PortNumbering.stAngle]
  | some st =>
    simp only [Option.isSome_some, if_true, Option.bind_some, PortNumbering.stAngle]
    exact congrArg Complex.ofReal (P.gibbs (lamC_pos hd).le (P.histOf_card hs _ _ h).1).symm

def Bounded (g : Read d) (M : ℝ) : Prop :=
  ∀ y, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → ‖g y‖ ≤ M

theorem target_bound (hd : 2 ≤ d) {g : Read d} {M : ℝ} (hM : 0 ≤ M)
    (hg : Bounded g M) (σ : P.Sd s t) : ‖target P s t g σ‖ ≤ M := by
  unfold target
  split
  · apply hg
    intro i
    unfold PortNumbering.childAngle
    apply P.stAngle_mem hd
    intro st' h
    cases hq : P.histOf s (P.Xs s t σ) t with
    | none => rw [hq] at h; cases h
    | some st => rw [hq] at h; exact P.child_good h
  · simpa using hM

variable (r : Fin (PortNumbering.padExp t))

abbrev Coarse := Tag (positions r) (NomAlph P s t)
abbrev Words := ∀ j, NomBlocks P s t r j
abbrev Extra := Coarse P s t r → ∀ j, NomBlocks P s t r j → Prop

/-- Only the tag, not the arbitrary completion, will survive assembly. -/
def rep (c : Coarse P s t r) : P.Sd s t :=
  assemble (positions r) c (groups (positions r) (P.defaultSeed s t))

omit [DecidableRel G.Adj] in
theorem draw_rep (σ : P.Sd s t) :
    draw P s t r (rep P s t r (tag (positions r) σ)) (groups (positions r) σ) = σ := by
  unfold draw rep
  rw [assemble_tag, assemble_self]

variable (E : Extra P s t r)

/-- Rejection of a coarse tag may be implemented by false unary tests. -/
def passes (σ : P.Sd s t) : Prop :=
  ∀ j, E (tag (positions r) σ) j (groups (positions r) σ j)

/-- Probability, on the original nominal law, of losing an alive history. -/
def discard : ℝ := ∑ σ : P.Sd s t,
  P.wS s t σ * (if P.liveS s t σ = true ∧ ¬ passes P s t r E σ then (1 : ℝ) else 0)

def passTest (c : Coarse P s t r) :=
  screens P s t r (rep P s t r c)
    (fun j z => E c j z ∧ ownStart P s t r (rep P s t r c) j z)

def passing (c : Coarse P s t r) := screenLaw (rawBlocks P s t r) (passTest P s t r E c)

def positive (c : Coarse P s t r) : Prop :=
  ∀ j, 0 < screenMass (rawBlocks P s t r) (passTest P s t r E c) j

omit [DecidableRel G.Adj] in
/-- A forgotten tag incurs only its original live mass. -/
theorem false_tag (c : Coarse P s t r) (he : ∀ j z, ¬ E c j z) :
    ¬ positive P s t r E c := by
  let j : Fin (cells r) := ⟨0, by unfold cells; positivity⟩
  have hn : ∀ z, ¬ passTest P s t r E c j z := fun z hz => he j z hz.1.1
  intro h
  have hp := h j
  simp [screenMass, hn] at hp

/-- Total virtual child tuple. No condition is placed on joint legality. -/
def values (c : Coarse P s t r) (x : Words P s t r)
    (I : Finset (Fin (cells r))) (y : Words P s t r) : Fin d → ℝ :=
  let σ := rep P s t r c
  field P s t σ (anchors P s t r σ ∪ ForecastSwap.erased (erasures P s t r σ) x I y)

def baseVal (c : Coarse P s t r) (x : Words P s t r) : Fin d → ℝ :=
  field P s t (rep P s t r c) (prior P s t r (rep P s t r c) x)

variable (g : Read d) (b : Bool)

def reconstructedPart (c : Coarse P s t r) (x : Words P s t r) : ℝ :=
  gate P s t (rep P s t r c) r (E c) x * part b (g (baseVal P s t r c x))

/-- After assembly the sole possible discrepancy is an extra unary rejection. -/
theorem exact_part (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s) (σ : P.Sd s t) :
    reconstructedPart P s t r E g b (tag (positions r) σ) (groups (positions r) σ) =
      if passes P s t r E σ then part b (target P s t g σ) else 0 := by
  let c := tag (positions r) σ
  let x := groups (positions r) σ
  let τ := rep P s t r c
  have hd' : 1 ≤ d := by omega
  have hw : gate P s t τ r (E c) x =
      if passes P s t r E σ ∧ P.liveS s t σ = true then (1 : ℝ) else 0 := by
    have hh := selector_with_start P s t r τ (E c) hinj hd' hs x
    have he : draw P s t r τ x = σ := draw_rep P s t r σ
    rw [he] at hh
    unfold gate SelectorCNF.value SelectorCNF.truth
    exact if_congr hh rfl rfl
  change gate P s t τ r (E c) x * part b (g (baseVal P s t r c x)) = _
  rw [hw]
  by_cases hl : P.liveS s t σ = true
  · have hlive : (P.histOf s (P.Xs s t σ) t).isSome = true := hl
    obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hlive
    have hv : baseVal P s t r c x =
        fun k => P.childAngle G (lamC d) s t (P.Xs s t σ) k := by
      have he : draw P s t r τ x = σ := draw_rep P s t r σ
      have hz := field_live P s t τ r hinj hd' hs x (st := st)
      rw [he] at hz
      exact hz hst
    rw [hv]
    by_cases hp : passes P s t r E σ <;> simp [target, hl, hp]
  · simp [target, hl, part_zero]

/-- Only the nominal mass of discarded live trajectories is charged. -/
theorem discard_bound (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    {M : ℝ} (hM : 0 ≤ M) (hg : Bounded g M) :
    ∑ σ : P.Sd s t, P.wS s t σ * (part b (target P s t g σ) -
      reconstructedPart P s t r E g b (tag (positions r) σ) (groups (positions r) σ))^2 ≤
      M^2 * discard P s t r E := by
  unfold discard
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [exact_part P s t r E g b hinj hd hs σ, mul_left_comm (M^2)]
  have hw : 0 ≤ P.wS s t σ :=
    pmass_nonneg (μ := P.nomSeedLaw (rootDart s) t) (fun i z => (seedLaw_pos _ _ i z).le) σ
  apply mul_le_mul_of_nonneg_left _ hw
  by_cases hp : passes P s t r E σ
  · simp [hp]
  by_cases hl : P.liveS s t σ = true
  · have h := (abs_part b _).trans (target_bound P s t hd hM hg σ)
    have hsquare := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hsquare
    simpa [hp, hl] using hsquare
  · simp [hp, hl, target, part_zero]

variable (D : Order)

/-- Integrated mixed-difference bound (II), not the fixed-draw hypothesis (I).
It is requested only on branches where *every* unary pass mass is positive. -/
def Mixed : Prop :=
  ∀ c : Coarse P s t r, positive P s t r E c →
    (Triangular.weight D.α D.R)^2 *
      (∑ Q ∈ (univ : Finset (Fin (cells r))).powersetCard D.R,
        ForecastSwap.pairSq (passing P s t r E c)
          (ForecastSwap.row (fun x I y => part b (g (values P s t r c x I y))) Q)) ≤ D.C

def branchCost (M : ℝ) : ℝ := validityCost (cells r) D.j D.k M 1 D.err

/-- Selector recovery on the original block law. No branch weight or
pass mass is inverted in the estimate. -/
theorem one_branch (hd : 2 ≤ d) {M : ℝ} (hg : Bounded g M)
    (hII : Mixed P s t r E g b D) (c : Coarse P s t r) :
    ∃ f : Words P s t r → ℝ, ∑ x, pmass (rawBlocks P s t r) x *
      (reconstructedPart P s t r E g b c x - anovaTrunc (rawBlocks P s t r)
        (D.j + D.k) f x)^2 ≤ branchCost t r D M := by
  have hμ : ∀ i z, 0 ≤ rawBlocks P s t r i z :=
    blockLaw_nonneg (positions r) (μ := P.nomSeedLaw (rootDart s) t)
      (fun i z => (seedLaw_pos _ _ i z).le)
  have h1 : ∀ i, ∑ z, rawBlocks P s t r i z = 1 :=
    sum_blockLaw (positions r) (μ := P.nomSeedLaw (rootDart s) t) (fun i => sum_seedLaw _ _ i)
  let σ := rep P s t r c
  let good := passTest P s t r E c
  let ex := fun j z => E c j z ∧ ownStart P s t r σ j z
  let f := fun x => part b (g (baseVal P s t r c x))
  have hf : ∀ x, |f x| ≤ M := fun x =>
    (abs_part b _).trans (hg _ (field_mem P s t σ hd _))
  have he : (∀ i, 0 < screenMass (rawBlocks P s t r) good i) →
      ∑ x, pmass (passing P s t r E c) x *
        (f x - anovaTrunc (passing P s t r E c) D.k f x)^2 ≤ D.err := by
    intro hp
    exact ForecastSwap.tail_weighted (screenLaw_nonneg good hμ) (screenLaw_sum good h1)
      (field_activated P s t σ r (fun y => part b (g y)))
      D.hα D.a D.R D.k le_rfl D.C (hII c hp)
  obtain ⟨w,hw⟩ := screened_recovery good hμ h1 (tests P s t r σ ex)
    (screens_of_holds P s t r σ ex) f D.j D.k M D.err hf he
  refine ⟨w, hw.trans ?_⟩
  have her : 0 ≤ D.err := mul_nonneg D.hC (Real.exp_pos _).le
  unfold branchCost validityCost
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (screen_probability good hμ h1).2 her)
    (by norm_num : (0 : ℝ) ≤ 2)) le_rfl

def componentCost (M : ℝ) : ℝ :=
  2 * (M^2 * discard P s t r E) + 2 * branchCost t r D M

/-- Energy bound on original midpoint sectors for one real component. -/
theorem one_component (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    {M : ℝ} (hM : 0 ≤ M) (hg : Bounded g M) (hII : Mixed P s t r E g b D) :
    ∑ A ∈ over (midpoints r) (D.j + D.k), energy (P.nomSeedLaw (rootDart s) t)
      (fun σ => part b (target P s t g σ)) A ≤ componentCost P s t r E D M := by
  refine (nominal_branch_energy P s t r (D.j + D.k)
    (fun σ => part b (target P s t g σ)) (reconstructedPart P s t r E g b)
    (fun _ => branchCost t r D M) (M^2 * discard P s t r E)
    (one_branch P s t r E g b D hd hg hII)
    (discard_bound P s t r E g b hinj hd hs hM hg)).trans_eq ?_
  rw [← sum_mul, sum_tagWeight (positions r) (μ := P.nomSeedLaw (rootDart s) t)
    (fun i => sum_seedLaw _ _ i), one_mul]
  rfl

/-- Both coordinates use the same tests and degree, but may have different approximants. -/
theorem one_level (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    {M : ℝ} (hM : 0 ≤ M) (hg : Bounded g M) (hII : ∀ b, Mixed P s t r E g b D) :
    ∑ A ∈ over (midpoints r) (D.j + D.k), cEnergy (P.nomSeedLaw (rootDart s) t)
      (target P s t g) A ≤ 2 * componentCost P s t r E D M := by
  unfold cEnergy
  rw [sum_add_distrib, two_mul]
  exact add_le_add (one_component P s t r E g true D hinj hd hs hM hg (hII true))
    (one_component P s t r E g false D hinj hd hs hM hg (hII false))

/-- Concrete input at a single time: only (II), degree arithmetic, and the
original rejection probabilities appear; no ANOVA-sector inequality. -/
def Allocation (M L : ℝ) (h : ℕ) : Prop :=
  ∃ (E : ∀ r, Extra P s t r) (D : Fin (PortNumbering.padExp t) → Order),
    (∀ r b, Mixed P s t r (E r) g b (D r)) ∧
    1 + ∑ r, ((D r).j + (D r).k) ≤ h ∧
    ∑ r, 2 * componentCost P s t r (E r) (D r) M ≤ Real.exp (-L)^2

theorem levels (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    {M L : ℝ} {h : ℕ} (hh : 1 ≤ h) (hM : 0 ≤ M) (hg : Bounded g M)
    (ha : t < s.S.card → Allocation P s t g M L h) :
    LevelBudget (b := PortNumbering.padExp t) (P.nomSeedLaw (rootDart s) t)
      (target P s t g) h (Real.exp (-L)) := by
  rcases Nat.lt_or_ge t s.S.card with ht | ht
  · obtain ⟨E,D,hII,hk,he⟩ := ha ht
    refine ⟨fun r => (D r).j + (D r).k, hk, le_trans ?_ he⟩
    exact sum_le_sum fun r _ => one_level P s t r (E r) g (D r) hinj hd hs hM hg (hII r)
  · have hz : target P s t g = fun _ => 0 := by
      funext σ
      simp [target, PortNumbering.liveS, P.histOf_eq_none hs _ ht]
    refine ⟨fun _ => 0, by simp [hh], ?_⟩
    rw [hz]
    simp [cEnergy, energy, anova, condMean, sq_nonneg]

/-- Readout agreement, unfolded before using the projection interface. -/
theorem target_readout (Gf : (Fin d → ℂ) → ℂ) :
    target P s t (fun y => Gf (fun k => (y k : ℂ))) =
      fun σ => P.readoutVal G (lamC d) s t Gf (P.nomDecode (rootDart s) t σ) := by
  funext σ
  unfold target PortNumbering.liveS PortNumbering.readoutVal PortNumbering.Xs
  rfl

/-- Direct conditional forecast on every time, including times with no live
history. The parameter M is a common sup bound for the original targets. -/
theorem forecast_of_mixed (hinj : P.PortInj) (hd : 2 ≤ d) (hs : P.Good s)
    (L : ℝ) (h : ℕ) (U : Set (Fin d → ℂ)) (B M : ℝ)
    (hh : 1 ≤ h) (hm : 2 ≤ M) (hB : B ≤ M)
    (hU : ∀ y : Fin d → ℝ, (∀ i, y i ∈ Set.Icc (0 : ℝ) 2) → (fun i => (y i : ℂ)) ∈ U)
    (hcur : ∀ t < s.S.card, Allocation P s t (fun y => (angF (lamC d) y : ℂ)) M L h)
    (hread : ∀ t < s.S.card, ∀ Gf ∈ AnalyticReadout d U B,
      Allocation P s t (fun y => Gf (fun k => (y k : ℂ))) M L h) :
    P.ForecastEstimate s L h U B := by
  have hM : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 2) hm
  apply forecast_of_levels
  · intro t
    have hb : Bounded (fun y : Fin d → ℝ => (angF (lamC d) y : ℂ)) M := by
      intro y _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (angF_mem_Ico hd y).1]
      exact (angF_mem_Ico hd y).2.le.trans hm
    have h0 := levels P s t _ hinj hd hs hh hM hb (hcur t)
    rw [target_ang P s t hd hs] at h0
    exact h0
  · intro t Gf hGf
    have hb : Bounded (fun y : Fin d → ℝ => Gf (fun k => (y k : ℂ))) M :=
      fun y hy => (hGf.2 _ (hU y hy)).trans hB
    have h0 := levels P s t (fun y => Gf (fun k => (y k : ℂ))) hinj hd hs
      hh hM hb (fun ht => hread t ht Gf hGf)
    rw [target_readout P s t Gf] at h0
    exact h0

end CriticalCounting.ForecastLayers.Dyadic.Branch
